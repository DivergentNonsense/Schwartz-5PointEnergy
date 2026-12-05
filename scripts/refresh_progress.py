"""Export the task index, pull-request activity, and Lean contribution totals."""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
import gzip
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from urllib.parse import quote
from urllib.request import Request, urlopen


REPO = "Phat-137/Schwartz-5PointEnergy"
HOST_LOGIN = REPO.split("/", 1)[0]
REPO_URL = f"https://github.com/{REPO}"
API = f"https://api.github.com/repos/{REPO}"
RAW = f"https://raw.githubusercontent.com/{REPO}"
OUTPUT = Path(__file__).resolve().parent / "dist" / "progress-data.js"
PREFIX = "window.PROJECT_PROGRESS = "
TASK_ID = r"(?:G[0-6]|C)-[A-Z0-9]+(?:-[A-Z0-9]+)*"
TASK_ROW = re.compile(
    rf"^\|\s*\[(?P<id>{TASK_ID}) (?P<title>[^\]]+)\]"
    r"\((?P<file>[^()]+)\)\s*\|\s*(?P<note>[^|]+)\|\s*$"
)
TASK_IN_TITLE = re.compile(rf"(?<![A-Z0-9-])({TASK_ID})(?![A-Z0-9-])")
DEPENDENCY_RANGE = re.compile(
    r"(?<![A-Z0-9-])(?P<prefix>(?:G[0-6]|C)-)(?P<first>[0-9]+)\s*"
    r"(?:至|到|[–—~～]|-(?=(?:G[0-6]|C)-))\s*(?P=prefix)?(?P<last>[0-9]+)(?![A-Z0-9-])"
)
SHARED_CONTEXT = re.compile(rf"[（(]\s*{TASK_ID}\s*(?:亦)?共用\s*[）)]")
SUBSCRIPTS = str.maketrans("0123456789", "₀₁₂₃₄₅₆₇₈₉")

NAMED_SLICE_ROW = re.compile(
    rf"^\|\s*`(?P<task>{TASK_ID}) · [^`]+`\s*\|"
    r"\s*\[`(?P<slice>[A-Za-z][A-Za-z0-9_]*)`\]\([^)]+\)\s*\|"
    r"[^|]+\|(?P<delivery>[^|]+)\|\s*`python scripts/verify_task\.py"
    r"\s+(?P=task)\s+--slice\s+(?P=slice)`"
)
SHARED_SLICE_SUPPORT = {("G4-4", "BoxSoundness")}
LEAF_DIRECTORY = "FivePointEnergy/Tasks/G6/Leaves/"
SHARD_MANIFEST = "scripts/g6/preliminary-shards-v1.json.gz"
LEAF_FILE = re.compile(r"(?P<potential>[A-Za-z][A-Za-z0-9]*)_(?P<root>root[01])_(?P<path>[0-3]+)\.lean")
TARGET_LEAF_LIST = re.compile(r"路径为 (?P<paths>`[0-3]+`(?:、`[0-3]+`)+)")


def get_bytes(url):
    request = Request(url, headers={"User-Agent": "Schwartz-5PointEnergy-progress"})
    if url.startswith(f"{API}/"):
        token = os.environ.get("GH_TOKEN")
        if token:
            request.add_unredirected_header("Authorization", f"Bearer {token}")
    with urlopen(request, timeout=15) as response:
        return response.read()


def get(url):
    return get_bytes(url).decode("utf-8")


def api(path):
    return json.loads(get(f"{API}/{path}"))


def git_bytes(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args], stderr=subprocess.PIPE)


def git(repo, *args):
    return git_bytes(repo, *args).decode("utf-8")


def project_sources(repo):
    if repo:
        revision, as_of = git(repo, "log", "-1", "--format=%H%n%cI").splitlines()

        def source(path):
            return git(repo, "show", f"{revision}:{path}")
    else:
        head = api("commits/main")
        revision, as_of = head["sha"], head["commit"]["committer"]["date"]

        def source(path):
            return get(f"{RAW}/{revision}/{quote(path)}")

    return revision, as_of, source("TASKS.md"), source("任务发布/README.md")


def named_slice_progress(overview):
    counts = {}
    for line in overview.splitlines():
        if not (row := NAMED_SLICE_ROW.match(line)):
            continue
        task = row["task"]
        delivery = row["delivery"]
        if (task, row["slice"]) in SHARED_SLICE_SUPPORT or "结束认领" in delivery:
            continue
        count = counts.setdefault(task, {"kind": "named", "done": 0, "total": 0, "label": "具名分片已验收"})
        count["total"] += 1
        count["done"] += int(any(mark in delivery for mark in ("已合并", "已验收并合并", "已通过验收")))
    return counts


def committed_leaf_files(repo, revision):
    if repo:
        paths = git(repo, "ls-tree", "-r", "--name-only", "-z", revision, "--", LEAF_DIRECTORY).split("\0")
        return {path.removeprefix(LEAF_DIRECTORY) for path in paths if path.startswith(LEAF_DIRECTORY)}

    data = api(f"git/trees/{revision}?recursive=1")
    if not data.get("truncated"):
        return {
            entry["path"].removeprefix(LEAF_DIRECTORY) for entry in data["tree"]
            if entry["type"] == "blob" and entry["path"].startswith(LEAF_DIRECTORY)
        }

    # A large global tree may be truncated. Descend to the leaf directory directly.
    tree_id = revision
    for component in LEAF_DIRECTORY.rstrip("/").split("/"):
        result = api(f"git/trees/{tree_id}")
        if result.get("truncated"):
            raise ValueError("GitHub 截断了叶盒目录记录。")
        tree = next((entry for entry in result["tree"]
                     if entry["path"] == component and entry["type"] == "tree"), None)
        if tree is None:
            return set()
        tree_id = tree["sha"]
    result = api(f"git/trees/{tree_id}")
    if result.get("truncated"):
        raise ValueError("GitHub 截断了叶盒文件列表。")
    return {entry["path"] for entry in result["tree"] if entry["type"] == "blob"}


def leaf_slice_progress(repo, revision, overview):
    compressed = (
        git_bytes(repo, "show", f"{revision}:{SHARD_MANIFEST}") if repo
        else get_bytes(f"{RAW}/{revision}/{SHARD_MANIFEST}")
    )
    manifest = json.loads(gzip.decompress(compressed))
    leaf_paths = {root_id: {path for path, _ in root["leaves"]} for root_id, root in manifest["roots"].items()}
    accepted = {}
    for file in committed_leaf_files(repo, revision):
        if match := LEAF_FILE.fullmatch(file):
            accepted.setdefault(match["potential"], set()).add((match["root"], match["path"]))

    # When the merged G6-10 cover narrows the registered scope, only these leaves remain.
    g6_10 = next((row for row in overview.splitlines() if row.startswith("| G6-10 |")), "")
    target_scope = TARGET_LEAF_LIST.search(g6_10)
    counts = {}
    for potential, entry in manifest["potentials"].items():
        task = entry["task_id"]
        required = {(root, path) for root in entry["root_ids"] for path in leaf_paths[root]}
        label = "登记叶盒已验收"
        if task == "G6-10" and target_scope:
            covering_leaves = {("root0", path) for path in re.findall(r"`([0-3]+)`", target_scope["paths"])}
            if len(covering_leaves) != 4 or not covering_leaves <= required:
                raise ValueError("G6-10 的目标域叶盒与母树清单不一致。")
            required = covering_leaves
            label = "目标域叶盒已验收"
        if required:
            counts[task] = {
                "kind": "leaf", "done": len(required & accepted.get(potential, set())),
                "total": len(required), "label": label,
            }
    return counts


def plain(text):
    """Preserve task labels and display short inline notation as plain text."""
    text = re.sub(r"\[([^\]]+)\]\(https?://[^)]+\)", r"\1", text)
    return text.strip().replace("\x60", "").replace("$", "")


def status_of(task_id, note):
    if task_id.startswith("C-"):
        return "shared"
    if note.startswith("已验收并合并"):
        return "complete"
    if note.startswith(("条件组装", "条件证明已合并", "整项条件证明已合并")):
        return "conditional"
    if note.startswith("待交付"):
        return "pending"
    if "已合并" in note:
        return "partial"
    raise ValueError(f"任务 {task_id} 的状态待确认：{note}")


def dependency_note(text):
    def math_label(match):
        label = match[1].replace(r"\Omega^*", "Ω*").replace(r"\Omega", "Ω")
        return re.sub(r"_\{?(\d+)\}?", lambda digits: digits[1].translate(SUBSCRIPTS), label)

    return plain(re.sub(r"\$([^$]+)\$", math_label, text))


def read_dependencies(overview, known_tasks):
    notes = {}
    for line in overview.splitlines():
        if not line.startswith("|"):
            continue
        cells = re.split(r"(?<!\\)\|", line)
        if len(cells) < 5 or (task_id := cells[1].strip()) not in known_tasks:
            continue
        if task_id in notes:
            raise ValueError(f"TASKS.md 的依赖登记重复：{task_id}")
        notes[task_id] = dependency_note(cells[3])
    missing = known_tasks - notes.keys()
    if missing:
        raise ValueError(f"TASKS.md 缺少依赖登记：{', '.join(sorted(missing))}")

    def expand(match):
        first, last = int(match["first"]), int(match["last"])
        prefix = match["prefix"]
        return "、".join(
            sorted(
                (
                    task_id for task_id in known_tasks
                    if task_id.startswith(prefix)
                    and (number := task_id.removeprefix(prefix)).isdigit()
                    and min(first, last) <= int(number) <= max(first, last)
                ),
                key=lambda task_id: int(task_id.removeprefix(prefix)),
                reverse=last < first,
            )
        )

    dependencies = {}
    for task_id, note in notes.items():
        # A parenthetical co-user of a shared definition is a sibling task.
        direct_text = DEPENDENCY_RANGE.sub(expand, SHARED_CONTEXT.sub("", note))
        ids = dict.fromkeys(
            dependency_id for dependency_id in TASK_IN_TITLE.findall(direct_text)
            if dependency_id in known_tasks and dependency_id != task_id
        )
        dependencies[task_id] = {"dependencyIds": list(ids), "dependencyNote": note}
    return dependencies


def read_tasks(revision, overview, index):
    tasks = []
    for line in index.splitlines():
        row = TASK_ROW.fullmatch(line)
        if row is None:
            continue
        task_id = row["id"]
        tasks.append(
            {
                "id": task_id,
                "title": plain(row["title"]),
                "group": task_id.split("-")[0],
                "status": status_of(task_id, row["note"].strip()),
                "note": plain(row["note"]),
                "url": f"{REPO_URL}/blob/{revision}/{quote('任务发布/' + row['file'])}",
            }
        )

    counts = Counter(task["status"] for task in tasks)
    total_pattern = r"共\s*(\d+)\s*项任务"
    overview_line = next((line for line in overview.splitlines() if re.search(total_pattern, line)), "")
    if not overview_line:
        raise ValueError("TASKS.md 缺少任务总数。")
    for pattern, actual in (
        (total_pattern, len(tasks)),
        (r"共\s*(\d+)\s*项已通过验收并合并", counts["complete"]),
        (r"共\s*(\d+)\s*项已交付整项条件证明", counts["conditional"]),
        (r"另有\s*(\d+)\s*项待完成交付", counts["partial"] + counts["pending"]),
    ):
        match = re.search(pattern, overview_line)
        if match and int(match[1]) != actual:
            raise ValueError("TASKS.md 的汇总与任务卡索引存在差异，请核对后更新快照。")
    known_tasks = {task["id"] for task in tasks}
    if not tasks or len(known_tasks) != len(tasks):
        raise ValueError("任务卡索引缺少有效记录，或包含重复编号。")
    dependencies = read_dependencies(overview, known_tasks)
    for task in tasks:
        task.update(dependencies[task["id"]])
    return tasks


def pull_request(pull, known_tasks):
    match = TASK_IN_TITLE.search(pull["title"])
    task_id = match[1] if match and match[1] in known_tasks else None
    return {
        "number": pull["number"],
        "title": pull["title"],
        "url": pull["html_url"],
        "taskId": task_id,
    }


def all_pull_requests():
    pulls = []
    page = 1
    while True:
        pagination = "" if page == 1 else f"&page={page}"
        batch = api(f"pulls?state=all{pagination}")
        pulls.extend(batch)
        if len(batch) < 30:
            return pulls
        page += 1


def read_activity(known_tasks, pulls):
    pull_requests = [
        {**pull_request(pull, known_tasks), "isDraft": pull["draft"]}
        for pull in pulls if pull["state"] == "open"
    ]
    merged = sorted(
        (pull for pull in pulls if pull["merged_at"]),
        key=lambda pull: pull["merged_at"],
        reverse=True,
    )[:10]
    recent = [
        {**pull_request(pull, known_tasks), "mergedAt": pull["merged_at"]}
        for pull in merged
    ]
    return datetime.now(timezone.utc).isoformat(timespec="seconds"), pull_requests, recent


def lean_lines_from_files(resource, key=None):
    total = 0
    for page in range(1, 31):
        response = api(f"{resource}?per_page=100&page={page}")
        files = response[key] if key else response
        total += sum(file["additions"] for file in files if file["filename"].endswith(".lean"))
        if len(files) < 100:
            return total
    raise ValueError(f"{resource} 达到 GitHub 文件清单上限。")


def lean_lines_from_numstat(stats):
    entries = iter(stats.rstrip(b"\0").split(b"\0"))
    total = 0
    for record in entries:
        if not record:
            continue
        added, _, filename = record.split(b"\t", 2)
        if not filename:
            next(entries)  # Previous path of a renamed or copied file.
            filename = next(entries)
        if filename.endswith(b".lean") and added.isdigit():
            total += int(added)
    return total


def lean_lines_added(number):
    # Git parses quoted paths, renames, binary changes and hunk counts in the public diff.
    try:
        diff = get_bytes(f"https://patch-diff.githubusercontent.com/raw/{REPO}/pull/{number}.diff")
        stats = subprocess.check_output(["git", "apply", "--numstat", "-z", "-"], input=diff, stderr=subprocess.PIPE)
        return lean_lines_from_numstat(stats)
    except (OSError, ValueError, StopIteration, subprocess.CalledProcessError):
        # Large PRs can exceed the raw diff limit. File metadata keeps per-file totals.
        return lean_lines_from_files(f"pulls/{number}/files")


def main_direct_commits(merged_shas):
    first_page = api("commits?sha=main&per_page=100")
    head = current = first_page[0]["sha"]
    history = {commit["sha"]: commit for commit in first_page}
    page = 1
    while current:
        while current not in history:
            page += 1
            batch = api(f"commits?sha={head}&per_page=100&page={page}")
            if not batch:
                raise ValueError(f"{current} 缺少主分支提交记录。")
            history.update((commit["sha"], commit) for commit in batch)
        commit = history[current]
        parents = commit["parents"]
        if len(parents) <= 1 and current not in merged_shas and commit.get("author"):
            yield commit
        current = parents[0]["sha"] if parents else None


def direct_lean_lines_added(sha, repo):
    if repo:
        try:
            stats = git_bytes(repo, "diff-tree", "--root", "--no-commit-id", "-r", "--numstat", "-M", "-z", sha)
            return lean_lines_from_numstat(stats)
        except subprocess.CalledProcessError:
            # The local checkout can trail GitHub's main branch.
            pass
    return lean_lines_from_files(f"commits/{sha}", key="files")


def cached_avatar(user, output):
    formats = {b"\x89PNG\r\n\x1a\n": "png", b"\xff\xd8\xff": "jpg", b"GIF8": "gif"}
    directory = output.parent / "avatars"
    for extension in formats.values():
        path = directory / f"{user['id']}.{extension}"
        if path.is_file():
            return f"avatars/{path.name}"
    source = user["avatar_url"]
    try:
        data = get_bytes(f"{source}{'&' if '?' in source else '?'}s=96")
        extension = next((ext for magic, ext in formats.items() if data.startswith(magic)), None)
        if extension:
            path = directory / f"{user['id']}.{extension}"
            directory.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
            return f"avatars/{path.name}"
    except OSError:
        pass
    return source


def read_contributors(pulls, previous_counts, previous_direct_counts, output, repo):
    authors = {}
    merged = {}
    for pull in pulls:
        user = pull.get("user")
        if not user or user["type"] != "User":
            continue
        authors.setdefault(user["id"], user)
        if pull["merged_at"] and pull["base"]["ref"] == "main":
            merged[str(pull["number"])] = pull

    totals = Counter()
    merged_prs = Counter()
    counts = {}
    direct_counts = {}
    merged_shas = {pull["merge_commit_sha"] for pull in pulls if pull["merged_at"] and pull["base"]["ref"] == "main"}
    direct_commits = list(main_direct_commits(merged_shas))
    with ThreadPoolExecutor(max_workers=6) as pool:
        pending = {}
        for number, pull in merged.items():
            cached = previous_counts.get(number)
            if cached and cached["mergeCommit"] == pull["merge_commit_sha"]:
                counts[number] = cached
            else:
                pending[number] = pool.submit(lean_lines_added, number)
        for number, future in pending.items():
            counts[number] = {"mergeCommit": merged[number]["merge_commit_sha"], "additions": future.result()}
        for number, record in counts.items():
            user_id = merged[number]["user"]["id"]
            totals[user_id] += record["additions"]
            merged_prs[user_id] += int(record["additions"] > 0)
        pending_direct = {
            commit["sha"]: pool.submit(direct_lean_lines_added, commit["sha"], repo)
            for commit in direct_commits if commit["sha"] not in previous_direct_counts
        }
        for commit in direct_commits:
            sha = commit["sha"]
            user = commit["author"]
            added = previous_direct_counts[sha] if sha in previous_direct_counts else pending_direct[sha].result()
            direct_counts[sha] = added
            if added and user["type"] == "User":
                authors.setdefault(user["id"], user)
                totals[user["id"]] += added
        avatar_urls = pool.map(lambda user: cached_avatar(user, output), authors.values())
        contributors = [
            {
                "login": user["login"],
                "profileUrl": user["html_url"],
                "avatarUrl": avatar,
                "leanAdded": totals[user_id],
                "mergedLeanPRs": merged_prs[user_id],
                "isHost": user["login"].casefold() == HOST_LOGIN.casefold(),
            }
            for (user_id, user), avatar in zip(authors.items(), avatar_urls)
        ]
    contributors.sort(key=lambda contributor: (-contributor["leanAdded"], contributor["login"].casefold()))
    return datetime.now(timezone.utc).isoformat(timespec="seconds"), contributors, counts, direct_counts


def saved_snapshot(output):
    if output.is_file():
        return json.loads(output.read_text(encoding="utf-8").removeprefix(PREFIX).rstrip().removesuffix(";"))
    return {}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, help="Read task status from the HEAD of a local Git checkout.")
    parser.add_argument("--offline", action="store_true", help="Use --repo and retain saved pull-request activity.")
    parser.add_argument("--require-fresh", action="store_true", help="Fail the export if the snapshot cannot be refreshed.")
    parser.add_argument("--output", type=Path, default=OUTPUT)
    args = parser.parse_args()
    if args.offline and args.repo is None:
        parser.error("--offline requires --repo")
    if args.offline and args.require_fresh:
        parser.error("--require-fresh requires online access")

    revision, as_of, overview, index = project_sources(args.repo)
    tasks = read_tasks(revision, overview, index)
    slices = named_slice_progress(overview)
    try:
        slices.update(leaf_slice_progress(args.repo, revision, overview))
    except (OSError, ValueError, KeyError, subprocess.CalledProcessError) as error:
        if args.require_fresh:
            raise
        print(f"叶盒验收记录暂时不可用。{error}", file=sys.stderr)
    for task in tasks:
        if task["id"] in slices:
            task["sliceProgress"] = slices[task["id"]]
    saved = saved_snapshot(args.output)
    saved_source = saved.get("source", {})
    activity_as_of = saved_source.get("activityAsOf")
    contributors_as_of = saved_source.get("contributorsAsOf")
    pull_requests, recent = saved.get("pullRequests", []), saved.get("recent", [])
    contributors, counts = saved.get("contributors", []), saved.get("mergedLeanLineCounts", {})
    direct_counts = saved.get("directLeanLineCounts", {})
    if not args.offline:
        try:
            pulls = all_pull_requests()
            activity_as_of, pull_requests, recent = read_activity({task["id"] for task in tasks}, pulls)
        except (OSError, ValueError) as error:
            if args.require_fresh:
                raise
            print(f"GitHub PR 快照暂时无法更新，沿用已有记录。{error}", file=sys.stderr)
        else:
            try:
                contributors_as_of, contributors, counts, direct_counts = read_contributors(
                    pulls, counts, direct_counts, args.output, args.repo
                )
            except (OSError, ValueError, KeyError) as error:
                if args.require_fresh:
                    raise
                print(f"贡献统计暂时无法更新，沿用已有记录。{error}", file=sys.stderr)

    payload = {
        "source": {
            "revision": revision,
            "asOf": as_of,
            "activityAsOf": activity_as_of,
            "contributorsAsOf": contributors_as_of,
            "repoUrl": REPO_URL,
        },
        "tasks": tasks,
        "pullRequests": pull_requests,
        "recent": recent,
        "contributors": contributors,
        "mergedLeanLineCounts": counts,
        "directLeanLineCounts": direct_counts,
    }
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(f"{PREFIX}{json.dumps(payload, ensure_ascii=False, indent=2)};\n", encoding="utf-8")
    activity = f"{len(pull_requests)} open pull requests" if activity_as_of else "no PR snapshot"
    print(f"{revision[:7]} | {len(tasks)} tasks | {activity}")


if __name__ == "__main__":
    main()
