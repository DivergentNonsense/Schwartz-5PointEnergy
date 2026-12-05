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

from g6.batch_manifest import BATCH_DIRECTORY, adopted_shards
from g6.shard_manifest import LEAF_DIRECTORY, MANIFEST, covered_analytically, covered_by_certificate, retained_paths

REPO = "Phat-137/Schwartz-5PointEnergy"
HOST_LOGIN = REPO.split("/", 1)[0]
# Repository maintenance committed with the delegated Codex identity.
HOST_DELEGATED_COMMITS = {"53fb007c6a6f30250cceecea0147acf076811929"}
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
SHARD_MANIFEST = f"scripts/g6/{MANIFEST.name}"
BLAME_SPAN = re.compile(rb"(?m)^([0-9a-f]{40}) [0-9]+ [0-9]+ ([0-9]+)$")


def get_bytes(url):
    request = Request(url, headers={"User-Agent": "Schwartz-5PointEnergy-progress"})
    if url == API or url.startswith(f"{API}/"):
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


def committed_files(repo, revision, directory):
    if repo:
        paths = git(repo, "ls-tree", "-r", "--name-only", "-z", revision, "--", directory).split("\0")
        return {path.removeprefix(directory) for path in paths if path.startswith(directory)}

    data = api(f"git/trees/{revision}?recursive=1")
    if not data.get("truncated"):
        return {
            entry["path"].removeprefix(directory) for entry in data["tree"]
            if entry["type"] == "blob" and entry["path"].startswith(directory)
        }

    # A large global tree may be truncated. Descend to the leaf directory directly.
    tree_id = revision
    for component in directory.rstrip("/").split("/"):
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


def leaf_slice_progress(repo, revision):
    compressed = (
        git_bytes(repo, "show", f"{revision}:{SHARD_MANIFEST}") if repo
        else get_bytes(f"{RAW}/{revision}/{SHARD_MANIFEST}")
    )
    manifest = json.loads(gzip.decompress(compressed))
    def roster_source(file):
        path = BATCH_DIRECTORY + file
        return git(repo, "show", f"{revision}:{path}") if repo else get(f"{RAW}/{revision}/{quote(path)}")

    accepted = adopted_shards(manifest, committed_files(repo, revision, LEAF_DIRECTORY),
                              committed_files(repo, revision, BATCH_DIRECTORY), roster_source)

    counts = {}
    for potential, entry in manifest["potentials"].items():
        task = entry["task_id"]
        required = {(root, path) for root in entry["root_ids"] for path in retained_paths(manifest, potential, root)}
        if required:
            analytic = {(root, path) for root, path in required if covered_analytically(manifest, potential, root, path)}
            certified = {(root, path) for root, path in required if covered_by_certificate(manifest, potential, root)}
            certificate_only = (required & (accepted.get(potential, set()) | certified)) - analytic
            counts[task] = {
                "kind": "leaf",
                "label": "根盒比较已覆盖",
                "done": len(analytic) + len(certificate_only),
                "total": len(required),
                "analytic": len(analytic),
                "certificate": len(certificate_only),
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


# Maintenance PRs that extend a contributor's proof; count only their surviving
# lines in the listed proof files against the original contributor's merged PR.
G6_BATCHES = "FivePointEnergy/Tasks/G6/Batches"
HEIGHT_BATCH = f"{G6_BATCHES}/g10SharpSharp_root0_0023131"
PAIR_BATCH = f"{G6_BATCHES}/g4_root0_0022020"
CUBIC_REUSE_COMMIT = "6db960f98356f6205a8cd3484caa8b5eff90da67"
CUBIC_1133023_REUSE_COMMIT = "6af2568ea839b5647ba14b6d5ed501e2f79d3479"
SAME_PATH_REUSE_COMMIT = "1e231cee56b8157a5acdfce4ff62f00bd1657ff2"
DIRECT_ADOPTION_COMMITS = (CUBIC_REUSE_COMMIT, CUBIC_1133023_REUSE_COMMIT, SAME_PATH_REUSE_COMMIT)
ADOPTED_PROOF_FILES = {
    (178, 174): {
        f"{HEIGHT_BATCH}.lean",
        f"{HEIGHT_BATCH}/Horizontal.lean",
        f"{HEIGHT_BATCH}/PairCompression.lean",
        f"{HEIGHT_BATCH}/TwoVariables.lean",
        "FivePointEnergy/Tasks/G6/Task_G6_10.lean",
    },
    (180, 179): {
        f"{PAIR_BATCH}.lean",
        f"{PAIR_BATCH}/Data.lean",
        f"{PAIR_BATCH}/PairInterval.lean",
        f"{PAIR_BATCH}/Replay.lean",
        f"{G6_BATCHES}/g5Flat_root0_0022020.lean",
        f"{G6_BATCHES}/g6_root0_0022020.lean",
        f"{G6_BATCHES}/g10Sharp_root0_0022020.lean",
    },
    ("maintain-g6-coverage-and-claims", 181): {
        f"{G6_BATCHES}/{potential}_root0_1012023.lean" for potential in ("g4", "g6", "g10Sharp")
    },
    ("maintain-g6-coverage-and-claims", 117): {"FivePointEnergy/Tasks/G1/Task_G1_4.lean"},
    ("maintain-g6-coverage-and-claims", 134): {"FivePointEnergy/Tasks/G1/Task_G1_N.lean"},
    ("maintain-g6-coverage-and-claims", 136): {"FivePointEnergy/Tasks/G2/Task_G2_5.lean"},
    (CUBIC_REUSE_COMMIT, 185): {
        f"{G6_BATCHES}/g3_root0_1012030.lean",
        f"{G6_BATCHES}/g3_root0_1012030/Root1012030.lean",
    },
    (CUBIC_REUSE_COMMIT, 198): {
        f"{G6_BATCHES}/g3_root0_1013130.lean",
        f"{G6_BATCHES}/g3_root0_1013130/Root1013130.lean",
    },
    (CUBIC_REUSE_COMMIT, 188): {
        f"{G6_BATCHES}/g3_root0_1013130/Root1022023.lean",
    },
    (CUBIC_REUSE_COMMIT, 194): {
        f"{G6_BATCHES}/g3_root0_1013130/Root1133032.lean",
    },
    (CUBIC_1133023_REUSE_COMMIT, 217): {
        f"{G6_BATCHES}/g3_root0_1133023.lean",
        f"{G6_BATCHES}/g3_root0_1133023/Root1133023.lean",
    },
    (SAME_PATH_REUSE_COMMIT, 215): {
        f"{G6_BATCHES}/g3_root0_1012031.lean",
        f"{G6_BATCHES}/g3_root0_1012031/Root1012031.lean",
        f"{G6_BATCHES}/g3_root0_1012031/Root1012031/",
        f"{G6_BATCHES}/g6_root0_1012031.lean",
        f"{G6_BATCHES}/g6_root0_1012031/",
        f"{G6_BATCHES}/g10Sharp_root0_1012031.lean",
        f"{G6_BATCHES}/g10Sharp_root0_1012031/",
    },
    (SAME_PATH_REUSE_COMMIT, 212): {
        f"{G6_BATCHES}/g3_root0_1012031/Root1023023.lean",
        f"{G6_BATCHES}/g3_root0_1012031/Root1023032.lean",
    },
    (SAME_PATH_REUSE_COMMIT, 214): {
        f"{G6_BATCHES}/g3_root0_1033131.lean",
        f"{G6_BATCHES}/g3_root0_1033131/",
    },
}


def retained_lean_lines(repo, revision, adopted_changes=None):
    """Attribute each tracked Lean line to its adoption commit on the main branch."""
    adopted_changes = adopted_changes or {}
    paths = git(repo, "ls-tree", "-r", "--name-only", "-z", revision).split("\0")
    lean_paths = [path for path in paths if path.endswith(".lean")]

    def file_counts(path):
        blame = git_bytes(repo, "blame", "--incremental", "--first-parent", "-w", "-M",
                          revision, "--", path)
        counts = Counter()
        owners = adopted_changes.get(path, {})
        for sha, line_count in BLAME_SPAN.findall(blame):
            commit = sha.decode("ascii")
            counts[owners.get(commit, commit)] += int(line_count)
        return counts

    totals = Counter()
    with ThreadPoolExecutor(max_workers=6) as pool:
        for counts in pool.map(file_counts, lean_paths):
            totals.update(counts)
    return totals


def commit_authors(revision, commits):
    """Resolve Git history authors through GitHub's account association."""
    remaining = set(commits)
    page = 1
    while remaining:
        batch = api(f"commits?sha={revision}&per_page=100&page={page}")
        if not batch:
            raise ValueError(f"GitHub 缺少 {len(remaining)} 条提交的作者记录。")
        for commit in batch:
            sha = commit["sha"]
            if sha in remaining:
                remaining.remove(sha)
                yield sha, commit.get("author")
        page += 1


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


def read_contributors(pulls, output, repo, revision):
    authors = {}
    merged = {}
    for pull in pulls:
        user = pull.get("user")
        if not user or user["type"] != "User":
            continue
        authors.setdefault(user["id"], user)
        if pull["merged_at"] and pull["base"]["ref"] == "main":
            merged[pull["merge_commit_sha"]] = user

    adopted_changes = {}
    merged_pulls = [pull for pull in pulls if pull["merged_at"] and pull["base"]["ref"] == "main"]
    by_reference = {pull["number"]: pull["merge_commit_sha"] for pull in merged_pulls}
    # Source PRs also own adapted certificates adopted directly on main.
    by_reference.update((commit, commit) for commit in DIRECT_ADOPTION_COMMITS)
    for pull in merged_pulls:
        head_repo = pull["head"]["repo"]
        if head_repo and head_repo["full_name"].casefold() == REPO.casefold():
            by_reference[pull["head"]["ref"]] = pull["merge_commit_sha"]
    for (adaptation, original), paths in ADOPTED_PROOF_FILES.items():
        if adaptation in by_reference and original in by_reference:
            for path in sorted(paths):
                if path.endswith("/"):
                    files = (path + filename for filename in committed_files(repo, revision, path)
                             if filename.endswith(".lean"))
                else:
                    files = (path,)
                for file in files:
                    adopted_changes.setdefault(file, {})[by_reference[adaptation]] = by_reference[original]
    counts = retained_lean_lines(repo, revision, adopted_changes)
    direct = counts.keys() - merged.keys()
    delegated = direct & HOST_DELEGATED_COMMITS
    direct_authors = dict(commit_authors(revision, direct - delegated))
    if delegated:
        host = json.loads(get(API))["owner"]
        direct_authors.update(dict.fromkeys(delegated, host))
    totals = Counter()
    merged_prs = Counter()
    for sha, lines in counts.items():
        user = merged.get(sha) or direct_authors.get(sha)
        if user and user["type"] == "User":
            authors.setdefault(user["id"], user)
            totals[user["id"]] += lines
            merged_prs[user["id"]] += int(sha in merged)

    with ThreadPoolExecutor(max_workers=6) as pool:
        avatar_urls = pool.map(lambda user: cached_avatar(user, output), authors.values())
        contributors = [
            {
                "login": user["login"],
                "profileUrl": user["html_url"],
                "avatarUrl": avatar,
                "leanLines": totals[user_id],
                "mergedLeanPRs": merged_prs[user_id],
                "isHost": user["login"].casefold() == HOST_LOGIN.casefold(),
            }
            for (user_id, user), avatar in zip(authors.items(), avatar_urls)
        ]
    contributors.sort(key=lambda contributor: (-contributor["leanLines"], contributor["login"].casefold()))
    return datetime.now(timezone.utc).isoformat(timespec="seconds"), contributors


def saved_snapshot(output):
    if output.is_file():
        return json.loads(output.read_text(encoding="utf-8").removeprefix(PREFIX).rstrip().removesuffix(";"))
    return {}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=Path(__file__).resolve().parents[1],
                        help="Git checkout for the task snapshot and retained Lean lines (default: this project).")
    parser.add_argument("--offline", action="store_true", help="Use --repo and retain saved pull-request activity.")
    parser.add_argument("--require-fresh", action="store_true", help="Fail the export if the snapshot cannot be refreshed.")
    parser.add_argument("--output", type=Path, default=OUTPUT)
    args = parser.parse_args()
    if args.offline and args.require_fresh:
        parser.error("--require-fresh requires online access")

    revision, as_of, overview, index = project_sources(args.repo)
    tasks = read_tasks(revision, overview, index)
    slices = named_slice_progress(overview)
    try:
        slices.update(leaf_slice_progress(args.repo, revision))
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
    contributors = saved.get("contributors", [])
    if any("leanLines" not in contributor for contributor in contributors):
        contributors_as_of, contributors = None, []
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
                contributors_as_of, contributors = read_contributors(pulls, args.output, args.repo, revision)
            except (OSError, ValueError, KeyError, subprocess.CalledProcessError) as error:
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
    }
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(f"{PREFIX}{json.dumps(payload, ensure_ascii=False, indent=2)};\n", encoding="utf-8")
    activity = f"{len(pull_requests)} open pull requests" if activity_as_of else "no PR snapshot"
    print(f"{revision[:7]} | {len(tasks)} tasks | {activity}")


if __name__ == "__main__":
    main()
