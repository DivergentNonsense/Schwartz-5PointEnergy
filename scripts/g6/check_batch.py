#!/usr/bin/env python3
"""Check the G6 delivery format, closed scopes and lightweight batch size."""

from collections import Counter
from dataclasses import dataclass, field
import json
import os
from pathlib import Path
import re
import subprocess
import sys

from .batch_manifest import BATCH_DIRECTORY, BATCH_PREFIX, read_batch
from .shard_manifest import (
    LEAF_DIRECTORY, POTENTIALS, PROJECT, REGIONS, SHARD_ID, read_manifest,
    numerical_paths, require_numerical_paths, retained_paths, retained_path_set,
)

LIGHTWEIGHT_BATCH_SIZE = 256
# Task_G6_4.lean assigns opcodes 4–10 to C1, C2 and C3. The energy opcode is 11.
REGION_WORD = r"\[\s*(?:[4-9]|10)\s*\]"
REGION_WORD_DEF = re.compile(
    rf"^[ \t]*(?:(?:private|public)\s+)?(?:def|abbrev)\s+(\w+)\s*:"
    rf"\s*List\s+(?:ℕ|Nat)\s*:=\s*{REGION_WORD}[ \t]*(?:--[^\r\n]*)?$",
    re.MULTILINE,
)
ROOT_REPLAY = re.compile(
    rf"\bcheckPacked\s+\S+\s+\.(\w+)\s+shardRoot\s+1\s+"
    rf"(\w+|{REGION_WORD})\s*=\s*true\b"
)
EXCEPTION = re.compile(
    r"G6 batch exception ([A-Za-z][A-Za-z0-9]*/root[01]) "
    r"(closeout|compute|budget): #[1-9][0-9]*\s+\S.*"
)


def count_lightweight_leaves(project: Path, added_paths: list[str]) -> Counter[str]:
    counts: Counter[str] = Counter()
    for path in set(added_paths):
        if not (path.startswith(LEAF_DIRECTORY) and path.endswith(".lean")):
            continue
        stem = path.removeprefix(LEAF_DIRECTORY).removesuffix(".lean")
        match = SHARD_ID.fullmatch(stem.replace("_", "-"))
        if match is None:
            continue
        potential, root, leaf_path = match.groups()
        if potential not in POTENTIALS or root not in POTENTIALS[potential][1]:
            continue
        if leaf_path not in retained_path_set(potential, root):
            continue
        source = (project / path).read_text(encoding="utf-8")
        literals = set(REGION_WORD_DEF.findall(source))
        if any(p == potential and (word in literals or word.startswith("["))
               for p, word in ROOT_REPLAY.findall(source)):
            counts[f"{potential}/{root}"] += 1
    return counts


@dataclass
class BatchPaths:
    paths: set[str] = field(default_factory=set)
    region_counts: dict[str, int] = field(default_factory=dict)


def collect_batches(project: Path, changed_paths: list[str]) -> dict[tuple[str, str], BatchPaths]:
    batches: dict[tuple[str, str], BatchPaths] = {}
    for path in sorted(set(changed_paths)):
        if path.startswith(BATCH_DIRECTORY) and path.endswith(".json"):
            name = path.removeprefix(BATCH_DIRECTORY).removesuffix(".json")
            if "/" in name:
                continue
            potential, root, kind, paths, leaf_counts = read_batch(
                project, BATCH_PREFIX + name.replace("_", "-")
            )
            batch = batches.setdefault((potential, root), BatchPaths())
            if overlap := batch.paths.intersection(paths):
                raise ValueError(f"本 PR 的批次重复登记了 {potential}-{root}-{min(overlap)}。")
            batch.paths.update(paths)
            if kind == "region":
                batch.region_counts.update(zip(paths, leaf_counts))
    return batches


def closed_scopes(potential: str, root: str, paths: set[str]) -> dict[str, set[str]]:
    manifest = read_manifest()
    if potential == "g10SharpSharp":
        # The competition cover assigns one independent closed scope to each of these roots.
        return {path: {path} for path in retained_paths(manifest, potential, root) if path in paths}
    completed = {}
    for region in REGIONS[root]:
        scope = set(numerical_paths(manifest, potential, root, region))
        if scope and scope <= paths:
            completed[region] = scope
    return completed


def batch_messages(batches: dict[tuple[str, str], BatchPaths], pr_body: str) -> list[tuple[str, bool]]:
    exceptions = dict(
        match.groups()
        for line in pr_body.splitlines()
        if (match := EXCEPTION.fullmatch(line.strip()))
    )
    messages = []
    for (potential, root), batch in sorted(batches.items()):
        group = f"{potential}/{root}"
        completed = closed_scopes(potential, root, batch.paths)
        if completed:
            labels = "、".join(completed)
            messages.append((f"{group} 路径清单覆盖完整登记闭域 {labels}，进入 Lean 验收。", False))
        covered = set().union(*completed.values())
        count = sum(count for path, count in batch.region_counts.items() if path not in covered)
        if not count:
            continue
        message = f"{group} 的轻量区域部分交付有 {count} 个终端叶。"
        if count >= LIGHTWEIGHT_BATCH_SIZE:
            messages.append((message, False))
        elif group in exceptions:
            messages.append((f"{message} PR 已登记例外（{exceptions[group]}）。", False))
        else:
            messages.append((
                f"{message} 同类轻量部分交付每批至少 {LIGHTWEIGHT_BATCH_SIZE} 叶，"
                "请按同势、同母根合批。收尾、重计算或重放预算例外按 TASKS.md 登记。",
                True,
            ))
    return messages


def pull_request_body() -> str:
    if event_path := os.environ.get("GITHUB_EVENT_PATH"):
        event = json.loads(Path(event_path).read_text(encoding="utf-8"))
        pull_request = event.get("pull_request") or {}
        if "body" in pull_request:
            return pull_request["body"] or ""

    # Some fork events do not include the PR body. The merge ref still identifies the PR.
    ref = re.fullmatch(r"refs/pull/([0-9]+)/merge", os.environ.get("GITHUB_REF", ""))
    repository = os.environ.get("GITHUB_REPOSITORY")
    if ref and repository:
        result = subprocess.run(
            ["gh", "api", f"repos/{repository}/pulls/{ref[1]}", "--jq", '.body // ""'],
            capture_output=True, text=True, encoding="utf-8",
        )
        if result.returncode == 0:
            return result.stdout
        print("::notice title=G6 批量交付::暂时无法读取 PR 正文中的例外登记。")
    return ""


def main() -> None:
    paths = sys.stdin.buffer.read().decode("utf-8", errors="surrogateescape").split("\0")
    try:
        for path in paths:
            directory = next((d for d in (LEAF_DIRECTORY, BATCH_DIRECTORY) if path.startswith(d)), None)
            if directory:
                component = path[len(directory):].split("/", 1)[0].split(".", 1)[0]
                if match := SHARD_ID.fullmatch(component.replace("_", "-")):
                    if directory == LEAF_DIRECTORY:
                        potential, root, leaf = match.groups()
                        require_numerical_paths(potential, root, [leaf])
        if count_lightweight_leaves(PROJECT, paths):
            sys.exit("单条区域指令请用共用检查器和批次清单交付。见 TASKS.md 的 G6 批次规则。")
        batches = collect_batches(PROJECT, paths)
        for (potential, root), batch in batches.items():
            require_numerical_paths(potential, root, batch.paths)
    except (OSError, ValueError) as error:
        sys.exit(str(error))
    if not batches:
        return
    messages = batch_messages(batches, "")
    if any(warning for _, warning in messages) and (body := pull_request_body()):
        messages = batch_messages(batches, body)
    for message, warning in messages:
        print(("::warning title=G6 批量交付::" if warning else "") + message)

    if messages and (summary := os.environ.get("GITHUB_STEP_SUMMARY")):
        with Path(summary).open("a", encoding="utf-8") as stream:
            stream.write("### G6 轻量叶盒批次\n\n")
            stream.writelines(f"- {message}\n" for message, _ in messages)


if __name__ == "__main__":
    main()
