#!/usr/bin/env python3
"""Report undersized batches of new G6 single-instruction region certificates."""

from collections import Counter
import json
import os
from pathlib import Path
import re
import subprocess
import sys

from shard_manifest import LEAF_DIRECTORY, POTENTIALS, PROJECT, SHARD_ID, read_manifest

MIN_BATCH = 100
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
    known_paths = {
        root: {path for path, _ in data["leaves"]}
        for root, data in read_manifest()["roots"].items()
    }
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
        if leaf_path not in known_paths[root]:
            continue
        source = (project / path).read_text(encoding="utf-8")
        literals = set(REGION_WORD_DEF.findall(source))
        if any(p == potential and (word in literals or word.startswith("["))
               for p, word in ROOT_REPLAY.findall(source)):
            counts[f"{potential}/{root}"] += 1
    return counts


def batch_messages(counts: Counter[str], pr_body: str) -> list[tuple[str, bool]]:
    exceptions = dict(
        match.groups()
        for line in pr_body.splitlines()
        if (match := EXCEPTION.fullmatch(line.strip()))
    )
    messages = []
    for batch, count in sorted(counts.items()):
        message = f"{batch} 新增 {count} 个轻量区域叶盒。"
        if count >= MIN_BATCH:
            messages.append((message, False))
        elif batch in exceptions:
            messages.append((f"{message} PR 已登记例外（{exceptions[batch]}）。", False))
        else:
            messages.append((
                f"{message} 常规批次至少 {MIN_BATCH} 个，请按同势、同母根合批提交。"
                "收尾、重计算或重放预算例外请按 TASKS.md 在 PR 正文登记。",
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
    counts = count_lightweight_leaves(PROJECT, paths)
    if not counts:
        return
    messages = batch_messages(counts, pull_request_body())
    for message, warning in messages:
        print(("::warning title=G6 批量交付::" if warning else "") + message)

    if messages and (summary := os.environ.get("GITHUB_STEP_SUMMARY")):
        with Path(summary).open("a", encoding="utf-8") as stream:
            stream.write("### G6 轻量叶盒批次\n\n")
            stream.writelines(f"- {message}\n" for message, _ in messages)


if __name__ == "__main__":
    main()
