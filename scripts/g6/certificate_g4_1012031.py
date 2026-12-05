#!/usr/bin/env python3
"""Reproduce the clipped, modular quartic certificate for retained root 1012031."""

import argparse
import re
from pathlib import Path

import certificate_g4_below as base

ROOT = "1012031"
MODULE = f"g4_root0_{ROOT}"
NAMESPACE = f"FivePointEnergy.Tasks.G6.Batches.{MODULE}"


def build_subtree(box, action, counts, depth=0):
    # Defer repeatedly splitting narrow dimensions; only exact leaf tests certify.
    if depth >= 48:
        raise ValueError(f"Subdivision exceeded depth 48 at {box}")
    if action is not None:
        counts[action] += 1
        return base.Tree(base.OPCODES[action], 1)
    widths = [r[1] - r[0] for r in box]
    widest = max(widths)
    options = []
    for axis, width in enumerate(widths):
        if width < widest / 4:
            continue
        children = [(c, *base.analyze(c)) for c in base.bisect(box, axis)]
        lower = [value for _, _, value in children]
        score = sum(lower) / len(lower) + min(lower) / 10 + 2 * width
        options.append((score, -axis, children))
    _, axis, kids = max(options)
    child_trees = tuple(build_subtree(c, a, counts, depth + 1) for c, a, _ in kids)
    return base.Tree(-axis, sum(t.leaves for t in child_trees), child_trees)


def write_modules(folder):
    data = folder / "Data.lean"
    source = data.read_text(encoding="utf-8")
    start = source.index("private theorem part0")
    finish = source.index("private theorem checkedComparison")
    setup = source[:start]
    match = re.compile(
        r"^private theorem part\d+.*\n  QuarticBelow\.replay_sound .*\n", re.M
    )
    parts = match.findall(source[start:finish])
    if len(parts) != 1219:
        raise ValueError(f"Expected 1219 replay chunks, found {len(parts)}")
    setup = setup.replace("public section", "@[expose] public section")
    setup = setup.replace("@[expose] def rootPath", "def rootPath")
    setup = setup.replace("private def shardRoot", "def shardRoot")
    setup = setup.replace("private theorem leaf_decoded", "theorem leaf_decoded")
    setup = setup.replace("private def subBox", "def subBox")
    (folder / "Setup.lean").write_text(setup + f"end {NAMESPACE}\n", encoding="utf-8")

    groups: list[list[str]] = [[]]
    size = energy = 0
    for part in parts:
        packed = re.search(r"replay_sound _ (\d+) \[([^\]]+)\]", part)
        if packed is None:
            raise ValueError("Proof does not contain its packed replay")
        n = int(packed[1])
        words = [int(word.strip(), 16) for word in packed[2].split(",")]
        n_energy = sum(((words[i // 16] >> (4 * (i % 16))) & 15) == 9 for i in range(n))
        if size + n > 1200 or energy + n_energy > 280:
            groups.append([])
            size = energy = 0
        groups[-1].append(part.replace("private theorem", "theorem", 1))
        size += n
        energy += n_energy

    for index, group in enumerate(groups):
        header = (
            f"module\n\npublic import {NAMESPACE}.Setup\n\npublic section\n\n"
            f"namespace {NAMESPACE}\n\nopen FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6\n"
            "open FivePointEnergy.Tasks.G6.PairBatches\n\n"
            "set_option Elab.async false\nset_option maxRecDepth 8192\n"
            "set_option maxHeartbeats 5000000\n\n"
        )
        (folder / f"Part{index:02}.lean").write_text(
            header + "\n".join(group) + f"\nend {NAMESPACE}\n", encoding="utf-8"
        )
    imports = "".join(f"import {NAMESPACE}.Part{i:02}\n" for i in range(len(groups)))
    header = (
        f"module\n\npublic import {NAMESPACE}.Setup\n" + imports +
        f"\npublic section\n\nnamespace {NAMESPACE}\n\n"
        "open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6\n"
        "open FivePointEnergy.Tasks.G6.PairBatches\n\n"
        "set_option maxRecDepth 8192\nset_option maxHeartbeats 5000000\n\n"
    )
    data.write_text(header + source[finish:], encoding="utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=base.PROJECT / "FivePointEnergy/Tasks/G6/Batches")
    args = parser.parse_args()
    base.subtree = build_subtree
    base.generate(ROOT, args.output)
    write_modules(args.output / MODULE)


if __name__ == "__main__":
    main()
