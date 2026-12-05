#!/usr/bin/env python3
"""Reproduce the split certificates for G6-6 retained root 0022020."""

from argparse import ArgumentParser
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations
import json
from pathlib import Path

from certificate_batch import LEAF_OPCODE, MAX_DEPTH, words
from exact_subtrees import OMEGA0, bisect, contained
from shard_manifest import PROJECT, shard_details


ROOT = "0022020"
MODULE = "g4_root0_0022020"
NAMESPACE = f"FivePointEnergy.Tasks.G6.Batches.{MODULE}"
OUTPUT = PROJECT / "FivePointEnergy/Tasks/G6/Batches"
TANGENTS = (Q(0), Q(1), Q(5, 4), Q(3, 2), Q(7, 4), Q(2))
PART_LEAVES = 48
OPCODES = LEAF_OPCODE | {"pairInterval": 9}


def square_bounds(lo, hi):
    a, b = lo * lo, hi * hi
    return (Q(0) if lo <= 0 <= hi else min(a, b)), max(a, b)


def norm_bounds(rect):
    xmin, xmax, ymin, ymax = rect
    x = square_bounds(xmin, xmax)
    y = square_bounds(ymin, ymax)
    return 1 + x[0] + y[0], 1 + x[1] + y[1]


def stereo_bounds(rect, norm):
    lo, hi = norm
    xlo, xhi, ylo, yhi = rect

    def coordinate(a, b):
        return 2 * a / (hi if a >= 0 else lo), 2 * b / (lo if b >= 0 else hi)

    return coordinate(xlo, xhi), coordinate(ylo, yhi), (1 - 2 / lo, 1 - 2 / hi)


def pair_bases(box, norms):
    xyz = tuple(stereo_bounds(rect, norm) for rect, norm in zip(box, norms, strict=True))
    for i, j in combinations(range(5), 2):
        if j == 4:
            yield 4 - 4 / norms[i][0], 4 - 4 / norms[i][1]
            continue
        a, b, c, d = box[i]
        e, f, g, h = box[j]
        x = square_bounds(a - f, b - e)
        y = square_bounds(c - h, d - g)
        products = [tuple(u * v for u in left for v in right)
                    for left, right in zip(xyz[i], xyz[j], strict=True)]
        dot_lo = 2 + 2 * sum(map(min, products))
        dot_hi = 2 + 2 * sum(map(max, products))
        lo = max(Q(0), 4 - 4 * (x[1] + y[1]) / (norms[i][0] * norms[j][0]), dot_lo)
        hi = min(Q(4), 4 - 4 * (x[0] + y[0]) / (norms[i][1] * norms[j][1]), dot_hi)
        yield lo, hi


def pair_bound(box, norms):
    bounds = tuple(pair_bases(box, norms))
    highest = Q(0)
    for t in TANGENTS:
        slope = 4 * t**3
        contact = (max(lo, min(hi, t)) for lo, hi in bounds)
        highest = max(highest, 15 * slope + sum(r**4 - slope * r for r in contact))
    return highest


def region(box, norms):
    inside = sum(hi < Q(5, 4) for _, hi in norms)
    outside = sum(lo > Q(5, 4) for lo, _ in norms)
    if inside % 2 and inside + outside == 4:
        return "parity"
    if any(lo > norms[0][1] for lo, _ in norms[1:]):
        return "normOrder"
    if any(lo >= Q(13, 4) for lo, _ in norms[1:]):
        return "normTooBig"
    if box[2][3] < 0 or max(box[1][2], box[2][2]) > box[3][3] or box[1][2] > box[2][3]:
        return "height"
    if contained(box, OMEGA0):
        return "omega0"
    return None


def analyze(box):
    norms = tuple(norm_bounds(rect) for rect in box)
    action = region(box, norms)
    if action is not None:
        return action, Q(130)
    lower = pair_bound(box, norms)
    return ("pairInterval" if lower > 99 else None), lower


def best_split(box):
    options = []
    for axis, (left, right, _, _) in enumerate(box):
        span = right - left
        if span < Q(1, 2**26):
            continue
        children = [(child, *analyze(child)) for child in bisect(box, axis)]
        strengths = [lower for _, _, lower in children]
        score = sum(strengths) / len(children) + min(strengths) / 10 + Q(7, 20) * span
        options.append((score, -axis, children))
    _, neg_axis, children = max(options)
    return -neg_axis, children


@dataclass(frozen=True)
class Tree:
    opcode: int
    leaves: int
    children: tuple = ()


def make_tree(box, action, counts, depth=0):
    if depth >= MAX_DEPTH:
        raise ValueError(f"Exceeded depth limit at {box}")
    if action is not None:
        counts[action] += 1
        return Tree(OPCODES[action], 1)
    axis, branches = best_split(box)
    children = tuple(make_tree(child, command, counts, depth + 1) for child, command, _ in branches)
    return Tree(axis, sum(child.leaves for child in children), children)


def preorder(tree):
    yield tree.opcode
    for child in tree.children:
        yield from preorder(child)


def render(path):
    return "[" + ", ".join(f"({axis}, {side})" for axis, side in path) + "]"


def partition(tree, proofs, path=()):
    if tree.leaves <= PART_LEAVES:
        commands = list(preorder(tree))
        name = f"part{len(proofs)}"
        data = ", ".join(words(commands))
        proofs.append(f"private theorem {name} : SharedComparison (subBox {render(path)}) :=\n"
                      f"  replay_four _ {len(commands)} [{data}] (by decide +kernel)\n")
        return name
    children = [partition(child, proofs, path + ((tree.opcode, i),))
                for i, child in enumerate(tree.children)]
    parent = f"(b := subBox {render(path)})"
    if tree.opcode == 0:
        combiner = f"shared_bisect {parent}"
    else:
        combiner = f"shared_quarter {parent} {tree.opcode}"
    return "(" + combiner + " " + " ".join(children) + ")"


def data_source(tree):
    proofs = []
    expression = partition(tree, proofs)
    return (f"module\n\npublic import {NAMESPACE}.Replay\n\n"
            "/-! Generated by `scripts/g6/certificate_g4_a_pair.py`. -/\n\n"
            "public section\n\n"
            f"namespace {NAMESPACE}\n\n"
            "open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6\n\n"
            "set_option Elab.async false\nset_option maxRecDepth 8192\n"
            "set_option maxHeartbeats 5000000\n\n"
            + "\n".join(proofs)
            + f"\ntheorem rootComparisons : SharedComparison shardRoot :=\n  {expression}\n\n"
            + "theorem rootComparison : StrictOnBlock .g4 shardRoot := rootComparisons .quartic\n\n"
            f"end {NAMESPACE}\n")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=OUTPUT,
                        help="directory for the Lean batch and roster")
    args = parser.parse_args()
    bbox = shard_details("g4", "root0", ROOT)["replay_bounds"]
    counts = Counter()
    box = tuple(tuple(map(Q, rect)) for rect in bbox)
    tree = make_tree(box, analyze(box)[0], counts)
    folder = args.output / MODULE
    folder.mkdir(parents=True, exist_ok=True)
    (folder / "Data.lean").write_text(data_source(tree), encoding="utf-8")
    roster = {"kind": "energy", "paths": [ROOT], "leaf_counts": [tree.leaves]}
    for potential in ("g4", "g5Flat", "g6", "g10Sharp"):
        (args.output / f"{potential}_root0_{ROOT}.json").write_text(
            json.dumps(roster, indent=2) + "\n", encoding="utf-8")
    print(f"{ROOT}: {tree.leaves} terminal leaves, {dict(sorted(counts.items()))}")


if __name__ == "__main__":
    main()
