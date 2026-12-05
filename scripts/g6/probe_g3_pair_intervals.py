#!/usr/bin/env python3
"""Evaluate the cubic bound on the stored G4 tree for 0022020, using exact rationals."""

from argparse import ArgumentParser
from ast import literal_eval
from collections import Counter
from fractions import Fraction
from itertools import pairwise
from pathlib import Path
import re

from certificate_g4_a_pair import MODULE, OPCODES, OUTPUT, ROOT, norm_bounds, pair_bases
from exact_subtrees import bisect
from shard_manifest import shard_details


PART = re.compile(
    r"private theorem part\d+ : (?:StrictOnBlock \.g4|SharedComparison) "
    r"\(subBox (\[[^\]]*\])\) :=\s+(?:replay_sound|replay_four) _ (\d+) \[([^\]]+)\]"
)
REGION_OPS = {OPCODES[name] for name in ("parity", "normOrder", "height")}


def leaves(box, path, commands):
    opcode = next(commands)
    if opcode in range(4):
        for side, child in enumerate(bisect(box, opcode)):
            yield from leaves(child, path + [(opcode, side)], commands)
    elif opcode == OPCODES["pairInterval"] or opcode in REGION_OPS:
        yield path, opcode, box
    else:
        raise ValueError(f"Unexpected opcode {opcode} at {path}")


def read_leaves(source):
    bounds = shard_details("g4", "root0", ROOT)["replay_bounds"]
    root = tuple(tuple(map(Fraction, rect)) for rect in bounds)
    for prefix, length, literal_words in PART.findall(source):
        box = root
        path = literal_eval(prefix)
        for axis, side in path:
            box = bisect(box, axis)[side]
        words = [int(word, 16) for word in literal_words.split(",")]
        commands = iter((words[i // 16] >> (4 * (i % 16))) & 15 for i in range(int(length)))
        yield from leaves(box, path, commands)
        if next(commands, None) is not None:
            raise ValueError(f"Trailing instructions after subtree {path}")


def cubic_minimum(bounds):
    """Minimize sum(u³) on the ten closed intervals with sum(u) ≥ 15.

    The multiplier for the sum constraint is 3t². At fixed t ≥ 0 each
    minimizer of u³ − 3t²u is t clamped to its own interval.
    """
    def contacts(t):
        return [max(lo, min(hi, t)) for lo, hi in bounds]

    if any(not 0 <= lo <= hi for lo, hi in bounds) or sum(hi for _, hi in bounds) < 15:
        return None
    t = Fraction(0)
    if sum(lo for lo, _ in bounds) < 15:
        knots = sorted({t} | {x for interval in bounds for x in interval})
        for a, b in pairwise(knots):
            left, right = sum(contacts(a)), sum(contacts(b))
            if left <= 15 <= right:
                t = a if left == right else a + (15 - left) * (b - a) / (right - left)
                break
    values = contacts(t)
    energy = sum(u**3 for u in values)
    if sum(values) < 15 or t * (sum(values) - 15) != 0:
        raise ValueError("Computed multiplier fails the sum constraint or complementarity")
    return energy, t, values


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--data", type=Path, default=OUTPUT / MODULE / "Data.lean",
                        help="read the original #179 or the shared Lean replay data")
    parser.add_argument("--list-unresolved", action="store_true",
                        help="list paths relative to 0022020 whose relaxed minimum is at most 51")
    args = parser.parse_args()
    counts = Counter()
    unresolved = []
    for path, opcode, box in read_leaves(args.data.read_text(encoding="utf-8-sig")):
        counts[opcode] += 1
        if opcode == OPCODES["pairInterval"]:
            bounds = tuple(pair_bases(box, tuple(map(norm_bounds, box))))
            result = cubic_minimum(bounds)
            if result is not None and result[0] <= 51:
                unresolved.append((path, *result))
    pairs = counts[OPCODES["pairInterval"]]
    if sum(counts.values()) != 626 or pairs != 308:
        raise ValueError(f"Expected the 626-leaf #179 certificate with 308 pair leaves, got {counts}")
    print(f"{pairs} pair leaves: {pairs-len(unresolved)} closed, {len(unresolved)} unresolved; "
          f"{sum(counts.values())-pairs} region leaves.")
    if unresolved:
        path, energy, t, values = min(unresolved, key=lambda row: len(str(row[1])) + len(str(row[2])))
        print(f"Relaxation witness at {path}: t={t}, min sum(u³)={energy}, "
              f"u=[{', '.join(map(str, values))}].")
    if args.list_unresolved:
        for path, *_ in unresolved:
            print(path)


if __name__ == "__main__":
    main()
