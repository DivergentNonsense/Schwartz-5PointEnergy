#!/usr/bin/env python3
"""Check another potential against the stored point-pair leaves, without splitting boxes."""

from argparse import ArgumentParser
from ast import literal_eval
from collections import Counter
from fractions import Fraction
from pathlib import Path
import re

from certificate_g4_a_pair import norm_bounds, pair_bases
from exact_subtrees import POTENTIALS, bisect, target
from shard_manifest import shard_details
from shared_pair_tree import pair_margin


PART = re.compile(
    r"\((?:subBox|boxAt) (\[[^\]]*\])\) :=\s+"
    r"(?:\w+\.)?(?:replay_sound|replay_four) [.\w ]*?(\d+) \[([^\]]+)\]"
)
CUTOFFS = dict(zip(("g3", "g4", "g5Flat", "g6", "g10Sharp"),
                   map(Fraction, ("19/10", "13/8", "3/2", "23/16", "5/4"))))


def leaves(box, commands):
    opcode = next(commands)
    if opcode < 4:
        for child in bisect(box, opcode):
            yield from leaves(child, commands)
    elif 4 <= opcode <= 10:
        yield opcode, box
    else:
        raise ValueError(f"Unexpected opcode {opcode}")


def packed_leaves(source, root):
    for prefix, size, words in PART.findall(source):
        box = root
        for axis, side in literal_eval(prefix):
            box = bisect(box, axis)[side]
        size = int(size)
        data = [int(word, 16) for word in words.split(",")]
        if len(data) != (size + 15) // 16 or data[-1] >> (4 * ((size - 1) % 16 + 1)):
            raise ValueError("Wrong word count or nonzero padding")
        commands = iter((data[i // 16] >> (4 * (i % 16))) & 15 for i in range(size))
        yield from leaves(box, commands)
        if next(commands, None) is not None:
            raise ValueError("Extra instructions after the end of a subtree")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("file", type=Path)
    parser.add_argument("path")
    parser.add_argument("source_potential", choices=CUTOFFS)
    parser.add_argument("leaf_count", type=int)
    parser.add_argument("potentials", nargs="+", choices=CUTOFFS)
    args = parser.parse_args()
    bounds = shard_details(args.source_potential, "root0", args.path)["replay_bounds"]
    root = tuple(tuple(map(Fraction, rect)) for rect in bounds)
    lo, hi, yl, yh = root[0]
    hi = min(hi, CUTOFFS[args.source_potential])
    root = ((lo, hi, yl, yh), *root[1:])
    counts, failures = Counter(), Counter()
    terms = {p: POTENTIALS[p.lower()] for p in args.potentials}
    benchmarks = {p: target(coeffs) for p, coeffs in terms.items()}
    for opcode, box in packed_leaves(args.file.read_text(encoding="utf-8-sig"), root):
        counts[opcode] += 1
        if opcode == 9:
            intervals = tuple(pair_bases(box, tuple(map(norm_bounds, box))))
            for p, coeffs in terms.items():
                if pair_margin(intervals, benchmarks[p], coeffs) <= 0:
                    failures[p] += 1
    if sum(counts.values()) != args.leaf_count:
        raise ValueError(f"Expected {args.leaf_count} leaves, decoded {sum(counts.values())}")
    print(f"{args.path}: {sum(counts.values())} leaves, {counts[9]} point-pair leaves")
    for p in terms:
        tail = "additional tail required" if CUTOFFS[p] > hi and hi < Fraction(bounds[0][1]) else "analytic tail available"
        print(f"{p}: {failures[p]} point-pair leaves fail, {tail}")


if __name__ == "__main__":
    main()
