#!/usr/bin/env python3
"""Reproduce G6 rectangle certificates split one chart coordinate at a time."""

from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as Q
from functools import cache
import json
import re
from pathlib import Path
from textwrap import indent

from certificate_batch import MAX_DEPTH, regional, words
from certificate_frame_moment_below import (
    OUTPUT, SETTINGS, TANGENTS, batch_source, clip_box, frame_bounds, make_inspector,
)
from certificate_g4_a_pair import OPCODES, Tree, norm_bounds, pair_bases, preorder, region
from exact_subtrees import POTENTIALS, target
from shard_manifest import require_numerical_paths, shard_details
from shared_pair_tree import pair_margin
from source_tree import load_source_text


AXES = ((0, 0), (1, 0), (1, 2), (2, 0), (2, 2), (3, 0), (3, 2))


def bisect(box, axis):
    point, coord = AXES[axis]
    rect = box[point]
    middle = (rect[coord] + rect[coord + 1]) / 2
    lower = list(rect)
    upper = list(rect)
    lower[coord + 1] = middle
    upper[coord] = middle
    return tuple(box[:point] + (tuple(child),) + box[point + 1:] for child in (lower, upper))


def render(path):
    return "[" + ", ".join(f"({axis}, {'true' if upper else 'false'})" for axis, upper in path) + "]"


def make_tree(box, potential, width_weight):
    _, north_norm = SETTINGS[potential]
    terms = POTENTIALS[potential.lower()]
    baseline = target(terms)
    slopes = [(t, sum(Q(k, 2) * c * t**(k - 2) for k, c in terms)) for t in TANGENTS]

    @cache
    def inspect(b):
        norms = tuple(map(norm_bounds, b))
        if excluded := region(b, norms):
            return (OPCODES[excluded], excluded), Q(0)
        if regional(b):
            return (10, "regional"), Q(0)
        if any(lo >= 1 + north_norm for lo, _ in norms[1:]):
            return (11, "twoNorth"), Q(0)
        b = clip_box(b)
        if any(lo > hi or bottom > top for lo, hi, bottom, top in b):
            return (4, "emptyClipped"), Q(0)
        norms = tuple(map(norm_bounds, b))
        ds = tuple(pair_bases(b, norms))
        first = pair_margin(ds, baseline, terms)
        if first > 0:
            return (4, "firstMoment"), first
        squares = frame_bounds(b, norms)
        bounds = []
        for t, slope in slopes:
            contacts = (max(lo, min(hi, t)) for lo, hi in ds)
            residual = sum(sum(c * u**k for k, c in terms) - slope * u**2 for u in contacts)
            bounds.append(squares * slope + residual)
        second = (max(bounds) - baseline) / baseline
        return ((4, "frameMoment") if second > 0 else None), max(first, second)

    counts = Counter()

    def visit(b, result, depth):
        leaf, _ = result
        if leaf is not None:
            opcode, reason = leaf
            counts[reason] += 1
            return Tree(opcode + 3, 1)
        if depth >= 2 * MAX_DEPTH:
            raise ValueError(f"Exceeded the packed replay depth at {b}")
        widths = [b[point][coord + 1] - b[point][coord] for point, coord in AXES]
        widest = max(widths)
        options = []
        for axis, width in enumerate(widths):
            if 8 * width < widest:
                continue
            branches = [(child, inspect(child)) for child in bisect(b, axis)]
            margins = [margin for _, (_, margin) in branches]
            score = min(margins) + sum(margins) / (4 * len(margins)) + width_weight * width
            options.append((score, -axis, branches))
        _, neg_axis, branches = max(options)
        children = tuple(visit(child, result, depth + 1) for child, result in branches)
        return Tree(-neg_axis, sum(child.leaves for child in children), children)

    return visit(box, inspect(box), 0), counts


def reuse_tree(box, potential, source, *, bisect_one_leaf=False):
    inspect = make_inspector(potential, clip_omega=True)
    counts = Counter()

    def try_leaf(box):
        result, _ = inspect(box)
        if result is not None:
            opcode, reason = result
            return Tree(opcode + 3, 1), reason
        return None

    def visit(tree, box):
        result = try_leaf(box)
        if result is not None:
            leaf, reason = result
            counts[reason] += 1
            return leaf
        if tree.children:
            children = tuple(visit(child, subbox) for child, subbox in
                             zip(tree.children, bisect(box, tree.opcode), strict=True))
            return Tree(tree.opcode, sum(child.leaves for child in children), children)
        if bisect_one_leaf:
            for axis in range(len(AXES)):
                children = [try_leaf(child) for child in bisect(box, axis)]
                if all(child is not None for child in children):
                    counts["new bisections"] += 1
                    return Tree(axis, 2, tuple(leaf for leaf, _ in children))
        counts["unclosed leaves"] += 1
        return tree

    return visit(source, box), counts


def partition(tree, proofs, potential, path=()):
    if tree.leaves <= 20:
        commands = list(preorder(tree))
        name = f"part{len(proofs)}"
        encoded = ", ".join(words(commands))
        proofs.append(f"private theorem {name} : StrictOnBlock .{potential} (boxAt {render(path)}) :=\n"
                      f"  BinaryMomentReplay.replay_sound .{potential} _ {len(commands)} [{encoded}] (by decide +kernel)\n")
        return name
    children = [partition(child, proofs, potential, path + ((tree.opcode, side),))
                for side, child in enumerate(tree.children)]
    b = f"(b := boxAt {render(path)})"
    glue = f"BinaryMomentReplay.strictOnBlock_of_split {b} {tree.opcode}"
    arguments = indent("\n".join(children), "  ")
    return f"({glue}\n{arguments})"


def root_source(namespace, path, potential, tree):
    proofs = []
    joined = partition(tree, proofs, potential)
    assertions = "\n".join(proofs)
    c = SETTINGS[potential][0]
    c_source = f"{c.numerator} / {c.denominator}"
    return f"""module

public import FivePointEnergy.Tasks.G6.PairBatches.BinaryMomentReplay

/-! Generated by `scripts/g6/certificate_binary_moment_below.py`. -/

@[expose] public section

namespace {namespace}.Root{path}

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6
open FivePointEnergy.Tasks.G6.PairBatches

def rootPath : List (Fin 4) := {list(map(int, path))}

def shardRoot : Block := (preliminaryPartition.leafBlock initial rootPath).getD initial

theorem leaf_decoded : preliminaryPartition.leafBlock initial rootPath = some shardRoot := rfl

private abbrev boxAt := BinaryMomentReplay.subBox (SecondMomentReplay.checkedRoot shardRoot ({c_source}))

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 7000000

{assertions}
private theorem lower : StrictOnBlock .{potential} (SecondMomentReplay.checkedRoot shardRoot ({c_source})) :=
{indent(joined, '  ')}

theorem rootComparison : StrictOnBlock .{potential} shardRoot :=
  SecondMomentReplay.full_root_sound (cutoff := {c_source})
    (fun q h => SecondMomentTail.energy_{potential}_gt_of_x q (by simpa only [Rat.cast_div, Rat.cast_ofNat] using h))
    lower

end {namespace}.Root{path}
"""


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=OUTPUT)
    inputs = parser.add_mutually_exclusive_group(required=True)
    inputs.add_argument("--width-weight", type=Q)
    inputs.add_argument("--source-tree", type=Path, action="append",
                        help="one already verified coordinate-bisection root file per target path")
    parser.add_argument("--bisect-one-leaf", action="store_true",
                        help="try one extra coordinate split only at a source leaf that fails")
    parser.add_argument("--scout", action="store_true", help="print totals without generating source")
    parser.add_argument("potential", choices=SETTINGS)
    parser.add_argument("paths", nargs="+")
    args = parser.parse_args()
    potential = args.potential
    paths = args.paths
    if sorted(set(paths)) != paths:
        parser.error("provide distinct paths in ascending order")
    if args.source_tree and len(paths) != len(args.source_tree):
        parser.error("provide one --source-tree per target path")
    if args.bisect_one_leaf and not args.source_tree:
        parser.error("--bisect-one-leaf requires --source-tree")
    require_numerical_paths(potential, "root0", paths)
    module = f"{potential}_root0_{paths[0]}"
    namespace = f"FivePointEnergy.Tasks.G6.Batches.{module}"
    cutoff, _ = SETTINGS[potential]
    folder = args.output / module
    trees = {}
    for i, path in enumerate(paths):
        first, *other = [tuple(map(Q, rect)) for rect in shard_details(potential, "root0", path)["replay_bounds"]]
        box = ((first[0], min(first[1], cutoff), *first[2:]), *other)
        if args.source_tree:
            source_path = args.source_tree[i]
            text = source_path.read_text(encoding="utf-8-sig")
            root = re.search(r"\bdef rootPath : List \(Fin 4\) := \[([0-3, ]+)\]", text)
            binary = any(f"PairBatches.{module}" in text for module in
                         ("BinaryMomentReplay", "FlatBinaryReplay"))
            if not binary or root is None or root[1].replace(",", "").replace(" ", "") != path:
                parser.error(f"{source_path} must be a coordinate-bisection certificate for {path}")
            source = load_source_text(text, coordinate_splits=True)
            tree, counts = reuse_tree(box, potential, source, bisect_one_leaf=args.bisect_one_leaf)
            print(f"{path}: source {source.leaves} leaves; target {tree.leaves} leaves, {dict(sorted(counts.items()))}",
                  flush=True)
        else:
            tree, counts = make_tree(box, potential, args.width_weight)
            print(f"{path}: {tree.leaves} leaves, {dict(sorted(counts.items()))}", flush=True)
        if counts["unclosed leaves"] == 0:
            trees[path] = tree
    if not args.scout:
        if len(trees) != len(paths):
            parser.error("target strict comparison failed on at least one source leaf")
        folder.mkdir(parents=True, exist_ok=True)
        for path, tree in trees.items():
            (folder / f"Root{path}.lean").write_text(root_source(namespace, path, potential, tree), encoding="utf-8")
        (args.output / f"{module}.lean").write_text(batch_source(namespace, paths, potential), encoding="utf-8")
        sizes = [tree.leaves for tree in trees.values()]
        roster = {"kind": "energy", "paths": paths, "leaf_counts": sizes}
        (args.output / f"{module}.json").write_text(json.dumps(roster, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
