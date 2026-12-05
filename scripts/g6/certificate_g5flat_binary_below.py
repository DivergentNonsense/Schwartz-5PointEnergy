#!/usr/bin/env python3
"""Reproduce the clipped signed-quintic 110 batch with coordinate bisection."""

from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
import json
from pathlib import Path
from textwrap import indent

from certificate_batch import MAX_DEPTH, regional, words
from certificate_g4_a_pair import OPCODES, Tree, norm_bounds, pair_bases, preorder, region
from certificate_g5flat_below import CUTOFF, delivery_source
from certificate_g5flat_frame_below import TARGET, TERMS, frame_lower, square_margins
from certificate_g5flat_omega_below import clip_box
from shard_manifest import PROJECT, require_numerical_paths, shard_details
from shared_pair_tree import pair_margin


ROOTS = ("1103031", "1103123", "1103132")
AXES = ((0, 0), (1, 0), (1, 2), (2, 0), (2, 2), (3, 0), (3, 2))
REPLAY = "FivePointEnergy.Tasks.G6.PairBatches.FlatBinaryReplay"
OUTPUT = PROJECT / "FivePointEnergy/Tasks/G6/Batches"
PART_LEAVES = 20


def split(box, axis):
    point, coordinate = AXES[axis]
    rectangle = box[point]
    lower, upper = list(rectangle), list(rectangle)
    middle = (rectangle[coordinate] + rectangle[coordinate+1]) / 2
    lower[coordinate+1] = middle
    upper[coordinate] = middle
    return tuple(box[:point] + (tuple(child),) + box[point+1:] for child in (lower, upper))


def make_tree(bounds):
    counts = Counter()

    @lru_cache(maxsize=8192)
    def inspect(box):
        norms = tuple(map(norm_bounds, box))
        if action := region(box, norms):
            return (OPCODES[action], action), Q(0)
        if regional(box):
            return (10, "regional"), Q(0)
        cropped = clip_box(box)
        if any(xhi < xlo or yhi < ylo for xlo, xhi, ylo, yhi in cropped):
            return (4, "emptyClip"), Q(0)
        norms = tuple(map(norm_bounds, cropped))
        if action := region(cropped, norms):
            return (OPCODES[action], f"clip{action.capitalize()}"), Q(0)
        if regional(cropped):
            return (10, "clipRegional"), Q(0)
        intervals = tuple(pair_bases(cropped, norms))
        first = pair_margin(intervals, TARGET, TERMS)
        glob, frame = square_margins(intervals, frame_lower(cropped, norms))
        margin = max(first, glob, frame)
        if first > 0:
            return (9, "pairInterval"), margin
        if glob > 0:
            return (11, "globalSquare"), margin
        if frame > 0:
            return (4, "frameSquare"), margin
        return None, margin

    def visit(box, checked, depth=0):
        if depth >= MAX_DEPTH:
            raise ValueError(f"Exceeded the replay depth at {box}")
        leaf, _ = checked
        if leaf is not None:
            opcode, reason = leaf
            counts[reason] += 1
            # Instructions 0–6 are axes, so shift every leaf opcode by three.
            return Tree(opcode+3, 1)

        widths = [box[point][coordinate+1] - box[point][coordinate] for point, coordinate in AXES]
        widest = max(widths)
        options = []
        for axis, width in enumerate(widths):
            if 8*width < widest:
                continue
            branches = [(child, inspect(child)) for child in split(box, axis)]
            margins = [margin for _, (_, margin) in branches]
            score = min(margins) + sum(margins)/(4*len(branches)) + width/20
            options.append((score, -axis, branches))
        _, neg_axis, branches = max(options)
        children = tuple(visit(child, checked, depth+1) for child, checked in branches)
        return Tree(-neg_axis, sum(child.leaves for child in children), children)

    box = tuple(tuple(map(Q, rect)) for rect in bounds)
    xlo, xhi, ylo, yhi = box[0]
    clipped = clip_box(((xlo, min(xhi, CUTOFF), ylo, yhi), *box[1:]))
    return visit(clipped, inspect(clipped)), counts


def render(path):
    return "[" + ", ".join(f"({axis}, {'true' if upper else 'false'})" for axis, upper in path) + "]"


def partition(tree, proofs, path=()):
    if tree.leaves <= PART_LEAVES:
        commands = list(preorder(tree))
        encoded = ", ".join(words(commands))
        name = f"part{len(proofs)}"
        proofs.append(
            f"private theorem {name} : StrictOnBlock .g5Flat (subBox {render(path)}) :=\n"
            f"  FlatBinaryReplay.replay_sound _ {len(commands)} [{encoded}] (by decide +kernel)\n"
        )
        return name
    children = [partition(child, proofs, path + ((tree.opcode, side),))
                for side, child in enumerate(tree.children)]
    parent = f"(b := subBox {render(path)})"
    combiner = f"BinaryMomentReplay.strictOnBlock_of_split {parent} {tree.opcode}"
    arguments = indent("\n".join(children), "  ")
    return f"({combiner}\n{arguments})"


def root_source(tree, namespace, root):
    proofs = []
    comparison = indent(partition(tree, proofs), "  ")
    path = ", ".join(root)
    part_proofs = "\n".join(proofs)
    return f"""module

public import {REPLAY}

/-! Generated by `scripts/g6/certificate_g5flat_binary_below.py`. -/

namespace {namespace}

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6
open FivePointEnergy.Tasks.G6.PairBatches

private def rootPath : List (Fin 4) := [{path}]

private def shardRoot : Block := (preliminaryPartition.leafBlock initial rootPath).getD initial

private theorem leaf_decoded : preliminaryPartition.leafBlock initial rootPath = some shardRoot := rfl

private def subBox := BinaryMomentReplay.subBox
  (OmegaClip.clip (BelowReplay.checkedRoot shardRoot (3 / 2)))

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 7000000

{part_proofs}
private theorem checkedComparison : StrictOnBlock .g5Flat (subBox []) :=
{comparison}

public theorem comparison : BatchComparison .g5Flat initial [[{path}]] :=
  BelowReplay.comparison (cutoff := 3 / 2) leaf_decoded
    (by simpa only [Rat.cast_div, Rat.cast_ofNat] using PairTangent.energy_g5Flat_gt_of_x)
    (OmegaClip.strictOnBlock checkedComparison)

end {namespace}
"""


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=OUTPUT, help="output directory for the batch")
    args = parser.parse_args()
    require_numerical_paths("g5Flat", "root0", ROOTS)
    module = f"g5Flat_root0_{ROOTS[0]}"
    namespace = f"FivePointEnergy.Tasks.G6.Batches.{module}"
    folder = args.output / module
    folder.mkdir(parents=True, exist_ok=True)
    sizes = []
    for path in ROOTS:
        bounds = shard_details("g5Flat", "root0", path)["replay_bounds"]
        tree, counts = make_tree(bounds)
        name = f"Root{path}"
        (folder / f"{name}.lean").write_text(root_source(tree, f"{namespace}.{name}", path), encoding="utf-8")
        sizes.append(tree.leaves)
        print(f"{path}: {tree.leaves} terminal leaves, {dict(sorted(counts.items()))}")
    (args.output / f"{module}.lean").write_text(delivery_source(namespace, ROOTS), encoding="utf-8")
    roster = {"kind": "energy", "paths": list(ROOTS), "leaf_counts": sizes}
    (args.output / f"{module}.json").write_text(json.dumps(roster, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
