#!/usr/bin/env python3
"""Reproduce the signed-quintic certificate with first and second pair moments."""

from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import product
import json
from pathlib import Path
from textwrap import indent

from certificate_batch import MAX_DEPTH, regional, words
from certificate_g4_a_pair import (
    OPCODES, Tree, norm_bounds, pair_bases, preorder, region, render, square_bounds, stereo_bounds,
)
from certificate_g5flat_below import CUTOFF, delivery_source
from exact_subtrees import bisect
from shard_manifest import PROJECT, require_numerical_paths, shard_details
from shared_pair_tree import pair_margin


ROOT = "1022020"
REPLAY = "FivePointEnergy.Tasks.G6.FlatFrameMoment"
OUTPUT = PROJECT / "FivePointEnergy/Tasks/G6/Batches"
TANGENTS = tuple(map(Q, ("3/2", "25/16", "13/8", "27/16", "7/4", "15/8", "2", "9/4")))
SLOPES = [(t, (5*t**4 - 25) / (2*t)) for t in TANGENTS]
TERMS = ((1, -25), (5, 1))
TARGET = -180
PART_LEAVES = 32


def frame_lower(box, norms):
    xyz = [stereo_bounds(rect, norm) for rect, norm in zip(box, norms, strict=True)]
    xyz.append(((Q(0), Q(0)), (Q(0), Q(0)), (Q(1), Q(1))))
    centroid = sum(square_bounds(sum(point[k][0] for point in xyz),
                                 sum(point[k][1] for point in xyz))[0] for k in range(3))
    frame = Q(0)
    for k in range(3):
        diagonal = [square_bounds(*point[k]) for point in xyz]
        frame += square_bounds(sum(lo for lo, _ in diagonal) - Q(5, 3),
                               sum(hi for _, hi in diagonal) - Q(5, 3))[0]
        for l in range(k+1, 3):
            bounds = [tuple(x*y for x, y in product(point[k], point[l])) for point in xyz]
            frame += 2*square_bounds(sum(map(min, bounds)), sum(map(max, bounds)))[0]
    return max(Q(27), Q(80, 3) + 4*centroid + 2*frame)


def square_margins(intervals, moment):
    # Use the same clamped contact for the global and box-dependent bounds.
    estimates = []
    for t, slope in SLOPES:
        contacts = [max(lo, min(hi, t)) for lo, hi in intervals]
        residual = sum(u**5 - 25*u - slope*u**2 for u in contacts)
        estimates.append((27*slope + residual, moment*slope + residual))
    return tuple((max(column) - TARGET) / abs(TARGET) for column in zip(*estimates, strict=True))


def make_tree(bounds, *, use_frame, width_weight):
    counts = Counter()

    @cache
    def inspect(box):
        norms = tuple(map(norm_bounds, box))
        if excluded := region(box, norms):
            return (OPCODES[excluded], excluded), Q(0)
        if regional(box):
            return (10, "regional"), Q(0)
        intervals = tuple(pair_bases(box, norms))
        first = pair_margin(intervals, TARGET, TERMS)
        moment = frame_lower(box, norms) if use_frame else Q(27)
        glob, frame = square_margins(intervals, moment)
        margin = max(first, glob, frame)
        if first > 0:
            return (9, "pairInterval"), margin
        if glob > 0:
            return (11, "globalSquare"), margin
        if frame > 0:
            return (4, "frameSquare"), margin
        return None, margin

    def visit(box, result, depth=0):
        leaf, _ = result
        if leaf is not None:
            opcode, label = leaf
            counts[label] += 1
            return Tree(opcode, 1)
        if depth >= MAX_DEPTH:
            raise ValueError(f"Exceeded the packed replay depth at {box}")
        widths = [right-left for left, right, _, _ in box]
        widest = max(widths)
        options = []
        for axis, width in enumerate(widths):
            if 8*width < widest:
                continue
            children = [(child, inspect(child)) for child in bisect(box, axis)]
            margins = [margin for _, (_, margin) in children]
            score = min(margins) + sum(margins)/(4*len(children)) + width_weight*width
            options.append((score, -axis, children))
        _, neg_axis, branches = max(options)
        children = tuple(visit(child, checked, depth+1) for child, checked in branches)
        return Tree(-neg_axis, sum(child.leaves for child in children), children)

    box = tuple(tuple(map(Q, rect)) for rect in bounds)
    xlo, xhi, ylo, yhi = box[0]
    clipped = ((xlo, min(xhi, CUTOFF), ylo, yhi), *box[1:])
    return visit(clipped, inspect(clipped)), counts


def partition(tree, proofs, path=()):
    if tree.leaves <= PART_LEAVES:
        commands = list(preorder(tree))
        data = ", ".join(words(commands))
        name = f"part{len(proofs)}"
        proofs.append(
            f"private theorem {name} : StrictOnBlock .g5Flat (subBox {render(path)}) :=\n"
            f"  FlatFrameMoment.replay_sound _ {len(commands)} [{data}] (by decide +kernel)\n"
        )
        return name
    children = [partition(child, proofs, path + ((tree.opcode, side),))
                for side, child in enumerate(tree.children)]
    parent = f"(b := subBox {render(path)})"
    if tree.opcode == 0:
        combiner = f"Task_G6_4.strictOnBlock_of_bisect {parent}"
    else:
        combiner = f"Task_G6_4.strictOnBlock_of_quarter {parent} {tree.opcode}"
    arguments = indent("\n".join(children), "  ")
    return f"({combiner}\n{arguments})"


def root_source(tree, namespace, root):
    proofs = []
    comparison = indent(partition(tree, proofs), "  ")
    path = ", ".join(root)
    part_proofs = "\n".join(proofs)
    return f"""module

public import {REPLAY}

/-! Generated by `scripts/g6/certificate_g5flat_frame_below.py`. -/

namespace {namespace}

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6
open FivePointEnergy.Tasks.G6.PairBatches

private def rootPath : List (Fin 4) := [{path}]

private def shardRoot : Block := (preliminaryPartition.leafBlock initial rootPath).getD initial

private theorem leaf_decoded : preliminaryPartition.leafBlock initial rootPath = some shardRoot := rfl

private def subBox := BelowReplay.subBox shardRoot (3 / 2)

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

{part_proofs}
private theorem checkedComparison : StrictOnBlock .g5Flat (subBox []) :=
{comparison}

public theorem comparison : BatchComparison .g5Flat initial [[{path}]] :=
  BelowReplay.comparison (cutoff := 3 / 2) leaf_decoded
    (by simpa only [Rat.cast_div, Rat.cast_ofNat] using PairTangent.energy_g5Flat_gt_of_x)
    checkedComparison

end {namespace}
"""


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=OUTPUT, help="output directory for the batch")
    args = parser.parse_args()
    require_numerical_paths("g5Flat", "root0", [ROOT])
    bounds = shard_details("g5Flat", "root0", ROOT)["replay_bounds"]
    tree, counts = make_tree(bounds, use_frame=True, width_weight=Q(1, 30))
    module = f"g5Flat_root0_{ROOT}"
    namespace = f"FivePointEnergy.Tasks.G6.Batches.{module}"
    folder = args.output / module
    folder.mkdir(parents=True, exist_ok=True)
    root = f"Root{ROOT}"
    (folder / f"{root}.lean").write_text(root_source(tree, f"{namespace}.{root}", ROOT), encoding="utf-8")
    (args.output / f"{module}.lean").write_text(delivery_source(namespace, [ROOT]), encoding="utf-8")
    roster = {"kind": "energy", "paths": [ROOT], "leaf_counts": [tree.leaves]}
    (args.output / f"{module}.json").write_text(json.dumps(roster, indent=2) + "\n", encoding="utf-8")
    print(f"{ROOT}: {tree.leaves} terminal leaves, {dict(sorted(counts.items()))}")


if __name__ == "__main__":
    main()
