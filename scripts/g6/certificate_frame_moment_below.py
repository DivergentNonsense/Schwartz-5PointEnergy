#!/usr/bin/env python3
"""Reproduce G6 closed-root proofs with box bounds for the quadratic moment."""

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
from exact_subtrees import POTENTIALS, bisect, target
from disk_clip import disk_box
from source_tree import load_source_tree
from shard_manifest import PROJECT, require_numerical_paths, shard_details
from shared_pair_tree import pair_margin


SETTINGS = {
    "g3": (Q(13, 8), Q(55, 32)),
    "g4": (Q(3, 2), Q(25, 16)),
    "g6": (Q(43, 32), Q(45, 32)),
    "g10Sharp": (Q(39, 32), Q(41, 32)),
}
TANGENTS = (Q(3, 2), Q(13, 8), Q(7, 4), Q(5, 4), Q(2), Q(1))
OUTPUT = PROJECT / "FivePointEnergy/Tasks/G6/Batches"


def frame_bounds(box, norms):
    xyz = [stereo_bounds(rect, norm) for rect, norm in zip(box, norms, strict=True)]
    xyz.append(((Q(0), Q(0)), (Q(0), Q(0)), (Q(1), Q(1))))
    centroid = sum(square_bounds(sum(p[k][0] for p in xyz), sum(p[k][1] for p in xyz))[0]
                   for k in range(3))
    tensor = Q(0)
    for k in range(3):
        diagonal = [square_bounds(*p[k]) for p in xyz]
        tensor += square_bounds(sum(lo for lo, _ in diagonal) - Q(5, 3),
                                sum(hi for _, hi in diagonal) - Q(5, 3))[0]
        for l in range(k + 1, 3):
            products = [tuple(u * v for u, v in product(p[k], p[l])) for p in xyz]
            tensor += 2 * square_bounds(sum(map(min, products)), sum(map(max, products)))[0]
    return max(Q(27), Q(80, 3) + 4 * centroid + 2 * tensor)


def clip_box(box):
    axis, first, second, third = box
    cap = axis[1]

    def bounded(rect, lower, upper):
        return max(rect[0], -cap), min(rect[1], cap), max(rect[2], lower), min(rect[3], upper)

    return (axis, bounded(first, -cap, min(cap, second[3], third[3])),
            bounded(second, max(Q(0), first[2]), min(cap, third[3])),
            bounded(third, max(Q(0), first[2], second[2]), cap))


def make_inspector(potential, clip_omega, *, clip_disk=False):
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
        if clip_omega or clip_disk:
            b = disk_box(b) if clip_disk else clip_box(b)
            if any(lo > hi or bottom > top for lo, hi, bottom, top in b):
                return (4, "emptyClipped"), Q(0)
            norms = tuple(map(norm_bounds, b))
        ds = tuple(pair_bases(b, norms))
        first = pair_margin(ds, baseline, terms)
        if first > 0:
            return (4 if clip_omega or clip_disk else 9, "firstMoment"), first
        squares = frame_bounds(b, norms)
        bounds = []
        for t, slope in slopes:
            contacts = (max(lo, min(hi, t)) for lo, hi in ds)
            residual = sum(sum(c * u**k for k, c in terms) - slope * u**2 for u in contacts)
            bounds.append(squares * slope + residual)
        second = (max(bounds) - baseline) / baseline
        return ((4, "frameMoment") if second > 0 else None), max(first, second)

    return inspect


def make_tree(box, potential, width_weight, clip_omega, *, clip_disk=False):
    inspect = make_inspector(potential, clip_omega, clip_disk=clip_disk)
    counts = Counter()

    def visit(b, result, depth):
        leaf, _ = result
        if leaf is not None:
            opcode, reason = leaf
            counts[reason] += 1
            return Tree(opcode, 1)
        if depth >= MAX_DEPTH:
            raise ValueError(f"Exceeded the packed replay depth at {b}")
        widths = [hi - lo for lo, hi, _, _ in b]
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


def prune_source(box, potential, clip_omega, source, *, clip_disk=False, bisect_one_leaf=False):
    """Prune an existing tree; optionally bisect one unresolved terminal on the first axis."""
    inspect = make_inspector(potential, clip_omega, clip_disk=clip_disk)
    counts = Counter()
    new_bisections = 0

    def terminal(outcome):
        opcode, kind = outcome
        counts[kind] += 1
        return Tree(opcode, 1)

    def visit(node, b):
        nonlocal new_bisections
        outcome, _ = inspect(b)
        if outcome is not None:
            return terminal(outcome)
        if not node.children:
            if bisect_one_leaf and new_bisections == 0:
                halves = [inspect(half)[0] for half in bisect(b, 0)]
                if all(outcome is not None for outcome in halves):
                    new_bisections += 1
                    return Tree(0, 2, tuple(terminal(outcome) for outcome in halves))
            raise ValueError(f"The target comparison is still open at source leaf {b}")
        children = tuple(visit(child, child_box) for child, child_box in
                         zip(node.children, bisect(b, node.opcode), strict=True))
        return Tree(node.opcode, sum(c.leaves for c in children), children)

    tree = visit(source, box)
    return tree, counts, new_bisections


def patch_source(box, potential, clip_omega, source, *, clip_disk=False):
    """Reuse a partition, allowing depth three at up to fifteen unresolved source leaves."""
    inspect = make_inspector(potential, clip_omega, clip_disk=clip_disk)
    openings = {}

    def terminal(b):
        outcome, _ = inspect(b)
        return Tree(outcome[0], 1) if outcome is not None else None

    def cut(node, b, path=()):
        leaf = terminal(b)
        if leaf is not None:
            return leaf
        if not node.children:
            openings[path] = b
            return node
        children = tuple(cut(child, subbox, path + (i,)) for i, (child, subbox) in
                         enumerate(zip(node.children, bisect(b, node.opcode), strict=True)))
        return Tree(node.opcode, sum(c.leaves for c in children), children)

    def repair(b, depth):
        leaf = terminal(b)
        if leaf is not None or depth == 0:
            return leaf
        for axis, (xlo, xhi, ylo, yhi) in enumerate(b):
            if axis and xhi - xlo != yhi - ylo:
                continue
            boxes = bisect(b, axis)
            if b in boxes:
                continue
            children = tuple(repair(subbox, depth - 1) for subbox in boxes)
            if all(child is not None for child in children):
                return Tree(axis, sum(c.leaves for c in children), children)
        return None

    def replace(node, path=()):
        if not node.children:
            return repairs.get(path, node)
        children = tuple(replace(child, path + (i,)) for i, child in enumerate(node.children))
        return Tree(node.opcode, sum(c.leaves for c in children), children)

    pruned = cut(source, box)
    if len(openings) > 15:
        raise ValueError(f"{len(openings)} unresolved source leaves exceed the local repair budget of 15")
    repairs = {}
    for path, b in openings.items():
        repaired = repair(b, 1) or repair(b, 2) or repair(b, 3)
        if repaired is None:
            raise ValueError(f"Source leaf {path} is still open after local repair")
        repairs[path] = repaired
    result = replace(pruned)
    return result, len(openings), result.leaves - pruned.leaves


def partition(tree, proofs, potential, replay, path=(), *, part_leaves=20):
    if tree.leaves <= part_leaves:
        commands = list(preorder(tree))
        name = f"part{len(proofs)}"
        encoded = ", ".join(words(commands))
        proofs.append(f"private theorem {name} : StrictOnBlock .{potential} (boxAt {render(path)}) :=\n"
                      f"  {replay}.replay_sound .{potential} _ {len(commands)} [{encoded}] (by decide +kernel)\n")
        return name
    children = [partition(child, proofs, potential, replay, path + ((tree.opcode, side),), part_leaves=part_leaves)
                for side, child in enumerate(tree.children)]
    b = f"(b := boxAt {render(path)})"
    glue = (f"Task_G6_4.strictOnBlock_of_bisect {b}" if tree.opcode == 0 else
            f"Task_G6_4.strictOnBlock_of_quarter {b} {tree.opcode}")
    arguments = indent("\n".join(children), "  ")
    return f"({glue}\n{arguments})"


def root_source(namespace, path, potential, tree, clip_omega, *, part_leaves=20, clip_disk=False):
    replay = "OmegaMomentReplay" if clip_omega else "FrameMomentReplay"
    if clip_disk:
        replay = "DiskMomentReplay"
    proofs = []
    joined = partition(tree, proofs, potential, replay, part_leaves=part_leaves)
    assertions = "\n".join(proofs)
    c = SETTINGS[potential][0]
    c_source = f"{c.numerator} / {c.denominator}"
    return f"""module

public import FivePointEnergy.Tasks.G6.PairBatches.{replay}

/-! Generated by `scripts/g6/certificate_frame_moment_below.py`. -/

@[expose] public section

namespace {namespace}.Root{path}

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6
open FivePointEnergy.Tasks.G6.PairBatches

def rootPath : List (Fin 4) := {list(map(int, path))}

def shardRoot : Block := (preliminaryPartition.leafBlock initial rootPath).getD initial

theorem leaf_decoded : preliminaryPartition.leafBlock initial rootPath = some shardRoot := rfl

private abbrev boxAt := PairReplay.subBox (SecondMomentReplay.checkedRoot shardRoot ({c_source}))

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


def batch_source(namespace, paths, potential):
    imports = "\n".join(f"public import {namespace}.Root{p}" for p in paths)
    path_constants = ", ".join(f"Root{p}.rootPath" for p in paths)
    roots = "\n".join(f"  · exact ⟨Root{p}.shardRoot, Root{p}.leaf_decoded, Root{p}.rootComparison⟩"
                      for p in paths)
    return f"""module

{imports}

@[expose] public section

namespace {namespace}

open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6

def paths : List (List (Fin 4)) := [{path_constants}]

theorem proof : BatchComparison .{potential} initial paths := by
  intro path hp
  simp only [paths, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with {" | ".join(["rfl"] * len(paths))}
{roots}

end {namespace}
"""


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=OUTPUT)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--width-weight", type=Q)
    mode.add_argument("--source-tree", type=Path, action="append",
                      help="one stored split tree per target root, in the same order; repeat for a batch")
    patch = parser.add_mutually_exclusive_group()
    patch.add_argument("--patch-local", action="store_true",
                       help="repair up to 15 source leaves, with at most 3 levels per leaf")
    patch.add_argument("--bisect-one-leaf", action="store_true",
                        help="allow one extra first-coordinate bisection per source tree")
    clips = parser.add_mutually_exclusive_group()
    clips.add_argument("--clip-disk", action="store_true", help="intersect the normalized coordinate box with the radial bounds")
    clips.add_argument("--clip-omega", action="store_true", help="clip the boxes to the normalized chart bounds")
    parser.add_argument("--scout", action="store_true", help="print totals without generating source")
    parser.add_argument("potential", choices=SETTINGS)
    parser.add_argument("paths", nargs="+")
    args = parser.parse_args()
    potential = args.potential
    paths = args.paths
    if sorted(set(paths)) != paths:
        parser.error("provide distinct ascending paths")
    if args.source_tree and len(args.source_tree) != len(paths):
        parser.error("supply one --source-tree per target root, in order")
    if (args.bisect_one_leaf or args.patch_local) and not args.source_tree:
        parser.error("leaf repair requires --source-tree")
    require_numerical_paths(potential, "root0", paths)
    module = f"{potential}_root0_{paths[0]}"
    namespace = f"FivePointEnergy.Tasks.G6.Batches.{module}"
    cutoff, _ = SETTINGS[potential]
    folder = args.output / module
    if not args.scout:
        folder.mkdir(parents=True, exist_ok=True)
    sizes = []
    for index, path in enumerate(paths):
        first, *other = [tuple(map(Q, rect)) for rect in shard_details(potential, "root0", path)["replay_bounds"]]
        box = ((first[0], min(first[1], cutoff), *first[2:]), *other)
        if args.source_tree:
            source = load_source_tree(args.source_tree[index])
            if args.patch_local:
                tree, patched, extra = patch_source(box, potential, args.clip_omega, source,
                                                     clip_disk=args.clip_disk)
                counts = {"source leaves repaired": patched, "new terminal leaves": extra}
                print(f"{path}: {source.leaves} source leaves", flush=True)
            else:
                tree, counts, extra = prune_source(box, potential, args.clip_omega, source,
                                                   clip_disk=args.clip_disk, bisect_one_leaf=args.bisect_one_leaf)
                print(f"{path}: {source.leaves} source leaves; {extra} new bisections", flush=True)
        else:
            tree, counts = make_tree(box, potential, args.width_weight, args.clip_omega, clip_disk=args.clip_disk)
        sizes.append(tree.leaves)
        print(f"{path}: {tree.leaves} leaves, {dict(sorted(counts.items()))}", flush=True)
        if not args.scout:
            (folder / f"Root{path}.lean").write_text(
                root_source(namespace, path, potential, tree, args.clip_omega,
                            part_leaves=48 if args.source_tree else 20, clip_disk=args.clip_disk), encoding="utf-8")
    if not args.scout:
        (args.output / f"{module}.lean").write_text(batch_source(namespace, paths, potential), encoding="utf-8")
        roster = {"kind": "energy", "paths": paths, "leaf_counts": sizes}
        (args.output / f"{module}.json").write_text(json.dumps(roster, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
