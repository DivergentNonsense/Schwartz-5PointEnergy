"""Outward dyadic coordinate bounds for the normalized stereographic disks."""

from fractions import Fraction as Q
from math import isqrt

from certificate_g4_a_pair import norm_bounds, pair_bases
from exact_subtrees import POTENTIALS, target
from shared_pair_tree import pair_margin


def min_square(lo, hi):
    return max(0, lo, -hi)**2


def grid_root(q, *, upper=False):
    scaled = max(Q(0), q) * 256**2
    k = isqrt(scaled.numerator // scaled.denominator)
    if upper and k*k < scaled:
        k += 1
    return Q(k, 256)


def disk_box(box):
    from certificate_frame_moment_below import clip_box

    axis, *others = clip_box(box)
    cap = min(axis[1], Q(3, 2))
    lower = axis[0]
    result = []
    for xlo, xhi, ylo, yhi in others:
        x2 = min_square(xlo, xhi)
        y2 = min_square(ylo, yhi)
        lower = max(lower, grid_root(x2 + y2))
        xmax = grid_root(cap**2 - y2, upper=True)
        ymax = grid_root(cap**2 - x2, upper=True)
        result.append((max(xlo, -xmax), min(xhi, xmax), max(ylo, -ymax), min(yhi, ymax)))
    return ((lower, *axis[1:]), *result)


def disk_margin(box, potential):
    clipped = disk_box(box)
    if any(x > X or y > Y for x, X, y, Y in clipped):
        return Q(1)
    terms = POTENTIALS[potential.lower()]
    pairs = tuple(pair_bases(clipped, tuple(map(norm_bounds, clipped))))
    return pair_margin(pairs, target(terms), terms)


def prune(tree, box, potential):
    from certificate_g4_a_pair import Tree
    from exact_subtrees import bisect

    if not tree.children:
        if tree.opcode not in range(4, 11):
            raise ValueError(f"Unsupported source leaf {tree.opcode}")
        return tree
    if disk_margin(box, potential) > 0:
        return Tree(11, 1)
    children = tuple(prune(branch, child, potential) for branch, child in
                     zip(tree.children, bisect(box, tree.opcode), strict=True))
    return Tree(tree.opcode, sum(c.leaves for c in children), children)


def main():
    from argparse import ArgumentParser
    from pathlib import Path
    from certificate_g5flat_below import root_source
    from shard_manifest import shard_details
    from source_tree import load_source_text

    parser = ArgumentParser(description="Prune an existing BelowReplay or QuarticBelow tree on its original closed root.")
    parser.add_argument("potential", choices=["g4", "g5Flat"])
    parser.add_argument("path", help="registered root0 path")
    parser.add_argument("source", type=Path, help="one root file or a directory of PartNN.lean files")
    parser.add_argument("--leaves", type=int, required=True, help="leaf count on the source roster")
    parser.add_argument("--lean-out", type=Path, help="write a standalone BatchComparison for kernel replay")
    args = parser.parse_args()
    files = (sorted(args.source.glob("Part[0-9]*.lean")) if args.source.is_dir()
             else [args.source])
    text = "\n".join(f.read_text(encoding="utf-8-sig") for f in files)
    dialect = "QuarticBelow.replay_sound" if args.potential == "g4" else "BelowReplay.replay_sound .g5Flat"
    if dialect not in text or any(dialect not in line for line in text.splitlines()
                                  if ".replay_sound" in line):
        parser.error("select the source files for a single root in the matching replay format")
    tree = load_source_text(text)
    if tree.leaves != args.leaves:
        parser.error(f"source tree has {tree.leaves} leaves, roster specifies {args.leaves}")
    rows = shard_details(args.potential, "root0", args.path)["replay_bounds"]
    axis, *others = [tuple(map(Q, rect)) for rect in rows]
    cutoff = Q(13, 8) if args.potential == "g4" else Q(3, 2)
    clipped = ((axis[0], min(axis[1], cutoff), *axis[2:]), *others)
    result = prune(tree, clipped, args.potential)
    print(f"{args.potential}/root0/{args.path}: {tree.leaves} -> {result.leaves} leaves")
    if args.lean_out:
        ns = f"FivePointEnergy.Tasks.G6.DiskExamples.{args.potential}_{args.path}"
        source = root_source(result, ns, args.path, disk_clip=True, potential=args.potential,
                             generator="disk_clip.py")
        args.lean_out.write_text(source, encoding="utf-8")


if __name__ == "__main__":
    main()
