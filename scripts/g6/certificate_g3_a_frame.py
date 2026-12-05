#!/usr/bin/env python3
"""Generate the cubic and quartic A-root replay using tight frame bounds and leaf clipping."""

import argparse
from fractions import Fraction
from functools import cache
import json
from pathlib import Path
import textwrap

from certificate_batch import MAX_DEPTH, words
from certificate_g6_a_moments import (
    D, D2, PAIRS, ROOT, Node, ceil_div, children, clamp, cover, exclusion,
    flatten, north, path_text, planar, scaled_box, square, stereo, tangents,
)
from shard_manifest import PROJECT, shard_details

OUTPUT = PROJECT / "FivePointEnergy/Tasks/G6/Batches"
BASELINES = {"g3": (3, 51), "g4": (4, 99)}
ENERGY = 11


def clip(box):
    """Apply the same coordinate and ordinate bounds as OmegaClip.clip."""
    cap = box[0][1]

    def rect(r, lo, hi):
        return max(r[0], -cap), min(r[1], cap), max(r[2], lo), min(r[3], hi)

    return (
        box[0],
        rect(box[1], -cap, min(cap, box[2][3], box[3][3])),
        rect(box[2], max(0, box[1][2]), min(cap, box[3][3])),
        rect(box[3], max(0, box[1][2], box[2][2]), cap),
    )


def frame_lower(xyz):
    """Round the second moment downward in units of D²."""
    centroid = 0
    frame = 0
    for k in range(3):
        north = D if k == 2 else 0
        centroid += square(north + sum(v[k][0] for v in xyz), north + sum(v[k][1] for v in xyz))[0]
        for l in range(k + 1):
            if k == l:
                entries = [square(*v[k]) for v in xyz]
                # Multiply by three to shift the entry by 5/3 on an integer grid.
                lo = 3 * (sum(a for a, _ in entries) + north * D) - 5 * D2
                hi = 3 * (sum(b for _, b in entries) + north * D) - 5 * D2
                frame += square(lo, hi)[0]
            else:
                products = [tuple(a * b for a in v[k] for b in v[l]) for v in xyz]
                lo, hi = sum(map(min, products)), sum(map(max, products))
                frame += 18 * square(lo, hi)[0]
    # Combine 80/3, four times the centroid square and twice the centered frame square.
    return max(27 * D2, (240 * D2**2 + 36 * D2 * centroid + 2 * frame) // (9 * D2))


@cache
def data(box):
    xyz = tuple(stereo(r)[1] for r in box)
    intervals = tuple(north(box[i]) if j == 4 else planar(box[i], box[j]) for i, j in PAIRS)
    return intervals, frame_lower(xyz)


def tree_for(root, potential):
    degree, target = BASELINES[potential]
    tbp = target * D**degree

    def margin(intervals, second, t):
        u = tuple(clamp(t, r) for r in intervals)
        return (2 * (sum(v**degree for v in u) - tbp)
                + degree * t**(degree - 2) * (second - sum(v * v for v in u)))

    @cache
    def analyze(box):
        b = clip(box)
        if any(a > z or c > w for a, z, c, w in b):
            return 10, None, 0
        if (op := exclusion(b, tuple(stereo(r)[0] for r in b))):
            return op, None, 0
        intervals, lower = data(b)
        strength, t = max((margin(intervals, lower, q), q)
                          for q in tangents(intervals, lower, 2))
        if strength > 0:
            for bits in (3, 4, 5, 7):
                unit = D >> bits
                m, rounded = max((margin(intervals, lower, q), q)
                                 for q in (t // unit * unit, ceil_div(t, unit) * unit))
                if m > 0:
                    t = rounded
                    break
        return ENERGY if strength > 0 else 0, t, strength

    def visit(box, result, depth):
        if depth >= MAX_DEPTH:
            raise ValueError(f"Subdivision reached depth {depth} at {box}")
        op, t, _ = result
        if op == ENERGY:
            intervals, lower = data(clip(box))
            witnesses = {(ENERGY, t)}
            witnesses.update((ENERGY, q) for q in range(0, 4 * D + 1, D // 8)
                             if margin(intervals, lower, q) > 0)
            return Node(op, witnesses=frozenset(witnesses))
        if op:
            return Node(op)
        widths = tuple(max(z - a, w - c) for a, z, c, w in box)
        widest = max(widths)
        choices = []
        for axis, width in enumerate(widths):
            if width * 8 < widest or width < 2:
                continue
            kids = tuple((q, analyze(q)) for q in children(box, axis))
            strengths = [child_result[2] for _, child_result in kids]
            score = (1600 * D * min(strengths) + (400 * D // len(kids)) * sum(strengths)
                     + 96 * tbp * width)
            choices.append((score, -axis, kids))
        _, negative_axis, kids = max(choices)
        return Node(-negative_axis, tuple(visit(b, r, depth + 1) for b, r in kids))

    return visit(root, analyze(root), 0)


def tangent_text(witness):
    _, t = witness
    q = Fraction(t, D)
    return f"({q.numerator} / {q.denominator})"


def partition(tree, potential):
    chunks = []

    def visit(node, path):
        flat = tuple(flatten(node))
        groups = [group for _, group in flat if group]
        count = sum(code >= 4 for code, _ in flat)
        if len(groups) <= 14 and count <= 40 and (hints := cover(groups)) is not None:
            name = f"part{len(chunks)}"
            slots = tuple(zip(hints, (9, 11)))
            ops = tuple(next(slot for hint, slot in slots if hint in group) if group else code
                        for code, group in flat)
            t0, t1 = tuple(map(tangent_text, hints)) + ("0",) * (2 - len(hints))
            chunk = (f"theorem {name} : StrictOnBlock .{potential} (boxAt {path_text(path)}) :=\n"
                     f"  replay_sound .{potential} {t0} {t1} _ {len(ops)} "
                     f"[{', '.join(words(ops))}] (by decide +kernel)\n")
            chunks.append((len(groups), count, chunk))
            return name
        parts = [visit(child, path + ((node.code, i),)) for i, child in enumerate(node.children)]
        parent = f"(b := boxAt {path_text(path)})"
        if node.code == 0:
            return f"(Task_G6_4.strictOnBlock_of_bisect {parent} {' '.join(parts)})"
        return f"(Task_G6_4.strictOnBlock_of_quarter {parent} {node.code} {' '.join(parts)})"

    return chunks, visit(tree, ())


def source(namespace, imports, body, scope="public section"):
    attrs = f"{scope}\n\n" if scope else ""
    return ("module\n\n" + "\n".join(imports) +
            "\n\n/-! Generated by `scripts/g6/certificate_g3_a_frame.py`. -/\n\n" + attrs +
            f"namespace {namespace}\n\nopen FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6\n\n"
            + body + f"\nend {namespace}\n")


def write_delivery(tree, target, potential):
    module = f"{potential}_root0_{ROOT}"
    namespace = f"FivePointEnergy.Tasks.G6.Batches.{module}"
    folder = target / module
    folder.mkdir(parents=True, exist_ok=True)
    chunks, expression = partition(tree, potential)
    total = sum(energy for energy, _, _ in chunks)
    leaves = sum(count for _, count, _ in chunks)
    root = "[" + ", ".join(ROOT) + "]"

    base = source(
        namespace,
        ["public import FivePointEnergy.Tasks.G6.TightFrameReplay"],
        f"def rootPath : List (Fin 4) := {root}\n"
        "def shardRoot : Block := (preliminaryPartition.leafBlock initial rootPath).getD initial\n"
        "theorem leaf_decoded : preliminaryPartition.leafBlock initial rootPath = some shardRoot := rfl\n"
        "def boxAt := FivePointEnergy.Tasks.G6.PairBatches.PairReplay.subBox shardRoot\n",
        scope="@[expose] public section",
    )
    (folder / "Base.lean").write_text(base, encoding="utf-8")

    start = end = checked = 0
    shares = []
    for index, suffix in enumerate("ABCD", 1):
        while end < len(chunks) and (index == 4 or 4 * checked < index * total):
            checked += chunks[end][0]
            end += 1
        imports = [f"public import {namespace}.Base"]
        # Keep two independent replay chains when the complete batch is built.
        if suffix in ("B", "D"):
            imports.append(f"public import {namespace}.Replay{chr(ord(suffix) - 1)}")
        content = source(
            namespace,
            imports,
            "open FivePointEnergy.Tasks.G6.TightFrameReplay\n\n"
            "set_option Elab.async false\nset_option maxRecDepth 12000\n"
            "set_option maxHeartbeats 0\n\n" + "\n".join(chunk for _, _, chunk in chunks[start:end]),
        )
        (folder / f"Replay{suffix}.lean").write_text(content, encoding="utf-8")
        shares.append(sum(energy for energy, _, _ in chunks[start:end]))
        start = end

    data_src = source(
        namespace,
        [f"public import {namespace}.Base", f"import {namespace}.ReplayB", f"import {namespace}.ReplayD"],
        "open FivePointEnergy.Tasks.G6\n\n"
        "set_option maxRecDepth 12000 in\n"
        "set_option maxHeartbeats 5000000 in\n"
        f"private theorem rootComparison : StrictOnBlock .{potential} shardRoot :=\n"
        + textwrap.fill(expression, width=112, initial_indent="  ", subsequent_indent="    ",
                        break_long_words=False, break_on_hyphens=False)
        + f"\n\ntheorem comparison : BatchComparison .{potential} initial [rootPath] := by\n"
        "  intro path h\n  simp only [List.mem_singleton] at h\n  subst path\n"
        "  exact ⟨shardRoot, leaf_decoded, rootComparison⟩\n",
    )
    (folder / "Data.lean").write_text(data_src, encoding="utf-8")
    label = "cubic" if potential == "g3" else "quartic"
    entry = source(
        namespace,
        ["public import FivePointEnergy.Tasks.G6.Batch", f"import {namespace}.Data"],
        f"/-- Strict {label} comparison on the complete retained A root. -/\n"
        f"public theorem proof : BatchComparison .{potential} initial [{root}] := comparison\n",
        scope="",
    )
    (target / f"{module}.lean").write_text(entry, encoding="utf-8")
    roster = {"kind": "energy", "paths": [ROOT], "leaf_counts": [leaves]}
    (target / f"{module}.json").write_text(json.dumps(roster, indent=2) + "\n", encoding="utf-8")
    print(f"{module}: {leaves} leaves, {total} energy witnesses, {len(chunks)} chunks "
          f"with {'/'.join(map(str, shares))} energy witnesses in the replay modules.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--potential", choices=BASELINES, default="g3")
    parser.add_argument("--output", type=Path, default=OUTPUT, help="directory for the Lean batch and roster")
    args = parser.parse_args()
    root = scaled_box(shard_details(args.potential, "root0", ROOT)["replay_bounds"])
    write_delivery(tree_for(root, args.potential), args.output, args.potential)


if __name__ == "__main__":
    main()
