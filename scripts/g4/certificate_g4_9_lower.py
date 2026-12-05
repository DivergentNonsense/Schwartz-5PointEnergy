#!/usr/bin/env python3
"""Generate the LowerSide closed-square certificate using the G4-4 checker."""

from fractions import Fraction as Q

from certificate_g4_4_upper import (
    Box, NAMESPACE, Output, Quadrant, candidate_enclosure, partition, write_power_table,
)

MODULE = "FivePointEnergy.Tasks.G4.Task_G4_9.LowerSide"
OUTPUT = Output(
    module=MODULE,
    generator="scripts/g4/certificate_g4_9_lower.py",
    layout=MODULE + ".Layout",
    leaves_per_batch=40,
    power_chunks_per_module=2,
    # Lean checks every resulting enclosure with exact arithmetic.
    power_enclosure=candidate_enclosure,
)
# Four upper squares cover [43,55] × [55,64] in sixty-fourths.
# Three lower squares cover [43,55]² up to reflection in the diagonal.
SQUARES = (
    ("UpperLeft", 43, 55, 9),
    ("RightLower", 52, 55, 3),
    ("RightMiddle", 52, 58, 3),
    ("RightUpper", 52, 61, 3),
    ("DiagonalLow", 43, 43, 6),
    ("OffDiagonal", 49, 43, 6),
    ("DiagonalHigh", 49, 49, 6),
)


def main():
    OUTPUT.directory.mkdir(parents=True, exist_ok=True)
    definitions = [
        f"def box{name} : Box := ⟨15, 7705 / 512, {x} / 64, {y} / 64, {side} / 64⟩"
        for name, x, y, side in SQUARES
    ]
    layout = [
        "module",
        "",
        f"public import {NAMESPACE.removesuffix('.Certificate')}.Checker",
        "",
        "@[expose] public section",
        "",
        f"namespace {OUTPUT.namespace}",
        "",
        f"open {NAMESPACE}",
        "",
        *definitions,
        "",
        f"end {OUTPUT.namespace}",
        "",
    ]
    (OUTPUT.directory / "Layout.lean").write_text("\n".join(layout), encoding="utf-8")

    powers = {}
    for name, x, y, side in SQUARES:
        box = Box(Q(15), Q(7705, 512), Q(x, 64), Q(y, 64), Q(side, 64))
        Quadrant(name, powers, OUTPUT).write(partition(box, power_enclosure=OUTPUT.power_enclosure), f"box{name}")
    write_power_table(powers, OUTPUT)


if __name__ == "__main__":
    main()
