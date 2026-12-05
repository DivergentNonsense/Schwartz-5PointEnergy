#!/usr/bin/env python3
"""Generate the UpperSide closed-square certificate using the G4-4 checker."""

from fractions import Fraction as Q

from certificate_g4_4_upper import (
    Box, NAMESPACE, Output, Quadrant, candidate_enclosure, partition, write_power_table,
)

MODULE = "FivePointEnergy.Tasks.G4.Task_G4_9.UpperSide"
OUTPUT = Output(
    module=MODULE,
    generator="scripts/g4/certificate_g4_9_upper.py",
    layout=MODULE + ".Layout",
    leaves_per_batch=40,
    power_chunks_per_module=2,
    # Lean checks every resulting enclosure with exact arithmetic.
    power_enclosure=candidate_enclosure,
)
# The six lower squares cover [56,64] × [43,56] in sixty-fourths.
# Three upper squares cover [56,64]² up to reflection in the diagonal.
SQUARES = (
    ("Bottom", 56, 43, 8),
    ("LowerLeft", 56, 51, 5),
    ("LowerMiddle", 61, 51, 3),
    ("LowerRight", 61, 54, 2),
    ("BottomTip", 63, 54, 1),
    ("TopTip", 63, 55, 1),
    ("DiagonalLow", 56, 56, 4),
    ("OffDiagonal", 60, 56, 4),
    ("DiagonalHigh", 60, 60, 4),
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
