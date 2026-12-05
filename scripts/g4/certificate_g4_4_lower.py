#!/usr/bin/env python3
"""Generate the G4-4 lower exponent certificate with proved exponent-face cells."""

from fractions import Fraction as Q

from certificate_g4_4_upper import Box, NAMESPACE, Output, Quadrant, partition, write_power_table


MODULE = "FivePointEnergy.Tasks.G4.Task_G4_4.LowerExponent"
OUTPUT = Output(
    module=MODULE,
    generator="scripts/g4/certificate_g4_4_lower.py",
    layout=MODULE + ".Layout",
    leaves_per_batch=48,
)
GRID_START, GRID_STOP = 43, 64
# The order of the four regional cells is RegionalExponent.origin in Lean.
REGIONAL_CELLS = ((54, 56), (55, 56), (54, 57), (53, 57))


def cover():
    assigned = {(55, 55): ".critical"}
    assigned.update({cell: f".regional {index}" for index, cell in enumerate(REGIONAL_CELLS)})
    cells = {(x, y) for x in range(GRID_START, GRID_STOP) for y in range(x, GRID_STOP)}
    remaining = cells - assigned.keys()
    squares = []
    for side in range(GRID_STOP - GRID_START, 0, -1):
        for x in range(GRID_START, GRID_STOP - side + 1):
            for y in range(x, GRID_STOP - side + 1):
                # Only upper-triangular cells need a tile. Lean transports the other half.
                upper = {(i, j) for i in range(x, x + side)
                         for j in range(max(i, y), y + side)}
                if upper and upper <= remaining:
                    tag = f".numeric {len(squares)}"
                    assigned.update(dict.fromkeys(upper, tag))
                    remaining.difference_update(upper)
                    squares.append((x, y, side))
    return assigned, squares


def write_layout(assigned, squares):
    boxes = [f"⟨13, 57 / 4, {x} / 64, {y} / 64, {side} / 64⟩" for x, y, side in squares]
    rows = ["    #[" + ", ".join(assigned[x, y] if x <= y else ".critical"
                                 for y in range(GRID_START, GRID_STOP)) + "]"
            for x in range(GRID_START, GRID_STOP)]
    (OUTPUT.directory / "Layout.lean").write_text(
        "module\n\n"
        f"public import {NAMESPACE.removesuffix('.Certificate')}.Checker\n"
        "public import FivePointEnergy.Tasks.G4.Task_G4_4.RegionalExponent\n\n"
        "/-! Generated upper-triangle cover for the lower slice. -/\n\n"
        "@[expose] public section\n\n"
        f"namespace {OUTPUT.namespace}\n\n"
        f"open {NAMESPACE} (Box)\n\n"
        f"def numericBox (i : Fin {len(squares)}) : Box :=\n"
        "  ![" + ",\n    ".join(boxes) + "] i\n\n"
        "inductive Tile where\n"
        "  | critical\n"
        "  | regional (i : Fin 4)\n"
        f"  | numeric (i : Fin {len(squares)})\n\n"
        "def Tile.box : Tile → Box\n"
        "  | .critical => ⟨13, 57 / 4, 55 / 64, 55 / 64, 1 / 64⟩\n"
        "  | .regional i => ⟨13, 57 / 4, RegionalExponent.xLo i, RegionalExponent.yLo i, 1 / 64⟩\n"
        "  | .numeric i => numericBox i\n\n"
        "def cellTile (i j : Fin 21) : Tile :=\n"
        "  let representatives : Array (Array Tile) := #[\n"
        + ",\n".join(rows) + "\n  ]\n"
        "  (representatives.getD i.val #[]).getD j.val .critical\n\n"
        f"end {OUTPUT.namespace}\n", encoding="utf-8")


def write_numeric(squares):
    imports = "\n".join(f"import {MODULE}.Tile{i}" for i in range(len(squares)))
    cases = "\n".join(f"  · exact Tile{i}.verified" for i in range(len(squares)))
    (OUTPUT.directory / "Numeric.lean").write_text(
        "module\n\n"
        f"public import {MODULE}.Layout\n" + imports + "\n"
        "import Mathlib.Tactic.FinCases\n\n"
        "/-! Generated dispatch for the directly certified tiles. -/\n\n"
        f"namespace {OUTPUT.namespace}\n\n"
        f"open {NAMESPACE} (PositiveOn)\n\n"
        f"public theorem numeric_positive (i : Fin {len(squares)}) : PositiveOn (numericBox i) := by\n"
        "  fin_cases i\n" + cases + "\n\n"
        f"end {OUTPUT.namespace}\n", encoding="utf-8")


def main():
    assigned, squares = cover()
    OUTPUT.directory.mkdir(parents=True, exist_ok=True)
    write_layout(assigned, squares)
    powers = {}
    for index, (x, y, side) in enumerate(squares):
        box = Box(Q(13), Q(57, 4), Q(x, 64), Q(y, 64), Q(side, 64))
        root = partition(box)
        Quadrant(f"Tile{index}", powers, OUTPUT).write(root, f"numericBox {index}")
    write_power_table(powers, OUTPUT)
    write_numeric(squares)


if __name__ == "__main__":
    main()
