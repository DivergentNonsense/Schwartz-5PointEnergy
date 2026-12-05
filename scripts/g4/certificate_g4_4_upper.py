#!/usr/bin/env python3
"""Generate the G4-4 UpperExponent certificate for [59/4, 15] × [43/64, 1]².

Run from any directory with Python 3. The generated Lean modules independently
check all power enclosures, vertex bounds, and closed subdivisions.
"""

from dataclasses import dataclass
from decimal import Decimal, ROUND_FLOOR, localcontext
from fractions import Fraction as Q
from functools import cache
from collections.abc import Callable
from itertools import product
from pathlib import Path


SCALE = 1 << 48
LEAVES_PER_BATCH = 96
POWER_CHUNK_SIZE = 64
POWER_CHUNKS_PER_MODULE = 19
BITS = (False, True)
ROOT = Path(__file__).resolve().parents[2]
MODULE = "FivePointEnergy.Tasks.G4.Task_G4_4.UpperExponent"
NAMESPACE = MODULE + ".Certificate"


@dataclass(frozen=True)
class Box:
    lo: Q
    hi: Q
    x: Q
    y: Q
    side: Q

    def bisect(self):
        mid = (self.lo + self.hi) / 2
        return (Box(self.lo, mid, self.x, self.y, self.side),
                Box(mid, self.hi, self.x, self.y, self.side))

    def quarter(self):
        half = self.side / 2
        return tuple(Box(self.lo, self.hi, self.x + i * half, self.y + j * half, half)
                     for i, j in product(BITS, repeat=2))

    def corners(self):
        for s, x, y in product((self.lo, self.hi), (self.x, self.x + self.side),
                               (self.y, self.y + self.side)):
            yield (s, min(x, y), max(x, y))

    def margin(self):
        return (self.hi - self.lo) ** 2 / 512 + self.side ** 2


@dataclass(frozen=True)
class Node:
    box: Box
    children: tuple = ()

    @property
    def leaves(self):
        return sum(child.leaves for child in self.children) if self.children else 1

    def split(self):
        return "bisect" if len(self.children) == 2 else "quarter"


@cache
def candidate_enclosure(base, exponent):
    n, d = exponent.as_integer_ratio()
    p, q = base.as_integer_ratio()
    with localcontext() as ctx:
        ctx.prec = 75
        approx = (Decimal(p) / q) ** (Decimal(n) / d)
        lo = int((approx * SCALE).to_integral_value(rounding=ROUND_FLOOR))
    return lo, lo + 1


@cache
def enclosure(base, exponent):
    n, d = exponent.as_integer_ratio()
    p, q = base.as_integer_ratio()
    lo, hi = candidate_enclosure(base, exponent)
    scaled = p ** n * SCALE ** d
    den = q ** n
    if not (0 <= lo and lo ** d * den <= scaled <= hi ** d * den):
        raise ArithmeticError(f"Invalid enclosure for {base}^{exponent}")
    return lo, hi


def opposite(x):
    return (1 + x ** 2) ** 2 / (16 * x ** 2)


def pole(x):
    return (1 + x ** 2) / 4


@cache
def vertex(s, x, y, power_enclosure=enclosure):
    cross = (1 + x ** 2) * (1 + y ** 2) / (4 * (x ** 2 + y ** 2))
    bases = (opposite(x), opposite(y), pole(x), pole(y), cross, Q(1, 2), Q(1, 3), Q(1, 4))
    keys = tuple((base, s / 2) for base in bases)
    bounds = [power_enclosure(*key) for key in keys]
    weights = (1, 1, 2, 2, 4, -6, -3, -1)
    lower = sum(w * (lo if w > 0 else hi) for w, (lo, hi) in zip(weights, bounds))
    return keys, lower


def partition(box, depth=0, power_enclosure=enclosure):
    if all(Q(vertex(*point, power_enclosure)[1], SCALE) > box.margin() for point in box.corners()):
        return Node(box)
    if depth >= 30:
        raise ArithmeticError(f"Uncertified box at depth {depth}: {box}")
    children = box.quarter() if 16 * box.side > box.hi - box.lo else box.bisect()
    return Node(box, tuple(partition(child, depth + 1, power_enclosure) for child in children))


def rational(value):
    if value.denominator == 1:
        return str(value.numerator)
    return f"{value.numerator} / {value.denominator}"


def array(rows):
    return "#[\n" + ",\n".join("  ⟨" + ", ".join(row) + "⟩" for row in rows) + "\n]"


def positions(node):
    if node.split() == "bisect":
        return (("false",), ("true",))
    return tuple(tuple(str(bit).lower() for bit in pair) for pair in product(BITS, repeat=2))


@dataclass(frozen=True)
class Output:
    module: str = MODULE
    generator: str = "scripts/g4/certificate_g4_4_upper.py"
    layout: str | None = None
    leaves_per_batch: int = LEAVES_PER_BATCH
    power_chunks_per_module: int = POWER_CHUNKS_PER_MODULE
    power_enclosure: Callable = enclosure

    @property
    def directory(self):
        return ROOT.joinpath(*self.module.split("."))

    @property
    def namespace(self):
        return self.module + ".Certificate"

    @property
    def checker_scope(self):
        return f"open {NAMESPACE}\n\n" if self.layout else ""


class Quadrant:
    def __init__(self, name, shared_powers, output=Output()):
        self.name = name
        self.output = output
        self.shared_powers = shared_powers
        self.blocks = []
        self.batch_count = 0

    def emit(self, node, box_expr):
        if node.leaves > self.output.leaves_per_batch:
            children = [self.emit(child, f"({box_expr}).{node.split()} {' '.join(args)}")
                        for child, args in zip(node.children, positions(node))]
            return f"(PositiveOn.{node.split()} {' '.join(children)})"

        name = f"batch{self.batch_count}"
        self.batch_count += 1
        vertices = {}

        def emit_tree(branch, indent):
            if branch.children:
                children = [emit_tree(child, indent + "  ") for child in branch.children]
                return f"(.{branch.split()}\n" + "\n".join(indent + "  " + c for c in children) + ")"
            indices = []
            for point in branch.box.corners():
                if point not in vertices:
                    keys, value = vertex(*point, self.output.power_enclosure)
                    ids = tuple(
                        self.shared_powers.setdefault(key, len(self.shared_powers)) for key in keys
                    )
                    vertices[point] = (len(vertices), ids, value)
                indices.append(str(vertices[point][0]))
            return "(.leaf #[" + ", ".join(indices) + "])"

        tree = emit_tree(node, "  ")
        vertex_rows = array([(*map(rational, point), *map(str, ids), str(value))
                             for point, (_, ids, value) in vertices.items()])
        self.blocks.append(
            f"-- {node.leaves} leaves, {len(vertices)} vertices.\n"
            f"private def {name}Box : Box := {box_expr}\n\n"
            f"private def {name}Vertices : Array VertexRow := {vertex_rows}\n\n"
            f"private def {name}Tree : Tree :=\n  {tree}\n\n"
            f"set_option maxHeartbeats 5000000 in\n"
            f"set_option maxRecDepth 8192 in\n"
            f"private theorem {name} : PositiveOn {name}Box :=\n"
            f"  sound (vertices := {name}Vertices) (tree := {name}Tree) SharedPowers.checked\n"
            f"    (by decide +kernel)\n"
        )
        return name

    def write(self, node, box_expr):
        proof = self.emit(node, box_expr)
        code = (
            "module\n\n"
            f"public import {self.output.module}.PowerTable\n"
            + (f"public import {self.output.layout}\n" if self.output.layout else "") + "\n"
            f"/-! Generated by `{self.output.generator}`. -/\n\n"
            "public section\n\n"
            f"namespace {self.output.namespace}.{self.name}\n\n"
            + self.output.checker_scope
            + "\n".join(self.blocks) + "\n"
            f"theorem verified : PositiveOn ({box_expr}) :=\n  {proof}\n\n"
            f"end {self.output.namespace}.{self.name}\n"
        )
        (self.output.directory / f"{self.name}.lean").write_text(code, encoding="utf-8")
        print(f"{self.name}: {node.leaves} leaves in {self.batch_count} batches")


def write_power_table(power_keys, output=Output()):
    directory = output.directory / "PowerTable"
    directory.mkdir(exist_ok=True)
    rows = [(rational(q), rational(u), *map(str, output.power_enclosure(q, u))) for q, u in power_keys]
    chunk_size = POWER_CHUNK_SIZE
    chunks = [rows[i:i + chunk_size] for i in range(0, len(rows), chunk_size)]
    parts = []
    for start in range(0, len(chunks), output.power_chunks_per_module):
        name = f"Part{len(parts)}"
        parts.append(name)
        chunk_defs = []
        chunk_names = []
        checks = []
        for idx, chunk in enumerate(chunks[start:start + output.power_chunks_per_module]):
            unit = f"chunk{idx}"
            chunk_names.append(unit)
            checks.append(f"{unit}_checked")
            chunk_defs += [
                f"def {unit} : Array PowerRow := {array(chunk)}",
                "",
                "set_option maxHeartbeats 5000000 in",
                "set_option maxRecDepth 8192 in",
                f"private theorem {unit}_checked : {unit}.all PowerRow.check = true := by",
                "  rw [← Array.all_toList]",
                "  decide +kernel",
                "",
            ]

        namespace = f"{output.namespace}.SharedPowers.{name}"
        simp_args = ",\n    ".join(", ".join(checks[i:i + 4]) for i in range(0, len(checks), 4))
        lines = [
            "module",
            "",
            f"public import {MODULE}.Checker",
            "",
            "/-! Generated by the upper exponent certificate generator. -/",
            "",
            "@[expose] public section",
            "",
            f"namespace {namespace}",
            "",
            *output.checker_scope.splitlines(),
            *chunk_defs,
            "def rows : PowerTable := #[" + ", ".join(chunk_names) + "]",
            "",
            "theorem checked : rows.check = true := by",
            "  simp only [PowerTable.check, rows, List.toList_toArray, List.all_cons, List.all_nil,",
            f"    Bool.true_and, {simp_args}]",
            "",
            f"end {namespace}",
        ]
        (directory / f"{name}.lean").write_text("\n".join(lines) + "\n", encoding="utf-8")

    namespace = f"{output.namespace}.SharedPowers"
    appended = " ++ ".join(f"{name}.rows" for name in parts)
    part_checks = " && ".join(f"{name}.rows.check" for name in parts)
    check_lemmas = ", ".join(f"{name}.checked" for name in parts)
    lines = [
        "module",
        "",
        *(f"public import {output.module}.PowerTable.{name}" for name in parts),
        "",
        "/-! Generated shared power enclosures for all directly certified quadrants. -/",
        "",
        "@[expose] public section",
        "",
        f"namespace {namespace}",
        "",
        *output.checker_scope.splitlines(),
        f"def powers : PowerTable := {appended}",
        "",
        "theorem checked : powers.check = true := by",
        "  simp only [powers, PowerTable.check, Array.toList_append, List.all_append]",
        f"  change ({part_checks}) = true",
        f"  simp only [{check_lemmas}, Bool.true_and]",
        "",
        f"end {namespace}",
    ]
    (output.directory / "PowerTable.lean").write_text("\n".join(lines) + "\n", encoding="utf-8")
    print(f"{len(rows)} unique power enclosures in {len(chunks)} chunks")


def main():
    root = Box(Q(59, 4), Q(15), Q(43, 64), Q(43, 64), Q(21, 64))
    shared_powers = {}
    # UpperExponent.lean transports LowerRight across the diagonal to cover UpperLeft.
    quadrants = ((0, "LowerLeft"), (2, "LowerRight"), (3, "UpperRight"))
    bits_by_index = tuple(product(BITS, repeat=2))
    boxes = root.quarter()
    for idx, name in quadrants:
        quadrant = Quadrant(name, shared_powers)
        args = " ".join(str(bit).lower() for bit in bits_by_index[idx])
        quadrant.write(partition(boxes[idx]), f"root.quarter {args}")
    write_power_table(shared_powers)


if __name__ == "__main__":
    main()
