"""Compare closed-box and exponent-face reductions for Critical II, Schwartz v4 §7.2.

Run the central test alone before producing new G4-4 certificates. All bounds
use fractions. Timings describe this candidate search; the registered Lean
slice declarations remain the acceptance targets.
"""

import argparse
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from time import perf_counter

T_MIN = Q(13, 2)
T_MAX = Q(15, 2)
T_UNFINISHED = Q(59, 8)
X_MIN = Q(43, 64)
SIDE = 1 - X_MIN


@cache
def power_bounds(base, exponent):
    """Enclose a positive rational power on a grid with spacing 2^-32."""
    numerator, denominator = exponent.as_integer_ratio()
    scale = 1 << 32
    radicand = base**numerator * scale**denominator
    target = radicand.numerator // radicand.denominator
    if denominator == 1:
        low = target
    else:
        low, high = 0, 1 << ((target.bit_length() + denominator - 1) // denominator + 1)
        while high - low > 1:
            mid = (low + high) // 2
            if mid**denominator <= target:
                low = mid
            else:
                high = mid
    return Q(low, scale), Q(low + 1, scale)


@cache
def log_bounds(base):
    """Sixteen odd-power terms and the tail bound used by C-2 logRemainderBound."""
    z = (base - 1) / (base + 1)
    total, term = Q(0), z
    for k in range(16):
        total += 2 * term / (2 * k + 1)
        term *= z * z
    error = 2 * abs(term) / (1 - z*z)
    return total - error, total + error


def pole(x):
    return (1 + x*x) / 2


def opposite(x):
    return (1 + x*x)**2 / (8*x*x)


def cross(x, y):
    return (1 + x*x) * (1 + y*y) / (2*(x*x + y*y))


def terms(xlo, xhi, ylo, yhi):
    """Base extrema on [43/64,1]^2. Pole increases; opposite and cross decrease."""
    return ((4, cross(xhi, yhi), cross(xlo, ylo)), (2, pole(xlo), pole(xhi)),
            (2, pole(ylo), pole(yhi)), (1, opposite(xhi), opposite(xlo)),
            (1, opposite(yhi), opposite(ylo)), (-3, Q(2, 3), Q(2, 3)),
            (-1, Q(1, 2), Q(1, 2)))


def slope_bounds(tlo, thi, xlo, xhi, ylo, yhi):
    low = high = Q(0)
    for weight, a, b in terms(xlo, xhi, ylo, yhi):
        power_low = min(power_bounds(a, tlo)[0], power_bounds(a, thi)[0])
        power_high = max(power_bounds(b, tlo)[1], power_bounds(b, thi)[1])
        log_low, log_high = log_bounds(a)[0], log_bounds(b)[1]
        products = [weight * p * z for p in (power_low, power_high) for z in (log_low, log_high)]
        low += min(products)
        high += max(products)
    return low, high


@cache
def normalized_lower(t, x, y):
    total = Q(-6)
    for weight, q, _ in terms(x, x, y, y):
        lower, upper = power_bounds(q, t)
        total += weight * (lower if weight > 0 else upper)
    return total


def direct_count(boxes):
    """Count one representative of each mirror pair; inputs are symmetric or representatives."""
    def visit(tlo, thi, x, y, side):
        if x > y:
            return 0
        exponent_error = (thi - tlo)**2 / 128
        remainder = exponent_error + side*side
        # The remainder bounds theta; the vertex arithmetic bounds 2^t * theta.
        if all(normalized_lower(t, min(a, b), max(a, b)) > power_bounds(Q(2), t)[1] * remainder
               for t in {tlo, thi} for a in (x, x + side) for b in (y, y + side)):
            return 1
        if exponent_error >= side*side:
            mid = (tlo + thi) / 2
            return visit(tlo, mid, x, y, side) + visit(mid, thi, x, y, side)
        half = side / 2
        return sum(visit(tlo, thi, x + i*half, y + j*half, half) for i in (0, 1) for j in (0, 1))
    return sum(visit(*box) for box in boxes)


def central():
    square = (Q(55, 64), Q(56, 64)) * 2
    bounds = [slope_bounds(T_MIN + Q(i, 4), T_MIN + Q(i+1, 4), *square)[1] for i in range(4)]
    assert max(bounds) < -Q(1, 200)
    assert slope_bounds(Q(7), Q(7), Q(1), Q(1), Q(1), Q(1))[0] > 0
    assert slope_bounds(Q(7), Q(7), X_MIN, X_MIN, Q(1), Q(1))[1] < 0
    print("Central square, four strips: slope < -1/200")


def baseline():
    count = direct_count([(T_MIN, T_UNFINISHED, X_MIN, X_MIN, SIDE)])
    assert count == 2966
    print("3D leaves, before the face reduction:", count)


def hybrid():
    cells = 32
    side = SIDE / cells
    coords = [X_MIN + j*side for j in range(cells + 1)]
    counts = Counter()
    fallback = []
    for j in range(cells):
        for k in range(j, cells):
            bounds = [slope_bounds(T_MIN + Q(i, 8), T_MIN + Q(i+1, 8),
                                   coords[j], coords[j+1], coords[k], coords[k+1]) for i in range(8)]
            if all(upper < 0 for _, upper in bounds):
                label = "decreasing"
            elif all(lower > 0 for lower, _ in bounds):
                label = "increasing"
            else:
                label = "undecided"
                fallback.append((T_MIN, T_UNFINISHED, coords[j], coords[k], side))
            counts[label] += 1 if j == k else 2
    face_count = direct_count([(T_MIN, T_MIN, X_MIN, X_MIN, SIDE)])
    fallback_count = direct_count(fallback)
    assert counts == {"increasing": 408, "decreasing": 383, "undecided": 233}
    assert face_count == 109 and fallback_count == 1352
    print("Spatial cells including mirrors:", dict(counts))
    print("s=13 face leaves:", face_count, "residual 3D leaves:", fallback_count)


def regional():
    """Reproduce the regional comparison on the 2,376-leaf upper certificate."""
    from pathlib import Path
    import re
    import subprocess

    repo = Path(__file__).resolve().parents[2]
    source = Path("FivePointEnergy/Tasks/G4/Task_G4_4/UpperExponent")
    baseline = "7161c77f6ae378bcd45a1de6a940758c4505f920"
    cells = [(54, 56), (55, 56), (54, 57), (53, 57), (55, 55)]
    counts = Counter()
    simple_lower = 0
    total = 0
    for name in ("LowerLeft", "LowerRight", "UpperRight"):
        path = source / f"{name}.lean"
        if (repo / path).is_file():
            text = (repo / path).read_text(encoding="utf-8")
        else:
            # The secant covers replace these three historical direct trees.
            result = subprocess.run(["git", "-C", str(repo), "show", f"{baseline}:{path.as_posix()}"],
                                    capture_output=True, text=True, encoding="utf-8")
            if result.returncode:
                raise SystemExit(f"The regional comparison needs the G4 baseline. Run git fetch origin {baseline}.")
            text = result.stdout
        # Only the direct trees have a local vertex array. Symmetry transfers have no leaf rows.
        for batch in re.finditer(r"private def batch(\d+)Vertices : Array VertexRow := #\[(.*?)\n\]"
                                 r"(.*?)private theorem batch\1\b", text, re.S):
            vertices = []
            for row in re.findall(r"⟨([^⟩]+)⟩", batch[2]):
                vertex = tuple(Q(q.strip().replace(" ", "")) for q in row.split(",")[1:3])
                vertices.append(sorted(vertex))
            for leaf in re.findall(r"\.leaf #\[([^\]]+)\]", batch[3]):
                points = [vertices[i] for i in map(int, leaf.split(","))]
                total += 1
                xlo, ylo = map(min, zip(*points))
                xhi, yhi = map(max, zip(*points))
                for i, j in cells:
                    if i <= 64*xlo and 64*xhi <= i+1 and j <= 64*ylo and 64*yhi <= j+1:
                        counts[i, j] += 1
                crude = (4*cross(xhi, yhi)**6 + 2*pole(xlo)**8 + 2*pole(ylo)**8
                         + opposite(xhi)**8 + opposite(yhi)**8 - 6 - 3*Q(2, 3)**6 - Q(1, 2)**6)
                simple_lower += crude > 0

    assert total == 2376 and [counts[c] for c in cells] == [214, 134, 72, 112, 159]
    assert simple_lower == 21
    print("Upper certificate leaves:", total, "closed cell counts:", [counts[c] for c in cells])
    print("New off-diagonal cells:", sum(counts[c] for c in cells[:4]))
    print("Leaves with positive integer-power lower bound:", simple_lower)
    # Seed the same four physical rectangles in each pending exponent slice.
    # This measures the direct alternative only on the regions the theorem closes.
    spatial = [(Q(i, 64), Q(j, 64), Q(1, 64)) for i, j in cells[:4]]
    for lo, hi, expected in [(T_MIN, Q(57, 8), [24, 18, 18, 24]),
                             (Q(57, 8), T_UNFINISHED, [40, 37, 31, 40])]:
        direct = [direct_count([(lo, hi, *cell)]) for cell in spatial]
        assert direct == expected
        print(f"s in [{2*lo}, {2*hi}]: direct 3D leaves {direct}, total {sum(direct)}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    modes = {"central": central, "baseline": baseline, "hybrid": hybrid, "regional": regional}
    parser.add_argument("mode", choices=modes)
    mode = parser.parse_args().mode
    start = perf_counter()
    modes[mode]()
    print(f"Python wall time: {perf_counter() - start:.3f} s")
