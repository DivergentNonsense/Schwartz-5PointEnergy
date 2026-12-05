"""Recompute the four exact G2-2 Hessian margin certificates.

Run with Python and SymPy. The variables are the scaled coordinates eta of G2-2:
xi = S eta, S = diag(1, 1, sqrt(3), 1, sqrt(3), 1, sqrt(3)).
The point-pair formula comes from FivePointEnergy/TaskStatements/G2.lean.
SymPy performs all differentiations and matrix computations over the rationals.
"""

from collections import Counter
from itertools import combinations

from sympy import Matrix, Rational, diag, diff, symbols, zeros


def main():
    coordinates = symbols("x0:7", real=True)
    x0, x1, y1, x2, y2, x3, y3 = coordinates
    points = [(x0, 0), (x1, y1), (x2, y2), (x3, y3)]
    center = dict(zip(coordinates, (1, 0, Rational(-1, 3), -1, 0, 0, Rational(1, 3))))

    def norm_sq(point):
        x, y = point
        return x**2 + 3 * y**2

    def north_base(point):
        norm = norm_sq(point)
        return 4 * norm / (1 + norm)

    def pair_base(left, right):
        a, b = left
        c, d = right
        norm_left = norm_sq(left)
        norm_right = norm_sq(right)
        return 4 * (1 + 2 * a * c + 6 * b * d + norm_left * norm_right) / (
            (1 + norm_left) * (1 + norm_right)
        )

    def value_at_center(expr):
        return expr.subs(center)

    # Each row gives the value, gradient and Hessian of 4 minus the squared chord length.
    bases = [north_base(point) for point in points]
    bases.extend(pair_base(a, b) for a, b in combinations(points, 2))
    jets = []
    for base in bases:
        derivative = [diff(base, coordinate) for coordinate in coordinates]
        gradient = Matrix(list(map(value_at_center, derivative)))
        hessian = Matrix(
            7, 7, lambda i, j: value_at_center(diff(derivative[i], coordinates[j]))
        )
        jets.append((value_at_center(base), gradient, hessian))

    assert Counter(value for value, _, _ in jets) == Counter({0: 1, 1: 3, 2: 6})

    t = symbols("t")
    potentials = {
        "G4": t**4,
        "G5flat": t**5 - 25 * t,
        "G6": t**6,
        "G10sharp/32": (t**10 + 13 * t**5 + 68 * t**2) / 32,
    }

    # In scaled coordinates the margin matrix is S^T H S - 39 S^T S.
    scale_gram = diag(1, 1, 3, 1, 3, 1, 3)
    for name, potential in potentials.items():
        first = diff(potential, t)
        second = diff(first, t)
        scaled_hessian = zeros(7)
        for value, gradient, hessian in jets:
            scaled_hessian += first.subs(t, value) * hessian
            scaled_hessian += second.subs(t, value) * gradient * gradient.T

        margin = scaled_hessian - 39 * scale_gram
        assert margin == margin.T
        assert all(entry.is_Rational for entry in margin)
        lower, diagonal = margin.LDLdecomposition()
        assert lower.is_lower and list(lower.diagonal()) == [1] * 7
        assert lower * diagonal * lower.T == margin
        pivots = list(diagonal.diagonal())
        assert all(pivot > 0 for pivot in pivots)
        print(f"{name}: smallest exact pivot {min(pivots)} ({float(min(pivots)):.6g})")
        print(f"  All seven positive pivots: {pivots}")


if __name__ == "__main__":
    main()
