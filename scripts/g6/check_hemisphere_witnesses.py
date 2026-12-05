#!/usr/bin/env python3
"""Check exact counterexamples to hemisphere containment on the remaining G6 roots.

CSV entries are the numerators of q1, q2, q3 with denominator 16.
A positive integer multiple of the inverse stereographic image of (a/D,b/D)
is (2Da,2Db,a²+b²−D²). Four rays span R³ and positively surround zero
when the four alternating 3 by 3 determinants are all strictly of one sign.
The witnesses concern geometry only; energy is not evaluated.
"""

import csv
from fractions import Fraction
from itertools import combinations
from pathlib import Path

from shard_manifest import numerical_paths, read_manifest, retained_paths


def require(condition, message):
    if not condition:
        raise ValueError(message)


def det(u, v, w):
    return (u[0] * (v[1] * w[2] - v[2] * w[1])
            - u[1] * (v[0] * w[2] - v[2] * w[0])
            + u[2] * (v[0] * w[1] - v[1] * w[0]))


def surrounds_zero(rays):
    for four in combinations(rays, 4):
        cofactors = [(-1)**i * det(*(four[:i] + four[i+1:])) for i in range(4)]
        if min(cofactors) > 0 or max(cofactors) < 0:
            return True
    return False


def check_points(path, box, q, d, competition):
    real_box = [tuple(map(Fraction, rect)) for rect in box]
    for (a, b), (xl, xh, yl, yh) in zip(q, real_box, strict=True):
        require(d*xl <= a <= d*xh and d*yl <= b <= d*yh, f"{path}: box membership")
    r = [a*a + b*b for a, b in q]
    x0 = q[0][0]
    y1, y2, y3 = (b for _, b in q[1:])
    require(q[0][1] == 0 and 0 < x0 < 2*d and max(r[1:]) < r[0], f"{path}: normalisation")
    require(len(set(q)) == 4, f"{path}: distinct points")
    require(4*max(r[1:]) < 9*d*d and y1 < y2 < y3 and 0 < y2, f"{path}: radius/order")
    require(sum(4*t <= d*d for t in r) % 2 == 0, f"{path}: parity")
    if competition:
        coords = (x0, *q[1], *q[2], *q[3])
        limits = [(433,498), (-16,16), (-464,-349), (-498,-400), (0,24), (-16,16), (349,464)]
        require(all(lo*d <= 512*t <= hi*d for t, (lo, hi) in zip(coords, limits)),
                f"{path}: competition domain")
    else:
        require(abs(x0 - d) * 2**17 > d, f"{path}: outside the local TBP cube")
        require(512*x0 < 433*d or 512*x0 > 498*d, f"{path}: outside the competition domain")
        require(4*x0 < 5*d, f"{path}: below the earliest of the five analytic tail cutoffs")
    rays = [(2*d*a, 2*d*b, t-d*d) for (a, b), t in zip(q, r)] + [(0, 0, 1)]
    require(surrounds_zero(rays), f"{path}: no strictly surrounding tetrahedron")


def main():
    manifest = read_manifest()
    with Path(__file__).with_name("hemisphere_witnesses.csv").open(encoding="ascii", newline="") as stream:
        rows = list(csv.DictReader(stream))
    paths = {row["path"] for row in rows}
    require(len(paths) == len(rows) == 63, "Expected 63 distinct ordinary witnesses")
    for potential in ("g3", "g4", "g5Flat", "g6", "g10Sharp"):
        require(set(numerical_paths(manifest, potential, "root0")) <= paths, f"{potential}: witness roster")
    for row in rows:
        path = row["path"]
        q0 = (13 if path[0] == "0" else 19, 0)
        q = [q0] + [(int(row[f"x{i}"]), int(row[f"y{i}"])) for i in (1, 2, 3)]
        check_points(path, manifest["roots"]["root0"]["leaves"][path], q, 16, False)

    boxes = manifest["competition_boxes"]
    require(len(boxes) == 4 and set(retained_paths(manifest, "g10SharpSharp", "root0")) == set(boxes),
            "Competition witness roster")
    for path, box in boxes.items():
        x1, x3 = (8 if Fraction(box[j][0]) == 0 else -8 for j in (1, 3))
        q = [(460, 0), (x1, -400), (-432, 12), (x3, 400)]
        check_points(path, box, q, 512, True)
    print("Strictly surrounding tetrahedra verified for 63 ordinary roots and 4 competition boxes.")


if __name__ == "__main__":
    main()
