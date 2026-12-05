#!/usr/bin/env python3
"""Find a five-weight Gram certificate for a G6 box or prune an existing split tree.

Only the optional candidate search uses NumPy and SciPy. The acceptance comparison
uses fractions and mirrors WeightedGram.check. Search never subdivides a box.
"""

import argparse
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path

from certificate_g4_a_pair import norm_bounds, pair_bases
from exact_subtrees import POTENTIALS, bisect, target
from source_tree import load_source_tree
from shard_manifest import shard_details

PAIRS = tuple(combinations(range(5), 2))


def slope(terms, t):
    return sum(k * c * t ** (k - 1) for k, c in terms)


def margin(potential, intervals, weights):
    """Exact replay of five rational weights against ten closed pair intervals."""
    terms = POTENTIALS[potential.lower()]
    result = -sum(w * w for w in weights) - target(terms)
    for (i, j), (lower, upper) in zip(PAIRS, intervals, strict=True):
        weight = weights[i] * weights[j]
        lo, hi = 0, 256
        for _ in range(8):
            mid = (lo + hi) // 2
            if slope(terms, Q(mid, 64)) < weight:
                lo = mid + 1
            else:
                hi = mid
        t = max(0, lower, min(upper, Q(lo, 64)))
        s = slope(terms, t)
        result += (sum(c * t ** k for k, c in terms) - s * t
                   + min((s - weight) * lower, (s - weight) * upper) + 2 * weight)
    return result


def find_weights(potential, box):
    """Optimise a rank-one dual bound for a pure power, then check the dyadic witness."""
    import numpy as np
    from scipy.optimize import minimize

    k = {"g3": 3, "g4": 4, "g6": 6}[potential]
    intervals = tuple(pair_bases(box, tuple(map(norm_bounds, box))))
    lower, upper = np.array(intervals, dtype=float).T
    left, right = np.triu_indices(5, 1)

    def objective(w):
        products = w[left] * w[right]
        t = np.clip((np.maximum(products, 0) / k) ** (1 / (k - 1)), lower, upper)
        gram = np.eye(5)
        gram[left, right] = gram[right, left] = t / 2 - 1
        value = (t**k - products*t).sum() + 2 * products.sum() - w @ w
        return -value, 2 * gram @ w

    start = np.full(5, (k * 1.5**(k - 1)) ** 0.5)
    result = minimize(objective, start, jac=True, method="L-BFGS-B",
                      options={"maxiter": 12, "ftol": 1e-7})
    if -result.fun <= float(target(POTENTIALS[potential.lower()])):
        return None
    weights = tuple(Q(round(float(v) * 16), 16) for v in result.x)
    return weights if margin(potential, intervals, weights) > 0 else None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("potential", choices=("g3", "g4", "g6"))
    parser.add_argument("root", help="registered seven-digit root path")
    parser.add_argument("--axis-cap", required=True, type=Q,
                        help="certified axis cap used by the source (e.g. 13/8)")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--tree", type=Path, help="measure cuts by following only this existing Root*.lean")
    mode.add_argument("--child", nargs="*", metavar="AXIS:SIDE", help="select a single descendant")
    args = parser.parse_args()
    rows = shard_details(args.potential, "root0", args.root)["replay_bounds"]
    axis, *rest = (tuple(map(Q, row)) for row in rows)
    box = ((axis[0], min(axis[1], args.axis_cap), axis[2], axis[3]), *rest)
    if args.tree:
        tree = load_source_tree(args.tree)
        cuts = 0

        def count(node, box):
            nonlocal cuts
            if not node.children:
                return 1
            if find_weights(args.potential, box) is not None:
                cuts += 1
                return 1
            return sum(count(child, subbox) for child, subbox in
                       zip(node.children, bisect(box, node.opcode), strict=True))

        remaining = count(tree, box)
        print(f"Original leaves: {tree.leaves}. After {cuts} Gram cuts: {remaining}.")
    else:
        for step in args.child or ():
            axis, side = map(int, step.split(":"))
            if axis not in range(4) or side not in range(2 if axis == 0 else 4):
                parser.error(f"Invalid child step {step}")
            box = bisect(box, axis)[side]
        weights = find_weights(args.potential, box)
        if weights is None:
            print("No positive certificate found with this search.")
            return
        print("WeightedGram.sound ." + args.potential + " (w := ![" +
              ", ".join(map(str, weights)) + "]) (by decide +kernel)")


if __name__ == "__main__":
    main()
