"""Compare the registered competition squares with an experimental 64-tile cover.

Follow only boxes intersecting four identical small closed scopes. No full-root
certificate is generated. The seven free coordinates are in units of 1/512.
"""

from collections import Counter
from fractions import Fraction
from itertools import product

from certificate_batch import ROUNDING_GUARD
from exact_subtrees import bisect, decision

SEEDS = [(470, 8, -408, -458, 12, 8, 408), (455, -12, -365, -430, 18, -12, 367),
         (479, 13, -446, -474, 9, -13, 447), (442, -4, -355, -409, 20, 15, 370)]


def scaled(rows):
    return tuple(tuple(Fraction(v, 512) for v in row) for row in rows)


def intersects(first, second):
    return all(max(a, e) <= min(b, f) and max(c, g) <= min(d, h)
               for (a, b, c, d), (e, f, g, h) in zip(first, second, strict=True))


def trace(box, scope, counts):
    if not intersects(box, scope):
        return
    action = decision(box, "g10sharpsharp", rounding_guard=ROUNDING_GUARD)
    if isinstance(action, str):
        counts[action] += 1
        return
    counts["splits"] += 1
    for child in bisect(box, action):
        trace(child, scope, counts)


def compare(seed):
    x, x1, y1, x2, y2, x3, y3 = seed
    scope = scaled([(x-1, x+1, 0, 0), (x1-1, x1+1, y1-1, y1+1),
                    (x2-1, x2+1, y2-1, y2+1), (x3-1, x3+1, y3-1, y3+1)])
    s1, s3 = (0 if t > 0 else -115 for t in (x1, x3))
    registered = scaled([(433,498,0,0), (s1,s1+115,-464,-349),
                         (-498,-400,0,98), (s3,s3+115,349,464)])
    old, new = Counter(), Counter()
    trace(registered, scope, old)
    for a, b, c in product((0,32,64,83), (0,25,50,73), (0,32,64,83)):
        tile = scaled([(433,498,0,0), (-16,16,-464+a,-432+a),
                       (-498+b,-473+b,0,25), (-16,16,349+c,381+c)])
        trace(tile, scope, new)
    return old, new


if __name__ == "__main__":
    for seed in SEEDS:
        before, after = compare(seed)
        print(seed, dict(before), dict(after))
