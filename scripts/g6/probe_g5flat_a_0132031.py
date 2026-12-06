"""Bounded signed-quintic audit of the accepted sextic A partition (no search by default)."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as Q
from functools import cache
import json
from pathlib import Path
from time import perf_counter

from certificate_batch import regional
from certificate_g4_a_pair import norm_bounds, pair_bases, region
from certificate_g5flat_frame_below import TERMS, TARGET, frame_lower, square_margins
from certificate_g5flat_omega_below import clip_box
from certificate_g5flat_a_0132031 import first_margins
from certificate_g6_a_moments import D, ROOT, scaled_box
from exact_subtrees import bisect
from shard_manifest import PROJECT, shard_details
from shared_pair_tree import pair_margin
from source_tree import load_source_text


def tight_first(box):
    margins = first_margins(scaled_box(box), (3*D//2,))
    return Q(max(margin for _, margin in margins), D**5)


@cache
def inspect(box):
    b = clip_box(box)
    if any(a > z or c > w for a,z,c,w in b):
        return 'emptyClip', Q(0)
    for a in (box, b):
        if reason := region(a, tuple(map(norm_bounds, a))):
            return reason, Q(0)
        if regional(a):
            return 'regional', Q(0)
    norms = tuple(map(norm_bounds, b))
    intervals = tuple(pair_bases(b, norms))
    pair = abs(TARGET)*pair_margin(intervals, TARGET, TERMS)
    if pair > 0:
        return 'pair', pair
    first = tight_first(b)
    if first > 0:
        return 'tightFirst', first
    glob, frame = (abs(TARGET)*x for x in square_margins(intervals, frame_lower(b, norms)))
    margin = max(first, pair, glob, frame)
    return ('globalSquare' if glob > 0 else 'frameSquare' if frame > 0 else 'open'), margin


def main():
    parser = ArgumentParser(__doc__)
    parser.add_argument('--remaining', type=Path, help='write all remaining source leaves as exact JSON')
    args = parser.parse_args()
    start = perf_counter()
    base = PROJECT / 'FivePointEnergy/Tasks/G6/Batches/g6_root0_0132031'
    src = load_source_text('\n'.join(p.read_text(encoding='utf-8') for p in sorted(base.glob('Replay*.lean'))))
    assert src.leaves == 1832
    box = tuple(tuple(map(Q, r)) for r in shard_details('g5Flat', 'root0', ROOT)['bounds'])
    counts = Counter()
    remaining = []

    def walk(node, b, path):
        if node.children:
            for side, (kid, child) in enumerate(zip(node.children, bisect(b, node.opcode), strict=True)):
                walk(kid, child, (*path, (node.opcode, side)))
        else:
            kind = 'energy' if node.opcode in (9, 11) else 'region'
            reason, margin = inspect(b)
            counts[kind, reason] += 1
            if reason == 'open':
                remaining.append((margin, path, b))

    walk(src, box, ())
    remaining.sort()
    print(sorted(counts.items()), f'open={len(remaining)} elapsed={perf_counter()-start:.3f}s')
    rows = [dict(path=p, box=[[str(v) for v in r] for r in b], margin=str(m)) for m,p,b in remaining]
    if args.remaining:
        args.remaining.write_text(json.dumps(rows, indent=2)+'\n', encoding='utf-8')
    for row in rows[:3]:
        print(row)


if __name__ == '__main__':
    main()
