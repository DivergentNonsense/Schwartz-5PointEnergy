"""Adapt the stored quartic 0133131 coordinate tree to the signed quintic."""

from argparse import ArgumentParser
from ast import literal_eval
from collections import Counter
import json
from pathlib import Path
import re

from certificate_g5flat_grouped_below import core, leaf_rules, tree_for, write_delivery
from shard_manifest import PROJECT, require_numerical_paths

ROOT = '0133131'
BATCHES = PROJECT / 'FivePointEnergy/Tasks/G6/Batches'
SOURCE = BATCHES / f'g4_root0_{ROOT}'
# Unlisted modules follow their parity predecessor. The fourth pair works through
# the tails of all three ranges, balancing the remaining work on a warm build.
REPLAY_PARENTS = {
    1216: None, 1217: None, 1224: None, 1225: None, 1380: None, 1381: None,
    1340: 1222, 1341: 1223, 1496: 1378, 1497: 1379,
}


def quartic_partition():
    """Recover split axes only. Every leaf bound is recomputed for g5Flat."""
    splits, chunks = {}, {}
    pattern = r'\(boxAt (\[[^\]]*\])\) :=\s*sound _ (.*?)\s*\(by decide \+kernel\)'
    for path in sorted(SOURCE.glob('Replay*.lean')):
        for prefix, term in re.findall(pattern, path.read_text(encoding='utf-8'), re.S):
            addr = tuple(literal_eval(prefix.replace('true', 'True').replace('false', 'False')))
            for i, (axis, _) in enumerate(addr):
                if splits.setdefault(addr[:i], axis) != axis:
                    raise ValueError(f'Inconsistent split at {addr[:i]}')
            tokens = iter(re.findall(r'\.(\w+)(?:\s+(\d+))?', term))

            def decode():
                tag, arg = next(tokens)
                if tag == 'split':
                    low, high = decode(), decode()
                    return core.Node(axis=int(arg), lower=low, upper=high, size=1+low.size+high.size)
                if tag not in {'exclude', 'secondMoment', 'squarePyramid', 'shape'}:
                    raise ValueError(f'Unknown quartic leaf {tag}')
                return core.Node()

            if addr in chunks:
                raise ValueError(f'Duplicate source chunk at {addr}')
            chunks[addr] = decode()
            if next(tokens, None) is not None:
                raise ValueError(f'Extra instructions at {addr}')

    def join(addr):
        if addr in chunks:
            return chunks.pop(addr)
        axis = splits.pop(addr)
        low, high = (join(addr + ((axis, side),)) for side in (False, True))
        return core.Node(axis=axis, lower=low, upper=high, size=1+low.size+high.size)

    result = join(())
    roster = json.loads(SOURCE.with_suffix('.json').read_text(encoding='utf-8'))
    if chunks or splits or roster['paths'] != [ROOT] or roster['leaf_counts'] != [(result.size+1)//2]:
        raise ValueError('Source partition disagrees with the quartic roster')
    return result


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, default=BATCHES)
    args = parser.parse_args()
    require_numerical_paths('g5Flat', 'root0', [ROOT])
    stats = Counter()
    tree = tree_for(ROOT, quartic_partition(), stats)
    counts = Counter(leaf_rules(tree))
    chunks, modules = write_delivery(ROOT, tree, args.output, Path(__file__).name,
                                    combine_limit=32, replay_parents=REPLAY_PARENTS)
    print(dict(stats), dict(counts), f'{sum(counts.values())} leaves, {chunks} chunks, {modules} replay modules')


if __name__ == '__main__':
    main()
