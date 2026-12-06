#!/usr/bin/env python3
"""Replay a stored coordinate tree for a new potential and extend its remaining open leaves."""

from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path
import json
import re

from certificate_binary_moment_below import (
    AXES, OUTPUT, SETTINGS, Tree, batch_source, bisect, make_inspector, make_tree, root_source,
)
from shard_manifest import require_numerical_paths, shard_details
from source_tree import load_source_text


def adapt_tree(box, source, potential, width_weight):
    """Keep the source splits that remain useful and recheck every target leaf."""
    inspect = make_inspector(potential, clip_omega=True)
    reasons = Counter()

    def classify(box):
        result, _ = inspect(box)
        if result is not None:
            opcode, label = result
            return Tree(opcode + 3, 1), label
        return None

    def visit(node, box):
        if result := classify(box):
            leaf, label = result
            reasons[label] += 1
            return leaf
        if node.children:
            branches = tuple(visit(child, subbox) for child, subbox in
                             zip(node.children, bisect(box, node.opcode), strict=True))
            return Tree(node.opcode, sum(child.leaves for child in branches), branches)

        # Prefer a single split whenever both children pass the exact checks.
        for axis in range(len(AXES)):
            lower_box, upper_box = bisect(box, axis)
            lower, upper = classify(lower_box), classify(upper_box)
            if lower is not None and upper is not None:
                lower_leaf, lower_reason = lower
                upper_leaf, upper_reason = upper
                reasons.update((lower_reason, upper_reason))
                return Tree(axis, 2, (lower_leaf, upper_leaf))

        extended, counts = make_tree(box, potential, width_weight)
        reasons.update(counts)
        return extended

    return visit(source, box), reasons


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, default=OUTPUT)
    parser.add_argument('--width-weight', type=Q, required=True,
                        help='width weight for recursively extending a surviving source leaf')
    parser.add_argument('--source-tree', action='append', type=Path, required=True,
                        help='one checked coordinate-bisection root file per target path')
    parser.add_argument('--scout', action='store_true')
    parser.add_argument('potential', choices=SETTINGS)
    parser.add_argument('paths', nargs='+')
    args = parser.parse_args()
    if sorted(set(args.paths)) != args.paths or len(args.source_tree) != len(args.paths):
        parser.error('provide one source tree per distinct path, in ascending path order')
    require_numerical_paths(args.potential, 'root0', args.paths)
    module = f'{args.potential}_root0_{args.paths[0]}'
    namespace = f'FivePointEnergy.Tasks.G6.Batches.{module}'
    cutoff, _ = SETTINGS[args.potential]
    trees = {}
    for path, source_file in zip(args.paths, args.source_tree, strict=True):
        text = source_file.read_text(encoding='utf-8-sig')
        root = re.search(r'\bdef rootPath : List \(Fin 4\) := \[([0-3, ]+)\]', text)
        binary = any(f'PairBatches.{replay}' in text for replay in
                     ('BinaryMomentReplay', 'FlatBinaryReplay'))
        if not binary or root is None or root[1].replace(',', '').replace(' ', '') != path:
            parser.error(f'{source_file} must be a coordinate-bisection certificate for {path}')
        source = load_source_text(text, coordinate_splits=True)
        bounds = shard_details(args.potential, 'root0', path)['replay_bounds']
        first, *other = [tuple(map(Q, rect)) for rect in bounds]
        box = ((first[0], min(first[1], cutoff), *first[2:]), *other)
        tree, counts = adapt_tree(box, source, args.potential, args.width_weight)
        trees[path] = tree
        print(f'{path}: {source.leaves} source leaves, {tree.leaves} target leaves, '
              f'{dict(sorted(counts.items()))}', flush=True)
    if args.scout:
        return
    folder = args.output / module
    folder.mkdir(parents=True, exist_ok=True)
    for path, tree in trees.items():
        root = root_source(namespace, path, args.potential, tree)
        root = root.replace('certificate_binary_moment_below.py', 'certificate_binary_source_extension.py')
        (folder / f'Root{path}.lean').write_text(root, encoding='utf-8')
    batch = batch_source(namespace, args.paths, args.potential)
    (args.output / f'{module}.lean').write_text(batch, encoding='utf-8')
    roster = {
        'kind': 'energy',
        'paths': args.paths,
        'leaf_counts': [tree.leaves for tree in trees.values()],
    }
    (args.output / f'{module}.json').write_text(json.dumps(roster, indent=2) + '\n', encoding='utf-8')


if __name__ == '__main__':
    main()
