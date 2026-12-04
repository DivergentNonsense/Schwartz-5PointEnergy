#!/usr/bin/env python3
"""Generate bounded benchmark candidates from the two original sample paths."""

import argparse
from collections import Counter
import json
import sys

from exact_subtrees import BASIS, bisect, decision, encode, sample_records


class NodeLimit(Exception):
    pass


def build(box, potential, limit):
    counts = Counter()
    deepest = 0

    def visit(current, depth):
        nonlocal deepest
        counts["nodes"] += 1
        if counts["nodes"] > limit:
            raise NodeLimit
        deepest = max(deepest, depth)
        action = decision(current, potential)
        if isinstance(action, str):
            counts[action] += 1
            return action
        counts[f"split{action}"] += 1
        return [action, *(
            visit(child, depth + 1) for child in bisect(current, action)
        )]

    tree = visit(box, 0)
    return tree, counts, deepest


def candidate(potential, path, target, include_tree):
    roots = [BASIS]
    for component, child in path:
        roots.append(bisect(roots[-1], component)[child])
    for count in reversed(range(len(roots))):
        try:
            tree, counts, depth = build(roots[count], potential, 8 * target)
        except NodeLimit:
            break
        if counts["nodes"] >= target:
            selected = dict(potential=potential, path=path[:count],
                            root=encode(roots[count]), depth=depth, counts=counts)
            if include_tree:
                selected["tree"] = tree
            return selected
    return None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", type=int, nargs="?", choices=(100, 1000, 10000), default=100)
    parser.add_argument("--tree", action="store_true", help="also emit the full candidate tree")
    args = parser.parse_args()
    missing = False
    for potential, path, _, _ in sample_records():
        result = candidate(potential, path, args.target, args.tree)
        if result is None:
            print(f"{potential}: no complete candidate within the node budget", file=sys.stderr)
            missing = True
        else:
            print(json.dumps(result, sort_keys=True))
    return 1 if missing else 0


if __name__ == "__main__":
    sys.exit(main())
