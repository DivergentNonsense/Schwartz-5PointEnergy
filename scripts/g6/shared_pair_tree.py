"""Choose a common exact-rational split tree for several G6 potentials."""

from collections import Counter
from fractions import Fraction

from certificate_batch import MAX_DEPTH
from certificate_g4_a_pair import OPCODES, TANGENTS, Tree, norm_bounds, pair_bases, region
from exact_subtrees import POTENTIALS, bisect, target


def pair_margin(intervals, threshold, terms):
    """Return the best certified relative margin among Lean's six tangent points."""
    margins = []
    for t in TANGENTS:
        slope = sum(exponent * coefficient * t**(exponent - 1)
                    for exponent, coefficient in terms)
        if slope < 0:
            continue
        contacts = (max(lo, min(hi, t)) for lo, hi in intervals)
        residual = sum(
            sum(coefficient * u**exponent for exponent, coefficient in terms) - slope * u
            for u in contacts
        )
        margins.append((15 * slope + residual - threshold) / abs(threshold))
    return max(margins)


def make_tree(bounds, potentials, width_weight):
    term_lists = [POTENTIALS[name.lower()] for name in potentials]
    polynomials = [(target(terms), terms) for terms in term_lists]
    counts = Counter()

    def analyze(box):
        norms = tuple(map(norm_bounds, box))
        action = region(box, norms)
        if action is not None:
            return action, Fraction(0)
        intervals = tuple(pair_bases(box, norms))
        margin = min(pair_margin(intervals, threshold, terms) for threshold, terms in polynomials)
        return ("pairInterval" if margin > 0 else None), margin

    def visit(box, result, depth):
        if depth >= MAX_DEPTH:
            raise ValueError(f"Exceeded the packed replay depth at {box}")
        action, _ = result
        if action is not None:
            counts[action] += 1
            return Tree(OPCODES[action], 1)
        widths = [right - left for left, right, _, _ in box]
        widest = max(widths)
        options = []
        for axis, width in enumerate(widths):
            if 8 * width < widest:
                continue
            branches = [(child, analyze(child)) for child in bisect(box, axis)]
            margins = [lower for _, (_, lower) in branches]
            # Favor the weakest child and prevent excluded children from dominating the score.
            score = min(margins) + sum(margins) / (4 * len(margins)) + width_weight * width
            options.append((score, -axis, branches))
        _, neg_axis, branches = max(options)
        children = tuple(visit(child, checked, depth + 1) for child, checked in branches)
        return Tree(-neg_axis, sum(child.leaves for child in children), children)

    box = tuple(tuple(map(Fraction, row)) for row in bounds)
    return visit(box, analyze(box), 0), counts
