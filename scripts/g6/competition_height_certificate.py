#!/usr/bin/env python3
"""Print the exact-rational quadtree for the G6-10 opposite-pair height bound."""

from fractions import Fraction
from itertools import product


def potential(u):
    return u**10 + 28 * u**5 + 102 * u**2


def slope(u):
    return 10 * u**9 + 140 * u**4 + 204 * u


def certificate(p_min, p_max, q_min, q_max):
    p_mid = (p_min + p_max) / 2
    q_mid = (q_min + q_max) / 2
    adjacent = 2 + p_mid * q_mid / 2
    pole_p = 2 - p_mid
    pole_q = 2 - q_mid
    center = 4 * potential(adjacent) + 2 * potential(pole_p) + 2 * potential(pole_q)
    adjacent_slope = 2 * slope(adjacent)
    pole_p_slope = 2 * slope(pole_p)
    pole_q_slope = 2 * slope(pole_q)

    def lower(p, q):
        return (center + adjacent_slope * (p * q - p_mid * q_mid)
                - pole_p_slope * (p - p_mid) - pole_q_slope * (q - q_mid))

    if all(lower(p, q) > 14361 for p, q in product((p_min, p_max), (q_min, q_max))):
        return None
    return (
        certificate(p_min, p_mid, q_min, q_mid),
        certificate(p_mid, p_max, q_min, q_mid),
        certificate(p_min, p_mid, q_mid, q_max),
        certificate(p_mid, p_max, q_mid, q_max),
    )


def format_tree(tree, indent):
    if tree is None:
        return ".leaf"
    if all(child is None for child in tree):
        return "(.split .leaf .leaf .leaf .leaf)"
    padding = " " * indent
    children = "\n".join(padding + "  " + format_tree(child, indent + 2) for child in tree)
    return "(.split\n" + children + ")"


def main():
    root = certificate(Fraction(0), Fraction(5, 12), Fraction(0), Fraction(3, 4))
    print("private def certificate : Tree :=\n  " + format_tree(root, 2))


if __name__ == "__main__":
    main()
