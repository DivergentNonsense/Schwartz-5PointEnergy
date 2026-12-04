"""Exact rational enclosure of Schwartz v4 HTML (105) at its stated point."""

from fractions import Fraction as Q
from math import isqrt


def log_bounds(base):
    # log(base) = 2 atanh((base-1)/(base+1)); bound the remaining odd series.
    z = (base - 1) / (base + 1)
    terms = 80
    center = 2 * sum(z ** (2*k + 1) / (2*k + 1) for k in range(terms))
    radius = 2 * abs(z) ** (2*terms + 1) / ((2*terms + 1) * (1 - z*z))
    return center - radius, center + radius


def sqrt_bounds(base):
    scale = 2**80
    lower = isqrt((base.numerator * scale**2) // base.denominator)
    return Q(lower, scale), Q(lower + 1, scale)


def derivative_bounds():
    t = Q(55, 64)
    opposite = (1 + t*t)**2 / (16*t*t)
    pole = (1 + t*t) / 4
    terms = ((2, opposite), (4, pole), (4, 2*opposite),
             (-6, Q(1, 2)), (-3, Q(1, 3)), (-1, Q(1, 4)))
    lower = upper = Q(0)
    for multiplicity, base in terms:
        products = [
            Q(multiplicity, 2) * base**7 * s * log
            for s in sqrt_bounds(base) for log in log_bounds(base)
        ]
        lower += min(products)
        upper += max(products)
    return lower, upper


if __name__ == "__main__":
    lower, upper = derivative_bounds()
    assert -Q(1, 128) < -Q(117, 10**6) < lower <= upper < -Q(116, 10**6)
    print("PASS: -1/128 < -117/1000000 < derivative < -116/1000000")
