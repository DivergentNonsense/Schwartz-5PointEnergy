"""Adaptive Taylor certificate sizing for the two G1-N slices.

Each claim is a sum of terms f_j(u) = (alpha_j + beta_j * u) * c_j ** u with
integer bases c_j in {2, 3, 4}.  On [p, q] with expansion point m in {p, q} or
the midpoint of an interior interval, Taylor's theorem gives the concave
quadratic lower bound

    Q(u) = f(m) + f'(m) * (u - m) - K * (u - m) ** 2 / 2,   K >= sup |f''|,

whose minimum on [p, q] is at an endpoint.  The claim functions vanish at u = 0
and u = 1, so the two endpoint intervals are expanded at the vanishing endpoint
and only need Q > 0 at the inner endpoint.  Intervals are bisected until the
certificate succeeds; endpoints stay dyadic.
"""

from fractions import Fraction as Fr
import mpmath as mp

mp.mp.dps = 60


def claim_terms():
    """(sign, [(base, alpha, beta)]) with sign +1 for f > 0 and -1 for f < 0."""
    def q(a, b):
        return (Fr(a), Fr(b))
    delta = [(4, *q(0, 2)), (2, *q(Fr(312, 18), Fr(48, 18))),
             (3, *q(Fr(96, 18), Fr(160, 18))), (4, *q(Fr(-408, 18), 0))]
    rows = [[(-312, -48), (-96, -160), (408, 0)],
            [(684, 108), (-288, 288), (-396, 0)],
            [(-402, -66), (264, -136), (138, 0)],
            [(30, 6), (-24, 8), (-6, 0)]]
    coeffs = []
    for row in rows:
        coeffs.append([(base, Fr(a, 144), Fr(b, 144))
                       for base, (a, b) in zip((2, 3, 4), row)])
    origin = [(4, Fr(-1), Fr(0))]
    for weight, terms in zip((4, 16, 64, 1024), coeffs):
        origin += [(base, weight * a, weight * b) for base, a, b in terms]
    return {"delta": (1, delta), "c1": (1, coeffs[0]), "c2": (1, coeffs[1]),
            "c3": (1, coeffs[2]), "c4": (1, coeffs[3]), "origin": (-1, origin)}


def endpoint_value(terms, at_one):
    if at_one:
        return sum((a + b) * base for base, a, b in terms)
    return sum(a for _, a, _ in terms)


def quad(terms, p, q, m):
    """Lower bound coefficients (A, B, K) of Q on [p, q] expanded at m."""
    pm, qm, mm = mp.mpf(p.numerator) / p.denominator, mp.mpf(q.numerator) / q.denominator, \
        mp.mpf(m.numerator) / m.denominator
    a_val = mp.mpf(0)
    b_val = mp.mpf(0)
    k_val = mp.mpf(0)
    for base, a, b in terms:
        af, bf = mp.mpf(a.numerator) / a.denominator, mp.mpf(b.numerator) / b.denominator
        logc = mp.log(mp.mpf(base))
        cm = mp.mpf(base) ** mm
        a_val += (af + bf * mm) * cm
        b_val += (bf + (af + bf * mm) * logc) * cm
        k_val += (2 * abs(bf) * logc + (abs(af) + abs(bf) * qm) * logc ** 2) * mp.mpf(base) ** qm
    return a_val, b_val, k_val


def endpoint_margin(terms, p, q, m):
    """Margin of Q at the endpoint that must be strictly positive."""
    a_val, b_val, k_val = quad(terms, p, q, m)
    pm = mp.mpf(p.numerator) / p.denominator
    qm = mp.mpf(q.numerator) / q.denominator
    mm = mp.mpf(m.numerator) / m.denominator
    qp = a_val + b_val * (pm - mm) - k_val * (pm - mm) ** 2 / 2
    qq = a_val + b_val * (qm - mm) - k_val * (qm - mm) ** 2 / 2
    return qp, qq


def certify(terms, p, q):
    """Return the list of certified leaves covering (p, q), or None."""
    if p == 0 and endpoint_value(terms, False) == 0:
        _, qq = endpoint_margin(terms, p, q, p)
        if qq > 0:
            return [(p, q)]
    if q == 1 and endpoint_value(terms, True) == 0:
        qp, _ = endpoint_margin(terms, p, q, q)
        if qp > 0:
            return [(p, q)]
    mid = (p + q) / 2
    qp, qm = endpoint_margin(terms, p, mid, mid)
    _, qq = endpoint_margin(terms, mid, q, mid)
    if qp > 0 and qm > 0 and qq > 0:
        return [(p, q)]
    mid = (p + q) / 2
    left = certify(terms, p, mid)
    right = certify(terms, mid, q)
    if left is None or right is None:
        return None
    return left + right


if __name__ == "__main__":
    print("自适应二进细分（端点区间在消失端展开）")
    for name, (sign, terms) in claim_terms().items():
        if sign < 0:
            terms = [(base, -a, -b) for base, a, b in terms]
        e0, e1 = endpoint_value(terms, False), endpoint_value(terms, True)
        leaves = certify(terms, Fr(0), Fr(1))
        if leaves is None:
            print("  %-8s 未能认证" % name)
            continue
        widths = [float(q - p) for p, q in leaves]
        print("  %-8s 叶数 %-5d 最窄 %.3e 最宽 %.3e  f(0)=%s f(1)=%s"
              % (name, len(leaves), min(widths), max(widths), e0, e1))
