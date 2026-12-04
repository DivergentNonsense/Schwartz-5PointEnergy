#!/usr/bin/env python3
"""Numerical certificate generator for task G4-5 (Schwartz v4 §7.3, Lemma 7.9).

The task certifies, for every ``(s, t)`` in the closed box
``[15, 15 + 25/512] × [55/64, 56/64]``, that

    deriv (fun u => difference u t) s < 0,

where ``difference s t = 2 a^u + 4 b^u + 4 (2a)^u - 6 (1/2)^u - 3 (1/3)^u - (1/4)^u``
with ``u = s/2``, ``a t = (1+t^2)^2/(16 t^2)`` and ``b t = (1+t^2)/4``.
Differentiating in ``s`` gives ``(1/2) * Σ_k c_k q_k^u log q_k`` with the six bases
``a, b, 2a, 1/2, 1/3, 1/4`` and the coefficients ``2, 4, 4, -6, -3, -1``.

The box is cut into the fixed ``8 × 8`` grid

    s_i = 15 + 25 i / 4096      (i = 0..8)
    t_j = (440 + j) / 512       (j = 0..8)

and on every cell the enclosure is produced by the four rational checkers of
``FivePointEnergy/Shared/PowerLogBounds.lean``:

    rpowPointCheck, rpowRectangleCheck, logCheck, logRectangleCheck.

This script recomputes every table from scratch, replicates the four checkers with
exact rational arithmetic, refuses to write the Lean module when a single check
fails or when a single cell sum is not strictly negative, and finally emits
``FivePointEnergy/Tasks/G4/Task_G4_5_Data.lean``.

Usage:  python3 scripts/g4/certificate_g4_5.py
"""

from __future__ import annotations

import math
import re
import sys
import time
from decimal import Decimal, getcontext, ROUND_CEILING, ROUND_FLOOR
from fractions import Fraction
from pathlib import Path

# 100 significant digits for the auxiliary high-precision values; the certificate
# itself only ever uses exact rationals.
getcontext().prec = 100

ROOT = Path(__file__).resolve().parents[2]
LEAN_OUT = ROOT / "FivePointEnergy" / "Tasks" / "G4" / "Task_G4_5_Data.lean"

B = 1 << 48            # 281474976710656, the common denominator
B2 = B * B             # 2^96
DEN97 = 2 * B2         # 2^97, the denominator used in the report

N_S = 8                # s-cells
N_T = 8                # t-cells
N_K = 6                # bases
N_TERMS = 40           # terms of the logarithm series

COEFFS = (2, 4, 4, -6, -3, -1)

# ---------------------------------------------------------------------------
# The fixed grid, as exact rationals.
# ---------------------------------------------------------------------------


def t_lo(j: int) -> Fraction:
    return Fraction(440 + j, 512)


def t_hi(j: int) -> Fraction:
    return Fraction(441 + j, 512)


def a_q(t: Fraction) -> Fraction:
    return (1 + t * t) ** 2 / (16 * t * t)


def b_q(t: Fraction) -> Fraction:
    return (1 + t * t) / 4


def u_of(i: int) -> Fraction:
    """u_i = s_i / 2 with s_i = 15 + 25 i / 4096, reduced."""
    return Fraction(15 + Fraction(25 * i, 4096), 2)


def q_lo(j: int, k: int) -> Fraction:
    if k == 0:
        return a_q(t_hi(j))
    if k == 1:
        return b_q(t_lo(j))
    if k == 2:
        return 2 * a_q(t_hi(j))
    if k == 3:
        return Fraction(1, 2)
    if k == 4:
        return Fraction(1, 3)
    if k == 5:
        return Fraction(1, 4)
    raise ValueError(k)


def q_hi(j: int, k: int) -> Fraction:
    if k == 0:
        return a_q(t_lo(j))
    if k == 1:
        return b_q(t_hi(j))
    if k == 2:
        return 2 * a_q(t_lo(j))
    if k == 3:
        return Fraction(1, 2)
    if k == 4:
        return Fraction(1, 3)
    if k == 5:
        return Fraction(1, 4)
    raise ValueError(k)


# ---------------------------------------------------------------------------
# High-precision auxiliaries (only used to propose the candidate rationals).
# ---------------------------------------------------------------------------


def dec(q: Fraction) -> Decimal:
    return Decimal(q.numerator) / Decimal(q.denominator)


def dec_log(q: Fraction) -> Decimal:
    return dec(q).ln()


def dec_pow(q: Fraction, u: Fraction) -> Decimal:
    return (dec(u) * dec(q).ln()).exp()


def floor_scaled(v: Decimal) -> int:
    return int((B * v).to_integral_value(rounding=ROUND_FLOOR))


def ceil_scaled(v: Decimal) -> int:
    return int((B * v).to_integral_value(rounding=ROUND_CEILING))


# ---------------------------------------------------------------------------
# Exact replication of the four checkers of PowerLogBounds.lean.
# ---------------------------------------------------------------------------

_pow_cache: dict[tuple[int, int, int], tuple[int, int]] = {}


def _pow_pair(num: int, den: int, e: int) -> tuple[int, int]:
    """``(num/den)^e`` as a pair of integers, without any gcd normalisation."""
    key = (num, den, e)
    hit = _pow_cache.get(key)
    if hit is None:
        if e >= 0:
            hit = (pow(num, e), pow(den, e))
        else:
            hit = (pow(den, -e), pow(num, -e))
        _pow_cache[key] = hit
    return hit


def _pow_le(anum: int, aden: int, ae: int, bnum: int, bden: int, be: int) -> bool:
    """Exact test ``(anum/aden)^ae <= (bnum/bden)^be`` for positive rationals."""
    an, ad = _pow_pair(anum, aden, ae)
    bn, bd = _pow_pair(bnum, bden, be)
    return an * bd <= bn * ad


def rpowPointCheck(x: Fraction, n: int, d: int, lo: Fraction, hi: Fraction) -> bool:
    """``decide (0 < x ∧ 0 < d ∧ 0 ≤ lo ∧ 0 ≤ hi ∧ lo ^ d ≤ x ^ n ∧ x ^ n ≤ hi ^ d)``."""
    if not x > 0:
        return False
    if not d > 0:
        return False
    if not lo >= 0:
        return False
    if not hi >= 0:
        return False
    if not _pow_le(lo.numerator, lo.denominator, d, x.numerator, x.denominator, n):
        return False
    if not _pow_le(x.numerator, x.denominator, n, hi.numerator, hi.denominator, d):
        return False
    return True


def rpowRectangleCheck(a: Fraction, b: Fraction, n0: int, d0: int, n1: int, d1: int,
                       lo: Fraction, hi: Fraction) -> bool:
    return (rpowPointCheck(a, n0, d0, lo, hi)
            and rpowPointCheck(a, n1, d1, lo, hi)
            and rpowPointCheck(b, n0, d0, lo, hi)
            and rpowPointCheck(b, n1, d1, lo, hi))


def logTransform(x: Fraction) -> Fraction:
    return (x - 1) / (x + 1)


def logPartialSum(x: Fraction, n: int) -> Fraction:
    z = logTransform(x)
    total = Fraction(0)
    for i in range(n):
        total += z ** (2 * i + 1) / (2 * i + 1)
    return 2 * total


def logRemainderBound(x: Fraction, n: int) -> Fraction:
    z = logTransform(x)
    return 2 * (abs(z) ** (2 * n + 1) / (1 - z * z))


def logCheck(x: Fraction, n: int, lo: Fraction, hi: Fraction) -> bool:
    if not x > 0:
        return False
    partial = logPartialSum(x, n)
    rem = logRemainderBound(x, n)
    return lo <= partial - rem and partial + rem <= hi


def logRectangleCheck(a: Fraction, b: Fraction, n: int, lo: Fraction, hi: Fraction) -> bool:
    return logCheck(a, n, lo, hi) and logCheck(b, n, lo, hi)


# ---------------------------------------------------------------------------
# Table construction.
# ---------------------------------------------------------------------------


def build_log_table():
    """``logLo[j][k]``, ``logHi[j][k]`` with denominator B, verified exactly."""
    table_lo: list[list[Fraction]] = [[None] * N_K for _ in range(N_T)]  # type: ignore
    table_hi: list[list[Fraction]] = [[None] * N_K for _ in range(N_T)]  # type: ignore
    slack_used: dict[tuple[int, int], int] = {}
    for j in range(N_T):
        for k in range(N_K):
            a, b = q_lo(j, k), q_hi(j, k)
            la, lb = dec_log(a), dec_log(b)
            slack = 2
            while True:
                lo = Fraction(floor_scaled(la) - slack, B)
                hi = Fraction(ceil_scaled(lb) + slack, B)
                if logRectangleCheck(a, b, N_TERMS, lo, hi):
                    break
                slack += 1
                if slack > 64:
                    raise SystemExit(f"log enclosure failed at (j,k)=({j},{k})")
            slack_used[(j, k)] = slack
            table_lo[j][k] = lo
            table_hi[j][k] = hi
    return table_lo, table_hi, slack_used


def build_rpow_table():
    """``rpowLo[i][j][k]``, ``rpowHi[i][j][k]`` with denominator B, verified exactly."""
    u_lo = [u_of(i) for i in range(N_S)]
    u_hi = [u_of(i + 1) for i in range(N_S)]
    table_lo = [[[None] * N_K for _ in range(N_T)] for _ in range(N_S)]  # type: ignore
    table_hi = [[[None] * N_K for _ in range(N_T)] for _ in range(N_S)]  # type: ignore
    slack_used: dict[tuple[int, int, int], int] = {}
    for i in range(N_S):
        n0, d0 = u_lo[i].numerator, u_lo[i].denominator
        n1, d1 = u_hi[i].numerator, u_hi[i].denominator
        for j in range(N_T):
            for k in range(N_K):
                a, b = q_lo(j, k), q_hi(j, k)
                corners = [dec_pow(a, u_lo[i]), dec_pow(a, u_hi[i]),
                           dec_pow(b, u_lo[i]), dec_pow(b, u_hi[i])]
                v_min, v_max = min(corners), max(corners)
                slack = 1
                while True:
                    lo = Fraction(floor_scaled(v_min) - slack, B)
                    hi = Fraction(ceil_scaled(v_max) + slack, B)
                    if rpowRectangleCheck(a, b, n0, d0, n1, d1, lo, hi):
                        break
                    slack += 1
                    if slack > 64:
                        raise SystemExit(f"rpow enclosure failed at (i,j,k)=({i},{j},{k})")
                slack_used[(i, j, k)] = slack
                table_lo[i][j][k] = lo
                table_hi[i][j][k] = hi
    return table_lo, table_hi, slack_used, u_lo, u_hi


# ---------------------------------------------------------------------------
# Independent cross-check in high precision (not part of the certificate).
# ---------------------------------------------------------------------------


def true_cell_sup(i: int, j: int, u_lo: list[Fraction], u_hi: list[Fraction]) -> Decimal:
    """The exact supremum of ``Σ_k c_k q_k^u log q_k`` over the cell, in Decimal.

    ``q^u log q`` increases in ``u`` and decreases in ``q`` on the relevant range, so
    the positive coefficients use the corner ``(q_-, u_+)`` and the negative ones the
    corner ``(q_+, u_-)``.
    """
    total = Decimal(0)
    for k in range(N_K):
        c = COEFFS[k]
        if c > 0:
            q = q_lo(j, k)
            u = u_hi[i]
        else:
            q = q_hi(j, k)
            u = u_lo[i]
        total += c * dec_pow(q, u) * dec_log(q)
    return total


def template_q(j: int, k: int, upper: bool) -> Fraction:
    """``qLo``/``qHi`` as written in the Lean template, re-derived independently."""
    t_lo = Fraction(440 + j, 512)
    t_hi = Fraction(441 + j, 512)
    a = lambda t: (1 + t ** 2) ** 2 / (16 * t ** 2)  # noqa: E731
    b = lambda t: (1 + t ** 2) / 4                    # noqa: E731
    if not upper:
        return [a(t_hi), b(t_lo), 2 * a(t_hi), Fraction(1, 2),
                Fraction(1, 3), Fraction(1, 4)][k]
    return [a(t_lo), b(t_hi), 2 * a(t_lo), Fraction(1, 2),
            Fraction(1, 3), Fraction(1, 4)][k]


def parse_emitted(text: str):
    """Parse the four data tables back out of the emitted Lean text."""
    tables: dict[str, dict] = {}
    current = None
    for line in text.splitlines():
        stripped = line.strip()
        head = re.match(r"def (rpowLo|rpowHi|logLo|logHi) ", stripped)
        if head:
            current = head.group(1)
            tables[current] = {}
            continue
        if current is None:
            continue
        if stripped.startswith("theorem") or stripped == "":
            current = None
            continue
        arm = re.match(r"\|\s*(.+?)\s*=>\s*(-?\d+)(?:\s*/\s*(\d+))?\s*$", stripped)
        if not arm:
            continue
        # Every pattern component is either `⟨n, _⟩` or the wildcard `_`.
        pats = [m.group(1) if m.group(1) is not None else None
                for m in re.finditer(r"⟨(\d+), _⟩|_", arm.group(1))]
        value = Fraction(int(arm.group(2)), int(arm.group(3) or 1))
        if len(pats) == 3:
            i = 0 if pats[0] is None else int(pats[0])
            j = pats[1]
            k = int(pats[2])
            for jj in ([j] if j is not None else range(N_T)):
                tables[current][(i, int(jj), k)] = value
        elif len(pats) == 2:
            j = pats[0]
            k = int(pats[1])
            for jj in ([j] if j is not None else range(N_T)):
                tables[current][(0, int(jj), k)] = value
        else:
            raise SystemExit(f"unparsable arm: {stripped}")
    return tables


def verify_emitted(text: str, rpow_lo, rpow_hi, log_lo, log_hi) -> None:
    """The emitted text must reproduce the verified tables exactly, in lowest terms."""
    tables = parse_emitted(text)
    expected = {
        "rpowLo": {(i, j, k): rpow_lo[i][j][k]
                   for i in range(N_S) for j in range(N_T) for k in range(N_K)},
        "rpowHi": {(i, j, k): rpow_hi[i][j][k]
                   for i in range(N_S) for j in range(N_T) for k in range(N_K)},
        "logLo": {(0, j, k): log_lo[j][k] for j in range(N_T) for k in range(N_K)},
        "logHi": {(0, j, k): log_hi[j][k] for j in range(N_T) for k in range(N_K)},
    }
    for name, want in expected.items():
        got = tables.get(name)
        if got is None:
            raise SystemExit(f"emitted file is missing the table {name}")
        if got != want:
            missing = sorted(set(want) - set(got))[:3]
            extra = sorted(set(got) - set(want))[:3]
            diff = [k for k in want if k in got and got[k] != want[k]][:3]
            raise SystemExit(f"emitted table {name} differs: missing={missing} "
                             f"extra={extra} mismatched={diff}")
        for key, value in got.items():
            if math.gcd(abs(value.numerator), value.denominator) != 1:
                raise SystemExit(f"{name}{key} is not in lowest terms")
            if B % value.denominator != 0:
                raise SystemExit(f"{name}{key} has a denominator that does not divide B")
    for needle in ("theorem log_cert", "theorem rpow_cert", "theorem logHi_nonpos",
                   "theorem logLo_nonpos", "theorem rpowLo_nonneg", "theorem cell_neg",
                   "namespace FivePointEnergy.Tasks.G4.Task_G4_5.Data",
                   "end FivePointEnergy.Tasks.G4.Task_G4_5.Data"):
        if needle not in text:
            raise SystemExit(f"emitted file is missing {needle!r}")


# ---------------------------------------------------------------------------
# Lean emission.
# ---------------------------------------------------------------------------


def lean_rat(q: Fraction) -> str:
    """A reduced rational as a plain numeral pair, e.g. ``-8156... / 2814...``."""
    if q.denominator == 1:
        return f"{q.numerator}"
    return f"{q.numerator} / {q.denominator}"


def fin_pat(n: int) -> str:
    return f"⟨{n}, _⟩"


def emit_lean(rpow_lo, rpow_hi, log_lo, log_hi, u_lo, u_hi) -> str:
    lines: list[str] = []
    add = lines.append

    add("module")
    add("")
    add("public import FivePointEnergy.Shared.PowerLogBounds")
    add("import Mathlib.Tactic.NormNum")
    add("import Mathlib.Tactic.FinCases")
    add("")
    add("/-! Generated certificate data for G4-5. See scripts/g4/certificate_g4_5.py. -/")
    add("")
    add("@[expose] public section")
    add("")
    add("namespace FivePointEnergy.Tasks.G4.Task_G4_5.Data")
    add("")
    add("/-- The t-cell endpoints t_j = (440 + j) / 512. -/")
    add("def tLo (j : Fin 8) : ℚ := (440 + (j : ℚ)) / 512")
    add("def tHi (j : Fin 8) : ℚ := (441 + (j : ℚ)) / 512")
    add("")
    add("/-- The reduced numerators and denominators of u_i = s_i / 2. -/")
    for name, table in (("nLo", [u.numerator for u in u_lo]),
                        ("dLo", [u.denominator for u in u_lo]),
                        ("nHi", [u.numerator for u in u_hi]),
                        ("dHi", [u.denominator for u in u_hi])):
        ty = "ℤ" if name.startswith("n") else "ℕ"
        add(f"def {name} (i : Fin 8) : {ty} :=")
        add("  match i with")
        for i in range(N_S):
            add(f"  | {fin_pat(i)} => {table[i]}")
        add("")

    add("/-- Rational versions of the two bases. -/")
    add("def aQ (t : ℚ) : ℚ := (1 + t ^ 2) ^ 2 / (16 * t ^ 2)")
    add("def bQ (t : ℚ) : ℚ := (1 + t ^ 2) / 4")
    add("")
    add("/-- The rational range of the k-th base over the j-th t-cell. -/")
    add("def qLo (j : Fin 8) (k : Fin 6) : ℚ :=")
    add("  match k with")
    add("  | ⟨0, _⟩ => aQ (tHi j)")
    add("  | ⟨1, _⟩ => bQ (tLo j)")
    add("  | ⟨2, _⟩ => 2 * aQ (tHi j)")
    add("  | ⟨3, _⟩ => 1 / 2")
    add("  | ⟨4, _⟩ => 1 / 3")
    add("  | ⟨5, _⟩ => 1 / 4")
    add("")
    add("def qHi (j : Fin 8) (k : Fin 6) : ℚ :=")
    add("  match k with")
    add("  | ⟨0, _⟩ => aQ (tLo j)")
    add("  | ⟨1, _⟩ => bQ (tHi j)")
    add("  | ⟨2, _⟩ => 2 * aQ (tLo j)")
    add("  | ⟨3, _⟩ => 1 / 2")
    add("  | ⟨4, _⟩ => 1 / 3")
    add("  | ⟨5, _⟩ => 1 / 4")
    add("")
    add("/-- The certified rational enclosures, all with denominator B = 2 ^ 48. -/")

    # rpow tables: one arm per (i, j, k) entry, with the j-independent bases k = 3, 4, 5
    # collapsed by a wildcard in the j position.
    for name, table in (("rpowLo", rpow_lo), ("rpowHi", rpow_hi)):
        add(f"def {name} (i j : Fin 8) (k : Fin 6) : ℚ :=")
        add("  match i, j, k with")
        # Wildcard arms come first: Lean's exhaustiveness checker rejects a match whose
        # specific arms precede a wildcard arm in the same scrutinee position.
        for k in range(3, N_K):
            for i in range(N_S):
                add(f"  | {fin_pat(i)}, _, {fin_pat(k)} => {lean_rat(table[i][0][k])}")
        for k in range(3):
            for i in range(N_S):
                for j in range(N_T):
                    add(f"  | {fin_pat(i)}, {fin_pat(j)}, {fin_pat(k)} => "
                        f"{lean_rat(table[i][j][k])}")
        add("")

    for name, table in (("logLo", log_lo), ("logHi", log_hi)):
        add(f"def {name} (j : Fin 8) (k : Fin 6) : ℚ :=")
        add("  match j, k with")
        # Wildcard arms first, for the same exhaustiveness reason as above.
        for k in range(3, N_K):
            add(f"  | _, {fin_pat(k)} => {lean_rat(table[0][k])}")
        for k in range(3):
            for j in range(N_T):
                add(f"  | {fin_pat(j)}, {fin_pat(k)} => {lean_rat(table[j][k])}")
        add("")

    add("theorem log_cert (j : Fin 8) (k : Fin 6) :")
    add("    logRectangleCheck (qLo j k) (qHi j k) 40 (logLo j k) (logHi j k) = true := by")
    add("  fin_cases j <;> fin_cases k <;> decide +kernel")
    add("")
    add("theorem rpow_cert (i j : Fin 8) (k : Fin 6) :")
    add("    rpowRectangleCheck (qLo j k) (qHi j k) (nLo i) (dLo i) (nHi i) (dHi i)")
    add("      (rpowLo i j k) (rpowHi i j k) = true := by")
    add("  fin_cases i <;> fin_cases j <;> fin_cases k <;> decide +kernel")
    add("")
    add("theorem logHi_nonpos (j : Fin 8) (k : Fin 6) : logHi j k ≤ 0 := by")
    add("  fin_cases j <;> fin_cases k <;> decide +kernel")
    add("")
    add("theorem logLo_nonpos (j : Fin 8) (k : Fin 6) : logLo j k ≤ 0 := by")
    add("  fin_cases j <;> fin_cases k <;> decide +kernel")
    add("")
    add("theorem rpowLo_nonneg (i j : Fin 8) (k : Fin 6) : 0 ≤ rpowLo i j k := by")
    add("  fin_cases i <;> fin_cases j <;> fin_cases k <;> decide +kernel")
    add("")
    add("/-- The certified upper bound of Σ_k c_k q_k^u log q_k is negative on every cell. -/")
    add("theorem cell_neg (i j : Fin 8) :")
    add("    2 * rpowLo i j 0 * logHi j 0 + 4 * rpowLo i j 1 * logHi j 1 +")
    add("      4 * rpowLo i j 2 * logHi j 2 - 6 * rpowHi i j 3 * logLo j 3 -")
    add("      3 * rpowHi i j 4 * logLo j 4 - rpowHi i j 5 * logLo j 5 < 0 := by")
    add("  fin_cases i <;> fin_cases j <;> decide +kernel")
    add("")
    add("end FivePointEnergy.Tasks.G4.Task_G4_5.Data")
    add("")
    return "\n".join(lines)


# ---------------------------------------------------------------------------
# Driver.
# ---------------------------------------------------------------------------


def main() -> int:
    t0 = time.time()

    print("== grid ==")
    for j in range(N_T):
        for k in range(N_K):
            if q_lo(j, k) != template_q(j, k, False) or q_hi(j, k) != template_q(j, k, True):
                print(f"FAIL the base range at (j,k)=({j},{k}) disagrees with the Lean template")
                return 1
    print("  the base ranges agree with the qLo/qHi definitions of the Lean template")
    u_all = [u_of(i) for i in range(N_S + 1)]
    for i in range(N_S + 1):
        print(f"  u_{i} = {u_all[i].numerator}/{u_all[i].denominator}"
              f"   (s_{i} = {15 + Fraction(25 * i, 4096)})")

    print("== log table ==")
    log_lo, log_hi, log_slack = build_log_table()
    t1 = time.time()
    print(f"  built in {t1 - t0:.1f}s; slack used (suggested 2): "
          f"{sorted(set(log_slack.values()))}")

    print("== rpow table ==")
    rpow_lo, rpow_hi, rpow_slack, u_lo, u_hi = build_rpow_table()
    t2 = time.time()
    print(f"  built in {t2 - t1:.1f}s; slack used (suggested 1): "
          f"{sorted(set(rpow_slack.values()))}")

    # --- re-verify every call independently of the construction loop ---------
    print("== verification ==")
    log_calls = 0
    log_distinct = set()
    for j in range(N_T):
        for k in range(N_K):
            a, b = q_lo(j, k), q_hi(j, k)
            lo, hi = log_lo[j][k], log_hi[j][k]
            log_calls += 1
            log_distinct.add((a, b, N_TERMS, lo, hi))
            if not logRectangleCheck(a, b, N_TERMS, lo, hi):
                print(f"FAIL logRectangleCheck at (j,k)=({j},{k})")
                return 1
            if not (lo <= 0 and hi <= 0):
                print(f"FAIL log sign at (j,k)=({j},{k})")
                return 1
            if not lo <= hi:
                print(f"FAIL log order at (j,k)=({j},{k})")
                return 1
    print(f"  logRectangleCheck: {log_calls} calls, {len(log_distinct)} distinct data entries: OK")

    rpow_calls = 0
    rpow_distinct = set()
    for i in range(N_S):
        n0, d0 = u_lo[i].numerator, u_lo[i].denominator
        n1, d1 = u_hi[i].numerator, u_hi[i].denominator
        for j in range(N_T):
            for k in range(N_K):
                a, b = q_lo(j, k), q_hi(j, k)
                lo, hi = rpow_lo[i][j][k], rpow_hi[i][j][k]
                rpow_calls += 1
                rpow_distinct.add((a, b, n0, d0, n1, d1, lo, hi))
                if not rpowRectangleCheck(a, b, n0, d0, n1, d1, lo, hi):
                    print(f"FAIL rpowRectangleCheck at (i,j,k)=({i},{j},{k})")
                    return 1
                if not lo >= 0:
                    print(f"FAIL rpowLo_nonneg at (i,j,k)=({i},{j},{k})")
                    return 1
                if not lo <= hi:
                    print(f"FAIL rpow order at (i,j,k)=({i},{j},{k})")
                    return 1
    print(f"  rpowRectangleCheck: {rpow_calls} calls, {len(rpow_distinct)} distinct data entries: OK")

    # --- cell sums ----------------------------------------------------------
    print("== cell sums ==")
    cells: list[tuple[int, int, Fraction]] = []
    for i in range(N_S):
        for j in range(N_T):
            s = (2 * rpow_lo[i][j][0] * log_hi[j][0]
                 + 4 * rpow_lo[i][j][1] * log_hi[j][1]
                 + 4 * rpow_lo[i][j][2] * log_hi[j][2]
                 - 6 * rpow_hi[i][j][3] * log_lo[j][3]
                 - 3 * rpow_hi[i][j][4] * log_lo[j][4]
                 - rpow_hi[i][j][5] * log_lo[j][5])
            if not s < 0:
                print(f"FAIL cell ({i},{j}) sum = {s} is not strictly negative")
                return 1
            cells.append((i, j, s))
    worst = max(cells, key=lambda c: c[2])
    print(f"  all {len(cells)} cells strictly negative")
    print(f"  maximum at (i,j)=({worst[0]},{worst[1]}): {worst[2]}")
    print(f"  maximum as a decimal: {dec(worst[2]):.12e}")
    num96 = worst[2] * B2
    num97 = worst[2] * DEN97
    assert num96.denominator == 1 and num97.denominator == 1
    print(f"  numerator over B^2 = 2^96: {num96.numerator}")
    print(f"  numerator over 2*B^2 = 2^97: {num97.numerator}")
    print(f"  the derivative bound (half of the sum) is {num96.numerator} / 2^97")
    print("  per-cell certified sums (i, j, decimal):")
    for i, j, s in cells:
        print(f"    ({i},{j}) {dec(s):.10e}")

    # --- independent high-precision sanity check ----------------------------
    print("== high-precision cross-check ==")
    bad = 0
    for i in range(N_S):
        for j in range(N_T):
            truth = true_cell_sup(i, j, u_lo, u_hi)
            cert = dec(next(s for (ci, cj, s) in cells if ci == i and cj == j))
            if cert < truth:
                print(f"FAIL certificate below the true supremum at ({i},{j}): "
                      f"{cert} < {truth}")
                bad += 1
    if bad:
        return 1
    print("  every certified upper bound dominates the high-precision supremum: OK")

    # --- emit ---------------------------------------------------------------
    text = emit_lean(rpow_lo, rpow_hi, log_lo, log_hi, u_lo, u_hi)
    verify_emitted(text, rpow_lo, rpow_hi, log_lo, log_hi)
    LEAN_OUT.parent.mkdir(parents=True, exist_ok=True)
    LEAN_OUT.write_text(text, encoding="utf-8")
    nlines = text.count("\n")
    print("== output ==")
    print("  the emitted tables parse back to the verified data in lowest terms: OK")
    print(f"  wrote {LEAN_OUT} ({nlines} lines)")
    print(f"  total time {time.time() - t0:.1f}s")
    return 0


if __name__ == "__main__":
    sys.exit(main())
