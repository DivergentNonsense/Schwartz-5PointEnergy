#!/usr/bin/env python3
"""Generate FivePointEnergy/Tasks/G1/Task_G1_N/CertificateData.lean.

The two G1-N slices reduce to positivity of

    claim terms u = sum_j (alpha_j + beta_j * u) * base_j ^ u,   base_j in {2, 3, 4}

on u in (0, 1).  This script produces the rational enclosures and the leaf lists that
`leafCheck` in `TaylorCert.lean` consumes, and certifies each leaf with exact rational
arithmetic that mirrors the Lean definitions.

Outline
-------
1. The term tables are read from `Terms.lean`, so the certificate always matches the
   Lean data.
2. `logCheck x logN lo hi` is replicated exactly, and one logarithm enclosure per base
   is emitted.
3. `rpowPointCheck x n d lo hi` is replicated exactly, and each enclosure of
   `base ^ (n / d)` is produced by interval arithmetic and then verified with exact
   integer comparisons.
4. Leaves are produced by adaptive dyadic bisection.  The leftmost leaf expands at
   `m = p = 0`, every other leaf expands at `m = q`, and consecutive leaves share an
   endpoint.  For each candidate leaf the enclosure precision is raised until
   `leafCheck` succeeds.
5. Every emitted leaf is re-verified, and the chain conditions are re-checked.  The
   script exits non-zero when any check fails.

Usage:  python3 scripts/g1/certificate_g1_n.py
"""

import os
import re
import sys
from fractions import Fraction as Fr

import gmpy2
import mpmath as mp

mp.iv.dps = 100

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
TERMS_PATH = os.path.join(ROOT, "FivePointEnergy", "Tasks", "G1", "Task_G1_N", "Terms.lean")
OUT_PATH = os.path.join(ROOT, "FivePointEnergy", "Tasks", "G1", "Task_G1_N",
                       "CertificateData.lean")

# `logN` in TaylorCert.lean
LOG_N = 30
# logarithm enclosure precision in bits
LOG_BITS = 48
# candidate enclosure precisions for `base ^ m`
BITS = [8, 12, 16, 20, 24, 28, 32, 36, 40, 44, 48, 52, 56, 60, 64]
# leaves per `decide +kernel` chunk
CHUNK = 40
MAX_DEPTH = 40


# --------------------------------------------------------------------------- parsing

def eval_frac(text):
    """Evaluate a Lean rational literal such as `-13 / 6` or `0`."""
    s = text.strip()
    m = re.fullmatch(r"(-?\d+)\s*/\s*(\d+)", s)
    if m:
        return Fr(int(m.group(1)), int(m.group(2)))
    return Fr(int(s))


def parse_terms(path):
    """Return `{name: [(base, alpha, beta), ...]}` for every `List Term` definition."""
    text = open(path, encoding="utf-8").read()
    tables = {}
    for m in re.finditer(r"def\s+(\w+)\s*:\s*List Term\s*:=\s*", text):
        name = m.group(1)
        i = m.end()
        if text[i] != "[":
            raise SystemExit("unexpected list literal for %s" % name)
        depth = 0
        j = i
        while True:
            if text[j] == "[":
                depth += 1
            elif text[j] == "]":
                depth -= 1
                if depth == 0:
                    break
            j += 1
        body = text[i:j + 1]
        rows = []
        for tm in re.finditer(r"⟨\s*([^,⟨⟩]+?)\s*,\s*([^,⟨⟩]+?)\s*,\s*([^,⟨⟩]+?)\s*⟩", body):
            base, alpha, beta = (eval_frac(x) for x in tm.groups())
            rows.append({"base": base, "alpha": alpha, "beta": beta})
        if not rows:
            raise SystemExit("no terms parsed for %s" % name)
        tables[name] = rows
    return tables


# ------------------------------------------------------------- mirrored Lean checks

def rpow_point_check(x, n, d, lo, hi):
    """`rpowPointCheck x n d lo hi` from PowerLogBounds.lean."""
    if not (x > 0 and d > 0 and lo >= 0 and hi >= 0):
        return False
    if n < 0:
        raise SystemExit("negative exponent numerator is not supported")
    X, Dx = gmpy2.mpz(x.numerator), gmpy2.mpz(x.denominator)
    Nl, Dl = gmpy2.mpz(lo.numerator), gmpy2.mpz(lo.denominator)
    Nh, Dh = gmpy2.mpz(hi.numerator), gmpy2.mpz(hi.denominator)
    xn_num, xn_den = X ** n, Dx ** n
    return (Nl ** d) * xn_den <= xn_num * (Dl ** d) and \
           xn_num * (Dh ** d) <= (Nh ** d) * xn_den


def log_transform(x):
    return (x - 1) / (x + 1)


def log_partial_sum(x, n):
    z = log_transform(x)
    return 2 * sum(z ** (2 * i + 1) / (2 * i + 1) for i in range(n))


def log_remainder_bound(x, n):
    z = log_transform(x)
    return 2 * (abs(z) ** (2 * n + 1) / (1 - z * z))


def log_check(x, n, lo, hi):
    """`logCheck x n lo hi` from PowerLogBounds.lean."""
    s = log_partial_sum(x, n)
    r = log_remainder_bound(x, n)
    return x > 0 and lo <= s - r and s + r <= hi


def enc_of(enc, b):
    for e in enc:
        if e["base"] == b:
            return e
    return {"base": b, "mLo": Fr(0), "mHi": Fr(0), "qLo": Fr(0), "qHi": Fr(0)}


def log_of(logs, b):
    for g in logs:
        if g["base"] == b:
            return g
    return {"base": b, "lo": Fr(0), "hi": Fr(0)}


def coeff(T, m):
    return T["alpha"] + T["beta"] * m


def mul_lo(c, lo, hi):
    return c * lo if c >= 0 else c * hi


def mul_hi(c, lo, hi):
    return c * hi if c >= 0 else c * lo


def prod_lo(d_lo, d_hi, x_lo, x_hi):
    return d_lo * x_lo if d_lo >= 0 else d_lo * x_hi


def prod_hi(d_lo, d_hi, x_lo, x_hi):
    return d_hi * x_hi if d_hi >= 0 else d_hi * x_lo


def sum_a(terms, enc, m):
    return sum(mul_lo(coeff(T, m), enc_of(enc, T["base"])["mLo"],
                      enc_of(enc, T["base"])["mHi"]) for T in terms)


def d_lo(T, g, m):
    return T["beta"] + mul_lo(coeff(T, m), g["lo"], g["hi"])


def d_hi(T, g, m):
    return T["beta"] + mul_hi(coeff(T, m), g["lo"], g["hi"])


def sum_b_lo(terms, enc, logs, m):
    out = Fr(0)
    for T in terms:
        e = enc_of(enc, T["base"])
        g = log_of(logs, T["base"])
        out += prod_lo(d_lo(T, g, m), d_hi(T, g, m), e["mLo"], e["mHi"])
    return out


def sum_b_hi(terms, enc, logs, m):
    out = Fr(0)
    for T in terms:
        e = enc_of(enc, T["base"])
        g = log_of(logs, T["base"])
        out += prod_hi(d_lo(T, g, m), d_hi(T, g, m), e["mLo"], e["mHi"])
    return out


def sum_k(terms, enc, logs, q):
    out = Fr(0)
    for T in terms:
        e = enc_of(enc, T["base"])
        g = log_of(logs, T["base"])
        out += (2 * abs(T["beta"]) * g["hi"] +
                (abs(T["alpha"]) + abs(T["beta"]) * q) * g["hi"] ** 2) * e["qHi"]
    return out


def qval(A, B, K, m, x):
    return A + B * (x - m) - K * (x - m) ** 2 / 2


def leaf_quad(logs, terms, L):
    """The `A`, `BLo`, `BHi`, `K` of `quadCheck` for a leaf."""
    m, q, enc = L["m"], L["q"], L["enc"]
    return (sum_a(terms, enc, m), sum_b_lo(terms, enc, logs, m),
            sum_b_hi(terms, enc, logs, m), sum_k(terms, enc, logs, q))


def leaf_check(logs, terms, L):
    """`leafCheck logs terms L` from TaylorCert.lean."""
    p, q, m, enc = L["p"], L["q"], L["m"], L["enc"]
    for T in terms:
        e = enc_of(enc, T["base"])
        if not rpow_point_check(T["base"], m.numerator, m.denominator, e["mLo"], e["mHi"]):
            return False
        if m == q:
            if not (e["qLo"] == e["mLo"] and e["qHi"] == e["mHi"]):
                return False
        else:
            if not rpow_point_check(T["base"], q.numerator, q.denominator, e["qLo"], e["qHi"]):
                return False
    for T in terms:
        g = log_of(logs, T["base"])
        if not log_check(T["base"], LOG_N, g["lo"], g["hi"]):
            return False
    if not (p >= 0 and p <= q):
        return False
    for T in terms:
        if not (T["base"] > 1):
            return False
    A, BLo, BHi, K = leaf_quad(logs, terms, L)
    if not (K > 0):
        return False
    if not (m == p or m == q):
        return False
    if m == p:
        if not (qval(A, BLo, K, m, p) >= 0 and qval(A, BLo, K, m, q) > 0):
            return False
    else:
        if not (qval(A, BHi, K, m, p) > 0 and qval(A, BHi, K, m, q) >= 0):
            return False
    return True


def chain_check(logs, terms, leaves):
    """`chainCheck logs terms leaves` from TaylorCert.lean."""
    if not leaves:
        return False
    L = leaves[0]
    if not leaf_check(logs, terms, L) or L["m"] != L["p"] or L["p"] != 0:
        return False
    prev = L["q"]
    for L in leaves[1:]:
        if not leaf_check(logs, terms, L) or L["m"] != L["q"] or L["p"] != prev:
            return False
        prev = L["q"]
    return prev == 1


# --------------------------------------------------------------- enclosure building

def floor_frac(f):
    return f.numerator // f.denominator


def ceil_frac(f):
    return -((-f.numerator) // f.denominator)


def make_log_enclosure(base, bits):
    s = log_partial_sum(base, LOG_N)
    r = log_remainder_bound(base, LOG_N)
    lo = Fr(floor_frac((s - r) * 2 ** bits), 2 ** bits)
    hi = Fr(ceil_frac((s + r) * 2 ** bits), 2 ** bits)
    return {"base": base, "lo": lo, "hi": hi}


def pow_enclosure(base, n, d, bits):
    """A rigorous dyadic enclosure of `base ^ (n / d)` with `bits` fractional bits."""
    a = mp.iv.mpf(int(base))
    e = mp.iv.mpf(int(n)) / mp.iv.mpf(int(d))
    w = (a ** e) * (mp.iv.mpf(2) ** bits)
    lo = int(mp.floor(w.a))
    hi = int(mp.ceil(w.b))
    if lo > hi:
        raise SystemExit("empty enclosure for base %s exponent %s/%s" % (base, n, d))
    return Fr(lo, 2 ** bits), Fr(hi, 2 ** bits)


def build_enc(terms, q, m, bits):
    bases = []
    for T in terms:
        if T["base"] not in bases:
            bases.append(T["base"])
    enc = []
    for b in bases:
        m_lo, m_hi = pow_enclosure(b, m.numerator, m.denominator, bits)
        if m == q:
            q_lo, q_hi = m_lo, m_hi
        else:
            q_lo, q_hi = pow_enclosure(b, q.numerator, q.denominator, bits)
        enc.append({"base": b, "mLo": m_lo, "mHi": m_hi, "qLo": q_lo, "qHi": q_hi})
    return enc


def try_certify(terms, logs, p, q, m):
    for bits in BITS:
        enc = build_enc(terms, q, m, bits)
        L = {"p": p, "q": q, "m": m, "enc": enc, "bits": bits}
        if leaf_check(logs, terms, L):
            return L
    return None


def build_first(terms, logs, p, q, depth=0):
    """Leaves covering `(p, q]` with the leftmost leaf expanded at `m = p`."""
    if depth > MAX_DEPTH:
        raise SystemExit("bisection too deep")
    L = try_certify(terms, logs, p, q, p)
    if L is not None:
        return [L]
    mid = (p + q) / 2
    return build_first(terms, logs, p, mid, depth + 1) + build(terms, logs, mid, q, depth + 1)


def build(terms, logs, p, q, depth=0):
    """Leaves covering `[p, q)` with every leaf expanded at `m = q`."""
    if depth > MAX_DEPTH:
        raise SystemExit("bisection too deep")
    L = try_certify(terms, logs, p, q, q)
    if L is not None:
        return [L]
    mid = (p + q) / 2
    return build(terms, logs, p, mid, depth + 1) + build(terms, logs, mid, q, depth + 1)


# ------------------------------------------------------------------------- emission

def lean_q(f):
    if f.denominator == 1:
        return str(f.numerator)
    return "%d / %d" % (f.numerator, f.denominator)


def leaf_text(L):
    encs = ", ".join("⟨%s, %s, %s, %s, %s⟩" % (
        lean_q(e["base"]), lean_q(e["mLo"]), lean_q(e["mHi"]),
        lean_q(e["qLo"]), lean_q(e["qHi"])) for e in L["enc"])
    return "⟨%s, %s, %s, [%s]⟩" % (lean_q(L["p"]), lean_q(L["q"]), lean_q(L["m"]), encs)


def emit(claims, logs, path):
    out = []
    w = out.append
    w("module")
    w("")
    w("public import FivePointEnergy.Tasks.G1.Task_G1_N.TaylorCert")
    w("")
    w("/-!")
    w("# G1-N 的证书数据")
    w("")
    w("本文件由 `scripts/g1/certificate_g1_n.py` 生成，内容是")
    w("`FivePointEnergy/Tasks/G1/Task_G1_N/TaylorCert.lean` 中 `leafCheck` 所需的有理包围")
    w("与叶表，以及由 `decide +kernel` 核验的判定定理与三个正性定理。")
    w("")
    w("提纲")
    w("")
    w("- `g1Logs`：底数 2、3、4 的对数包围，由 `logCheck` 核验。")
    w("- 每个声明的叶表按 `CHUNK` 个叶切成若干块，每块一条 `decide +kernel` 定理。")
    w("- `chainShape` 核验链的形状，`chainCheck_of` 把形状与逐块判定合成为 `chainCheck`。")
    w("- `chainCheck_sound` 给出 `(0, 1)` 上的严格正性。")
    w("-/")
    w("")
    w("@[expose] public section")
    w("")
    w("namespace FivePointEnergy.Tasks.G1.Task_G1_N")
    w("")
    w("/-- 底数 2、3、4 的对数包围。 -/")
    w("def g1Logs : List LogEnclosure := [%s]" % ", ".join(
        "⟨%s, %s, %s⟩" % (lean_q(g["base"]), lean_q(g["lo"]), lean_q(g["hi"])) for g in logs))
    w("")
    for name, info in claims.items():
        leaves = info["leaves"]
        nchunks = (len(leaves) + CHUNK - 1) // CHUNK
        for k in range(nchunks):
            part = leaves[k * CHUNK:(k + 1) * CHUNK]
            w("def %sChunk%d : List Leaf := [" % (name, k))
            for L in part:
                w("  %s," % leaf_text(L))
            w("]")
            w("")
        w("/-- `%s` 的叶表，共 %d 叶。 -/" % (name, len(leaves)))
        w("def %sLeaves : List Leaf := %s" % (
            name, " ++ ".join("%sChunk%d" % (name, k) for k in range(nchunks))))
        w("")
        w("theorem %sShape : chainShape %sLeaves = true := by decide +kernel" % (name, name))
        w("")
        for k in range(nchunks):
            w("theorem %sChunk%d_ok : %sChunk%d.all (leafCheck g1Logs %s) = true := by "
              "decide +kernel" % (name, k, name, k, info["key"]))
        w("")
        w("theorem %sLeaves_ok : %sLeaves.all (leafCheck g1Logs %s) = true := by" % (
            name, name, info["key"]))
        if nchunks == 1:
            w("  exact %sChunk0_ok" % name)
        else:
            ok_names = ", ".join("%sChunk%d_ok" % (name, k) for k in range(nchunks))
            w("  simp only [%sLeaves, List.all_append, %s, Bool.and_self]" % (name, ok_names))
        w("")
        w("theorem %sChain : chainCheck g1Logs %s %sLeaves = true :=" % (
            name, info["key"], name))
        w("  chainCheck_of g1Logs %s %sLeaves %sShape %sLeaves_ok" % (
            info["key"], name, name, name))
        w("")
    w("theorem delta_positive : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 < claim deltaTerms u :=")
    w("  chainCheck_sound g1Logs deltaTerms deltaLeaves deltaChain")
    w("")
    w("theorem coeff_positive : ∀ i : Fin 4, ∀ u ∈ Set.Ioo (0 : ℝ) 1, "
      "0 < claim (coeffTerms i) u := by")
    w("  intro i")
    w("  fin_cases i")
    w("  · exact chainCheck_sound g1Logs coeffTerm1 coeff1Leaves coeff1Chain")
    w("  · exact chainCheck_sound g1Logs coeffTerm2 coeff2Leaves coeff2Chain")
    w("  · exact chainCheck_sound g1Logs coeffTerm3 coeff3Leaves coeff3Chain")
    w("  · exact chainCheck_sound g1Logs coeffTerm4 coeff4Leaves coeff4Chain")
    w("")
    w("theorem origin_positive : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 < claim originTerms u :=")
    w("  chainCheck_sound g1Logs originTerms originLeaves originChain")
    w("")
    w("end FivePointEnergy.Tasks.G1.Task_G1_N")
    w("")
    open(path, "w", encoding="utf-8").write("\n".join(out))


# ---------------------------------------------------------------------------- main

def main():
    tables = parse_terms(TERMS_PATH)
    for key in ("deltaTerms", "coeffTerm1", "coeffTerm2", "coeffTerm3", "coeffTerm4",
                "originTerms"):
        if key not in tables:
            raise SystemExit("missing term table %s in %s" % (key, TERMS_PATH))

    logs = [make_log_enclosure(Fr(b), LOG_BITS) for b in (2, 3, 4)]
    for g in logs:
        if not log_check(g["base"], LOG_N, g["lo"], g["hi"]):
            raise SystemExit("log enclosure failed for base %s" % g["base"])

    order = [("delta", "deltaTerms"), ("coeff1", "coeffTerm1"), ("coeff2", "coeffTerm2"),
             ("coeff3", "coeffTerm3"), ("coeff4", "coeffTerm4"), ("origin", "originTerms")]
    claims = {}
    for name, key in order:
        terms = tables[key]
        leaves = build_first(terms, logs, Fr(0), Fr(1))
        # Re-verify every leaf and the chain.
        for L in leaves:
            if not leaf_check(logs, terms, L):
                raise SystemExit("leaf re-verification failed in %s" % name)
        if not chain_check(logs, terms, leaves):
            raise SystemExit("chain verification failed in %s" % name)
        claims[name] = {"terms": terms, "key": key, "leaves": leaves}

    emit(claims, logs, OUT_PATH)

    # Report.
    print("已生成 %s" % OUT_PATH)
    for name, key in order:
        info = claims[name]
        terms, leaves = info["terms"], info["leaves"]
        margin = None
        floor = None
        maxbits = 0
        for L in leaves:
            A, BLo, BHi, K = leaf_quad(logs, terms, L)
            B = BLo if L["m"] == L["p"] else BHi
            qp = qval(A, B, K, L["m"], L["p"])
            qq = qval(A, B, K, L["m"], L["q"])
            strict = qq if L["m"] == L["p"] else qp
            if margin is None or strict < margin:
                margin = strict
            low = min(qp, qq)
            if floor is None or low < floor:
                floor = low
            maxbits = max(maxbits, L["bits"])
        widths = [float(L["q"] - L["p"]) for L in leaves]
        print("  %-8s 叶数 %-5d 最窄 %.3e 最宽 %.3e 最高精度 %2d 位 最小严格正余量 %s 下界 %s"
              % (name, len(leaves), min(widths), max(widths), maxbits, margin, floor))
    return 0


if __name__ == "__main__":
    sys.exit(main())
