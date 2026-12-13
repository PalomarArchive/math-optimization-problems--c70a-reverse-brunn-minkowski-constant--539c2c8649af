#!/usr/bin/env python3
"""
Zero-dependency pure Python stdlib strictly-directed Decimal interval verifier
for L_sym, L_peak_even, C_70, the independent general C_20b analytic
construction, and the non-symmetric Reverse Brunn-Minkowski (RBM) bridge.

Rigorous arithmetic design (zero third-party dependencies, immune to mpmath#1181):
- Uses ONLY exact integer arithmetic and Decimal four-operation arithmetic
  (+, -, *, /) under explicit Context(prec=110, rounding=ROUND_FLOOR) and
  Context(prec=110, rounding=ROUND_CEILING).
- Never relies on Decimal.exp() or Decimal.ln() rounding modes:
  * sqrt(x): verified via exact directed squaring (UP(lo*lo) <= x.lo, DN(hi*hi) >= x.hi).
  * cbrt(x): verified via exact directed cubing (UP(lo^3) <= x.lo, DN(hi^3) >= x.hi).
  * exp(x): binary reduction x / 2^k to |t| <= 1/8 + strictly nonnegative Taylor sum
    for u >= 0 with explicit Lagrange remainder <= 2 * u^{N+1}/(N+1)! + k directed
    squarings (negative arguments via 1 / exp(-x)).
  * ln(x): power-of-2 reduction to w in [1, 2) (or 1/w for w < 1) + strictly
    nonnegative odd atanh((w-1)/(w+1)) series with explicit geometric remainder
    bound (using precomputed verified ln(2) = 2 * atanh(1/3)).
  * pi: precomputed via Machin's formula 16*atan(1/5) - 4*atan(1/239) with
    explicit alternating-series bracket bounds.
- Zero `assert` statements for verification (all checks raise ValueError, so
  `python3 -B -O` enforces every gate identically).
"""

from decimal import Context, Decimal, ROUND_CEILING, ROUND_FLOOR
from fractions import Fraction
import json
import math
import os
import sys
import time

PREC = 110
CTX_DN = Context(prec=PREC, rounding=ROUND_FLOOR)
CTX_UP = Context(prec=PREC, rounding=ROUND_CEILING)

D0 = Decimal(0)
D1 = Decimal(1)
D2 = Decimal(2)
D3 = Decimal(3)
D4 = Decimal(4)
D8 = Decimal(8)
TAIL_TOL = Decimal("1e-102")


def _chk_dec_finite(v: Decimal, ctx_msg: str) -> None:
    if not isinstance(v, Decimal) or not v.is_finite():
        raise ValueError(f"Non-finite Decimal in {ctx_msg}: {v!r}")


class Iv:
    """Closed real interval [lo, hi] represented by exact finite Decimals."""

    __slots__ = ("lo", "hi")

    def __init__(self, lo: Decimal, hi: Decimal):
        _chk_dec_finite(lo, "Iv.lo")
        _chk_dec_finite(hi, "Iv.hi")
        if lo > hi:
            raise ValueError(f"Empty interval: lo={lo} > hi={hi}")
        self.lo = lo
        self.hi = hi

    def __repr__(self) -> str:
        return f"Iv({self.lo}, {self.hi})"

    def __add__(self, other: "Iv") -> "Iv":
        return Iv(CTX_DN.add(self.lo, other.lo), CTX_UP.add(self.hi, other.hi))

    def __sub__(self, other: "Iv") -> "Iv":
        return Iv(CTX_DN.subtract(self.lo, other.hi), CTX_UP.subtract(self.hi, other.lo))

    def __neg__(self) -> "Iv":
        return Iv(self.hi.copy_negate(), self.lo.copy_negate())

    def __mul__(self, other: "Iv") -> "Iv":
        a, b = self.lo, self.hi
        c, d = other.lo, other.hi
        if a >= D0 and c >= D0:
            return Iv(CTX_DN.multiply(a, c), CTX_UP.multiply(b, d))
        lo = min(
            CTX_DN.multiply(a, c),
            CTX_DN.multiply(a, d),
            CTX_DN.multiply(b, c),
            CTX_DN.multiply(b, d),
        )
        hi = max(
            CTX_UP.multiply(a, c),
            CTX_UP.multiply(a, d),
            CTX_UP.multiply(b, c),
            CTX_UP.multiply(b, d),
        )
        return Iv(lo, hi)

    def __truediv__(self, other: "Iv") -> "Iv":
        c, d = other.lo, other.hi
        if c <= D0 <= d:
            raise ValueError(f"Interval division across zero: [{c}, {d}]")
        a, b = self.lo, self.hi
        if a >= D0 and c > D0:
            return Iv(CTX_DN.divide(a, d), CTX_UP.divide(b, c))
        lo = min(
            CTX_DN.divide(a, c),
            CTX_DN.divide(a, d),
            CTX_DN.divide(b, c),
            CTX_DN.divide(b, d),
        )
        hi = max(
            CTX_UP.divide(a, c),
            CTX_UP.divide(a, d),
            CTX_UP.divide(b, c),
            CTX_UP.divide(b, d),
        )
        return Iv(lo, hi)


def iv_int(n: int) -> Iv:
    d = Decimal(n)
    return Iv(d, d)


def iv_rat(num: int, den: int) -> Iv:
    if den <= 0:
        raise ValueError(f"Non-positive denominator: {num}/{den}")
    dn = Decimal(num)
    dd = Decimal(den)
    return Iv(CTX_DN.divide(dn, dd), CTX_UP.divide(dn, dd))


def iv_sq(x: Iv) -> Iv:
    if x.lo >= D0:
        return Iv(CTX_DN.multiply(x.lo, x.lo), CTX_UP.multiply(x.hi, x.hi))
    if x.hi <= D0:
        return Iv(CTX_DN.multiply(x.hi, x.hi), CTX_UP.multiply(x.lo, x.lo))
    neg_lo = x.lo.copy_negate()
    m = x.hi if x.hi >= neg_lo else neg_lo
    return Iv(D0, CTX_UP.multiply(m, m))


def sqrt_dn(v: Decimal) -> Decimal:
    """Strictly verified lower bound on sqrt(v) for v >= 0: UP(lo*lo) <= v."""
    if v < D0:
        raise ValueError(f"sqrt_dn domain error: {v}")
    if v == D0:
        return D0
    lo = CTX_DN.sqrt(v)
    while CTX_UP.multiply(lo, lo) > v:
        lo = CTX_DN.next_minus(lo)
    if lo < D0:
        lo = D0
    if CTX_UP.multiply(lo, lo) > v:
        raise ValueError("sqrt_dn postcondition failed")
    return lo


def sqrt_up(v: Decimal) -> Decimal:
    """Strictly verified upper bound on sqrt(v) for v >= 0: DN(hi*hi) >= v."""
    if v < D0:
        raise ValueError(f"sqrt_up domain error: {v}")
    if v == D0:
        return D0
    hi = CTX_UP.sqrt(v)
    while CTX_DN.multiply(hi, hi) < v:
        hi = CTX_UP.next_plus(hi)
    if CTX_DN.multiply(hi, hi) < v:
        raise ValueError("sqrt_up postcondition failed")
    return hi


def iv_sqrt(x: Iv) -> Iv:
    if x.lo < D0:
        raise ValueError(f"iv_sqrt domain error: {x}")
    return Iv(sqrt_dn(x.lo), sqrt_up(x.hi))


def _cbrt_seed(v: Decimal) -> Decimal:
    """Newton seed for cube root of v > 0 (seed only; verified strictly below)."""
    # Scale v into [1, 1000) via exponent multiple of 3 for fast float seed
    adj = v.adjusted()
    q3, rem = divmod(adj, 3)
    scaled = v.scaleb(-3 * q3)
    y = Decimal(f"{float(scaled) ** (1.0 / 3.0):.17g}").scaleb(q3)
    # 5 Newton steps in high precision (quadratically converges > 110 digits)
    for _ in range(6):
        y2 = CTX_DN.multiply(y, y)
        y = CTX_DN.divide(CTX_DN.add(CTX_DN.multiply(D2, y), CTX_DN.divide(v, y2)), D3)
    return y


def _cube_up(y: Decimal) -> Decimal:
    return CTX_UP.multiply(CTX_UP.multiply(y, y), y)


def _cube_dn(y: Decimal) -> Decimal:
    return CTX_DN.multiply(CTX_DN.multiply(y, y), y)


def cbrt_dn(v: Decimal) -> Decimal:
    """Strictly verified lower bound on v^(1/3) for v > 0: UP(lo^3) <= v."""
    if v <= D0:
        raise ValueError(f"cbrt_dn domain error: {v}")
    lo = _cbrt_seed(v)
    # Step down if above, or nudge upward while safely below
    while _cube_up(lo) > v:
        lo = CTX_DN.next_minus(lo)
    # One-sided tighten at most a few ULPs
    for _ in range(4):
        nxt = CTX_UP.next_plus(lo)
        if _cube_up(nxt) <= v:
            lo = nxt
        else:
            break
    if lo <= D0 or _cube_up(lo) > v:
        raise ValueError("cbrt_dn postcondition failed")
    return lo


def cbrt_up(v: Decimal) -> Decimal:
    """Strictly verified upper bound on v^(1/3) for v > 0: DN(hi^3) >= v."""
    if v <= D0:
        raise ValueError(f"cbrt_up domain error: {v}")
    hi = _cbrt_seed(v)
    while _cube_dn(hi) < v:
        hi = CTX_UP.next_plus(hi)
    for _ in range(4):
        prv = CTX_DN.next_minus(hi)
        if prv > D0 and _cube_dn(prv) >= v:
            hi = prv
        else:
            break
    if _cube_dn(hi) < v:
        raise ValueError("cbrt_up postcondition failed")
    return hi


def iv_pow_2_3(x: Iv) -> Iv:
    """Exact directed x^(2/3) = (cbrt(x))^2 for x > 0 using pure Decimal arithmetic."""
    if x.lo <= D0:
        raise ValueError(f"iv_pow_2_3 domain error: {x}")
    lo_c = cbrt_dn(x.lo)
    hi_c = cbrt_up(x.hi)
    return Iv(CTX_DN.multiply(lo_c, lo_c), CTX_UP.multiply(hi_c, hi_c))


def iv_pow_4_3(x: Iv) -> Iv:
    """Exact directed x^(4/3) = x * cbrt(x) for x > 0 using pure Decimal arithmetic."""
    if x.lo <= D0:
        raise ValueError(f"iv_pow_4_3 domain error: {x}")
    lo_c = cbrt_dn(x.lo)
    hi_c = cbrt_up(x.hi)
    return Iv(CTX_DN.multiply(x.lo, lo_c), CTX_UP.multiply(x.hi, hi_c))


def _exp_small_nonneg(u: Decimal) -> tuple[Decimal, Decimal]:
    """
    Strictly directed [lo, hi] enclosing exp(u) for 0 <= u <= 1/8 using ONLY
    pure Decimal +, *, / (all terms >= 0; Lagrange remainder <= 2 * u^{N+1}/(N+1)!
    since for 0 <= u <= 1/8, e^u < 1/(1-u) <= 8/7 < 2).
    """
    if u < D0 or CTX_UP.multiply(u, D8) > D1:
        raise ValueError(f"_exp_small_nonneg out of range: {u}")
    if u == D0:
        return D1, D1
    t_lo = D1
    t_hi = D1
    s_lo = D1
    s_hi = D1
    for j in range(1, 90):
        dj = Decimal(j)
        t_lo = CTX_DN.divide(CTX_DN.multiply(t_lo, u), dj)
        t_hi = CTX_UP.divide(CTX_UP.multiply(t_hi, u), dj)
        s_lo = CTX_DN.add(s_lo, t_lo)
        s_hi = CTX_UP.add(s_hi, t_hi)
        if t_hi < TAIL_TOL:
            rem_hi = CTX_UP.multiply(D2, CTX_UP.divide(CTX_UP.multiply(t_hi, u), Decimal(j + 1)))
            s_hi = CTX_UP.add(s_hi, rem_hi)
            return s_lo, s_hi
    raise ValueError("_exp_small_nonneg failed to converge")


def exp_nonneg_bounds(u: Decimal) -> tuple[Decimal, Decimal]:
    """Strictly directed [lo, hi] enclosing exp(u) for u >= 0 via binary squaring."""
    if u < D0:
        raise ValueError(f"exp_nonneg_bounds domain error: {u}")
    if u == D0:
        return D1, D1
    k = 0
    scale = D1
    while CTX_UP.multiply(u, D8) > scale:
        k += 1
        scale = Decimal(1 << k)
    t_lo = CTX_DN.divide(u, scale)
    t_hi = CTX_UP.divide(u, scale)
    lo, _ = _exp_small_nonneg(t_lo)
    _, hi = _exp_small_nonneg(t_hi)
    for _ in range(k):
        lo = CTX_DN.multiply(lo, lo)
        hi = CTX_UP.multiply(hi, hi)
    return lo, hi


def exp_dn(x: Decimal) -> Decimal:
    if x >= D0:
        return exp_nonneg_bounds(x)[0]
    _, hi_pos = exp_nonneg_bounds(x.copy_negate())
    return CTX_DN.divide(D1, hi_pos)


def exp_up(x: Decimal) -> Decimal:
    if x >= D0:
        return exp_nonneg_bounds(x)[1]
    lo_pos, _ = exp_nonneg_bounds(x.copy_negate())
    return CTX_UP.divide(D1, lo_pos)


def iv_exp(x: Iv) -> Iv:
    return Iv(exp_dn(x.lo), exp_up(x.hi))


def _atanh_nonneg(y_lo: Decimal, y_hi: Decimal) -> tuple[Decimal, Decimal]:
    """
    Strictly directed [lo, hi] enclosing atanh(y) for 0 <= y_lo <= y_hi <= 1/2
    using ONLY pure Decimal +, -, *, / (all terms strictly nonnegative; geometric
    remainder <= y_hi^{2N+1} / ((2N+1) * (1 - y_hi^2))).
    """
    if y_lo < D0 or y_lo > y_hi or CTX_UP.multiply(y_hi, D2) > D1:
        raise ValueError(f"_atanh_nonneg out of range: [{y_lo}, {y_hi}]")
    if y_hi == D0:
        return D0, D0
    y2_lo = CTX_DN.multiply(y_lo, y_lo)
    y2_hi = CTX_UP.multiply(y_hi, y_hi)
    p_lo = y_lo
    p_hi = y_hi
    s_lo = y_lo
    s_hi = y_hi
    for j in range(1, 200):
        denom = Decimal(2 * j + 1)
        p_lo = CTX_DN.multiply(p_lo, y2_lo)
        p_hi = CTX_UP.multiply(p_hi, y2_hi)
        t_lo = CTX_DN.divide(p_lo, denom)
        t_hi = CTX_UP.divide(p_hi, denom)
        s_lo = CTX_DN.add(s_lo, t_lo)
        s_hi = CTX_UP.add(s_hi, t_hi)
        if t_hi < TAIL_TOL:
            nxt_p_hi = CTX_UP.multiply(p_hi, y2_hi)
            one_m_y2_lo = CTX_DN.subtract(D1, y2_hi)
            if one_m_y2_lo <= D0:
                raise ValueError("_atanh_nonneg geometric denominator <= 0")
            rem_hi = CTX_UP.divide(
                CTX_UP.divide(nxt_p_hi, Decimal(2 * j + 3)),
                one_m_y2_lo,
            )
            s_hi = CTX_UP.add(s_hi, rem_hi)
            return s_lo, s_hi
    raise ValueError("_atanh_nonneg failed to converge")


def _compute_ln2() -> Iv:
    """ln(2) = 2 * atanh(1/3), strictly verified via pure Decimal arithmetic."""
    y_lo = CTX_DN.divide(D1, D3)
    y_hi = CTX_UP.divide(D1, D3)
    a_lo, a_hi = _atanh_nonneg(y_lo, y_hi)
    return Iv(CTX_DN.multiply(D2, a_lo), CTX_UP.multiply(D2, a_hi))


def _atan_inv_int(m: int) -> Iv:
    """Strictly directed enclosure of atan(1/m) for integer m >= 5 via alternating series."""
    if m < 5:
        raise ValueError(f"_atan_inv_int requires m >= 5, got {m}")
    dm = Decimal(m)
    m2 = Decimal(m * m)
    # Alternating decreasing terms a_k = 1 / ((2k+1) * m^{2k+1})
    # Even partial sum S_{2K} >= atan(1/m); odd partial sum S_{2K+1} <= atan(1/m).
    p_lo = CTX_DN.divide(D1, dm)
    p_hi = CTX_UP.divide(D1, dm)
    s_lo = p_lo
    s_hi = p_hi
    for k in range(1, 160):
        p_lo = CTX_DN.divide(p_lo, m2)
        p_hi = CTX_UP.divide(p_hi, m2)
        dk = Decimal(2 * k + 1)
        t_lo = CTX_DN.divide(p_lo, dk)
        t_hi = CTX_UP.divide(p_hi, dk)
        if k & 1:
            # Subtracting term: lower bound subtracts t_hi, upper subtracts t_lo
            s_lo = CTX_DN.subtract(s_lo, t_hi)
            s_hi = CTX_UP.subtract(s_hi, t_lo)
            if t_hi < TAIL_TOL:
                # Next term is positive (+a_{k+1}), so s_lo <= atan(1/m) <= s_hi + next_hi
                nxt_hi = CTX_UP.divide(CTX_UP.divide(p_hi, m2), Decimal(2 * k + 3))
                return Iv(s_lo, CTX_UP.add(s_hi, nxt_hi))
        else:
            s_lo = CTX_DN.add(s_lo, t_lo)
            s_hi = CTX_UP.add(s_hi, t_hi)
    raise ValueError(f"_atan_inv_int({m}) failed to converge")


def _compute_pi() -> Iv:
    """pi = 16 * atan(1/5) - 4 * atan(1/239) via Machin's identity."""
    return iv_int(16) * _atan_inv_int(5) - iv_int(4) * _atan_inv_int(239)


LN2_IV = _compute_ln2()
PI_IV = _compute_pi()
E_IV = iv_exp(iv_int(1))
INV_E_IV = iv_int(1) / E_IV
TWO_PI_E_IV = iv_int(2) * PI_IV * E_IV
SQRT2_DEC = sqrt_dn(D2)


def _ln_ge1_bounds(w_lo: Decimal, w_hi: Decimal) -> tuple[Decimal, Decimal]:
    """Strictly directed bounds on ln(w) for 1 <= w_lo <= w_hi <= 2.01."""
    if w_lo < D1 or w_lo > w_hi:
        raise ValueError(f"_ln_ge1_bounds invalid range: [{w_lo}, {w_hi}]")
    if w_hi == D1:
        return D0, D0
    # y = (w - 1) / (w + 1) is strictly increasing in w >= 1, with y in [0, 0.34]
    y_lo = CTX_DN.divide(CTX_DN.subtract(w_lo, D1), CTX_UP.add(w_lo, D1))
    if y_lo < D0:
        y_lo = D0
    y_hi = CTX_UP.divide(CTX_UP.subtract(w_hi, D1), CTX_DN.add(w_hi, D1))
    a_lo, a_hi = _atanh_nonneg(y_lo, y_hi)
    return CTX_DN.multiply(D2, a_lo), CTX_UP.multiply(D2, a_hi)


def ln_point_bounds(v: Decimal) -> tuple[Decimal, Decimal]:
    """Strictly directed [lo, hi] enclosing ln(v) for positive Decimal v in finite IEEE-754 binary64 range (float(v) and float(1/v) finite and positive)."""
    if v <= D0:
        raise ValueError(f"ln domain error: v={v}")
    if v == D1:
        return D0, D0
    if v < D1:
        # ln(v) = -ln(1/v)
        inv_lo = CTX_DN.divide(D1, v)
        inv_hi = CTX_UP.divide(D1, v)
        # Re-use power-of-2 reduction on [inv_lo, inv_hi] >= 1
        m = max(0, int(math.floor(math.log2(float(inv_lo)))))
        while Decimal(1 << (m + 1)) <= inv_lo:
            m += 1
        while m > 0 and Decimal(1 << m) > inv_lo:
            m -= 1
        pow2 = Decimal(1 << m)
        w_lo = CTX_DN.divide(inv_lo, pow2)
        w_hi = CTX_UP.divide(inv_hi, pow2)
        if w_lo < D1:
            w_lo = D1
        if w_hi > Decimal("2.01"):
            # Safe fallback if rounding nudged slightly across 2
            m += 1
            pow2 = Decimal(1 << m)
            w_lo = CTX_DN.divide(inv_lo, pow2)
            w_hi = CTX_UP.divide(inv_hi, pow2)
        # Note: if w_hi >= 1 >= w_lo after nudge, split; normally inv_lo/2^m in [1, 2)
        if w_lo < D1:
            # Extremely close to 2^m; evaluate endpoints separately
            l_lo = _ln_single_gt1(inv_lo)[0]
            l_hi = _ln_single_gt1(inv_hi)[1]
            return l_hi.copy_negate(), l_lo.copy_negate()
        lw_lo, lw_hi = _ln_ge1_bounds(w_lo, w_hi)
        dm = Decimal(m)
        tot_lo = CTX_DN.add(lw_lo, CTX_DN.multiply(dm, LN2_IV.lo))
        tot_hi = CTX_UP.add(lw_hi, CTX_UP.multiply(dm, LN2_IV.hi))
        return tot_hi.copy_negate(), tot_lo.copy_negate()
    return _ln_single_gt1(v)


def _ln_single_gt1(v: Decimal) -> tuple[Decimal, Decimal]:
    if v < D1:
        raise ValueError(f"_ln_single_gt1 requires v >= 1, got {v}")
    if v == D1:
        return D0, D0
    m = max(0, int(math.floor(math.log2(float(v)))))
    while Decimal(1 << (m + 1)) <= v:
        m += 1
    while m > 0 and Decimal(1 << m) > v:
        m -= 1
    pow2 = Decimal(1 << m)
    w_lo = CTX_DN.divide(v, pow2)
    w_hi = CTX_UP.divide(v, pow2)
    if w_lo < D1:
        w_lo = D1
    lw_lo, lw_hi = _ln_ge1_bounds(w_lo, w_hi)
    dm = Decimal(m)
    return (
        CTX_DN.add(lw_lo, CTX_DN.multiply(dm, LN2_IV.lo)),
        CTX_UP.add(lw_hi, CTX_UP.multiply(dm, LN2_IV.hi)),
    )


def iv_ln(x: Iv) -> Iv:
    if x.lo <= D0:
        raise ValueError(f"iv_ln domain error: {x}")
    lo = ln_point_bounds(x.lo)[0]
    hi = ln_point_bounds(x.hi)[1]
    return Iv(lo, hi)


def run_arithmetic_self_tests() -> None:
    """Verify elementary directed functions, including the mpmath#1181 regression."""
    # 1. mpmath#1181 regression: exp(2^-268) must strictly enclose 1 + 2^-268
    # (1 + 2^-268 < exp(2^-268) < 1 + 2^-268 + 2^-535)
    t_small_hi = CTX_UP.divide(D1, Decimal(1 << 268))
    t_small_lo = CTX_DN.divide(D1, Decimal(1 << 268))
    e_s = iv_exp(Iv(t_small_lo, t_small_hi))
    exact_1_plus = Fraction(1, 1) + Fraction(1, 1 << 268)
    if Fraction(e_s.lo) > exact_1_plus or Fraction(e_s.hi) <= exact_1_plus:
        raise ValueError("Self-test failed: mpmath#1181 exp(2^-268) enclosure check")
    # 2. exp(0)=1, ln(1)=0, ln(exp(1)) encloses 1
    e0 = iv_exp(iv_int(0))
    if e0.lo > D1 or e0.hi < D1:
        raise ValueError("Self-test failed: exp(0)")
    l1 = iv_ln(iv_int(1))
    if l1.lo > D0 or l1.hi < D0:
        raise ValueError("Self-test failed: ln(1)")
    le1 = iv_ln(E_IV)
    if le1.lo > D1 or le1.hi < D1:
        raise ValueError("Self-test failed: ln(e) does not enclose 1")
    # 3. pi and e digits sanity
    if not (Decimal("3.14159265358979323846") < PI_IV.lo <= PI_IV.hi < Decimal("3.14159265358979323847")):
        raise ValueError("Self-test failed: pi bounds")
    if not (Decimal("2.71828182845904523536") < E_IV.lo <= E_IV.hi < Decimal("2.71828182845904523537")):
        raise ValueError("Self-test failed: e bounds")
    # 4. cbrt and sqrt exact verification
    c8 = iv_pow_2_3(iv_int(8))
    if c8.lo > D4 or c8.hi < D4:
        raise ValueError("Self-test failed: 8^(2/3)")
    s2 = iv_sqrt(iv_int(2))
    if CTX_UP.multiply(s2.lo, s2.lo) > D2 or CTX_DN.multiply(s2.hi, s2.hi) < D2:
        raise ValueError("Self-test failed: sqrt(2)")
    # 5. Full-precision negation & identity check (guards against default-context 28-digit truncation)
    canc = iv_sqrt(TWO_PI_E_IV) * iv_exp(-(iv_ln(TWO_PI_E_IV) / iv_int(2)))
    if canc.lo > D1 or canc.hi < D1 or CTX_UP.subtract(canc.hi, canc.lo) > Decimal("1e-95"):
        raise ValueError(f"Self-test failed: sqrt(2*pi*e)*exp(-ln(2*pi*e)/2)={canc}")


def _fmt_scaled_decimal(n: int, places: int) -> str:
    scale = 10 ** places
    neg = n < 0
    m = -n if neg else n
    ip, fp = divmod(m, scale)
    return f"{'-' if neg else ''}{ip}.{fp:0{places}d}"


def fmt_iv_outward(x: Iv, places: int = 22) -> str:
    """Format Iv [lo, hi] with exact Fraction outward rounding and round-trip check."""
    fa = Fraction(x.lo)
    fb = Fraction(x.hi)
    if fa > fb:
        raise ValueError(f"Empty interval in fmt_iv_outward: {fa} > {fb}")
    scale = 10 ** places
    fa_sc = fa * scale
    fb_sc = fb * scale
    lo_int = fa_sc.numerator // fa_sc.denominator
    hi_int = -((-fb_sc.numerator) // fb_sc.denominator)
    lo_s = _fmt_scaled_decimal(lo_int, places)
    hi_s = _fmt_scaled_decimal(hi_int, places)
    if Fraction(lo_s) > fa or Fraction(hi_s) < fb or Fraction(lo_s) > Fraction(hi_s):
        raise ValueError(
            f"Outward display rounding invariant violated: [{lo_s}, {hi_s}] does not enclose [{fa}, {fb}]"
        )
    return f"[{lo_s}, {hi_s}]"


def fmt_lb_outward(v: Decimal, places: int = 10) -> str:
    """Format scalar Decimal lower bound strictly downward with exact round-trip check."""
    fv = Fraction(v)
    scale = 10 ** places
    fv_sc = fv * scale
    lo_int = fv_sc.numerator // fv_sc.denominator
    lo_s = _fmt_scaled_decimal(lo_int, places)
    if Fraction(lo_s) > fv:
        raise ValueError(f"Lower-bound display rounding invariant violated: {lo_s} > {fv}")
    return lo_s


def parse_iv_rat(text: str) -> Iv:
    if not isinstance(text, str):
        raise ValueError(f"Expected exact rational string, got {type(text).__name__}")
    s = text.strip()
    if "/" in s:
        parts = s.split("/")
        if len(parts) != 2:
            raise ValueError(f"Malformed rational: {text!r}")
        num, den = int(parts[0].strip()), int(parts[1].strip())
        if den <= 0:
            raise ValueError(f"Non-positive denominator: {text!r}")
        return iv_rat(num, den)
    return iv_int(int(s))


def chk_gt(a: Iv, b: Iv, msg: str) -> None:
    if not (a.lo > b.hi):
        raise ValueError(f"STDLIB VERIFY FAIL [{msg}]: [{a.lo}, {a.hi}] not > [{b.lo}, {b.hi}]")


def chk_ge(a: Iv, b: Iv, msg: str) -> None:
    if not (a.lo >= b.hi):
        raise ValueError(f"STDLIB VERIFY FAIL [{msg}]: [{a.lo}, {a.hi}] not >= [{b.lo}, {b.hi}]")


def chk_lt(a: Iv, b: Iv, msg: str) -> None:
    if not (a.hi < b.lo):
        raise ValueError(f"STDLIB VERIFY FAIL [{msg}]: [{a.lo}, {a.hi}] not < [{b.lo}, {b.hi}]")


def K_pt(q: Iv, x: Iv, param: Iv) -> Iv:
    """Evaluate K_param(q, x) = x^(-4) + 2*param*((2-q^2)/q^2)*x^(-2) + param^2."""
    one = iv_int(1)
    two = iv_int(2)
    q2 = q * q
    xm2 = one / (x * x)
    rf = (two - q2) / q2
    return xm2 * xm2 + two * param * rf * xm2 + param * param


def delta_monotone_lb_box(qa: Iv, qb: Iv, xa: Iv, xb: Iv, p: dict):
    """
    Sound lower bound on Delta(q, x) = Phi_lb(q, x) - u_v - w1 * h_hi(q, x)^2
    over the 2D rectangle [qa, qb] x [xa, xb] subset (0, 1] x (0, infty),
    using exact componentwise monotonicity of every subexpression.
    """
    one = iv_int(1)
    two = iv_int(2)
    three = iv_int(3)

    xa2 = xa * xa
    xa4 = xa2 * xa2
    qb2 = qb * qb
    rf_min = (two - qb2) / qb2
    if not (rf_min.lo > D0):
        return None
    rf_min_23 = iv_pow_2_3(rf_min)

    qa2 = qa * qa
    xb2 = xb * xb
    rf_max = (two - qa2) / qa2
    nu_xb2 = p["nu"] * xb2
    y_max = iv_sqrt(one + two * p["nu"] * rf_max * xb2 + nu_xb2 * nu_xb2)
    if not (y_max.lo > D1):
        return None
    phi_pole_lo = xa4 * (two * y_max - one) / (y_max * y_max)
    phi_lb_lo = p["a0"] * xa4 + two * p["a1"] * xa2 + three * p["a2"] * rf_min_23 + p["ap"] * phi_pole_lo

    qb_43 = iv_pow_4_3(qb)
    km_max = K_pt(qa, xa, p["mu"])

    kl_min = K_pt(qb, xb, p["lam"])
    kl_max = K_pt(qa, xa, p["lam"])
    uv_lo = iv_sqrt(kl_min)
    uv_hi = iv_sqrt(kl_max)
    u2v2_hi = two * rf_max / xa2 + two * p["lam"]
    q_lam_lo = two * iv_sqrt(uv_lo) / iv_sqrt(u2v2_hi + two * uv_hi)
    if not (q_lam_lo.lo > D0):
        return None
    el_lo_min = (three * q_lam_lo * q_lam_lo / (one + two * q_lam_lo)) / uv_hi

    h_hi_ub = qb_43 * xb2 - p["C"] * el_lo_min - p["D"] / km_max + p["b1"]
    if not (h_hi_ub.lo > D0):
        return None
    return phi_lb_lo - p["u_v"] - p["w1"] * (h_hi_ub * h_hi_ub)


def certify_2d_monotone(q_lo: Iv, q_hi: Iv, x_lo: Iv, x_hi: Iv, p: dict, label: str,
                        max_depth: int = 24, max_boxes: int = 80000):
    two = iv_int(2)
    work = [(q_lo, q_hi, x_lo, x_hi, 0)]
    certified = 0
    min_lb = None
    while work:
        if certified > max_boxes:
            raise ValueError(f"STDLIB VERIFY FAIL [{label}]: exceeded max_boxes={max_boxes}")
        qa, qb, xa, xb, depth = work.pop()
        lb = delta_monotone_lb_box(qa, qb, xa, xb, p)
        if lb is not None and (lb.lo > D0):
            certified += 1
            if min_lb is None or lb.lo < min_lb:
                min_lb = lb.lo
        else:
            if depth >= max_depth:
                raise ValueError(
                    f"STDLIB VERIFY FAIL [{label}]: max_depth={max_depth} hit on q=[{qa.lo},{qb.hi}], x=[{xa.lo},{xb.hi}], lb={lb}"
                )
            dq = float(CTX_UP.subtract(qb.hi, qa.lo))
            dlogx = math.log(float(xb.hi) / float(xa.lo))
            if dq > 0.1 and dlogx > 0.2:
                qm = (qa + qb) / two
                xm = iv_sqrt(xa * xb)
                work.append((qm, qb, xm, xb, depth + 1))
                work.append((qm, qb, xa, xm, depth + 1))
                work.append((qa, qm, xm, xb, depth + 1))
                work.append((qa, qm, xa, xm, depth + 1))
            elif dq >= 0.4 * dlogx:
                qm = (qa + qb) / two
                work.append((qm, qb, xa, xb, depth + 1))
                work.append((qa, qm, xa, xb, depth + 1))
            else:
                xm = iv_sqrt(xa * xb)
                work.append((qa, qb, xm, xb, depth + 1))
                work.append((qa, qb, xa, xm, depth + 1))
    return certified, min_lb


def eval_psi_iv(r: Iv, p: dict, alpha: Iv, d0: Iv, d1: Iv, d2: Iv) -> Iv:
    one = iv_int(1)
    rm1 = r - one
    return (
        r * iv_ln(r)
        - p["C"] * rm1 * iv_ln(r + p["lam"])
        + p["D"] * rm1 / (r + p["mu"])
        - alpha * p["ap"] * r / (r + p["nu"])
        + d2 * iv_sq(r) + d1 * r + d0
    )


def eval_psi_deriv_iv(r: Iv, p: dict, alpha: Iv, d1: Iv, d2: Iv) -> Iv:
    one = iv_int(1)
    two = iv_int(2)
    r_lam = r + p["lam"]
    r_mu = r + p["mu"]
    r_nu = r + p["nu"]
    return (
        iv_ln(r) + one
        - p["C"] * iv_ln(r_lam)
        - p["C"] * (r - one) / r_lam
        + p["D"] * (p["mu"] + one) / iv_sq(r_mu)
        - alpha * p["ap"] * p["nu"] / iv_sq(r_nu)
        + two * d2 * r + d1
    )


def eval_psi_mvt_box(ra: Iv, rb: Iv, p: dict, alpha: Iv, d0: Iv, d1: Iv, d2: Iv) -> Iv:
    """Mean Value Theorem centered-form enclosure intersected with direct evaluation."""
    r_box = Iv(ra.lo, rb.hi)
    mid = (ra + rb) / iv_int(2)
    delta = Iv(CTX_DN.subtract(ra.lo, mid.hi), CTX_UP.subtract(rb.hi, mid.lo))
    enc_mvt = eval_psi_iv(mid, p, alpha, d0, d1, d2) + eval_psi_deriv_iv(r_box, p, alpha, d1, d2) * delta
    enc_dir = eval_psi_iv(r_box, p, alpha, d0, d1, d2)
    lo = enc_mvt.lo if enc_mvt.lo >= enc_dir.lo else enc_dir.lo
    hi = enc_mvt.hi if enc_mvt.hi <= enc_dir.hi else enc_dir.hi
    if lo > hi:
        raise ValueError(f"Empty enclosure intersection on [{ra.lo}, {rb.hi}]")
    return Iv(lo, hi)


def certify_1d_trisect(left: Iv, right: Iv, threshold: Iv, p: dict, alpha: Iv,
                       d0: Iv, d1: Iv, d2: Iv, label: str, max_depth: int = 24, max_boxes: int = 80000):
    three = iv_int(3)
    two = iv_int(2)
    work = [(left, right, 0)]
    certified = 0
    min_lb = None
    while work:
        if certified > max_boxes:
            raise ValueError(f"STDLIB VERIFY FAIL [{label}]: exceeded max_boxes={max_boxes}")
        a, b, depth = work.pop()
        enc = eval_psi_mvt_box(a, b, p, alpha, d0, d1, d2)
        if enc.lo > threshold.hi:
            certified += 1
            if min_lb is None or enc.lo < min_lb:
                min_lb = enc.lo
        else:
            if depth >= max_depth:
                raise ValueError(f"STDLIB VERIFY FAIL [{label}]: max_depth={max_depth} hit on [{a.lo},{b.hi}], enc={enc}")
            p1 = (two * a + b) / three
            p2 = (a + two * b) / three
            work.append((p2, b, depth + 1))
            work.append((p1, p2, depth + 1))
            work.append((a, p1, depth + 1))
    return certified, min_lb


def verify_branch(branch: dict, tag: str, expected_poinc: int, expected_hdeg: int) -> dict:
    zero = iv_int(0)
    one = iv_int(1)
    two = iv_int(2)
    three = iv_int(3)
    four = iv_int(4)

    raw_poinc = branch["poincare_constant"]
    raw_hdeg = branch["hermite_min_degree"]
    if type(raw_poinc) is not int or raw_poinc != expected_poinc:
        raise ValueError(
            f"STDLIB VERIFY FAIL [{tag}]: poincare_constant must be exact int {expected_poinc}, got {raw_poinc!r}"
        )
    if type(raw_hdeg) is not int or raw_hdeg != expected_hdeg:
        raise ValueError(
            f"STDLIB VERIFY FAIL [{tag}]: hermite_min_degree must be exact int {expected_hdeg}, got {raw_hdeg!r}"
        )
    poinc = iv_int(raw_poinc)
    hdeg = iv_int(raw_hdeg)
    p = {k: parse_iv_rat(v) for k, v in branch["parameters"].items()}
    c0_cert = parse_iv_rat(branch["c0"])
    d2d = {k: parse_iv_rat(v) for k, v in branch["domain_2d"].items()}
    d1d = {k: parse_iv_rat(v) for k, v in branch["domain_1d"].items()}

    # Structural parameter checks
    chk_gt(poinc, zero, f"{tag}: poinc > 0")
    chk_gt(hdeg, zero, f"{tag}: hdeg > 0")
    chk_gt(p["w1"], zero, f"{tag}: w1 > 0")
    chk_gt(p["a0"], p["w1"], f"{tag}: a0 > w1")
    chk_ge(p["a1"], zero, f"{tag}: a1 >= 0")
    chk_gt(p["a2"], zero, f"{tag}: a2 > 0")
    chk_ge(p["ap"], zero, f"{tag}: ap >= 0")
    chk_gt(p["nu"], zero, f"{tag}: nu > 0")
    chk_ge(p["C"], zero, f"{tag}: C >= 0")
    chk_ge(one, p["C"], f"{tag}: C <= 1")
    chk_gt(p["lam"], zero, f"{tag}: lam > 0")
    chk_ge(p["D"], zero, f"{tag}: D >= 0")
    chk_gt(p["mu"], zero, f"{tag}: mu > 0")
    chk_gt(p["b1"], zero, f"{tag}: b1 > 0")
    chk_ge(p["u_v"], zero, f"{tag}: u_v >= 0")
    chk_gt(p["eta"], zero, f"{tag}: eta > 0")
    chk_ge(p["x0"], zero, f"{tag}: x0 >= 0")

    h_floor = p["b1"] - p["C"] / p["lam"] - p["D"] / iv_sq(p["mu"])
    chk_gt(h_floor, zero, f"{tag}: h_floor > 0")
    chk_gt(three * p["a2"], p["u_v"] + p["w1"] * iv_sq(p["b1"]), f"{tag}: 3*a2 > u_v + w1*b1^2")

    q_small, x_min, x_max = d2d["q_small"], d2d["x_min"], d2d["x_max"]
    r_min, r_max = d1d["r_min"], d1d["r_max"]
    chk_gt(q_small, zero, f"{tag}: q_small > 0")
    chk_lt(q_small, one, f"{tag}: q_small < 1")
    chk_gt(x_min, zero, f"{tag}: x_min > 0")
    chk_lt(x_min, x_max, f"{tag}: x_min < x_max")
    chk_gt(r_min, zero, f"{tag}: r_min > 0")
    chk_lt(r_min, INV_E_IV, f"{tag}: r_min < 1/e")
    chk_ge(r_max, one, f"{tag}: r_max >= 1")
    chk_lt(r_min, r_max, f"{tag}: r_min < r_max")

    # 2D Tail 1: 0 < x <= x_min
    chk_gt(three * p["a2"] - p["u_v"] - p["w1"] * iv_sq(x_min * x_min + p["b1"]), zero, f"{tag}: 2D Tail 1")

    # 2D Tail 2: x >= x_max
    y0 = x_max * x_max
    qa_c = p["a0"] - p["w1"]
    qb_c = two * p["a1"] - two * p["w1"] * p["b1"]
    qc_c = three * p["a2"] - p["u_v"] - p["w1"] * iv_sq(p["b1"])
    chk_gt(qa_c * y0 * y0 + qb_c * y0 + qc_c, zero, f"{tag}: 2D Tail 2 value")
    chk_gt(two * qa_c * y0 + qb_c, zero, f"{tag}: 2D Tail 2 deriv")

    # 2D Tail 3: 0 < q <= q_small, x <= x_max
    rf_qsm = (two - q_small * q_small) / (q_small * q_small)
    qsm_43 = iv_pow_4_3(q_small)
    t3 = three * p["a2"] * iv_pow_2_3(rf_qsm) - p["u_v"] - p["w1"] * iv_sq(qsm_43 * y0 + p["b1"])
    chk_gt(t3, zero, f"{tag}: 2D Tail 3")

    # 2D Core [q_small, 1] x [x_min, x_max]
    boxes_2d, min_2d = certify_2d_monotone(q_small, one, x_min, x_max, p, f"{tag}: 2D core")

    # 1D psi(r) > c0_cert on (0, infty)
    alpha = one / (four * poinc * p["eta"] * p["w1"])
    A = one / (two * (hdeg + p["x0"]))
    q_coeff = poinc * p["u_v"] * alpha - A - p["eta"]
    d2 = p["b1"] - alpha * p["a2"] + q_coeff
    d1 = -p["b1"] - alpha * p["a1"] - two * q_coeff - p["c1"]
    d0 = -alpha * p["a0"] + q_coeff + p["c1"]
    chk_gt(d2, zero, f"{tag}: d2 > 0")

    # 1D Left tail (0, r_min]
    rlogr_lb = r_min * iv_ln(r_min)
    r_box = Iv(D0, r_min.hi)
    rm1_box = r_box - one
    psi_left = (
        rlogr_lb
        - p["C"] * rm1_box * iv_ln(r_box + p["lam"])
        + p["D"] * rm1_box / (r_box + p["mu"])
        - alpha * p["ap"] * r_box / (r_box + p["nu"])
        + d2 * iv_sq(r_box) + d1 * r_box + d0
    )
    chk_gt(psi_left, c0_cert, f"{tag}: 1D left tail")

    # 1D Core [r_min, r_max]
    boxes_1d, min_1d = certify_1d_trisect(r_min, r_max, c0_cert, p, alpha, d0, d1, d2, f"{tag}: 1D core")

    # 1D Right tail [r_max, infty)
    c_tail = d0 + p["C"] * iv_ln(r_max + p["lam"]) - p["C"] * p["lam"] - alpha * p["ap"]
    chk_gt(d2 * r_max * r_max + d1 * r_max + c_tail, c0_cert, f"{tag}: 1D right tail val")
    chk_gt(two * d2 * r_max + d1, zero, f"{tag}: 1D right tail deriv")

    c_val = iv_ln(TWO_PI_E_IV) / two - iv_ln(one + p["x0"] / hdeg) / two + A * p["x0"] + c0_cert
    L_val = iv_exp(-c_val)
    pi_cancel = iv_sqrt(one + p["x0"] / hdeg) * iv_exp(-A * p["x0"] - c0_cert)
    direct = iv_sqrt(TWO_PI_E_IV) * L_val
    if pi_cancel.hi < direct.lo or direct.hi < pi_cancel.lo:
        raise ValueError(f"STDLIB VERIFY FAIL [{tag}]: pi-cancelled vs direct disjoint")

    return {
        "h_floor": h_floor,
        "boxes_2d": boxes_2d,
        "min_2d": min_2d,
        "boxes_1d": boxes_1d,
        "min_1d": min_1d,
        "c_val": c_val,
        "L_val": L_val,
        "pi_cancel": pi_cancel,
        "direct": direct,
    }


def verify_certificate(cert_path: str, verbose: bool = True) -> dict:
    t0 = time.perf_counter()
    run_arithmetic_self_tests()

    def forbid_float(tok: str):
        raise ValueError(f"Disallowed JSON float token: {tok}")

    def forbid_constant(tok: str):
        raise ValueError(f"Disallowed JSON non-finite constant: {tok}")

    def forbid_dup_keys(pairs):
        out = {}
        for k, v in pairs:
            if k in out:
                raise ValueError(f"Duplicate JSON object key: {k!r}")
            out[k] = v
        return out

    with open(cert_path, "r", encoding="utf-8") as fh:
        data = json.load(
            fh,
            parse_float=forbid_float,
            parse_constant=forbid_constant,
            object_pairs_hook=forbid_dup_keys,
        )
    if not isinstance(data, dict):
        raise ValueError("Top-level certificate JSON must be an object")

    zero, one, two = iv_int(0), iv_int(1), iv_int(2)
    claims = {k: parse_iv_rat(v) for k, v in data["claimed_bounds"].items()}
    bp = {k: parse_iv_rat(v) for k, v in data["bridge_parameters"].items()}

    chk_gt(bp["t1"], zero, "bridge t1 > 0")
    chk_lt(bp["t1"], bp["t2"], "bridge t1 < t2")
    chk_ge(one, bp["t2"], "bridge t2 <= 1")
    chk_gt(bp["alpha1"], zero, "bridge alpha1 > 0")
    chk_gt(bp["beta1"], zero, "bridge beta1 > 0")
    chk_lt(bp["beta1"], one, "bridge beta1 < 1")

    m1 = (one + one / bp["alpha1"]) * (one + bp["t1"] / bp["beta1"]) * iv_sqrt(iv_sq(bp["alpha1"]) + iv_sq(bp["beta1"]))
    m2 = two * iv_sqrt(one + iv_sq(bp["t2"]))
    p_exp = iv_ln(m2 / m1) / iv_ln(bp["t2"] / bp["t1"])
    chk_gt(p_exp, zero, "bridge p > 0")
    chk_lt(p_exp, one, "bridge p < 1")

    k_left = m1 / (one + bp["t1"])
    k_right = m2 / (one + bp["t2"])
    k_mid = iv_exp(iv_ln(m1) - p_exp * iv_ln(bp["t1"]) + p_exp * iv_ln(p_exp) + (one - p_exp) * iv_ln(one - p_exp))
    kappa_star = Iv(max(k_left.lo, k_mid.lo, k_right.lo), max(k_left.hi, k_mid.hi, k_right.hi))

    gen = verify_branch(data["general_certificate"], "GENERAL_C20b", expected_poinc=1, expected_hdeg=2)
    evn = verify_branch(data["even_certificate"], "EVEN_Lsym", expected_poinc=2, expected_hdeg=3)

    L_peak_even = E_IV * evn["L_val"]
    C_70_cancel = kappa_star * evn["pi_cancel"]
    C_70_direct = kappa_star * evn["direct"]
    C_RBM_gen_cancel = kappa_star * gen["pi_cancel"]
    C_RBM_gen_direct = kappa_star * gen["direct"]
    # Informational check: same RBM bridge paired with OpenAI (Oct 5, 2026) sharp C_20b <= 1/e
    C_RBM_with_inv_e = kappa_star * iv_sqrt(TWO_PI_E_IV) * INV_E_IV

    chk_gt(gen["c_val"], claims["c_a_lower"], "c_a > c_a_lower")
    chk_lt(gen["L_val"], claims["C_20b_upper"], "C_20b < C_20b_upper")
    chk_gt(evn["c_val"], claims["c_e_lower"], "c_e > c_e_lower")
    chk_lt(evn["L_val"], claims["L_sym_upper"], "L_sym < L_sym_upper")
    chk_lt(L_peak_even, claims["L_peak_even_upper"], "L_peak_even < L_peak_even_upper")
    chk_lt(L_peak_even, one, "L_peak_even < 1")
    chk_lt(claims["L_peak_even_upper"], one, "L_peak_even_upper < 1")
    chk_lt(kappa_star, claims["kappa_star_upper"], "kappa_* < kappa_star_upper")
    chk_lt(C_70_cancel, claims["C_70_upper"], "C_70 (cancel) < C_70_upper")
    chk_lt(C_70_direct, claims["C_70_upper"], "C_70 (direct) < C_70_upper")
    chk_lt(C_RBM_gen_cancel, claims["C_RBM_gen_upper"], "C_RBM_gen (cancel) < C_RBM_gen_upper")
    chk_lt(C_RBM_gen_direct, claims["C_RBM_gen_upper"], "C_RBM_gen (direct) < C_RBM_gen_upper")

    elapsed = time.perf_counter() - t0
    raw_claims = data["claimed_bounds"]
    fmt = lambda x: fmt_iv_outward(x, places=22)
    c_a_enc = fmt(gen["c_val"])
    c20b_ub_enc = fmt(gen["L_val"])
    c_e_enc = fmt(evn["c_val"])
    lsym_ub_enc = fmt(evn["L_val"])
    lpeak_ub_enc = fmt(L_peak_even)
    kstar_enc = fmt(kappa_star)
    c70_ub_enc = fmt(C_70_cancel)
    crbm_ub_enc = fmt(C_RBM_gen_cancel)
    crbm_inve_enc = fmt(C_RBM_with_inv_e)
    if verbose:
        print("=" * 84)
        print("Pure-Stdlib Directed Decimal Interval Verifier (L_sym / C_70 / C_20b / RBM)")
        print("=" * 84)
        print(f"Certificate                  : {cert_path}")
        print(f"Precision                    : {PREC} decimal digits (strict ROUND_FLOOR/ROUND_CEILING four-op arithmetic)")
        print(f"[EVEN L_sym]                 : (p_P=2, d_H=3) 2D core = {evn['boxes_2d']} monotone boxes (min_lo >= {fmt_lb_outward(evn['min_2d'], 10)}), "
              f"1D core = {evn['boxes_1d']} MVT boxes, h_floor >= {fmt_lb_outward(evn['h_floor'].lo, 8)} > 0 [PASS]")
        print(f"  entropy lb expr c_e        : in {c_e_enc}  > {raw_claims['c_e_lower']}  [PASS]")
        print(f"  L_sym <= upper-bound expr  : in {lsym_ub_enc}  < {raw_claims['L_sym_upper']}  [PASS]")
        print(f"  L_peak_even <= e*ub_expr   : in {lpeak_ub_enc}  < {raw_claims['L_peak_even_upper']}  (< 1) [PASS]")
        print(f"[GENERAL C_20b (indep.)]     : (p_P=1, d_H=2) 2D core = {gen['boxes_2d']} monotone boxes (min_lo >= {fmt_lb_outward(gen['min_2d'], 10)}), "
              f"1D core = {gen['boxes_1d']} MVT boxes, h_floor >= {fmt_lb_outward(gen['h_floor'].lo, 8)} > 0 [PASS]")
        print(f"  entropy lb expr c_a        : in {c_a_enc}  > {raw_claims['c_a_lower']}  [PASS]")
        print(f"  C_20b <= upper-bound expr  : in {c20b_ub_enc}  < {raw_claims['C_20b_upper']}  [PASS]")
        print(f"[BRIDGE & RBM]               : kappa_* expr in {kstar_enc}  < {raw_claims['kappa_star_upper']}  [PASS]")
        print(f"  C_70 <= upper-bound expr   : in {c70_ub_enc}  < {raw_claims['C_70_upper']}  [PASS]")
        print(f"  C_RBM^gen <= ub_expr       : in {crbm_ub_enc}  < {raw_claims['C_RBM_gen_upper']}  [PASS]")
        print(f"  (Bridge + C_20b<=1/e note) : in {crbm_inve_enc}")
        print(f"Elapsed                      : {elapsed:.3f} s")
        print("Note                         : Intervals enclose computed bound expressions (not two-sided bounds on constants);")
        print("                               universal theorem conclusions rely on the analytic reductions in PROOF.md.")
        print("STATUS                       : ALL NUMERICAL CERTIFICATE CHECKS PASSED (EXIT 0)")
    return {
        "elapsed_s": elapsed,
        "c_a_lb_enclosure": c_a_enc,
        "C_20b_ub_enclosure": c20b_ub_enc,
        "c_e_lb_enclosure": c_e_enc,
        "L_sym_ub_enclosure": lsym_ub_enc,
        "L_peak_even_ub_enclosure": lpeak_ub_enc,
        "kappa_star_enclosure": kstar_enc,
        "C_70_ub_enclosure": c70_ub_enc,
        "C_RBM_gen_ub_enclosure": crbm_ub_enc,
        "C_RBM_with_inv_e_enclosure": crbm_inve_enc,
    }


if __name__ == "__main__":
    default_cert = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "certificate", "certificate_c20b.json")
    path = sys.argv[1] if len(sys.argv) > 1 else default_cert
    verify_certificate(path, verbose=True)
