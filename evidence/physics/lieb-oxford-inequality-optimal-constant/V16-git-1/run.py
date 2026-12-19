#!/usr/bin/env python3
"""Exact integer/rational certificate for the 3D Lieb-Oxford constant C_LO.

Runs under `python3 -I run.py` using only Python standard-library integers and
exact `fractions.Fraction` (zero floating-point operations or float literals).
Prints a single JSON line `{"interval": ["<lo>", "<hi>"]}` at the end.
"""

import json
import math
from fractions import Fraction

# ---------------------------------------------------------------------------
# 1. Exact integer & rational primitives (zero floats anywhere)
# ---------------------------------------------------------------------------

def icbrt_floor(n: int) -> int:
    if n < 0:
        raise ValueError("negative icbrt")
    if n == 0:
        return 0
    lo = 0
    hi = 1 << ((n.bit_length() + 2) // 3 + 1)
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if mid * mid * mid <= n:
            lo = mid
        else:
            hi = mid - 1
    assert lo * lo * lo <= n < (lo + 1) * (lo + 1) * (lo + 1)
    return lo


def sqrt_lo(x: Fraction, scale: int = 10**12) -> Fraction:
    assert x >= 0
    if x == 0:
        return Fraction(0)
    # floor(sqrt(x * scale^2)) / scale
    n = (x.numerator * scale * scale) // x.denominator
    r = math.isqrt(n)
    res = Fraction(r, scale)
    assert res * res <= x
    return res


def sqrt_hi(x: Fraction, scale: int = 10**12) -> Fraction:
    assert x >= 0
    if x == 0:
        return Fraction(0)
    n = (x.numerator * scale * scale + x.denominator - 1) // x.denominator
    r = math.isqrt(n)
    if r * r < n:
        r += 1
    res = Fraction(r, scale)
    assert res * res >= x
    return res


def cbrt_lo(x: Fraction, scale: int = 10**9) -> Fraction:
    assert x >= 0
    if x == 0:
        return Fraction(0)
    n = (x.numerator * (scale**3)) // x.denominator
    r = icbrt_floor(n)
    res = Fraction(r, scale)
    assert res**3 <= x
    return res


def cbrt_hi(x: Fraction, scale: int = 10**9) -> Fraction:
    assert x >= 0
    if x == 0:
        return Fraction(0)
    n = (x.numerator * (scale**3) + x.denominator - 1) // x.denominator
    r = icbrt_floor(n)
    if r**3 < n:
        r += 1
    res = Fraction(r, scale)
    assert res**3 >= x
    return res


def exp_lo(x: Fraction, terms: int = 36) -> Fraction:
    """Strict lower bound on exp(x) for x >= 0 via truncated Taylor series."""
    assert x >= 0
    total = Fraction(1)
    term = Fraction(1)
    for k in range(1, terms + 1):
        term = term * x / k
        total += term
    return total


def log_hi(a: Fraction, bits: int = 44) -> Fraction:
    """Certified rational upper bound L >= log(a) for a >= 1, checked via a <= exp_lo(L)."""
    assert a >= 1
    if a == 1:
        return Fraction(0)
    lo = Fraction(0)
    hi = Fraction(1)
    while exp_lo(hi, 36) < a:
        hi *= 2
    for _ in range(bits):
        mid = (lo + hi) / 2
        if exp_lo(mid, 36) >= a:
            hi = mid
        else:
            lo = mid
    assert exp_lo(hi, 36) >= a
    return hi


def poly_eval(p, x: Fraction) -> Fraction:
    v = Fraction(0)
    for c in reversed(p):
        v = v * x + c
    return v


def poly_add(a, b):
    n = max(len(a), len(b))
    out = [Fraction(0)] * n
    for i, c in enumerate(a):
        out[i] += c
    for i, c in enumerate(b):
        out[i] += c
    return out


def poly_mul(a, b):
    out = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, ca in enumerate(a):
        if ca == 0:
            continue
        for j, cb in enumerate(b):
            if cb != 0:
                out[i + j] += ca * cb
    return out


def poly_int(p):
    out = [Fraction(0)] * (len(p) + 1)
    for i, c in enumerate(p):
        out[i + 1] = c / (i + 1)
    return out


def poly_div_linear(p, root: Fraction):
    """Exact synthetic division of p(x) by (x - root), asserting zero remainder."""
    q = [Fraction(0)] * (len(p) - 1)
    rem = Fraction(0)
    for i in range(len(p) - 1, -1, -1):
        val = p[i] + rem
        if i > 0:
            q[i - 1] = val
            rem = val * root
        else:
            assert val == 0
    return q


def mobius_nonneg(p, a: Fraction, b: Fraction) -> bool:
    """Certify p(x) >= 0 on [a, b] via x = (a + b*t)/(1 + t), t >= 0."""
    deg = len(p) - 1
    res = [Fraction(0)] * (deg + 1)
    lin_ab = [a, b]
    lin_11 = [Fraction(1), Fraction(1)]
    pow_ab = [[Fraction(1)]]
    pow_11 = [[Fraction(1)]]
    for _ in range(deg):
        pow_ab.append(poly_mul(pow_ab[-1], lin_ab))
        pow_11.append(poly_mul(pow_11[-1], lin_11))
    for k, ck in enumerate(p):
        if ck == 0:
            continue
        term = poly_mul(pow_ab[k], pow_11[deg - k])
        for j, v in enumerate(term):
            res[j] += ck * v
    return all(c >= 0 for c in res)


# ---------------------------------------------------------------------------
# 2. High-precision pi bounds via Machin's identity (exact integers)
# ---------------------------------------------------------------------------

def atan_inv_bounds(m: int, scale: int, n_terms: int):
    m2 = m * m
    p_lo = scale // m
    p_hi = (scale + m - 1) // m
    s_lo = 0
    s_hi = 0
    for k in range(n_terms):
        d = 2 * k + 1
        t_lo = p_lo // d
        t_hi = (p_hi + d - 1) // d
        if k % 2 == 0:
            s_lo += t_lo
            s_hi += t_hi
        else:
            s_lo -= t_hi
            s_hi -= t_lo
        p_lo = p_lo // m2
        p_hi = (p_hi + m2 - 1) // m2
    d = 2 * n_terms + 1
    rem_hi = (p_hi + d - 1) // d
    if n_terms % 2 == 0:
        s_hi += rem_hi
    else:
        s_lo -= rem_hi
    return s_lo, s_hi


def compute_pi_bounds(shift: int = 960):
    scale = 1 << shift
    a5_lo, a5_hi = atan_inv_bounds(5, scale, 210)
    a239_lo, a239_hi = atan_inv_bounds(239, scale, 65)
    pi_lo = 16 * a5_lo - 4 * a239_hi
    pi_hi = 16 * a5_hi - 4 * a239_lo
    assert 3 * scale < pi_lo < pi_hi < 4 * scale
    return pi_lo, pi_hi, scale


# ---------------------------------------------------------------------------
# 3. Screening weight M(z), exact optimal C_Z, and variance certificates
# ---------------------------------------------------------------------------

# W(z^3) = (3/20) * z * (1 - z)^3 * (8 + 9z + 3z^2)
W_POLY = poly_mul(
    poly_mul([Fraction(0), Fraction(3, 20)], [Fraction(1), Fraction(-3), Fraction(3), Fraction(-1)]),
    [Fraction(8), Fraction(9), Fraction(3)],
)
# M'(z) = 3 z^4 W(z^3)
M_PRIME_POLY = poly_mul([Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(3)], W_POLY)
M_POLY = poly_int(M_PRIME_POLY)
assert poly_eval(M_POLY, Fraction(1)) == Fraction(1, 77)


def certify_CZ() -> Fraction:
    """Certify ||Z(u)||_2^2 <= C_Z * J via exact piecewise optimal weight on [0, 7/50] U [7/50, 1]."""
    z_star = Fraction(7, 50)
    m1 = Fraction(1, 77)
    m_zs = poly_eval(M_POLY, z_star)
    s0 = (m1 - m_zs) / (1 - z_star**4)
    # D(z) = M(z) - M(z_star) - s0 * (z^4 - z_star^4) >= 0 on [z_star, 1]
    d_poly = list(M_POLY)
    d_poly[0] += -m_zs + s0 * (z_star**4)
    d_poly[4] -= s0
    q1 = poly_div_linear(d_poly, z_star)
    q2 = [-c for c in poly_div_linear(q1, Fraction(1))]
    assert mobius_nonneg(q2, z_star, Fraction(1)), "C_Z monotonicity polynomial failed"
    # Upper bound on int_0^{z_star} 20 z / ((1 - z)^3 (8 + 9z + 3z^2)) dz via 100 monotone bins
    n_bins = 100
    part1 = Fraction(0)
    for i in range(n_bins):
        l = z_star * i / n_bins
        h = z_star * (i + 1) / n_bins
        part1 += (20 * h) / (((1 - h) ** 3) * (8 + 9 * l + 3 * l * l)) * (h - l)
    part2 = Fraction(9, 16) * ((1 - z_star**4) ** 2) / (m1 - m_zs)
    c_z = Fraction(8, 3) * (part1 + part2)
    return c_z


def certify_gamma_lb(tau: Fraction) -> Fraction:
    """Certify a tight rational lower bound g <= gamma(tau) = inf_{x>0} (1 + lam*(x-1)^2*(2x+1))/x.

    Proof: Q(x) = 2 lam x^3 - 3 lam x^2 - g x + (1 + lam)
                = 2 lam x (x - r)^2 + lam*(4r - 3)*x^2 - (g + 2 lam r^2)*x + (1 + lam).
    If r > 3/4 and the quadratic has negative discriminant, then Q(x) > 0 for all x > 0.
    """
    if tau == 0:
        return Fraction(1)
    if tau == 1:
        return Fraction(0)
    lam = (1 - tau * tau) / (tau * tau)
    # Exact minimizer x_* of Q'(x) = 6 lam x^2 - 6 lam x - g (using g ~ gamma(tau))
    # First find tight rational g by binary search with certified SOS quadratic!
    lo = Fraction(0)
    hi = Fraction(1)
    for _ in range(28):
        g = (lo + hi) / 2
        # Candidate r ~ (1 + sqrt(1 + 2 g / (3 lam))) / 2
        rad = 1 + Fraction(2, 3) * g / lam
        r = (1 + sqrt_lo(rad, 10**6)) / 2
        a2 = lam * (4 * r - 3)
        a1 = -(g + 2 * lam * r * r)
        a0 = 1 + lam
        if a2 > 0 and a1 * a1 < 4 * a2 * a0:
            lo = g
        else:
            hi = g
    # Final explicit verification at lo
    g = lo
    rad = 1 + Fraction(2, 3) * g / lam
    r = (1 + sqrt_lo(rad, 10**6)) / 2
    a2 = lam * (4 * r - 3)
    a1 = -(g + 2 * lam * r * r)
    a0 = 1 + lam
    assert r > Fraction(3, 4) and a2 > 0 and a1 * a1 < 4 * a2 * a0
    return g


def certify_variance(tp_poly, alpha: Fraction, tc_min: Fraction, z_end: Fraction,
                     tau_grid, n_bins: int = 300) -> Fraction:
    """Certify alpha * int_0^1 W v - Var_f(Z) >= R_lo * V(z_end^3) for pure polynomial T'(z^3).

    Uses continuous-tau decomposition on tau_grid = [0, tau_1, ..., tau_M = 1] and exact
    integer outward-rounded arithmetic at scale S = 10**24 for the inner bin sum.
    """
    assert tp_poly[0] > 0 and all(c >= 0 for c in tp_poly)
    # T(z^3) = int_0^z 3 s^2 T'(s^3) ds
    t_poly = poly_int(poly_mul([Fraction(0), Fraction(0), Fraction(3)], tp_poly))
    # f(z^3) dt = (3/2)(1 - z^2) dz
    f_poly = [Fraction(3, 2), Fraction(0), Fraction(-3, 2)]
    tf_int = poly_int(poly_mul(t_poly, f_poly))
    mu = poly_eval(tf_int, Fraction(1))
    # N(z) = int_0^z (mu - T(s^3)) * (3/2)(1 - s^2) ds
    mu_minus_t = list([-c for c in t_poly])
    mu_minus_t[0] += mu
    n_poly = poly_int(poly_mul(mu_minus_t, f_poly))
    assert poly_eval(n_poly, Fraction(0)) == 0
    assert poly_eval(n_poly, Fraction(1)) == 0
    # N_tilde(z) = int_0^z 3 s^4 N(s) ds
    ntilde_poly = poly_int(poly_mul([Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(3)], n_poly))

    # 1. Verify P'(z) <= 0 on [z_end, 1] via Mobius positivity of N(z) - alpha * W(z^3) * T'(z^3)
    aw_tp = poly_mul([alpha * c for c in W_POLY], tp_poly)
    q_tail = poly_add(n_poly, [-c for c in aw_tp])
    assert mobius_nonneg(q_tail, z_end, Fraction(1)), "P'(z) <= 0 tail check failed"

    # 2. Verify P'(z) >= 0 on [0, z_inc] (z_inc = 3/5) via exact Mobius positivity of
    #    (alpha * W(z^3) * T'(z^3) - N(z)) / z (exact quotient since both vanish at z = 0).
    z_inc = Fraction(3, 5)
    q_head_z = poly_add(aw_tp, [-c for c in n_poly])
    assert q_head_z[0] == 0
    q_head = q_head_z[1:]
    assert mobius_nonneg(q_head, Fraction(0), z_inc), "P'(z) >= 0 near 0 failed"
    # Also verify strict positivity at 0 so P(z) > 0 for all z in (0, z_inc]
    assert q_head[0] > 0

    # 3. Certify gamma(tau_k) lower bounds and resulting m_k factors on tau_grid
    assert tau_grid[0] == 0 and tau_grid[-1] == 1
    m_facs = []
    for tau in tau_grid:
        gk = certify_gamma_lb(tau)
        # coeff of |Y_t|^2 / t is min(2/3 + tc_min*(4*gk/3 - 2/3), 4*gk/3)
        c1 = Fraction(2, 3) + tc_min * (Fraction(4, 3) * gk - Fraction(2, 3))
        c2 = Fraction(4, 3) * gk
        m_facs.append(c1 if c1 < c2 else c2)

    # 4. Precompute exact bin endpoints and integer-scaled quantities at S = 10**24
    S = 10**24
    def floor_s(q: Fraction) -> int:
        return (q.numerator * S) // q.denominator

    def ceil_s(q: Fraction) -> int:
        return (q.numerator * S + q.denominator - 1) // q.denominator

    # Exact antiderivative of (1 - F(x^3)) * 3 x^2 dx = (1 - (3x - x^3)/2) * 3 x^2 dx
    # = (3/2)(2 x^2 - 3 x^3 + x^5) dx  ->  x^3 - (9/8) x^4 + (1/4) x^6
    omf_int_poly = [Fraction(0), Fraction(0), Fraction(0), Fraction(1), Fraction(-9, 8), Fraction(0), Fraction(1, 4)]

    edges = [Fraction(i, n_bins) for i in range(n_bins + 1)]
    tp_at = [poly_eval(tp_poly, e) for e in edges]
    n_at = [poly_eval(n_poly, e) for e in edges]
    m_at = [poly_eval(M_POLY, e) for e in edges]
    nt_at = [poly_eval(ntilde_poly, e) for e in edges]
    omf_at = [poly_eval(omf_int_poly, e) for e in edges]
    f_at = [Fraction(1, 2) * (3 * e - e**3) for e in edges]

    # Precompute integer-scaled arrays for fast exact inner loop
    tp_lo_s = [floor_s(v) for v in tp_at]
    tp_hi_s = [ceil_s(v) for v in tp_at]
    omf_w_lo_s = [floor_s(omf_at[j + 1] - omf_at[j]) for j in range(n_bins)]
    # Check unimodality of N: N' = (mu - T) * f changes sign once, so on every bin min N = min(N(l), N(h))
    # Propagate exact rational P_lo(edges[i]) across all bins using 8-substep refinement for dK_hi
    p_lo = [Fraction(0)] * (n_bins + 1)
    p_bin_min = [Fraction(0)] * n_bins
    sub_k = 8
    for i in range(n_bins):
        dM = alpha * (m_at[i + 1] - m_at[i])
        l_b = edges[i]
        h_b = edges[i + 1]
        dK_hi = Fraction(0)
        for s_i in range(sub_k):
            sl = l_b + (h_b - l_b) * s_i / sub_k
            sh = l_b + (h_b - l_b) * (s_i + 1) / sub_k
            dK_hi += (poly_eval(ntilde_poly, sh) - poly_eval(ntilde_poly, sl)) / poly_eval(tp_poly, sl)
        # On [0, z_inc], P'(z) >= 0 is certified above so min_{[l, h]} P = P(l) >= p_lo[i]
        if edges[i + 1] <= z_inc:
            p_bin_min[i] = p_lo[i]
        else:
            p_bin_min[i] = p_lo[i] - dK_hi
        p_lo[i + 1] = p_lo[i] + dM - dK_hi

    # Find exact bin index end_idx <= z_end
    end_idx = int(z_end * n_bins)
    assert edges[end_idx] == z_end, "z_end must align with bin grid"

    # For each bin i in [1, end_idx - 1], verify p_bin_min[i] > 0 and accumulate reserve
    reserve_s = 0  # scaled by S
    m_facs_lo_s = [floor_s(v) for v in m_facs]
    M_tau = len(tau_grid) - 1

    for i in range(1, end_idx):
        assert p_bin_min[i] > 0, f"P_bin_min <= 0 at bin {i}"
        l = edges[i]
        h = edges[i + 1]
        # Cap from V - ||Y||^2: l^2 * min(N(l), N(h)) / T'(h^3)
        n_min = n_at[i] if n_at[i] < n_at[i + 1] else n_at[i + 1]
        cap_s = floor_s((l * l * n_min) / tp_at[i + 1])

        # P_bin / h^3 (lower bound on P(z) / z^3 on [l, h])
        p_over_t_lo_s = floor_s(p_bin_min[i] / (h**3))

        # Prefactor of U(z; tau) on [l, h]: l^2 * F(l^3) / T'(h^3)
        pref_lo_s = floor_s((l * l * f_at[i]) / tp_at[i + 1])

        # Minimize over all tau subintervals [tau_{k-1}, tau_k], k = 1..M_tau
        best_g_s = cap_s
        for k in range(1, M_tau + 1):
            # Term 1: m(tau_k) * P_bin / h^3
            t1_s = (m_facs_lo_s[k] * p_over_t_lo_s) // S
            # Term 2: U_lo(l, h; tau_{k-1}) (0 if k == 1 since tau_0 == 0)
            t2_s = 0
            tau_prev = tau_grid[k - 1]
            if tau_prev > 0:
                c_hi = tp_at[i + 1] / tau_prev
                c_hi_s = ceil_s(c_hi)
                # Sum over bins j >= i + 1 where tp_at[j] >= c_hi:
                # integrand >= tp_lo_s[j] * (1 - c_hi / tp_lo[j])^2 = (tp_lo - c_hi)^2 / tp_lo
                # Wait: (y - c)^2 / y is strictly increasing in y >= c!
                # Use y_lo = tp_lo_s[j] >= c_hi_s, and y_hi = tp_lo_s[j] (same value y_lo, since f_c(y) increases in y and y >= y_lo >= c_hi!)
                inner_s = 0
                for j in range(i + 1, n_bins):
                    y_s = tp_lo_s[j]
                    if y_s <= c_hi_s:
                        continue
                    diff_s = y_s - c_hi_s
                    # floor((diff_s^2) / y_s) is a strict lower bound on S * (y - c)^2 / y!
                    val_s = (diff_s * diff_s) // y_s
                    inner_s += (omf_w_lo_s[j] * val_s) // S
                t2_s = (pref_lo_s * inner_s) // S
            tot_s = t1_s + t2_s
            if tot_s < best_g_s:
                best_g_s = tot_s
        assert best_g_s >= 0
        dt_bin_lo_s = floor_s(h**3 - l**3)
        reserve_s += (best_g_s * dt_bin_lo_s) // S

    r_lo = p_lo[n_bins] + Fraction(reserve_s, S)
    return r_lo


# ---------------------------------------------------------------------------
# 4. New occupancy bound via d_t(r_t^3) = 1 / rho_bar_t
# ---------------------------------------------------------------------------

def certify_occupancy(z: Fraction, z0: Fraction, eta_occ: Fraction, n_bins: int = 400):
    """Certify X <= xL * L + xJ * J using h(t) = sqrt(f(t)) * 1_{[z0^3, z^3]}."""
    u = z**3
    g_u = Fraction(1, 2) * ((1 - z) ** 2) * (2 + z)
    # c0 = (1 / sqrt(2)) * ((1 - z0^2)^(3/2) - (1 - z^2)^(3/2))
    s2_hi = sqrt_hi(Fraction(2))
    s2_lo = sqrt_lo(Fraction(2))
    a_lo = (1 - z0 * z0) * sqrt_lo(1 - z0 * z0)
    b_hi = (1 - z * z) * sqrt_hi(1 - z * z)
    c0_lo = (a_lo - b_hi) / s2_hi
    assert c0_lo > 0

    # Certify M_h = sup_{s in [z0, 1]} H(s^3) / M(s)
    # H(s^3) = (1 / (5 sqrt(2))) * [ (1 - z0^2)^(3/2)*(2 + 3 z0^2) - (1 - s^2)^(3/2)*(2 + 3 s^2) ] on [z0, z]
    h_base_hi = (1 - z0 * z0) * sqrt_hi(1 - z0 * z0) * (2 + 3 * z0 * z0)

    def H_hi(s: Fraction) -> Fraction:
        s_eff = s if s < z else z
        sub_lo = (1 - s_eff * s_eff) * sqrt_lo(1 - s_eff * s_eff) * (2 + 3 * s_eff * s_eff)
        return (h_base_hi - sub_lo) / (5 * s2_lo)

    m_h = Fraction(0)
    for i in range(n_bins):
        l = z0 + (z - z0) * i / n_bins
        h = z0 + (z - z0) * (i + 1) / n_bins
        ratio = H_hi(h) / poly_eval(M_POLY, l)
        if ratio > m_h:
            m_h = ratio
    # On [z, 1], H(s^3) = H(z^3) is constant and M(s) increases, so check at s = z
    ratio_tail = H_hi(z) / poly_eval(M_POLY, z)
    if ratio_tail > m_h:
        m_h = ratio_tail

    one_m_eta2 = 1 - eta_occ * eta_occ
    x_L = Fraction(1) / (g_u * one_m_eta2 * c0_lo * c0_lo)
    x_J = (12 * (1 - eta_occ) * u * m_h) / (one_m_eta2 * c0_lo)
    return x_L, x_J, c0_lo, m_h


# ---------------------------------------------------------------------------
# 5. Pure-rational disk-slice & c_theta lens certification
# ---------------------------------------------------------------------------

def disk_slice_vol_lo(sl: Fraction, sh: Fraction, D: Fraction, ell: Fraction, n_t: int = 32) -> Fraction:
    """Orientation-free pure-rational lower bound on Vol(L(s) cap B(y, ell)) for s in [sl, sh] (sl >= 1/2)."""
    if sl < Fraction(1, 2):
        return Fraction(0)
    delta0_lo = ell * ell - (D * D + 1 - 2 * sl * sl)
    d_par_hi = sqrt_hi(D * D - sl * sl, 10**8)
    t_max = 1 - sh
    if t_max <= 0:
        return Fraction(0)
    dt = t_max / n_t
    total = Fraction(0)
    for j in range(n_t):
        tl = dt * j
        th = dt * (j + 1)
        r2_lo = 1 - (th + sh) * (th + sh)
        if r2_lo <= 0:
            continue
        num = delta0_lo + 2 * sl * tl
        if num < 0:
            continue
        c_lo = num / (2 * d_par_hi)
        r_hi = sqrt_hi(1 - (tl + sl) * (tl + sl), 10**8)
        lam = c_lo / r_hi
        if lam > 1:
            lam = Fraction(1)
        # Pure-rational circular-segment bound: 1 - (1/2)*(1 - lam)*(1 - lam^2 / 2)
        frac = 1 - Fraction(1, 2) * (1 - lam) * (1 - Fraction(1, 2) * lam * lam)
        total += r2_lo * frac * dt
    return Fraction(3, 2) * total


def contracted_or_ball_vol_lo(sl: Fraction, sh: Fraction, D1: Fraction, D2: Fraction, ell: Fraction,
                              n_ct: int = 24) -> Fraction:
    """Rigorous lower bound on Vol(L(s) cap B(y, ell)) on [sl, sh] minimized over c_theta in [0, 1]."""
    nu_L_lo = Fraction(1, 2) * (2 + sh) * ((1 - sh) ** 2)
    r_perp_hi = sqrt_hi(1 - sl * sl, 10**8)
    d_para_sq = Fraction(1, 2) * (D1 * D1 + D2 * D2) - sl * sl
    d_para_hi = sqrt_hi(d_para_sq, 10**8) if d_para_sq > 0 else Fraction(0)

    # Quick check: full lens fits for all orientations
    if d_para_hi + r_perp_hi <= ell:
        return nu_L_lo

    worst = nu_L_lo
    for j in range(n_ct):
        cl = Fraction(j, n_ct)
        ch = Fraction(j + 1, n_ct)
        st2_hi = 1 - cl * cl
        st2_lo = 1 - ch * ch
        # Upper bound on d_max(s, c_theta) on [sl, sh] x [cl, ch] (decreasing in s and c_theta -> eval at sl, cl!)
        d_far_sq = D2 * D2 - sl * sl * st2_hi
        d_far_hi = sqrt_hi(d_far_sq, 10**8) - sl * cl if d_far_sq > 0 else Fraction(0)
        d_hi = d_para_hi if d_para_hi < d_far_hi else d_far_hi
        if d_hi < 0:
            d_hi = Fraction(0)

        # Lower bound on r_max(s, c_theta) on [sl, sh] x [cl, ch] (decreasing in s and c_theta -> eval at sh, ch!)
        r_far_sq = 1 - sh * sh * st2_lo
        r_lo = sqrt_lo(r_far_sq, 10**8) - sh * ch if r_far_sq > 0 else Fraction(0)
        if r_lo < 0:
            r_lo = Fraction(0)

        best_cell = Fraction(0)
        # Method A: full lens fits
        if d_hi + r_perp_hi <= ell:
            best_cell = nu_L_lo
        else:
            # Method C: contracted facing half-lens via convex combination (1 - t)*p0 + t*L_+(s)
            # Need (max(0, d_hi - (1 - t)*r_lo))^2 + t^2*(1 - sl^2) <= ell^2
            t_lo_b = Fraction(0)
            t_hi_b = Fraction(1)
            for _ in range(18):
                tm = (t_lo_b + t_hi_b) / 2
                rem = d_hi - (1 - tm) * r_lo
                if rem < 0:
                    rem = Fraction(0)
                if rem * rem + tm * tm * (1 - sl * sl) <= ell * ell:
                    t_lo_b = tm
                else:
                    t_hi_b = tm
            vol_c = Fraction(1, 2) * (t_lo_b**3) * nu_L_lo
            if vol_c > best_cell:
                best_cell = vol_c

            # Method E: exact inscribed 2-ball intersection B(o, 1 - sh) cap B(y, ell)
            r1 = 1 - sh
            if d_hi + r1 <= ell:
                vol_e = r1**3
            elif d_hi + ell <= r1:
                vol_e = ell**3
            elif d_hi < r1 + ell and d_hi > 0:
                ov = r1 + ell - d_hi
                vol_e = (ov * ov * (d_hi * d_hi + 2 * d_hi * (r1 + ell) - 3 * (r1 - ell) ** 2)) / (16 * d_hi)
            else:
                vol_e = Fraction(0)
            if vol_e > best_cell:
                best_cell = vol_e

        if best_cell < worst:
            worst = best_cell
    return worst


def certify_lenses(a: Fraction, D: Fraction, r_in_hi: Fraction, ell: Fraction, eps: Fraction):
    """Certify C_out, C_star1, C_in after subtracting quantile bad-set volume eps."""
    # Adaptive non-uniform grid: coarse on [0, 0.90], medium on [0.90, 0.96], fine on [0.96, a]
    pts = [Fraction(i, 80) for i in range(72)]  # 0 .. 0.90
    s1 = Fraction(9, 10)
    s2 = Fraction(96, 100)
    for i in range(60):
        pts.append(s1 + (s2 - s1) * i / 60)
    n_fine = 240
    for i in range(n_fine + 1):
        pts.append(s2 + (a - s2) * i / n_fine)

    c_out = Fraction(0)
    c_star1 = Fraction(0)
    c_in = Fraction(0)
    for i in range(len(pts) - 1):
        sl = pts[i]
        sh = pts[i + 1]
        w_hi = 1 - (sl * sl) / (a * a)

        # Outer-outer pair (D, D): use pure-rational disk-slice on s >= 0.955, fallback to contracted/ball otherwise
        v_o = Fraction(0)
        if sl >= Fraction(95, 100):
            v_o = disk_slice_vol_lo(sl, sh, D, ell, n_t=48)
        if v_o <= eps or (w_hi / (v_o - eps) > 56):
            v_c = contracted_or_ball_vol_lo(sl, sh, D, D, ell, n_ct=24)
            if v_c > v_o:
                v_o = v_c
            if Fraction(9, 10) <= sl < Fraction(95, 100):
                v_ds = disk_slice_vol_lo(sl, sh, D, ell, n_t=36)
                if v_ds > v_o:
                    v_o = v_ds
        assert v_o > eps, f"outer lens vol <= eps on [{sl}, {sh}]"
        r_o = w_hi / (v_o - eps)
        if r_o > c_out:
            c_out = r_o

        # Star pair (r_in_hi, D)
        v_s = contracted_or_ball_vol_lo(sl, sh, r_in_hi, D, ell, n_ct=14)
        assert v_s > eps, f"star lens vol <= eps on [{sl}, {sh}]"
        r_s = w_hi / (v_s - eps)
        if r_s > c_star1:
            c_star1 = r_s

        # Inner-inner pair (r_in_hi, r_in_hi) for bins overlapping [0, r_in_hi]
        if sl < r_in_hi:
            sh_in = sh if sh <= r_in_hi else r_in_hi
            v_i = contracted_or_ball_vol_lo(sl, sh_in, r_in_hi, r_in_hi, ell, n_ct=12)
            assert v_i > eps, f"inner lens vol <= eps on [{sl}, {sh_in}]"
            r_i = w_hi / (v_i - eps)
            if r_i > c_in:
                c_in = r_i

    return c_out, c_star1, c_in


# ---------------------------------------------------------------------------
# 6. Certified 2D box cover for oscillation constant P_* (Riesz 6/5 + BM)
# ---------------------------------------------------------------------------

def certify_oscillation_Pstar(ell: Fraction, B: Fraction, B_avg: Fraction, t0: Fraction,
                              eps: Fraction, P_target: Fraction) -> Fraction:
    """Certify 3(d - t0) <= P_target * int_{|xi|<=B} |grad f_y|^2 dnu over ALL (d, w)
    with t0 <= d <= 1/3 and 0 < w <= 1 - 3d, via a complete exact rational 2D box cover.

    Bound 1 (thickened quantile measure on E_y + B(0, h), h >= 0):
      - Brunn-Minkowski gives nu(E_y + B(0, h))^(1/3) >= (eps*w)^(1/3) + h;
      - Riesz rearrangement (Lieb-Loss Thm 3.7) gives Newton self-energy <= 6 / (5 * rad);
      - Cubic Lipschitz loss on E_y + B(0, h) is <= w^(2/3) h + w^(1/3) h^2 + (1/3) h^3.
    Bound 2 (pointwise radial measure mu_v with density 2s/h^2 around any v in E_y):
      - Self-energy = 4 / (3 h);
      - Cubic Lipschitz loss <= (2/3) w^(2/3) h + (1/2) w^(1/3) h^2 + (2/15) h^3.
    """
    assert ell * cbrt_hi(1 - 3 * t0, 10**8) < B

    # Precompute a dense table of certified log_hi(1/(1 - eta)) to avoid repeated log calls!
    # Wait: even simpler, cache log_hi on a 400-point eta grid [0, 0.995] and round eta UP to next grid point?
    # Better: compute log_hi directly on each unique R_supp or use 250-point monotone grid of eta!
    eta_pts = [Fraction(i, 200) for i in range(190)] + [Fraction(950 + i, 1000) for i in range(48)]
    log_eta_hi = [log_hi(Fraction(1) / (1 - e), bits=28) for e in eta_pts]

    def H_bound(eta_val: Fraction) -> Fraction:
        # Find smallest grid point >= eta_val
        assert eta_val < eta_pts[-1]
        # Binary search
        lo_i, hi_i = 0, len(eta_pts) - 1
        while lo_i < hi_i:
            mid = (lo_i + hi_i) // 2
            if eta_pts[mid] >= eta_val:
                hi_i = mid
            else:
                lo_i = mid + 1
        eg = eta_pts[hi_i]
        return (eg / (1 - eg) + log_eta_hi[hi_i]) / B

    # Build initial coarse d-grid and w-grid, then adaptively subdivide only boxes exceeding P_target!
    d_grid = [t0]
    for i in range(1, 21):
        d_grid.append(t0 + (Fraction(9, 100) - t0) * i / 20)
    for i in range(1, 9):
        d_grid.append(Fraction(9, 100) + (Fraction(1, 3) - Fraction(9, 100)) * i / 8)
    assert d_grid[-1] == Fraction(1, 3)

    w_grid = [
        Fraction(0), Fraction(1, 300), Fraction(1, 100), Fraction(1, 40),
        Fraction(1, 18), Fraction(1, 9), Fraction(1, 5), Fraction(1, 3),
        Fraction(1, 2), Fraction(7, 10), Fraction(1 - 3 * t0)
    ]

    h_mults = [Fraction(0), Fraction(1, 20), Fraction(1, 10), Fraction(1, 6), Fraction(1, 4),
               Fraction(1, 3), Fraction(1, 2), Fraction(2, 3), Fraction(1), Fraction(3, 2),
               Fraction(2), Fraction(3), Fraction(5)]

    def eval_box(dl: Fraction, dh: Fraction, wl: Fraction, wh: Fraction):
        w_cap = 1 - 3 * dl
        if wl >= w_cap:
            return Fraction(0)
        if wh > w_cap:
            wh = w_cap
        w13 = cbrt_hi(wh, 10**6)
        w23 = w13 * w13
        re = ell * w13
        rho_l = cbrt_lo(eps * wl, 10**6)
        h_base = dl / (w23 + Fraction(1, 10))
        h_room = B - re - Fraction(1, 2000)

        box_P = None
        # Bound 1: thickened quantile measure E_y + B(0, h)
        for hm in h_mults:
            h = hm * h_base
            if h > h_room:
                h = h_room if h_room > 0 else Fraction(0)
            rad = rho_l + h
            if rad <= 0:
                continue
            r_supp = re + h
            if r_supp >= B - Fraction(1, 4000):
                continue
            loss = w23 * h + w13 * h * h + Fraction(1, 3) * (h**3)
            margin = dl - loss
            if margin <= 0:
                continue
            eta_hi = (r_supp * r_supp) / (B * B)
            if eta_hi >= eta_pts[-1]:
                continue
            bg = Fraction(6, 5) / B_avg - Fraction(2) / (B_avg if B_avg > r_supp else r_supp)
            c_hi = H_bound(eta_hi) + bg
            if c_hi < 0:
                c_hi = Fraction(0)
            val = ((dh - t0) * (Fraction(6, 5) / rad + c_hi)) / (margin * margin)
            if box_P is None or val < box_P:
                box_P = val
                if box_P <= P_target:
                    return box_P

        # Bound 2: pointwise smeared measure mu_v
        eta_v = (re * re) / (B * B)
        if eta_v < eta_pts[-1] and h_room > 0:
            bg_pt = Fraction(6, 5) / B_avg - Fraction(2) / B
            c_pt = H_bound(eta_v) + bg_pt
            if c_pt < 0:
                c_pt = Fraction(0)
            for hm in h_mults[1:]:
                h = hm * h_base
                if h > h_room:
                    h = h_room
                if h <= 0:
                    continue
                loss = Fraction(2, 3) * w23 * h + Fraction(1, 2) * w13 * h * h + Fraction(2, 15) * (h**3)
                margin = dl - loss
                if margin <= 0:
                    continue
                val = ((dh - t0) * (Fraction(4, 3) / h + c_pt)) / (margin * margin)
                if box_P is None or val < box_P:
                    box_P = val
                    if box_P <= P_target:
                        return box_P
        return box_P

    # Adaptive BFS/DFS stack covering the entire continuous triangle!
    stack = []
    for id_i in range(len(d_grid) - 1):
        dl, dh = d_grid[id_i], d_grid[id_i + 1]
        w_cap = 1 - 3 * dl
        for iw in range(len(w_grid) - 1):
            wl, wh = w_grid[iw], w_grid[iw + 1]
            if wl >= w_cap:
                break
            stack.append((dl, dh, wl, wh if wh <= w_cap else w_cap, 0))

    worst_P = Fraction(0)
    while stack:
        dl, dh, wl, wh, depth = stack.pop()
        bp = eval_box(dl, dh, wl, wh)
        if bp is not None and bp <= P_target:
            if bp > worst_P:
                worst_P = bp
            continue
        assert depth < 6, f"Box d=[{dl},{dh}] w=[{wl},{wh}] failed at max depth: {bp}"
        dm = (dl + dh) / 2
        wm = (wl + wh) / 2
        stack.append((dl, dm, wl, wm, depth + 1))
        stack.append((dl, dm, wm, wh, depth + 1))
        stack.append((dm, dh, wl, wm, depth + 1))
        stack.append((dm, dh, wm, wh, depth + 1))
    return worst_P


# ---------------------------------------------------------------------------
# 7. Independent 230-digit floating BCC lower bound (S-fraction + Taylor)
# ---------------------------------------------------------------------------

def bcc_shells_verified(K_dir: int, K_dual: int):
    """Enumerate BCC direct and dual shells and cross-check via 1D theta-series convolutions."""
    K = max(K_dir, K_dual)
    lim = math.isqrt(K)
    direct = {}
    dual = {}
    for a in range(-lim, lim + 1):
        a2 = a * a
        for b in range(-lim, lim + 1):
            ab2 = a2 + b * b
            if ab2 > K:
                continue
            rc = math.isqrt(K - ab2)
            for c in range(-rc, rc + 1):
                q = ab2 + c * c
                if q == 0:
                    continue
                if (a & 1) == (b & 1) == (c & 1):
                    direct[q] = direct.get(q, 0) + 1
                if ((a + b + c) & 1) == 0:
                    dual[q] = dual.get(q, 0) + 1

    # Independent cross-check via 1D even/odd theta-series polynomial convolutions!
    # Direct: even^3 + odd^3 (nonzero). Dual: even^3 + 3 * even * odd^2 (nonzero).
    ev = [0] * (K + 1)
    od = [0] * (K + 1)
    for x in range(-lim, lim + 1):
        x2 = x * x
        if x2 <= K:
            if (x & 1) == 0:
                ev[x2] += 1
            else:
                od[x2] += 1

    def conv_trunc(p, q):
        out = [0] * (K + 1)
        for i, pi in enumerate(p):
            if pi == 0:
                continue
            for j in range(K + 1 - i):
                qj = q[j]
                if qj:
                    out[i + j] += pi * qj
        return out

    ev2 = conv_trunc(ev, ev)
    od2 = conv_trunc(od, od)
    ev3 = conv_trunc(ev2, ev)
    od3 = conv_trunc(od2, od)
    ev_od2 = conv_trunc(ev, od2)
    for q in range(1, K + 1):
        assert direct.get(q, 0) == ev3[q] + od3[q]
        assert dual.get(q, 0) == ev3[q] + 3 * ev_od2[q]

    dir_out = {q: m for q, m in direct.items() if q <= K_dir}
    dual_out = {d: m for d, m in dual.items() if d <= K_dual}
    return dir_out, dual_out


def compute_bcc_lower_bound(pi_lo: int, pi_hi: int, shift: int = 960, digits: int = 230) -> str:
    """Certify 230-decimal-place floor of C_BCC using Laplace's S-fraction + binary-halving exp."""
    scale = 1 << shift

    def mul_iv(a_lo: int, a_hi: int, b_lo: int, b_hi: int):
        return (a_lo * b_lo) >> shift, ((a_hi * b_hi) + scale - 1) >> shift

    def div_iv(a_lo: int, a_hi: int, b_lo: int, b_hi: int):
        return (a_lo << shift) // b_hi, ((a_hi << shift) + b_lo - 1) // b_lo

    def exp_neg_iv(y_lo: int, y_hi: int):
        k = 0
        while (y_hi >> k) > (scale >> 2):
            k += 1
        x_lo = y_lo >> k
        x_hi = (y_hi + (1 << k) - 1) >> k
        t_lo = scale
        t_hi = scale
        s_lo = scale
        s_hi = scale
        last_j = 0
        for j in range(1, 181):
            t_lo = (t_lo * x_lo) // (j * scale)
            t_hi = (t_hi * x_hi + j * scale - 1) // (j * scale)
            last_j = j
            if j % 2 == 1:
                s_lo -= t_hi
                s_hi -= t_lo
            else:
                s_lo += t_lo
                s_hi += t_hi
                if t_hi <= 1 and j >= 40:
                    break
        assert last_j % 2 == 0
        next_hi = (t_hi * x_hi + (last_j + 1) * scale - 1) // ((last_j + 1) * scale)
        s_lo -= next_hi
        if s_lo < 0:
            s_lo = 0
        for _ in range(k):
            s_lo, s_hi = mul_iv(s_lo, s_hi, s_lo, s_hi)
        return s_lo, s_hi

    def direct_term_iv(q: int):
        # int_{1/4}^inf t^{-1/2} exp(-pi q t) dt = q^{-1/2} - int_0^1 exp(-y s^2) ds = (exp(-y)/(2y)) I(y)
        y_lo = (pi_lo * q) // 4
        y_hi = (pi_hi * q + 3) // 4
        if y_hi <= 32 * scale:
            inv_sq_lo = math.isqrt((scale * scale) // q)
            inv_sq_hi = inv_sq_lo + 1
            assert inv_sq_lo * inv_sq_lo * q <= scale * scale < inv_sq_hi * inv_sq_hi * q
            t_lo = scale
            t_hi = scale
            s_lo = scale
            s_hi = scale
            last_j = 0
            for j in range(1, 501):
                t_lo = (t_lo * y_lo) // (j * scale)
                t_hi = (t_hi * y_hi + j * scale - 1) // (j * scale)
                d = 2 * j + 1
                last_j = j
                if j % 2 == 1:
                    s_lo -= (t_hi + d - 1) // d
                    s_hi -= t_lo // d
                else:
                    s_lo += t_lo // d
                    s_hi += (t_hi + d - 1) // d
                    if t_hi <= 2 and j >= 140:
                        break
            assert last_j % 2 == 0
            next_hi = (t_hi * y_hi + (last_j + 1) * scale - 1) // ((last_j + 1) * scale)
            s_lo -= (next_hi + 2 * last_j + 2) // (2 * last_j + 3)
            return max(0, inv_sq_lo - s_hi), max(0, inv_sq_hi - s_lo)
        else:
            # Backward interval evaluation of Laplace's positive S-fraction for I(y)
            # Remainder r_M in [0, M / (2 y_lo)] trivially since all partial numerators > 0
            M = 1200 if y_lo < 100 * scale else (450 if y_lo < 250 * scale else 220)
            r_lo = 0
            r_hi = (M * scale * scale + 2 * y_lo - 1) // (2 * y_lo)
            for k in range(M - 1, 0, -1):
                den_hi = 2 * y_hi * (scale + r_hi)
                den_lo = 2 * y_lo * (scale + r_lo)
                num = k * scale * scale * scale
                r_lo = num // den_hi
                r_hi = (num + den_lo - 1) // den_lo
            i_lo, i_hi = div_iv(scale, scale, scale + r_hi, scale + r_lo)
            e_lo, e_hi = exp_neg_iv(y_lo, y_hi)
            ei_lo, ei_hi = mul_iv(e_lo, e_hi, i_lo, i_hi)
            v_lo, v_hi = div_iv(ei_lo, ei_hi, 2 * y_lo, 2 * y_hi)
            return v_lo, v_hi

    K_dir = 820
    K_dual = 210
    direct, dual = bcc_shells_verified(K_dir, K_dual)

    sig_lo = 0
    sig_hi = 0
    for q, mult in direct.items():
        t_lo, t_hi = direct_term_iv(q)
        sig_lo += mult * t_lo
        sig_hi += mult * t_hi
    for d, mult in dual.items():
        y_lo = pi_lo * d
        y_hi = pi_hi * d
        e_lo, e_hi = exp_neg_iv(y_lo, y_hi)
        t_lo, t_hi = div_iv(e_lo, e_hi, y_lo, y_hi)
        sig_lo += mult * t_lo
        sig_hi += mult * t_hi

    # Rigorous tail bound:
    # Since pi > 3, exp(pi/4) > 1 + 3/4 + 9/32 = 65/32 > 2, so exp(-pi q / 4) <= 2^{-q}
    # and exp(-pi d) <= 16^{-d}. Multiplicity <= (2 sqrt(q) + 1)^3 <= 27 q^2 for all q >= 1.
    def geom_tail(K: int, r: Fraction) -> Fraction:
        omr = 1 - r
        return 27 * (r ** (K + 1)) * (
            Fraction((K + 1) ** 2, omr)
            + Fraction((2 * K + 3) * r, omr * omr)
            + Fraction(2 * r * r, omr**3)
        )

    assert exp_lo(Fraction(3, 4), 4) > 2
    tail = geom_tail(K_dir, Fraction(1, 2)) + geom_tail(K_dual, Fraction(1, 16))
    sig_hi += (tail.numerator * scale + tail.denominator - 1) // tail.denominator

    # C_BCC = 4^{1/3} * (2 - Sigma) / 2  =>  C_BCC^3 = (2 - Sigma)^3 / 2
    u_lo = 2 * scale - sig_hi
    u_hi = 2 * scale - sig_lo
    assert 0 < u_lo < u_hi

    p10 = 10**digits
    den = 2 * (scale**3)
    r_lo = icbrt_floor(((p10**3) * (u_lo**3)) // den)
    r_hi = icbrt_floor(((p10**3) * (u_hi**3) + den - 1) // den)
    assert r_lo == r_hi, f"BCC precision mismatch: diff={r_hi - r_lo}"
    # Explicit exact cube enclosure check
    assert (r_lo**3) * den <= (p10**3) * (u_lo**3)
    assert (p10**3) * (u_hi**3) < ((r_lo + 1) ** 3) * den
    s = str(r_lo)
    return f"{s[0]}.{s[1:]}"


# ---------------------------------------------------------------------------
# 8. Main upper-bound assembly and final interval output
# ---------------------------------------------------------------------------

def main():
    pi_lo_int, pi_hi_int, pi_scale = compute_pi_bounds(960)
    pi_hi = Fraction(pi_hi_int, pi_scale)

    # --- Variance certificates ---
    # Dense tau grid in [0, 1] (concentrated in [0.85, 1] where gamma(tau) drops steeply)
    tau_grid = (
        [Fraction(0), Fraction(1, 2), Fraction(7, 10), Fraction(4, 5), Fraction(17, 20), Fraction(88, 100)]
        + [Fraction(90 + i, 100) for i in range(7)]
        + [Fraction(970 + 2 * i, 1000) for i in range(10)]
        + [Fraction(990 + i, 1000) for i in range(1, 10)]
        + [Fraction(9995, 10000), Fraction(1)]
    )

    # Branch 1 (unconditional, tc >= 0): J - (3/8) Var_f(Z) >= (1/50) J
    eps0 = Fraction(1, 10**6)
    lam_uncond = Fraction(1, 50)
    r_uncond = certify_variance(
        [Fraction(1), Fraction(0), Fraction(12)],
        alpha=1 - lam_uncond,
        tc_min=Fraction(0),
        z_end=Fraction(21, 25),  # 0.84
        tau_grid=tau_grid,
        n_bins=250,
    )
    assert r_uncond > 0

    # Branch 2 (conditional on J < eps0 * I, so t*c(t) >= 1 - 77*eps0):
    # J - (3/8) Var_f(Z) >= lam_J * J + (3/8) * R_lo * V(u)
    tc_min = 1 - 77 * eps0
    lam_J = Fraction(9, 1000)
    z_end = Fraction(169, 200)  # 0.845
    r_cond = certify_variance(
        [Fraction(1), Fraction(11, 10), Fraction(0), Fraction(0), Fraction(12)],
        alpha=1 - lam_J,
        tc_min=tc_min,
        z_end=z_end,
        tau_grid=tau_grid,
        n_bins=400,
    )
    assert r_cond > 0
    lam_V = Fraction(3, 8) * r_cond

    # --- Exact optimal C_Z ---
    c_z = certify_CZ()

    # --- Fixed-charge, packing, quantile, and oscillation parameters ---
    z = Fraction(9946, 10000)
    assert z_end <= z  # guarantees V(z_end^3) >= V(u)
    u = z**3
    a = Fraction(989, 1000)
    D = Fraction(139865, 100000)
    assert D * D <= 2 * a * a
    ap = Fraction(73, 100)
    ell = Fraction(107, 100)
    B = Fraction(1076, 1000)
    B_avg = Fraction(53, 100)
    t0 = Fraction(127, 10000)
    eps = Fraction(1, 9600)
    beta_ce = Fraction(42, 100)
    tau_V = Fraction(86, 10000)
    tau_J = Fraction(20, 10000)
    eta_occ = Fraction(28, 100)
    z0_occ = Fraction(3, 20)

    # --- Occupancy ---
    x_L, x_J, _, _ = certify_occupancy(z, z0_occ, eta_occ, n_bins=600)

    # --- Flat-top packing moments (exact outward enclosures) ---
    u1 = ap / ((1 + ap) * (2 + ap))
    u2 = Fraction(1) / (2 + ap)
    su1_lo, su1_hi = sqrt_lo(u1), sqrt_hi(u1)
    su2_lo, su2_hi = sqrt_lo(u2), sqrt_hi(u2)
    u1_52_lo, u1_52_hi = u1 * u1 * su1_lo, u1 * u1 * su1_hi
    u2_52_lo, u2_52_hi = u2 * u2 * su2_lo, u2 * u2 * su2_hi
    u1_72_lo, u1_72_hi = u1 * u1_52_lo, u1 * u1_52_hi
    u2_72_lo, u2_72_hi = u2 * u2_52_lo, u2 * u2_52_hi

    L5_lo = 1 + ap * u2_52_lo - (1 + ap) * u1_52_hi
    L5_hi = 1 + ap * u2_52_hi - (1 + ap) * u1_52_lo
    Lg_hi = 1 + ((1 + ap) ** 2 - 1) * u2_52_hi - ((1 + ap) ** 2) * u1_52_lo
    kappa_lo = Fraction(2, 5) * (D**3) * L5_lo
    kappa_hi = Fraction(2, 5) * (D**3) * L5_hi
    assert kappa_lo > 0

    # --- Quantile ball-cap radius lower bound lam_eps ---
    # Verify rho_cap^3 * (1/2 - 3*rho_cap/(16*ell)) > eps
    rho_cap = Fraction(61, 1000)
    assert rho_cap < ell and (rho_cap**3) * (Fraction(1, 2) - Fraction(3) * rho_cap / (16 * ell)) > eps
    lam_eps = 1 - rho_cap
    assert lam_eps + ell > D

    # --- Lenses & zero-penalty subset cost C_eff ---
    r_in_hi = D * su2_hi
    c_out, c_star1, c_in = certify_lenses(a, D, r_in_hi, ell, eps)
    mu2 = (2 * ap) / (2 + ap + ap * ap)
    # Exact m_in >= 2 subset cost check
    assert c_out >= c_star1 and c_out >= c_in
    sav_m2 = min(2 * (c_out - c_star1), Fraction(1, 2) * (c_out - c_in))
    gap_m2 = Fraction(1, 2) * mu2 * c_in - sav_m2
    if gap_m2 < 0:
        gap_m2 = Fraction(0)
    c_eff = max(c_out + gap_m2, (2 * (1 + ap) / (2 + ap)) * c_star1)

    # --- Common envelope C_X (sharper radial integral) and C_E (3x sharper p^-2 integral) ---
    W0 = 1 + 2 * ell
    inv_1mx = W0 / (1 + ell)
    j_log_W0 = log_hi(W0)
    j_log_inv = log_hi(inv_1mx)
    cx_rad = (
        3 * ((1 + ell) ** 3) * (Fraction(3, 2) + Fraction(1, 2) * inv_1mx * inv_1mx - 2 * inv_1mx + j_log_inv)
        + 3 * (ell**3) * j_log_W0
    )
    C_X = (1 + beta_ce) * c_eff * cx_rad / (kappa_lo * u)
    C_E = 4 * (1 + Fraction(1) / beta_ce) * c_eff * (ell**5) * (Fraction(1, 2) - Fraction(3, 10) / (W0 * W0)) / kappa_lo

    # --- Transport B0_V and B0_J (with exact closed-form A2*) ---
    M0_hi = Fraction(2, 5) * Fraction(3, 5) * sqrt_hi(Fraction(3, 5))
    j1 = log_hi((1 + ell + D) / (lam_eps + ell - D))
    A0_hi = kappa_hi + 3 * (D**3) * M0_hi * j1

    # Closed-form A2* for unimodal g_1(t) = t * Omega(D t) peaking at t_* = sqrt(2 / (3*(2+ap)))
    t_star_sq = Fraction(2) / (3 * (2 + ap))
    assert u1 < t_star_sq < u2 and u2 > Fraction(1, 3)
    ts_lo, ts_hi = sqrt_lo(t_star_sq), sqrt_hi(t_star_sq)
    ts5_lo, ts5_hi = (t_star_sq**2) * ts_lo, (t_star_sq**2) * ts_hi
    ts7_lo, ts7_hi = t_star_sq * ts5_lo, t_star_sq * ts5_hi
    I_0_ts_hi = (
        u1_52_hi / 5
        + (1 + ap * u2) * (ts5_hi - u1_52_lo) / 5
        - (1 + ap) * (ts7_lo - u1_72_hi) / 7
    )
    I_ts_1_hi = (
        (1 + ap * u2) * (u2_52_hi - ts5_lo) / 5
        - (1 + ap) * (u2_72_lo - ts7_hi) / 7
        + (1 - u2_52_lo) / 5
        - (1 - u2_72_hi) / 7
    )
    M1_hi = ts_hi * ((1 + ap * u2) - (1 + ap) * t_star_sq)
    inv1D4 = Fraction(1) / ((1 + D) ** 4)
    A2_hi = (D**5) * (inv1D4 * I_0_ts_hi + Fraction(1, 4) * M1_hi * (t_star_sq**2) * (1 - inv1D4) + I_ts_1_hi)

    B0_V = (
        sqrt_hi(A0_hi / kappa_lo)
        + 3 * sqrt_hi(A2_hi / kappa_lo)
        + sqrt_hi(Fraction(99, 40) * B_avg * B_avg)
    )
    B0_J = (D * D / (kappa_lo * u)) * sqrt_hi(Lg_hi * (1 + 3 * j1) * c_z / 5)

    # --- Oscillation P_* and F_0 ---
    P_target = Fraction(910)
    P_star = certify_oscillation_Pstar(ell, B, B_avg, t0, eps, P_target)
    F0 = Fraction(11, 8) * (B**3) * P_star

    # --- Final assembly ---
    p = 1 - 3 * t0 - Fraction(1) / (kappa_lo * u) - (tau_V + tau_J)
    assert p > 0
    v_fac = Fraction(9, 4) * z * z
    H_V = ((F0 + C_E) + (B0_V * B0_V) / (4 * tau_V)) * v_fac
    H_J = 154 * p / (z**4) + C_X * x_J + (B0_J * B0_J) / (4 * tau_J)
    H_L = C_X * x_L

    # Optimal exact split x_opt in (0, lam_J] shifting surplus lam_J * J into V(u) via J >= (3/8)*M(z)*V(u)
    c_JV = Fraction(3, 8) * poly_eval(M_POLY, z)
    x_opt = (H_J * (lam_V + c_JV * lam_J)) / (H_V + c_JV * H_J)
    if x_opt > lam_J:
        x_opt = lam_J
    assert 0 < x_opt <= lam_J
    eff_lam_V = lam_V + c_JV * (lam_J - x_opt)

    denom = max(H_V / eff_lam_V, H_J / x_opt, H_L)
    delta = (p / (z**4)) / denom
    assert delta <= lam_uncond * eps0, "Branch 1 threshold check failed"

    # Upper bound in atomic units: (9/10 - delta) * (4*pi/3)^(1/3), rounded UP to 30 decimals
    gap_coeff = Fraction(9, 10) - delta
    assert gap_coeff > 0
    upper_cube = (gap_coeff**3) * Fraction(4, 3) * pi_hi
    p30 = 10**30
    u_floor = icbrt_floor((upper_cube.numerator * (p30**3)) // upper_cube.denominator)
    u_ceil = u_floor + 1
    assert (u_ceil**3) * upper_cube.denominator >= upper_cube.numerator * (p30**3)
    us = str(u_ceil)
    upper_str = f"{us[0]}.{us[1:]}"

    # Independent 230-digit BCC lower bound
    lower_str = compute_bcc_lower_bound(pi_lo_int, pi_hi_int, shift=960, digits=230)

    print(json.dumps({"interval": [lower_str, upper_str]}))


if __name__ == "__main__":
    main()
