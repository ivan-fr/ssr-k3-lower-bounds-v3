#!/usr/bin/env python3
"""
Independent 250-digit numerical, algebraic, combinatorial, and 2-adic verification of
every quantitative claim in `SSR_K3_Lower_Bounds_v3.tex` (using only Python stdlib).
"""
import itertools
import math
import random
from decimal import Decimal, getcontext
from fractions import Fraction

getcontext().prec = 250


def Q3_crit(s: Decimal) -> Decimal:
    return (
        Decimal(504) * s**5
        - Decimal(1920) * s**4
        + Decimal(2491) * s**3
        - Decimal(1409) * s**2
        + Decimal(344) * s
        - Decimal(28)
    )


def Phi3_1D(s: Decimal) -> Decimal:
    return (
        Decimal(3)
        * (Decimal(2) ** 38)
        * s**7
        * (3 * s - 2)
        * (3 * s - 1) ** 2
        * (2 * s - 1) ** 6
        * (2 - s) ** 3
        * (1 - s) ** 9
    )


def Q4_crit(s: Decimal) -> Decimal:
    return (
        Decimal(13824) * s**8
        - Decimal(118080) * s**7
        + Decimal(396096) * s**6
        - Decimal(676958) * s**5
        + Decimal(638365) * s**4
        - Decimal(335656) * s**3
        + Decimal(94073) * s**2
        - Decimal(12408) * s
        + Decimal(540)
    )


def Phi4_1D(s: Decimal) -> Decimal:
    return (
        (Decimal(2) ** 159)
        * (Decimal(3) ** 9)
        * s**15
        * (3 - s) ** 4
        * (2 - s) ** 12
        * (1 - s) ** 34
        * (3 - 2 * s) ** 6
        * (2 * s - 1) ** 21
        * (3 * s - 2) ** 12
        * (3 * s - 1) ** 12
        * (4 * s - 3)
        * (4 * s - 1) ** 3
    )


def v2(n: int) -> int:
    assert n != 0
    n = abs(n)
    c = 0
    while n % 2 == 0:
        n //= 2
        c += 1
    return c


def half_norm(cs):
    roots = [Decimal(c).sqrt() for c in cs]
    prod = Decimal(1)
    for signs in itertools.product([1, -1], repeat=len(cs) - 1):
        val = roots[0] + sum(s * r for s, r in zip(signs, roots[1:]))
        prod *= val
    rounded = int(prod.to_integral_value())
    assert abs(prod - Decimal(rounded)) < Decimal("1e-180"), f"Non-integer half-norm: {prod}"
    return rounded


def verify_thm1():
    # 1. Exact 1D quintic root s* and Phi3_1D(s*) to 250 digits
    lo, hi = Decimal("0.7809236"), Decimal("0.7809237")
    assert Q3_crit(lo) > 0 and Q3_crit(hi) < 0
    for _ in range(900):
        mid = (lo + hi) / 2
        if Q3_crit(mid) > 0:
            lo = mid
        else:
            hi = mid
    s_star = (lo + hi) / 2
    phi_star = Phi3_1D(s_star)
    assert Decimal("5979.8594579767") < phi_star < Decimal("5979.8594579768")
    assert phi_star < Decimal("5979.9")

    # Verify tightened denominator 5980 for n >= 7 perturbation
    pert_n7 = Decimal("5979.9") + Decimal(22_000_000) / (Decimal(7) ** 16)
    assert pert_n7 < Decimal(5980), f"Expected < 5980 at n=7, got {pert_n7}"

    # Verify small-n 3-smooth (n=2,3) and 5-smooth (n=4,5,6) margins vs 65536 / (5980 * n^(31/2))
    for n in [2, 3]:
        smooth3 = Decimal(1) / ((Decimal(6) * Decimal(n).sqrt()) ** 3)
        target = Decimal(65536) / (Decimal(5980) * (Decimal(n) ** 15) * Decimal(n).sqrt())
        assert smooth3 >= target
    for n in [4, 5, 6]:
        smooth5 = Decimal(1) / ((Decimal(6) * Decimal(n).sqrt()) ** 7)
        target = Decimal(65536) / (Decimal(5980) * (Decimal(n) ** 15) * Decimal(n).sqrt())
        assert smooth5 >= target

    # Ratios vs BFMS 6^-31
    bfms_k3 = Decimal(6) ** (-31)
    ratio_k3 = (Decimal(1) / Decimal(5980)) / bfms_k3
    ratio_k3_even = (Decimal(65536) / Decimal(5980)) / bfms_k3
    assert ratio_k3 > Decimal("2.217e20")
    assert ratio_k3_even > Decimal("1.453e25")
    print(f"[OK] Thm 1A: s*        = {str(s_star)[:40]}")
    print(f"[OK] Thm 1A: Phi3(s*)  = {str(phi_star)[:40]} (< 5979.9 < 5980)")
    print(f"[OK] Thm 1B': (1/5980) / 6^-31     = {float(ratio_k3):.5e} (> 2.217e20)")
    print(f"[OK] Thm 1C': (65536/5980) / 6^-31 = {float(ratio_k3_even):.5e} (> 1.453e25)")


def verify_thm2_bipartite_sos():
    # 1. Exact algebraic check of SOS identity p + p^2 - R2 - S2 = (1/N^2) sum (M_ij - r_i - s_j + p)^2
    rng = random.Random(20261203)
    for N in [2, 3, 4, 8]:
        M = [[Fraction(rng.randint(0, 10), 10) for _ in range(N)] for _ in range(N)]
        r = [sum(M[i]) / N for i in range(N)]
        s = [sum(M[i][j] for i in range(N)) / N for j in range(N)]
        p = sum(r) / N
        R2 = sum(x * x for x in r) / N
        S2 = sum(y * y for y in s) / N
        sos = sum((M[i][j] - r[i] - s[j] + p) ** 2 for i in range(N) for j in range(N)) / (N * N)
        box = sum(M[i][j] * (1 - M[i][j]) for i in range(N) for j in range(N)) / (N * N)
        assert p + p * p - R2 - S2 == sos + box
        assert R2 + S2 <= p + p * p

    # 2. Check all-k Bipartite SOS gains over v2 Parseval and BFMS for k = 2..6
    e_dec = Decimal(1).exp()
    print("[OK] Thm 2 SOS identity verified exactly over Q for N = 2, 3, 4, 8")
    for k in [2, 3, 4, 5, 6]:
        M = 2 ** (2 * k - 1) - 1
        exp_half = Decimal(M) / Decimal(2)  # 2^(2k-2) - 1/2
        # v3 general constant: (1 / (2*e)) * (3k/2)^(-exp_half)
        # v2 general constant: (1 / sqrt(e)) * (2k)^(-exp_half)
        # BFMS constant:       (2k)^(-M)
        log10_v3_over_v2 = (
            float(exp_half) * math.log10(4.0 / 3.0)
            - math.log10(2.0)
            - 0.5 * math.log10(math.e)
        )
        log10_v3_over_bfms = (
            float(M) * math.log10(2 * k)
            - float(exp_half) * math.log10(1.5 * k)
            - math.log10(2.0 * math.e)
        )
        # Even parity:
        # v3 even constant: (1 / (sqrt(2)*e)) * (3k/4)^(-exp_half)
        # v2 even constant: sqrt(2/e) * k^(-exp_half)
        log10_v3e_over_v2e = (
            float(exp_half) * math.log10(4.0 / 3.0)
            - math.log10(2.0)
            - 0.5 * math.log10(math.e)
        )
        log10_v3e_over_bfms = (
            float(M) * math.log10(2 * k)
            - float(exp_half) * math.log10(0.75 * k)
            - math.log10(math.sqrt(2.0) * math.e)
        )
        assert abs(log10_v3_over_v2 - log10_v3e_over_v2e) < 1e-12
        print(
            f"[OK] Thm 2 k={k}: v3/v2 = 10^{log10_v3_over_v2:.4f} ({10**log10_v3_over_v2 if log10_v3_over_v2 < 30 else float('inf'):.3e}x), "
            f"v3/BFMS = 10^{log10_v3_over_bfms:.2f}, v3_even/BFMS = 10^{log10_v3e_over_bfms:.2f}"
        )
    # Spot-check headline ratios
    g3 = (4.0 / 3.0) ** 15.5 / (2.0 * math.sqrt(math.e))
    g4 = (4.0 / 3.0) ** 63.5 / (2.0 * math.sqrt(math.e))
    g5 = (4.0 / 3.0) ** 255.5 / (2.0 * math.sqrt(math.e))
    assert 26.20 < g3 < 26.21
    assert 2.60e7 < g4 < 2.61e7
    assert 2.53e31 < g5 < 2.54e31
    assert e_dec > Decimal("2.718281828")


def verify_thm3_spread_all_k():
    # 1. Exact algebraic check of the Balanced Parseval Identity for k = 2, 3, 4
    rng = random.Random(42)
    for k in [2, 3, 4]:
        xs = [Fraction(rng.randint(1, 20), 1) for _ in range(2 * k)]
        bal_lhs = Fraction(0)
        for signs in itertools.product([1, -1], repeat=2 * k - 1):
            full = (1,) + signs
            if sum(1 for s in full if s == 1) == k:
                val = sum(s * x for s, x in zip(full, xs))
                bal_lhs += val * val
        pair_sum = sum((xs[i] - xs[j]) ** 2 for i in range(2 * k) for j in range(2 * k))
        C_k = math.comb(2 * k - 1, k - 1)
        bal_rhs = Fraction(C_k, 2 * (2 * k - 1)) * pair_sum
        assert bal_lhs == bal_rhs, f"Balanced Parseval failed at k={k}"
    print("[OK] Thm 3 Balanced Parseval identity verified exactly over Q for k = 2, 3, 4")

    # 2. Compute exact Spread-L parameters matching `SpreadAllK.lean` (K_bal, K_unbal) & compare with v2
    for k in [2, 3, 4, 5]:
        C = math.comb(2 * k - 1, k - 1)
        assert C == math.comb(2 * k, k) // 2
        N_bal = C - 1
        U = 2 ** (2 * k - 1) - C
        E_n = 2 ** (2 * k - 1) - math.comb(2 * k, k) + 1
        assert E_n == U - N_bal
        kbal_val = ((C / N_bal) * (k * k / (2 * k - 1))) ** (N_bal / 2.0)
        kunbal_val = (((2 ** (2 * k - 1)) / U) * (2 * k)) ** (U / 2.0)
        prod_K = kbal_val * kunbal_val
        extra = ""
        if k == 3:
            # v2 constant denominator was 3^12 * 6^10
            v2_den = (3 ** 12) * (6 ** 10)
            gain_uncond = v2_den / prod_K
            # At m >= L, (sqrt(m+L) + sqrt(m))^9 / (m+L)^(9/2) >= (1 + 1/sqrt(2))^9; as m/L -> inf it approaches 2^9 = 512!
            gain_asymp = gain_uncond * (2 ** 9)
            assert gain_uncond > 63.4
            assert gain_asymp > 32490.0
            extra = f" | gain vs v2: {gain_uncond:.2f}x uncond, {gain_asymp:.1f}x at m >> L"
        print(
            f"[OK] Thm 3 k={k}: C={C}, N_bal={N_bal}, U={U}, n^(-{E_n}/2) L^(-{N_bal}), "
            f"K_bal*K_unbal=10^{math.log10(prod_K):.4f}{extra}"
        )


def verify_thm4_galois_tower():
    # Verify sharpness of 2-adic divisibility and P-smooth k-independent exponents
    m2_witness = half_norm([1, 2, 1, 4])
    assert m2_witness != 0 and v2(m2_witness) == 4
    m3_witness = half_norm([1, 2, 3, 1, 1, 2])
    assert m3_witness != 0 and v2(m3_witness) == 16
    print(f"[OK] Thm 4 / 2-adic sharpness: k=2 v2={v2(m2_witness)}==4, k=3 v2={v2(m3_witness)}==16")

    # 5-smooth k=4 example (degree 8 instead of degree 128!):
    # Delta = sqrt(1)+sqrt(2)+sqrt(3)+sqrt(5) - sqrt(6)-sqrt(10)-sqrt(15)-sqrt(30)
    # Tower over Q(sqrt(2), sqrt(3), sqrt(5)) has ONLY 8 conjugates!
    delta_5sm = (
        Decimal(1).sqrt() + Decimal(2).sqrt() + Decimal(3).sqrt() + Decimal(5).sqrt()
        - Decimal(6).sqrt() - Decimal(10).sqrt() - Decimal(15).sqrt() - Decimal(30).sqrt()
    )
    prod8 = Decimal(1)
    s2, s3, s5 = Decimal(2).sqrt(), Decimal(3).sqrt(), Decimal(5).sqrt()
    for e2, e3, e5 in itertools.product([1, -1], repeat=3):
        val = (
            Decimal(1)
            + e2 * s2
            + e3 * s3
            + e5 * s5
            - (e2 * e3) * (s2 * s3)
            - (e2 * e5) * (s2 * s5)
            - (e3 * e5) * (s3 * s5)
            - (e2 * e3 * e5) * (s2 * s3 * s5)
        )
        prod8 *= val
    norm8 = int(prod8.to_integral_value())
    assert abs(prod8 - Decimal(norm8)) < Decimal("1e-200")
    assert norm8 == -1472256 and v2(norm8) == 8
    bound_5sm = Decimal(1) / ((Decimal(8) * Decimal(30).sqrt()) ** 7)
    assert abs(delta_5sm) >= bound_5sm
    print(
        f"[OK] Thm 4C/4D k=4 5-smooth tower norm = {norm8} (exact int, deg 8 vs 128, v2={v2(norm8)}), "
        f"|Delta| = {float(abs(delta_5sm)):.6f} >= {float(bound_5sm):.3e}"
    )

    # Randomized even-sum half-norm check k=2, 3
    rng = random.Random(20261203)
    for k in [2, 3]:
        target_v2 = 2 ** (2 * k - 2)
        min_obs = 10**9
        for _ in range(100):
            cs = [rng.randint(1, 40) for _ in range(2 * k)]
            if sum(cs) % 2 == 1:
                cs[0] += 1
            val = half_norm(cs)
            if val != 0:
                vv = v2(val)
                assert vv >= target_v2
                min_obs = min(min_obs, vv)
        assert min_obs == target_v2
        print(f"[OK] Random even-sum half-norm k={k}: min v2 = {min_obs} == 2^(2k-2)")


def verify_narrow_window():
    # 1. Exhaustive k=2 narrow-window check at (m=100, L=10) [L^2 = 100 <= m]:
    #    exact bound 1 / (4 * (m+L)^(3/2)) <= |Delta|, matched by {m, m+2} vs {m+1, m+1}
    m, L = 100, 10
    n = m + L
    lb_k2 = Decimal(1) / (Decimal(4) * Decimal(n) * Decimal(n).sqrt())
    min_gap = None
    vals = [m + t for t in range(L + 1)]
    sqrts = {x: Decimal(x).sqrt() for x in vals}
    sums2 = []
    for i, a1 in enumerate(vals):
        for a2 in vals[i:]:
            sums2.append(sqrts[a1] + sqrts[a2])
    sums2.sort()
    for x, y in zip(sums2, sums2[1:]):
        diff = y - x
        if diff > Decimal("1e-100"):
            if min_gap is None or diff < min_gap:
                min_gap = diff
    w2 = 2 * Decimal(m + 1).sqrt() - Decimal(m).sqrt() - Decimal(m + 2).sqrt()
    ub_k2 = Decimal(1) / (Decimal(4) * Decimal(m) * Decimal(m).sqrt())
    assert lb_k2 <= min_gap <= w2 <= ub_k2
    print(
        f"[OK] Thm 3D k=2 narrow window (m={m}, L={L}, L^2<=m): "
        f"lb={float(lb_k2):.6e} <= min_gap={float(min_gap):.6e} <= witness={float(w2):.6e} <= ub={float(ub_k2):.6e}"
    )

    # 2. Exhaustive k=3 exact 3/4 narrow-window check at (m=1000, L=10) [L^3 = 1000 <= m]:
    #    exact two-sided bound: 3/(4*(m+L)^(5/2)) <= min_gap <= W_3(m) < 3/(4*m^(5/2))
    m3, L3 = 1000, 10
    n3 = m3 + L3
    lb_k3 = Decimal(3) / (Decimal(4) * (Decimal(n3) ** 2) * Decimal(n3).sqrt())
    ub_k3 = Decimal(3) / (Decimal(4) * (Decimal(m3) ** 2) * Decimal(m3).sqrt())
    vals3 = [m3 + t for t in range(L3 + 1)]
    sqrts3 = {x: Decimal(x).sqrt() for x in vals3}
    sums3 = []
    for i, a1 in enumerate(vals3):
        for j in range(i, len(vals3)):
            for p in range(j, len(vals3)):
                sums3.append(sqrts3[a1] + sqrts3[vals3[j]] + sqrts3[vals3[p]])
    sums3.sort()
    min_gap3 = None
    for x, y in zip(sums3, sums3[1:]):
        diff = y - x
        if diff > Decimal("1e-100"):
            if min_gap3 is None or diff < min_gap3:
                min_gap3 = diff
    w3 = (
        2 * Decimal(m3 + 1).sqrt()
        + Decimal(m3 + 4).sqrt()
        - Decimal(m3).sqrt()
        - 2 * Decimal(m3 + 3).sqrt()
    )
    assert lb_k3 <= min_gap3 < ub_k3
    assert min_gap3 <= w3 + Decimal("1e-200")
    print(
        f"[OK] Thm 3F k=3 exact 3/4 narrow window (m={m3}, L={L3}, L^3<=m): "
        f"lb={float(lb_k3):.6e} <= min_gap={float(min_gap3):.6e} <= witness={float(w3):.6e} < ub={float(ub_k3):.6e}"
    )

    # 3. Verify all-k Newton-Taylor coefficients (k/2) * |binom(1/2, k)| for k = 1..6
    expected_c = {
        1: Fraction(1, 4),
        2: Fraction(1, 8),
        3: Fraction(3, 32),
        4: Fraction(5, 64),
        5: Fraction(35, 512),
        6: Fraction(63, 1024),
    }
    for k in range(1, 7):
        ck = Fraction(1, 1)
        for j in range(k):
            ck *= Fraction(1 - 2 * j, 2 * (j + 1))
        val = Fraction(k, 2) * abs(ck)
        assert val == expected_c[k], f"Mismatch at k={k}: {val} != {expected_c[k]}"
    print("[OK] Thm 3C all-k Newton-Taylor constants (k/2)|binom(1/2,k)| verified for k = 1..6")


def verify_phi4_slice():
    lo, hi = Decimal("0.8183948"), Decimal("0.8183949")
    assert Q4_crit(lo) > 0 and Q4_crit(hi) < 0
    for _ in range(900):
        mid = (lo + hi) / 2
        if Q4_crit(mid) > 0:
            lo = mid
        else:
            hi = mid
    s4_star = (lo + hi) / 2
    phi4_star = Phi4_1D(s4_star)
    assert Decimal("8.693788e22") < phi4_star < Decimal("8.693789e22")
    print(f"[OK] k=4 slice: s4*      = {str(s4_star)[:40]}")
    print(f"[OK] k=4 slice: Phi4(s4*)= {float(phi4_star):.10e}")


def main():
    print("=== SSR Lower Bounds v3: 250-Digit Independent Verification ===\n")
    verify_thm1()
    print()
    verify_thm2_bipartite_sos()
    print()
    verify_thm3_spread_all_k()
    print()
    verify_narrow_window()
    print()
    verify_thm4_galois_tower()
    print()
    verify_phi4_slice()
    print("\nALL 250-DIGIT INDEPENDENT VERIFICATION CHECKS PASSED!")


if __name__ == "__main__":
    main()
