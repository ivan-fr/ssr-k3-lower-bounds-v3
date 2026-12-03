# Narrow-Window Separation, Exact Asymptotic Constants for $k = 2, 3$, All-$k$ Balanced-Parseval Spread Bounds, Bipartite Sum-of-Squares Constants, and Exact Norm-Method Floors for the Sum-of-Square-Roots Problem

[![CI — Lean 4, Rust Certifier, 250-Digit Python & Paper](https://github.com/ivan-fr/ssr-k3-lower-bounds-v3/actions/workflows/ci.yml/badge.svg)](https://github.com/ivan-fr/ssr-k3-lower-bounds-v3/actions/workflows/ci.yml)

**Author:** Ivan Besevic (ESIEE-IT, France — ORCID [0009-0004-4124-1465](https://orcid.org/0009-0004-4124-1465))  
**License:** MIT

## Overview & Main Results

This repository provides a **100% pure Lean 4.36.0** formalization (**59 audited theorems across 12 modules**, zero `sorry`/`admit`/`native_decide`/`unsafe`/`opaque`, strictly `[propext, Classical.choice, Quot.sound]`), an independent pure-Rust certification suite (`pandroots 0.31.0`, `pandsysroots 0.34.0`, `pandrealpcs 0.31.0`), a 250-digit + brute-force Python verifier, and the complete AMS LaTeX paper for lower bounds on the Sum-of-Square-Roots separation function

$$r(n, k) = \min \left\{ \left|\sum_{i=1}^k \sqrt{a_i} - \sum_{j=1}^k \sqrt{b_j}\right| > 0 \;:\; 1 \le a_i, b_j \le n \right\}$$

and its windowed version $r_{[m, m+L]}(k)$ over $[m, m + L]$ ($n = m + L$).

1. **Narrow-Window Separation for All $k \ge 1$ & Exact Asymptotic Constants for $k = 2, 3$ (`NarrowWindow.lean`, `K3NarrowExact.lean`) — Linear Exponent $-(k - \frac{1}{2})$, Independent of $L$:**
   - **All $k \ge 1$ (`all_k_narrow_window_newton_taylor`):** Whenever $2k\, L^{k+1} \le m$, pure $\mathbb{Z}[X]$ Newton power-sum divisibility + alternating Taylor bounds prove
     $$r_{[m, m+L]}(k) \;\ge\; \frac{k}{2}\left|\binom{1/2}{k}\right| m^{-(k - 1/2)}$$
     with **zero dependence on $L$**. The upper-bound exponent $O_k(n^{-(k-1/2)})$ via Prouhet–Tarry–Escott (PTE) identities is due to Ronald Graham (as noted in Qian–Wang, ISORA 2006, and Steinerberger 2024); our lower-bound exponent $-(k - \frac{1}{2})$ is matched with exact constants $1/4$ and $3/4$ in Lean 4 for $k = 2, 3$, and is optimal in exponent for every $k$ admitting an ideal PTE solution of size $k$ (known for $k \le 10$ and $k = 12$; Borwein–Ingalls 1994). Any construction achieving separation $o_k(n^{-(k-1/2)})$ must span a window of width $L = \Omega_k(n^{1/(k+1)})$.
   - **Exact two-sided $k = 2$ bound up to $L \le m^{1/2}$ (`k2_narrow_window_exact_quarter`, `k2_narrow_window_upper_sharp`):** Matches the upper-bound witness $|\sqrt{m} - 2\sqrt{m+1} + \sqrt{m+2}| < \frac{1}{4} m^{-3/2}$ of Qian–Wang (ISORA 2006, Lemma 1) with a uniform lower bound over the entire window $L \le m^{1/2}$, pinning down both the exact exponent $-3/2$ and exact asymptotic constant $1/4$:
     $$\frac{1}{4}\,(m + L)^{-3/2} \;\le\; r_{[m, m+L]}(2) \;\le\; \frac{1}{4}\, m^{-3/2} \qquad (2 \le L \le m^{1/2}).$$
   - **Exact two-sided $k = 3$ bound up to $L \le m^{1/3}$ (`k3_narrow_window_exact_three_quarters`, `k3_narrow_window_upper_sharp`):** Proves both the exact exponent $-5/2$ and exact asymptotic constant $3/4$ (closing the $8\times$ gap from $3/32$ and widening $L \le (m/6)^{1/4}$ to $L \le m^{1/3}$ for all $m \ge 1$) via $|e_3(v) - e_3(u)| \ge 4$ for integer $k = 3$ PTE pairs, cubic root interlacing, and a pure Rolle-theorem $3$-convexity proof:
     $$\frac{3}{4}\,(m + L)^{-5/2} \;\le\; r_{[m, m+L]}(3) \;\le\; \frac{3}{4}\, m^{-5/2} \qquad (4 \le L \le m^{1/3}).$$
2. **Unconditional All-$k$ Spread-$L$ Bounds via Balanced Parseval Identities (`SpreadAllK.lean`):**
   - Valid for **all** $k \ge 2$ and **all** $L \ge 1$ (covering wider windows such as $L \asymp n^{1/2}$ beyond the narrow-window threshold), saving all $N_{\mathrm{bal}}(k) = \frac{1}{2}\binom{2k}{k} - 1$ powers of $n$ ($n^{-3/2} L^{-2}$ at $k=2$, $n^{-13/2} L^{-9}$ at $k=3$ with $63.48\times$–$32\,504\times$ sharper constant than v2, $n^{-59/2} L^{-34}$ at $k=4$), boosted by $2^{2^{2k-2}}$ under even parity.
3. **Improved Generic Norm-Method Constants (`BipartiteSOS.lean`, `K3Sharp5980.lean`):**
   - Without hypotheses on the inputs, the generic exponent remains the classical half-norm exponent $-(2^{2k-2} - \frac{1}{2})$. Within the norm method, a one-line matrix Sum-of-Squares inequality lowers the all-$k$ base from v2's $2kn$ to $\frac{3}{2}kn$ (and $kn \to \frac{3}{4}kn$ under even parity), improving on v2 by $26.20\times$ at $k=3$, $2.60 \times 10^7\times$ at $k=4$, and $2.53 \times 10^{31}\times$ at $k=5$.
   - At $k = 3$, closing $n \le 6$ tightens the unconditional norm-method floors from denominator $5981$ to the exact integer ceiling $\lceil \Phi_3(s^*) \rceil = 5980$: $r(n, 3) \ge \frac{1}{5980} n^{-31/2}$ and $|\Delta|_{\mathrm{even}} \ge \frac{16384}{1495} n^{-31/2}$. (Note: these constants are sharp for the *norm method*, not for the true value of $r(n, 3)$.)
4. **Lean 4 Formalization of Cheng's Multiplicative-Basis Theorem & Galois-Tower Refinements (`GaloisTower.lean`):**
   - Explicit finite-rank $\mathbb{Z}$-algebra `SqrtTower d` (zero Galois-theory black boxes) formalizing Qi Cheng's multiplicative-basis separation theorem (MFCS 2006 / `arXiv:cs/0603002`, Theorem 1; Cheng–Li, TCS 2011) — including its $P$-smooth specialization $|\Delta| \ge (2k)^{-(2^d-1)} n^{-(2^{d-1}-1/2)}$ ($d = \pi(P)$) — together with formalized $2^{2^{d-1}}$ even-parity boosts and odd-hyperplane degree halving ($n^{-(2^{d-2}-1/2)}$ under even-size square relations).

## Audited Lean 4.36.0 Modules (59 Exported Theorems, 12 Modules)

| Module | Audited Thms | Main Theorems |
| :--- | ---: | :--- |
| `SSRK3.NarrowWindow` | 8 | `newton_identity_int`, `all_k_narrow_window_newton_taylor`, `k2_narrow_window_exact_quarter`, `k2_narrow_window_upper_sharp`, `k3_narrow_window_lower_bound`, `k3_narrow_window_upper_sharp` |
| `SSRK3.K3NarrowExact` | 5 | `pte3_e3_diff_ge_four`, `cubic_interlacing_of_shift`, `three_convex_sum_le`, `k3_equal_p1_p2_exact_three_quarters`, `k3_narrow_window_exact_three_quarters` |
| `SSRK3.SpreadAllK` | 6 | `balanced_parseval_identity`, `all_k_spread_lower_bound`, `all_k_spread_lower_bound_nl`, `all_k_spread_even_parity_lower_bound`, $k=2,4$ corollaries |
| `SSRK3.BipartiteSOS` | 6 | `bipartite_sos_matrix_ineq`, `bipartite_entropy_three_halves`, `all_k_bipartite_sos_lower_bound`, `all_k_bipartite_sos_even_parity_lower_bound` |
| `SSRK3.GaloisTower` | 7 | `tower_invariant_is_int`, `galois_tower_lower_bound`, `galois_tower_even_parity_lower_bound`, `galois_tower_odd_hyperplane_lower_bound`, `p_smooth_ssr_lower_bound`, `five_smooth_ssr_lower_bound` |
| `SSRK3.K3Sharp5980` | 2 | `k3_lower_bound_all_n_5980`, `k3_lower_bound_even_parity_5980` |
| `SSRK3.PureCertS2` – `SpreadAndSubfield` | 25 | Core v1/v2 modules (`s2_cert_ok` zero axioms, $\Phi_3$ global maximum, all-$k$ Parseval & 2-adic parity) |
| **Total** | **59** | Strictly `[propext, Classical.choice, Quot.sound]` (`s2_cert_ok`: no axioms) |

## Quick Verification

```bash
# 1. Lean 4.36.0 kernel build, 59-theorem axiom audit & forbidden-keyword check
cd lean && lake exe cache get && lake build SSRK3 && lake env lean check_axioms.lean
! grep -rnE "\b(sorry|admit|native_decide|axiom |unsafe |opaque )\b" SSRK3/ SSRK3.lean

# 2. Independent pure-Rust certification (pandroots 0.31.0, pandsysroots 0.34.0, pandrealpcs 0.31.0)
cd ../rust-certifier && cargo test --release && cargo run --release

# 3. Independent 250-digit & exhaustive narrow-window Python verification
cd .. && python3 scripts/verify_claims.py
```
