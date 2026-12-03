# Bipartite Sum-of-Squares Separation, All-$k$ Balanced-Parseval Spread Bounds, Arbitrary-Rank Galois-Tower Collapse, and Sharp $k = 3$ Floors for the Sum-of-Square-Roots Problem — Version 3

[![CI — Lean 4, Rust Certifier, 250-Digit Python & Paper](https://github.com/ivan-fr/ssr-k3-lower-bounds-v3/actions/workflows/ci.yml/badge.svg)](https://github.com/ivan-fr/ssr-k3-lower-bounds-v3/actions/workflows/ci.yml)

**Author:** Ivan Besevic (ESIEE-IT, France — ORCID [0009-0004-4124-1465](https://orcid.org/0009-0004-4124-1465))  
**License:** MIT

> **Version 3 breakthroughs over v2 (`ssr-k3-lower-bounds-v2`):**
> 1. **Universal All-$k$ Bipartite SOS ($2kn \to \frac{3}{2}kn$, even parity $kn \to \frac{3}{4}kn$):** A one-line matrix Sum-of-Squares identity yields a doubly-exponential gain $\sim (4/3)^{2^{2k-2}}$ over v2 for *all* $k \ge 2$ (**$26.20\times$** at $k=3$, **$2.60 \times 10^7\times$** at $k=4$ [$> 10^{64}\times$ over BFMS; $> 10^{83}\times$ over BFMS in even parity], **$2.53 \times 10^{31}\times$** at $k=5$).
> 2. **Universal All-$k$ Spread-$L$ Theorem via Balanced Parseval Identities:** Proved for *every* $k \ge 2$ (v2 only had $k = 3$), saving all $N_{\mathrm{bal}}(k) = \frac{1}{2}\binom{2k}{k} - 1$ integer powers of $n$ unconditionally ($+1$ power at $k = 2$: $n^{-3/2} L^{-2}$; **$63.48\times$–$32\,504\times$** sharper constant at $k = 3$; **$+9$ full powers of $n$** at $k = 4$: $n^{-59/2} L^{-34}$), plus universal $2^{2^{2k-2}}$-fold even-parity boosts.
> 3. **Arbitrary $\mathbb{F}_2$-Rank Galois-Tower Collapse & $k$-Independent $P$-Smooth Separation:** Pure finite-rank $\mathbb{Z}$-algebra `SqrtTower d` (zero Galois-theory black boxes) handles *arbitrary* $r = 2k - d$ multiplicative square relations, dropping the odd-hyperplane exponent to $-(2^{d-2} - \frac{1}{2})$ and proving that for $P$-smooth integers ($d = \pi(P)$ primes), $|\Delta| \ge (2k)^{-(2^d-1)} n^{-(2^{d-1}-1/2)}$ has an $n$-exponent **completely independent of $k$** ($n^{-3/2}$ for $3$-smooth, $n^{-7/2}$ for $5$-smooth, for all $k \ge 1$).
> 4. **Tightened $k = 3$ Unconditional Floors ($1/5980$ & $65\,536/5980$) + Pure-Rust Certified Suite (`pandroots 0.31.0`, `pandsysroots 0.34.0`, `pandrealpcs 0.31.0`):** Tightens v2's $1/5981$ to the exact integer ceiling $1/5980$ (and $16384/1495 > 10.959$ under even parity), certifies $\Phi_3$'s quintic $Q_3(s)$, 2D interior stratum, 8D factored global extremum, the irreducible degree-8 $k = 4$ symmetric slice $\Phi_4(s)$, and 5 exact minimal polynomials (degrees 4, 8, 8, 16, 32).

## Main Theorems (46 Audited Lean 4.36.0 Theorems, 10 Modules)

Every theorem in `lean/SSRK3/` compiles cleanly under Lean **4.36.0** with **zero `sorry`**, **zero `admit`**, **zero `native_decide`**, **zero `unsafe`/`opaque`**, and strictly standard axioms `[propext, Classical.choice, Quot.sound]` (`SSRK3.PureCertS2.s2_cert_ok` depends on **no axioms at all**).

| Theorem | Lean Identifier(s) | Statement | Improvement over Classical BFMS / v2 |
| :--- | :--- | :--- | :--- |
| **Theorem 1B' / 1C' (Tightened All-$n$ $k=3$ Floors)** | `k3_lower_bound_all_n_5980`, `k3_lower_bound_even_parity_5980` | $\forall n \ge 1,\; r(n, 3) \ge \frac{1}{5980} n^{-31/2}$ and $\|\Delta\|_{\mathrm{even}} \ge \frac{65536}{5980} n^{-31/2} > 10.959\,n^{-31/2}$ | **$> 2.218 \times 10^{20}\times$** (gen.) & **$> 1.453 \times 10^{25}\times$** (even) over $6^{-31} n^{-31/2}$ |
| **Theorem 2A (All-$k$ Bipartite SOS)** | `all_k_bipartite_sos_lower_bound` | $\forall k \ge 2, n \ge 1,\; r(n, k) \ge \frac{1}{2e}\left(\frac{3}{2}kn\right)^{-(2^{2k-2}-1/2)}$ | **$26.20\times$** v2 ($k=3$), **$2.60\times 10^7\times$** v2 / **$10^{64.54}\times$** BFMS ($k=4$), **$2.53\times 10^{31}\times$** v2 ($k=5$) |
| **Theorem 2B (All-$k$ Bipartite SOS Even Parity)** | `all_k_bipartite_sos_even_parity_lower_bound` | Under $\sum a_i \equiv \sum b_j \pmod 2$, $\|\Delta\| \ge \frac{1}{\sqrt{2}\,e}\left(\frac{3}{4}kn\right)^{-(2^{2k-2}-1/2)}$ | **$10^{18.08}\times$** BFMS ($k=3$), **$10^{83.81}\times$** BFMS ($k=4$), **$10^{363.75}\times$** BFMS ($k=5$) |
| **Theorem 3A / 3B (Universal All-$k$ Spread-$L$)** | `balanced_parseval_identity`, `all_k_spread_lower_bound`, `all_k_spread_lower_bound_nl`, `all_k_spread_even_parity_lower_bound` | For $a_i, b_j \in [m, m+L]$ ($n=m+L$), $\|\Delta\| \ge \frac{(\sqrt{m+L}+\sqrt{m})^{N_{\mathrm{bal}}}}{K_{\mathrm{bal}}(k) K_{\mathrm{unbal}}(k) n^{U/2} L^{N_{\mathrm{bal}}}}$ (boosted by $2^{2^{2k-2}}$ under even parity) | $k=2$: $n^{-3/2} L^{-2}$ ($+1$ power); $k=3$: **$63.48\times$–$32\,504\times$** v2; $k=4$: $n^{-59/2} L^{-34}$ ($+9$ powers) |
| **Theorem 4A / 4A' / 4B (Arbitrary $\mathbb{F}_2$-Rank Galois Tower)** | `galois_tower_lower_bound`, `galois_tower_even_parity_lower_bound`, `galois_tower_odd_hyperplane_lower_bound` | Rank $d$ tower: $n^{-(2^{d-1}-1/2)}$ (with $2^{2^{d-1}}$ parity boost); odd-hyperplane collapse ($d = 2k - r$): $n^{-(2^{d-2}-1/2)}$ | Breaks generic exponent arbitrarily: at $k=3$, $-31/2 \to -15/2 \to -7/2 \to -3/2$ |
| **Theorem 4C / 4D ($P$-Smooth $k$-Independent Separation)** | `p_smooth_ssr_lower_bound`, `five_smooth_ssr_lower_bound` | For $P$-smooth inputs ($d = \pi(P)$ primes) and *any* $k \ge 1$, $\|\Delta\| \ge (2k)^{-(2^d-1)} n^{-(2^{d-1}-1/2)}$ | $n$-exponent completely independent of $k$ ($3$-smooth: $n^{-3/2}$; $5$-smooth: $n^{-7/2}$) |

## Repository Structure

- `lean/SSRK3/` — 10 pure Lean 4.36.0 modules (`PureCertS2`, `NormAndDegeneracy`, `Phi3GlobalMax`, `K3LowerBound`, `AllKParseval`, `SpreadAndSubfield`, `BipartiteSOS`, `SpreadAllK`, `GaloisTower`, `K3Sharp5980`) and `lean/check_axioms.lean` auditing all 46 exported theorems.
- `rust-certifier/` — Standalone pure-Rust certified verification suite using published crates `pandroots 0.31.0`, `pandsysroots 0.34.0`, and `pandrealpcs 0.31.0` (certifying $Q_3(s)$, 2D/8D Krawczyk enclosures of $\Phi_3$, the degree-8 $k=4$ slice $Q_4(s)$, and 5 exact minimal polynomials of degrees 4–32).
- `scripts/verify_claims.py` — Independent 250-digit Python stdlib verifier checking every constant, ratio, SOS identity, Balanced Parseval identity, $P$-smooth tower norm, and 2-adic divisibility witness.
- `paper/SSR_K3_Lower_Bounds_v3.tex` & `paper/SSR_K3_Lower_Bounds_v3.pdf` — Complete pure 7-bit ASCII AMS LaTeX paper and compiled PDF.

## Quick Verification

```bash
# 1. Lean 4.36.0 kernel build, 46-theorem axiom audit & forbidden-keyword check
cd lean && lake exe cache get && lake build SSRK3 && lake env lean check_axioms.lean
! grep -rnE "\b(sorry|admit|native_decide|axiom |unsafe |opaque )\b" SSRK3/ SSRK3.lean

# 2. Independent pure-Rust certification (pandroots, pandsysroots, pandrealpcs)
cd ../rust-certifier && cargo test --release && cargo run --release

# 3. Independent 250-digit numerical & 2-adic verification
cd .. && python3 scripts/verify_claims.py
```
