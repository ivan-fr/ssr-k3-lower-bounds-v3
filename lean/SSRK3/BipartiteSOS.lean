import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic
import SSRK3.AllKParseval

/-!
# Bipartite Sum-of-Squares Separation Bounds for All k ≥ 2 (Theorems 2A & 2B)

This module proves the doubly-exponential sharpening of the universal all-`k`
Parseval–AM–GM separation bound via a one-line matrix Sum-of-Squares identity:

1. **Bipartite Matrix SOS (`bipartite_sos_matrix_ineq`)**:
   For any `N ≥ 1` and any matrix `M : Fin N → Fin N → ℝ` with `0 ≤ M i j ≤ 1`,
   row means `r_i = (1/N) ∑_j M_{ij}`, column means `s_j = (1/N) ∑_i M_{ij}`, and
   global mean `p = (1/N²) ∑_{i,j} M_{ij}`:
     `R₂ + S₂ ≤ p + p²`,
   proved in one line from `0 ≤ (1/N²) ∑_{i,j} (M_{ij} - r_i - s_j + p)²`.

2. **Entropy–Quadratic Supremum (`bipartite_entropy_three_halves`)**:
   For all `t ∈ (0, 1)`, `(1 - t(1 - t)) / (t^t (1 - t)^(1 - t)) ≤ 3/2`,
   proved via strict concavity `g''(t) = (u² + 3u - 1) / (u(1 - u)²) < 0` for `u = t(1 - t) ≤ 1/4`.

3. **Weight-1/2 Excess Bound (`bipartite_alpha_exp_bound`)**:
   For `α = 1 - 1/(2 N²)` (`N ≥ 2`), `((α² - 2α + 4) / (3 α²))^(N² α) ≤ exp 1`,
   proved in one line from `1 + 2x + (4/3) x² ≤ 1 + 2x + (2x)²/2 ≤ exp(2x)` for `x = (1 - α)/α > 0`.

4. **Theorem 2A (`all_k_bipartite_sos_lower_bound`)**:
   For every `k ≥ 2`, `n ≥ 1`, and `a, b : Fin k → ℕ` in `{1, ..., n}` with `Δ ≠ 0`:
     `|Δ| ≥ 1 / (2 e) · ((3/2) k n)^(-(2^(2k - 2) - 1/2))`.

5. **Theorem 2B (`all_k_bipartite_sos_even_parity_lower_bound`)**:
   Under even parity `∑ a_i ≡ ∑ b_j (mod 2)`:
     `|Δ| ≥ 1 / (√2 · e) · ((3/4) k n)^(-(2^(2k - 2) - 1/2))`.
-/

namespace SSRK3

open scoped BigOperators

set_option maxHeartbeats 400000

/-! ### Part 1: One-Line Matrix Sum-of-Squares Inequality -/

/-- Exact matrix variance-decomposition SOS identity:
    for any `N ≥ 1` and `M : Fin N → Fin N → ℝ` with row means `r_i`, column means `s_j`,
    and global mean `p`:
      `∑_{i,j} (M_{ij} - r_i - s_j + p)² = ∑_{i,j} M_{ij}² - N ∑_i r_i² - N ∑_j s_j² + N² p²`. -/
lemma matrix_sos_identity (N : ℕ) (hN : 1 ≤ N) (M : Fin N → Fin N → ℝ) :
    let r : Fin N → ℝ := fun i => (∑ j : Fin N, M i j) / (N : ℝ)
    let s : Fin N → ℝ := fun j => (∑ i : Fin N, M i j) / (N : ℝ)
    let p : ℝ := (∑ i : Fin N, ∑ j : Fin N, M i j) / ((N : ℝ) ^ 2)
    ∑ i : Fin N, ∑ j : Fin N, (M i j - r i - s j + p) ^ 2 =
      (∑ i : Fin N, ∑ j : Fin N, (M i j) ^ 2)
      - (N : ℝ) * (∑ i : Fin N, (r i) ^ 2)
      - (N : ℝ) * (∑ j : Fin N, (s j) ^ 2)
      + (N : ℝ) ^ 2 * p ^ 2 := by
  intro r s p
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hsum_r_j : ∀ i : Fin N, ∑ j : Fin N, M i j = (N : ℝ) * r i := by
    intro i; simp only [r]; field_simp [hNr]
  have hsum_s_i : ∀ j : Fin N, ∑ i : Fin N, M i j = (N : ℝ) * s j := by
    intro j; simp only [s]; field_simp [hNr]
  have hsum_r : ∑ i : Fin N, r i = (N : ℝ) * p := by
    simp only [r, p, ← Finset.sum_div]; field_simp [hNr]
  have hsum_s : ∑ j : Fin N, s j = (N : ℝ) * p := by
    simp only [s, p, ← Finset.sum_div]
    rw [Finset.sum_comm]; field_simp [hNr]
  have hsum_M : ∑ i : Fin N, ∑ j : Fin N, M i j = (N : ℝ) ^ 2 * p := by
    simp only [p]; field_simp [hNr]
  -- Expand `(M i j - r i - s j + p)^2` cleanly term-by-term
  have hexp : ∀ i j : Fin N, (M i j - r i - s j + p) ^ 2 =
      (M i j) ^ 2 + (r i) ^ 2 + (s j) ^ 2 + p ^ 2
      - 2 * (M i j * r i) - 2 * (M i j * s j) + 2 * (p * M i j)
      + 2 * (r i * s j) - 2 * (p * r i) - 2 * (p * s j) := by
    intro i j; ring
  simp_rw [hexp]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  -- Evaluate each double sum
  have h1 : ∑ i : Fin N, ∑ _j : Fin N, (r i) ^ 2 = (N : ℝ) * ∑ i : Fin N, (r i) ^ 2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  have h2 : ∑ _i : Fin N, ∑ j : Fin N, (s j) ^ 2 = (N : ℝ) * ∑ j : Fin N, (s j) ^ 2 := by
    simp [Finset.sum_const, nsmul_eq_mul]
  have h3 : ∑ _i : Fin N, ∑ _j : Fin N, p ^ 2 = (N : ℝ) ^ 2 * p ^ 2 := by
    simp [Finset.sum_const, nsmul_eq_mul]; ring
  have h4 : ∑ i : Fin N, ∑ j : Fin N, M i j * r i = (N : ℝ) * ∑ i : Fin N, (r i) ^ 2 := by
    have : ∀ i : Fin N, ∑ j : Fin N, M i j * r i = (N : ℝ) * (r i) ^ 2 := by
      intro i; rw [← Finset.sum_mul, hsum_r_j i]; ring
    simp_rw [this, ← Finset.mul_sum]
  have h5 : ∑ i : Fin N, ∑ j : Fin N, M i j * s j = (N : ℝ) * ∑ j : Fin N, (s j) ^ 2 := by
    rw [Finset.sum_comm]
    have : ∀ j : Fin N, ∑ i : Fin N, M i j * s j = (N : ℝ) * (s j) ^ 2 := by
      intro j; rw [← Finset.sum_mul, hsum_s_i j]; ring
    simp_rw [this, ← Finset.mul_sum]
  have h8 : ∑ i : Fin N, ∑ _j : Fin N, r i = (N : ℝ) ^ 2 * p := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    rw [hsum_r]; ring
  have h9 : ∑ _i : Fin N, ∑ j : Fin N, s j = (N : ℝ) ^ 2 * p := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum_s]
    ring
  have h7' : ∑ i : Fin N, r i * ∑ j : Fin N, s j = (N : ℝ) ^ 2 * p ^ 2 := by
    rw [← Finset.sum_mul, hsum_r, hsum_s]; ring
  rw [h1, h2, h3, h4, h5, hsum_M, h7', h8, h9]
  ring

/-- **Bipartite Matrix SOS Inequality**:
    For any `N ≥ 1` and any matrix `M : Fin N → Fin N → ℝ` with `0 ≤ M i j ≤ 1`:
      `R₂ + S₂ ≤ p + p²`,
    where `R₂ = (1/N) ∑ r_i²`, `S₂ = (1/N) ∑ s_j²`, and `p = (1/N²) ∑_{i,j} M_{ij}`. -/
theorem bipartite_sos_matrix_ineq (N : ℕ) (hN : 1 ≤ N) (M : Fin N → Fin N → ℝ)
    (hM0 : ∀ i j, 0 ≤ M i j) (hM1 : ∀ i j, M i j ≤ 1) :
    let r : Fin N → ℝ := fun i => (∑ j : Fin N, M i j) / (N : ℝ)
    let s : Fin N → ℝ := fun j => (∑ i : Fin N, M i j) / (N : ℝ)
    let p : ℝ := (∑ i : Fin N, ∑ j : Fin N, M i j) / ((N : ℝ) ^ 2)
    (∑ i : Fin N, (r i) ^ 2) / (N : ℝ) + (∑ j : Fin N, (s j) ^ 2) / (N : ℝ) ≤ p + p ^ 2 := by
  intro r s p
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hid := matrix_sos_identity N hN M
  have hnn : 0 ≤ ∑ i : Fin N, ∑ j : Fin N, (M i j - r i - s j + p) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hsq_le : ∑ i : Fin N, ∑ j : Fin N, (M i j) ^ 2 ≤ (N : ℝ) ^ 2 * p := by
    have hpt : ∀ i j : Fin N, (M i j) ^ 2 ≤ M i j := fun i j => by nlinarith [hM0 i j, hM1 i j]
    have hsum_le : ∑ i : Fin N, ∑ j : Fin N, (M i j) ^ 2 ≤ ∑ i : Fin N, ∑ j : Fin N, M i j :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hpt i j))
    have hM_eq : ∑ i : Fin N, ∑ j : Fin N, M i j = (N : ℝ) ^ 2 * p := by
      simp only [p]; field_simp [ne_of_gt hNpos]
    linarith
  have hkey : (N : ℝ) * (∑ i : Fin N, (r i) ^ 2) + (N : ℝ) * (∑ j : Fin N, (s j) ^ 2) ≤
      (N : ℝ) ^ 2 * (p + p ^ 2) := by
    linarith
  have hdiv : ((N : ℝ) * (∑ i : Fin N, (r i) ^ 2) + (N : ℝ) * (∑ j : Fin N, (s j) ^ 2)) / (N : ℝ) ^ 2 ≤
      ((N : ℝ) ^ 2 * (p + p ^ 2)) / (N : ℝ) ^ 2 :=
    div_le_div_of_nonneg_right hkey (sq_nonneg _)
  have hlhs : ((N : ℝ) * (∑ i : Fin N, (r i) ^ 2) + (N : ℝ) * (∑ j : Fin N, (s j) ^ 2)) / (N : ℝ) ^ 2 =
      (∑ i : Fin N, (r i) ^ 2) / (N : ℝ) + (∑ j : Fin N, (s j) ^ 2) / (N : ℝ) := by
    field_simp [ne_of_gt hNpos]
  have hrhs : ((N : ℝ) ^ 2 * (p + p ^ 2)) / (N : ℝ) ^ 2 = p + p ^ 2 := by
    field_simp [ne_of_gt hNpos]
  linarith

/-! ### Part 2: Exact Entropy–Quadratic Supremum (3/2) & Weight-1/2 Excess (e) -/

/-- For all `t ∈ (0, 1)`, `log (1 - t(1 - t)) - t log t - (1 - t) log (1 - t) ≤ log (3/2)`.
    Proof: `g'(t) = (2t - 1)/(1 - t + t²) - log t + log(1 - t)` has derivative
    `g''(t) = (u² + 3u - 1) / (u(1 - u)²) < 0` for `u = t(1 - t) ∈ (0, 1/4]`, so `g'` is strictly
    decreasing with `g'(1/2) = 0`, hence `g(t) ≤ g(1/2) = log(3/2)`. -/
lemma log_quad_entropy_le (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    Real.log (1 - t * (1 - t)) - t * Real.log t - (1 - t) * Real.log (1 - t) ≤
    Real.log (3 / 2) := by
  let g : ℝ → ℝ := fun x => Real.log (1 - x + x ^ 2) - x * Real.log x - (1 - x) * Real.log (1 - x)
  let g' : ℝ → ℝ := fun x => (2 * x - 1) / (1 - x + x ^ 2) - Real.log x + Real.log (1 - x)
  have hq_pos : ∀ x : ℝ, 0 < 1 - x + x ^ 2 := fun x => by nlinarith [sq_nonneg (x - 1/2)]
  have hg_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (g' x) x := by
    intro x ⟨hx0, hx1⟩
    have hx1' : 0 < 1 - x := by linarith
    have h1 : HasDerivAt (fun y : ℝ => 1 - y + y ^ 2) (2 * x - 1) x := by
      have ha : HasDerivAt (fun y : ℝ => 1 - y) (0 - 1) x :=
        (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)
      have hb : HasDerivAt (fun y : ℝ => y ^ 2) ((2 : ℕ) * x ^ (2 - 1)) x := hasDerivAt_pow 2 x
      exact (ha.fun_add hb).congr_deriv (by norm_num; ring)
    have hlog1 : HasDerivAt (fun y : ℝ => Real.log (1 - y + y ^ 2)) ((2 * x - 1) / (1 - x + x ^ 2)) x :=
      h1.log (ne_of_gt (hq_pos x))
    have hlog2 : HasDerivAt (fun y : ℝ => y * Real.log y) (Real.log x + 1) x := by
      have hm := (hasDerivAt_id' x).fun_mul (Real.hasDerivAt_log (ne_of_gt hx0))
      exact hm.congr_deriv (by field_simp [ne_of_gt hx0])
    have h1mx : HasDerivAt (fun y : ℝ => 1 - y) (-1) x :=
      ((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)).congr_deriv (by ring)
    have hlog3 : HasDerivAt (fun y : ℝ => (1 - y) * Real.log (1 - y)) (-(Real.log (1 - x) + 1)) x := by
      have hm := h1mx.fun_mul (h1mx.log (ne_of_gt hx1'))
      exact hm.congr_deriv (by field_simp [ne_of_gt hx1']; ring)
    exact ((hlog1.fun_sub hlog2).fun_sub hlog3).congr_deriv (by simp only [g']; ring)
  have hg'_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt g' ((1 + 2 * x - 2 * x ^ 2) / (1 - x + x ^ 2) ^ 2 - 1 / x - 1 / (1 - x)) x := by
    intro x ⟨hx0, hx1⟩
    have hx1' : 0 < 1 - x := by linarith
    have hnum : HasDerivAt (fun y : ℝ => 2 * y - 1) 2 x :=
      (((hasDerivAt_id' x).const_mul 2).fun_sub (hasDerivAt_const x (1 : ℝ))).congr_deriv (by ring)
    have hden : HasDerivAt (fun y : ℝ => 1 - y + y ^ 2) (2 * x - 1) x := by
      have ha : HasDerivAt (fun y : ℝ => 1 - y) (0 - 1) x :=
        (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)
      have hb : HasDerivAt (fun y : ℝ => y ^ 2) ((2 : ℕ) * x ^ (2 - 1)) x := hasDerivAt_pow 2 x
      exact (ha.fun_add hb).congr_deriv (by norm_num; ring)
    have hfrac : HasDerivAt (fun y : ℝ => (2 * y - 1) / (1 - y + y ^ 2))
        ((1 + 2 * x - 2 * x ^ 2) / (1 - x + x ^ 2) ^ 2) x :=
      (hnum.fun_div hden (ne_of_gt (hq_pos x))).congr_deriv (by ring)
    have hlogx : HasDerivAt (fun y : ℝ => Real.log y) (1 / x) x :=
      (Real.hasDerivAt_log (ne_of_gt hx0)).congr_deriv (by ring)
    have h1mx : HasDerivAt (fun y : ℝ => 1 - y) (-1) x :=
      ((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)).congr_deriv (by ring)
    have hlog1mx : HasDerivAt (fun y : ℝ => Real.log (1 - y)) (-1 / (1 - x)) x :=
      h1mx.log (ne_of_gt hx1')
    exact ((hfrac.fun_sub hlogx).fun_add hlog1mx).congr_deriv (by ring)
  have hg''_neg : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      (1 + 2 * x - 2 * x ^ 2) / (1 - x + x ^ 2) ^ 2 - 1 / x - 1 / (1 - x) ≤ 0 := by
    intro x ⟨hx0, hx1⟩
    have hx1' : 0 < 1 - x := by linarith
    have hq : 0 < 1 - x + x ^ 2 := hq_pos x
    set u := x * (1 - x)
    have hu_pos : 0 < u := mul_pos hx0 hx1'
    have hu_le : u ≤ 1 / 4 := by simp only [u]; nlinarith [sq_nonneg (x - 1/2)]
    have hnum_neg : u ^ 2 + 3 * u - 1 ≤ 0 := by nlinarith
    have hcomb : (1 + 2 * x - 2 * x ^ 2) / (1 - x + x ^ 2) ^ 2 - 1 / x - 1 / (1 - x) =
        (u ^ 2 + 3 * u - 1) / (u * (1 - u) ^ 2) := by
      have h1u : 1 - x + x ^ 2 = 1 - u := by simp only [u]; ring
      have h2u : 1 + 2 * x - 2 * x ^ 2 = 1 + 2 * u := by simp only [u]; ring
      have h1u_pos : 0 < 1 - u := by linarith
      rw [h1u, h2u]
      field_simp [ne_of_gt hx0, ne_of_gt hx1', ne_of_gt hu_pos, ne_of_gt h1u_pos]
      simp only [u]; ring
    rw [hcomb]
    exact div_nonpos_of_nonpos_of_nonneg hnum_neg (by positivity)
  -- `g'` is antitone on `(0, 1)`
  have hg'_anti : AntitoneOn g' (Set.Ioo (0 : ℝ) 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioo 0 1)
    · exact fun x hx => (hg'_deriv x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioo] at hx
      exact (hg'_deriv x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ioo] at hx
      rw [(hg'_deriv x hx).deriv]
      exact hg''_neg x hx
  have hg'_half : g' (1 / 2) = 0 := by
    simp only [g']; norm_num
  have hg_half : g (1 / 2) = Real.log (3 / 2) := by
    simp only [g]
    have h1 : (1 : ℝ) - 1 / 2 + (1 / 2) ^ 2 = 3 / 4 := by norm_num
    have h2 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [h1, h2]
    have h34 : Real.log (3 / 4) = Real.log (3 / 2) + Real.log (1 / 2) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    linarith
  have hgoal : g t ≤ g (1 / 2) := by
    rcases le_total t (1 / 2) with hle | hge
    · -- On `[t, 1/2] ⊂ (0, 1)`, `g' x ≥ g'(1/2) = 0`, so `g` is monotone on `[t, 1/2]`
      have hmono : MonotoneOn g (Set.Icc t (1 / 2)) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc t (1 / 2))
        · intro x hx
          have hxo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
          exact (hg_deriv x hxo).continuousAt.continuousWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          have hxo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
          exact (hg_deriv x hxo).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          have hxo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
          rw [(hg_deriv x hxo).deriv, ← hg'_half]
          exact hg'_anti hxo (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo 0 1) (le_of_lt hx.2)
      exact hmono ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
    · -- On `[1/2, t] ⊂ (0, 1)`, `g' x ≤ g'(1/2) = 0`, so `g` is antitone on `[1/2, t]`
      have hanti : AntitoneOn g (Set.Icc (1 / 2) t) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc (1 / 2) t)
        · intro x hx
          have hxo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
          exact (hg_deriv x hxo).continuousAt.continuousWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          have hxo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
          exact (hg_deriv x hxo).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          have hxo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
          rw [(hg_deriv x hxo).deriv, ← hg'_half]
          exact hg'_anti (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo 0 1) hxo (le_of_lt hx.1)
      exact hanti ⟨le_rfl, hge⟩ ⟨hge, le_rfl⟩ hge
  have hgt : g t = Real.log (1 - t * (1 - t)) - t * Real.log t - (1 - t) * Real.log (1 - t) := by
    simp only [g]; congr 2; ring
  linarith [hgoal, hg_half, hgt]

/-- **Entropy–Quadratic Supremum**:
    For all `t ∈ (0, 1)`, `(1 - t(1 - t)) / (t^t · (1 - t)^(1 - t)) ≤ 3/2`. -/
theorem bipartite_entropy_three_halves (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    (1 - t * (1 - t)) / (t ^ t * (1 - t) ^ (1 - t)) ≤ 3 / 2 := by
  have h1t : 0 < 1 - t := by linarith
  have hq : 0 < 1 - t * (1 - t) := by nlinarith [sq_nonneg (t - 1/2)]
  have hden : 0 < t ^ t * (1 - t) ^ (1 - t) := by positivity
  rw [← Real.exp_log (div_pos hq hden), ← Real.exp_log (by norm_num : (0 : ℝ) < 3 / 2)]
  apply Real.exp_le_exp.mpr
  rw [Real.log_div (ne_of_gt hq) (ne_of_gt hden),
      Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos ht0 t)) (ne_of_gt (Real.rpow_pos_of_pos h1t (1 - t))),
      Real.log_rpow ht0, Real.log_rpow h1t]
  linarith [log_quad_entropy_le t ht0 ht1]

/-- **One-Line Weight-1/2 Excess Bound**:
    For `α = 1 - 1 / (2 N²)` (`N ≥ 2`), `((α² - 2α + 4) / (3 α²))^(N² α) ≤ exp 1`.
    Proof: setting `x = (1 - α)/α = 1 / (2 N² α) > 0`, the base is `1 + 2x + (4/3) x² ≤ 1 + 2x + 2x² ≤ exp(2x)`. -/
theorem bipartite_alpha_exp_bound (N : ℕ) (hN : 2 ≤ N) :
    let α : ℝ := 1 - 1 / (2 * (N : ℝ) ^ 2)
    ((α ^ 2 - 2 * α + 4) / (3 * α ^ 2)) ^ ((N : ℝ) ^ 2 * α) ≤ Real.exp 1 := by
  intro α
  have hN2 : (4 : ℝ) ≤ (N : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith
  have hα_pos : 0 < α := by
    simp only [α]
    have : 1 / (2 * (N : ℝ) ^ 2) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hα_lt1 : α < 1 := by
    simp only [α]
    have : 0 < 1 / (2 * (N : ℝ) ^ 2) := by positivity
    linarith
  set x : ℝ := (1 - α) / α
  have hx_pos : 0 < x := div_pos (by linarith) hα_pos
  have hinv_α : 1 / α = 1 + x := by simp only [x]; field_simp [ne_of_gt hα_pos]; ring
  have hbase_eq : (α ^ 2 - 2 * α + 4) / (3 * α ^ 2) = 1 + 2 * x + (4 / 3) * x ^ 2 := by
    have h1 : (α ^ 2 - 2 * α + 4) / (3 * α ^ 2) =
        1 / 3 - (2 / 3) * (1 / α) + (4 / 3) * (1 / α) ^ 2 := by
      field_simp [ne_of_gt hα_pos]
    rw [h1, hinv_α]; ring
  have hexp_eq : (N : ℝ) ^ 2 * α = 1 / (2 * x) := by
    have h1α : 1 - α = 1 / (2 * (N : ℝ) ^ 2) := by simp only [α]; ring
    simp only [x, h1α]
    field_simp [ne_of_gt hα_pos, ne_of_gt (by linarith : (0 : ℝ) < (N : ℝ) ^ 2)]
  -- `1 + 2x + (4/3) x² ≤ 1 + 2x + (2x)²/2 ≤ exp(2x)`
  have hquad_exp : 1 + 2 * x + (4 / 3) * x ^ 2 ≤ Real.exp (2 * x) := by
    have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 2 * x by linarith) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hsum
    nlinarith [sq_nonneg x]
  rw [hbase_eq, hexp_eq]
  have hbase_nn : 0 ≤ 1 + 2 * x + (4 / 3) * x ^ 2 := by positivity
  calc (1 + 2 * x + (4 / 3) * x ^ 2) ^ (1 / (2 * x))
      ≤ (Real.exp (2 * x)) ^ (1 / (2 * x)) := Real.rpow_le_rpow hbase_nn hquad_exp (by positivity)
    _ = Real.exp ((2 * x) * (1 / (2 * x))) := (Real.exp_mul (2 * x) (1 / (2 * x))).symm
    _ = Real.exp 1 := by congr 1; field_simp [ne_of_gt hx_pos]

/-- Companion bound for degenerate endpoints `p = 0` or `q = 0`: `(1 / α²)^(N² α) ≤ exp 1`. -/
lemma bipartite_alpha_endpoint_bound (N : ℕ) (hN : 2 ≤ N) :
    let α : ℝ := 1 - 1 / (2 * (N : ℝ) ^ 2)
    (1 / α ^ 2) ^ ((N : ℝ) ^ 2 * α) ≤ Real.exp 1 := by
  intro α
  have hN2 : (4 : ℝ) ≤ (N : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith
  have hα_pos : 0 < α := by
    simp only [α]
    have : 1 / (2 * (N : ℝ) ^ 2) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hle : 1 / α ^ 2 ≤ (α ^ 2 - 2 * α + 4) / (3 * α ^ 2) := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hα_pos) (by positivity)]
    nlinarith [sq_nonneg (α - 1)]
  calc (1 / α ^ 2) ^ ((N : ℝ) ^ 2 * α)
      ≤ ((α ^ 2 - 2 * α + 4) / (3 * α ^ 2)) ^ ((N : ℝ) ^ 2 * α) :=
        Real.rpow_le_rpow (by positivity) hle (by positivity)
    _ ≤ Real.exp 1 := bipartite_alpha_exp_bound N hN

/-! ### Part 3: Weighted AM–GM Product Bound via Bipartite SOS -/

/-- Weighted AM–GM for non-negative `X_i` with non-negative weights `w_i` summing to `W > 0`:
      `∏_i X_i^{w_i} ≤ ( ((∑_i w_i² / W²) * (∑_i X_i)) )^W`.
    Proof: restrict to `S = {i | w_i > 0}` and apply weighted AM–GM twice:
      `∏_{i ∈ S} (X_i / w_i)^{w_i / W} ≤ (∑_i X_i) / W`
    and `∏_{i ∈ S} w_i^{w_i / W} ≤ (∑_i w_i²) / W`. -/
lemma weighted_rpow_prod_le_l2_sum (N : ℕ) (X w : Fin N → ℝ)
    (hX : ∀ i, 0 ≤ X i) (hw : ∀ i, 0 ≤ w i)
    (hW : 0 < ∑ i : Fin N, w i) :
    ∏ i : Fin N, (X i) ^ (w i) ≤
      (((∑ i : Fin N, (w i) ^ 2) / (∑ i : Fin N, w i) ^ 2) * (∑ i : Fin N, X i)) ^
        (∑ i : Fin N, w i) := by
  set W := ∑ i : Fin N, w i
  set S : Finset (Fin N) := Finset.univ.filter (fun i => 0 < w i)
  have hW_S : ∑ i ∈ S, w i = W := by
    simp only [W, S]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    split_ifs with h
    · rfl
    · exact (le_antisymm (le_of_not_gt h) (hw i)).symm
  have hsum_wt : ∑ i ∈ S, (w i / W) = 1 := by
    rw [← Finset.sum_div, hW_S, div_self (ne_of_gt hW)]
  have hprod_S : ∏ i : Fin N, (X i) ^ (w i) = ∏ i ∈ S, (X i) ^ (w i) := by
    symm
    refine Finset.prod_subset (Finset.subset_univ S) (fun i _ hi => ?_)
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    have h0 : w i = 0 := le_antisymm hi (hw i)
    rw [h0, Real.rpow_zero]
  -- Bound 1: `∏_{i ∈ S} (X_i / w_i)^{w_i / W} ≤ (∑ X_i) / W`
  have ham1 := Real.geom_mean_le_arith_mean_weighted S (fun i => w i / W) (fun i => X i / w i)
    (fun i _ => div_nonneg (hw i) (le_of_lt hW)) hsum_wt
    (fun i hi => div_nonneg (hX i) (le_of_lt (Finset.mem_filter.mp hi).2))
  have hrhs1 : ∑ i ∈ S, (w i / W) * (X i / w i) ≤ (∑ i : Fin N, X i) / W := by
    have heq : ∑ i ∈ S, (w i / W) * (X i / w i) = (∑ i ∈ S, X i) / W := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hwi : w i ≠ 0 := ne_of_gt (Finset.mem_filter.mp hi).2
      field_simp [hwi, ne_of_gt hW]
    rw [heq]
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun i _ _ => hX i))
      (le_of_lt hW)
  -- Bound 2: `∏_{i ∈ S} w_i^{w_i / W} ≤ (∑ w_i²) / W`
  have ham2 := Real.geom_mean_le_arith_mean_weighted S (fun i => w i / W) w
    (fun i _ => div_nonneg (hw i) (le_of_lt hW)) hsum_wt (fun i _ => hw i)
  have hrhs2 : ∑ i ∈ S, (w i / W) * w i ≤ (∑ i : Fin N, (w i) ^ 2) / W := by
    have heq : ∑ i ∈ S, (w i / W) * w i = (∑ i ∈ S, (w i) ^ 2) / W := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl (fun i _ => by ring)
    rw [heq]
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun i _ _ => sq_nonneg _))
      (le_of_lt hW)
  -- Multiply Bound 1 and Bound 2
  have hmul : ∏ i ∈ S, (X i) ^ (w i / W) ≤
      ((∑ i : Fin N, (w i) ^ 2) / W ^ 2) * (∑ i : Fin N, X i) := by
    have hlhs : ∏ i ∈ S, (X i) ^ (w i / W) =
        (∏ i ∈ S, (X i / w i) ^ (w i / W)) * (∏ i ∈ S, (w i) ^ (w i / W)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun i hi => ?_)
      have hwi : 0 < w i := (Finset.mem_filter.mp hi).2
      rw [← Real.mul_rpow (div_nonneg (hX i) (le_of_lt hwi)) (le_of_lt hwi),
          div_mul_cancel₀ _ (ne_of_gt hwi)]
    rw [hlhs]
    have h1 := le_trans ham1 hrhs1
    have h2 := le_trans ham2 hrhs2
    have hnn1 : 0 ≤ ∏ i ∈ S, (X i / w i) ^ (w i / W) :=
      Finset.prod_nonneg (fun i hi => Real.rpow_nonneg (div_nonneg (hX i) (le_of_lt (Finset.mem_filter.mp hi).2)) _)
    have hnn2 : 0 ≤ ∏ i ∈ S, (w i) ^ (w i / W) :=
      Finset.prod_nonneg (fun i _ => Real.rpow_nonneg (hw i) _)
    calc (∏ i ∈ S, (X i / w i) ^ (w i / W)) * (∏ i ∈ S, (w i) ^ (w i / W))
        ≤ ((∑ i : Fin N, X i) / W) * ((∑ i : Fin N, (w i) ^ 2) / W) :=
          mul_le_mul h1 h2 hnn2 (div_nonneg (Finset.sum_nonneg (fun i _ => hX i)) (le_of_lt hW))
      _ = ((∑ i : Fin N, (w i) ^ 2) / W ^ 2) * (∑ i : Fin N, X i) := by ring
  -- Raise both sides to the positive power `W`
  have hpow := Real.rpow_le_rpow
    (Finset.prod_nonneg (fun i _ => Real.rpow_nonneg (hX i) _)) hmul (le_of_lt hW)
  have hpow_lhs : (∏ i ∈ S, (X i) ^ (w i / W)) ^ W = ∏ i ∈ S, (X i) ^ (w i) := by
    have hprod_rpow : ∀ (T : Finset (Fin N)) (f : Fin N → ℝ), (∀ i ∈ T, 0 ≤ f i) →
        (∏ i ∈ T, f i) ^ W = ∏ i ∈ T, (f i) ^ W := by
      intro T f hf
      induction T using Finset.induction_on with
      | empty => simp [Real.one_rpow]
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha,
            Real.mul_rpow (hf a (Finset.mem_insert_self a s))
              (Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))),
            ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]
    rw [hprod_rpow S (fun i => (X i) ^ (w i / W)) (fun i _ => Real.rpow_nonneg (hX i) _)]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [← Real.rpow_mul (hX i), div_mul_cancel₀ _ (ne_of_gt hW)]
  rw [hprod_S, ← hpow_lhs]
  exact hpow

/-- Clean standalone algebraic lemma for the interior case `0 < p, 0 < q, p + q = α` of
    `bipartite_max_prod_bound`. -/
private lemma bipartite_interior_core (R2 C2 p q α : ℝ)
    (hR2 : 0 ≤ R2) (hC2 : 0 ≤ C2) (hp : 0 < p) (hq : 0 < q) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hpq : p + q = α) (hRC : R2 + C2 ≤ 1 - α * (1 - α) / 2 - p * q) :
    (R2 / p ^ 2) ^ (p / α) * (C2 / q ^ 2) ^ (q / α) ≤
    ((α ^ 2 - 2 * α + 4) / (3 * α ^ 2)) * (3 / 2 : ℝ) := by
  set t : ℝ := p / α
  have ht0 : 0 < t := div_pos hp hα0
  have ht1 : t < 1 := by simp only [t]; rw [div_lt_one hα0]; linarith
  have h1mt : 1 - t = q / α := by simp only [t]; field_simp [ne_of_gt hα0]; linarith
  rw [← h1mt]
  have hp_eq : p = α * t := by simp only [t]; field_simp [ne_of_gt hα0]
  have hq_eq : q = α * (1 - t) := by rw [h1mt]; field_simp [ne_of_gt hα0]
  have h2am : (R2 / p) ^ t * (C2 / q) ^ (1 - t) ≤ (R2 + C2) / α := by
    have ham := Real.geom_mean_le_arith_mean2_weighted (le_of_lt ht0) (by linarith : 0 ≤ 1 - t)
      (div_nonneg hR2 (le_of_lt hp)) (div_nonneg hC2 (le_of_lt hq)) (by ring)
    have hrhs : t * (R2 / p) + (1 - t) * (C2 / q) = (R2 + C2) / α := by
      rw [h1mt]; simp only [t]; field_simp [ne_of_gt hp, ne_of_gt hq, ne_of_gt hα0]
    linarith
  have hsplit : (R2 / p ^ 2) ^ t * (C2 / q ^ 2) ^ (1 - t) =
      ((R2 / p) ^ t * (C2 / q) ^ (1 - t)) / (α * (t ^ t * (1 - t) ^ (1 - t))) := by
    have h1 : R2 / p ^ 2 = (R2 / p) / p := by field_simp [ne_of_gt hp]
    have h2 : C2 / q ^ 2 = (C2 / q) / q := by field_simp [ne_of_gt hq]
    rw [h1, h2, Real.div_rpow (div_nonneg hR2 (le_of_lt hp)) (le_of_lt hp),
        Real.div_rpow (div_nonneg hC2 (le_of_lt hq)) (le_of_lt hq)]
    have hden : p ^ t * q ^ (1 - t) = α * (t ^ t * (1 - t) ^ (1 - t)) := by
      rw [hp_eq, hq_eq, Real.mul_rpow (le_of_lt hα0) (le_of_lt ht0),
          Real.mul_rpow (le_of_lt hα0) (by linarith)]
      calc α ^ t * t ^ t * (α ^ (1 - t) * (1 - t) ^ (1 - t))
          = (α ^ t * α ^ (1 - t)) * (t ^ t * (1 - t) ^ (1 - t)) := by ring
        _ = α ^ (t + (1 - t)) * (t ^ t * (1 - t) ^ (1 - t)) := by rw [← Real.rpow_add hα0]
        _ = α * (t ^ t * (1 - t) ^ (1 - t)) := by rw [add_sub_cancel, Real.rpow_one]
    have hpos_p : 0 < p ^ t := Real.rpow_pos_of_pos hp t
    have hpos_q : 0 < q ^ (1 - t) := Real.rpow_pos_of_pos hq (1 - t)
    rw [← hden]; field_simp [ne_of_gt hpos_p, ne_of_gt hpos_q]
  rw [hsplit]
  have hden_pos : 0 < t ^ t * (1 - t) ^ (1 - t) :=
    mul_pos (Real.rpow_pos_of_pos ht0 t) (Real.rpow_pos_of_pos (by linarith) (1 - t))
  have hstep1 : ((R2 / p) ^ t * (C2 / q) ^ (1 - t)) / (α * (t ^ t * (1 - t) ^ (1 - t))) ≤
      ((R2 + C2) / α ^ 2) / (t ^ t * (1 - t) ^ (1 - t)) := by
    have h1 : ((R2 / p) ^ t * (C2 / q) ^ (1 - t)) / (α * (t ^ t * (1 - t) ^ (1 - t))) ≤
        ((R2 + C2) / α) / (α * (t ^ t * (1 - t) ^ (1 - t))) :=
      div_le_div_of_nonneg_right h2am (by positivity)
    have h2 : ((R2 + C2) / α) / (α * (t ^ t * (1 - t) ^ (1 - t))) =
        ((R2 + C2) / α ^ 2) / (t ^ t * (1 - t) ^ (1 - t)) := by
      field_simp [ne_of_gt hα0, ne_of_gt hden_pos]
    linarith
  have hnum_le : (R2 + C2) / α ^ 2 ≤ ((α ^ 2 - 2 * α + 4) / (3 * α ^ 2)) * (1 - t * (1 - t)) := by
    have hsym' : R2 + C2 ≤ 1 - α * (1 - α) / 2 - α ^ 2 * (t * (1 - t)) := by
      have : p * q = α ^ 2 * (t * (1 - t)) := by rw [hp_eq, hq_eq]; ring
      linarith
    have hq_ge : (3 / 4 : ℝ) ≤ 1 - t * (1 - t) := by nlinarith [sq_nonneg (t - 1/2)]
    have hid : ((α ^ 2 - 2 * α + 4) / 3) * (1 - t * (1 - t)) -
        (1 - α * (1 - α) / 2 - α ^ 2 * (t * (1 - t))) =
        (1 - α) * (2 + α) / 2 * ((4 / 3) * (1 - t * (1 - t)) - 1) := by ring
    have hnn : 0 ≤ (1 - α) * (2 + α) / 2 * ((4 / 3) * (1 - t * (1 - t)) - 1) := by
      have h1 : 0 ≤ (4 / 3 : ℝ) * (1 - t * (1 - t)) - 1 := by linarith
      have h2 : 0 ≤ (1 - α) * (2 + α) / 2 := by nlinarith
      exact mul_nonneg h2 h1
    have hdiv := div_le_div_of_nonneg_right (show R2 + C2 ≤ ((α ^ 2 - 2 * α + 4) / 3) * (1 - t * (1 - t)) by linarith) (sq_nonneg α)
    have hrhs : ((α ^ 2 - 2 * α + 4) / 3) * (1 - t * (1 - t)) / α ^ 2 =
        ((α ^ 2 - 2 * α + 4) / (3 * α ^ 2)) * (1 - t * (1 - t)) := by ring
    linarith
  have hstep2 : ((R2 + C2) / α ^ 2) / (t ^ t * (1 - t) ^ (1 - t)) ≤
      ((α ^ 2 - 2 * α + 4) / (3 * α ^ 2)) * ((1 - t * (1 - t)) / (t ^ t * (1 - t) ^ (1 - t))) := by
    have := div_le_div_of_nonneg_right hnum_le (le_of_lt hden_pos)
    linarith [show ((α ^ 2 - 2 * α + 4) / (3 * α ^ 2)) * (1 - t * (1 - t)) / (t ^ t * (1 - t) ^ (1 - t)) =
      ((α ^ 2 - 2 * α + 4) / (3 * α ^ 2)) * ((1 - t * (1 - t)) / (t ^ t * (1 - t) ^ (1 - t))) by ring]
  have hstep3 : ((α ^ 2 - 2 * α + 4) / (3 * α ^ 2)) * ((1 - t * (1 - t)) / (t ^ t * (1 - t) ^ (1 - t))) ≤
      ((α ^ 2 - 2 * α + 4) / (3 * α ^ 2)) * (3 / 2 : ℝ) := by
    have hcoeff_nn : 0 ≤ (α ^ 2 - 2 * α + 4) / (3 * α ^ 2) := by
      have : 0 < α ^ 2 - 2 * α + 4 := by nlinarith [sq_nonneg (α - 1)]
      positivity
    exact mul_le_mul_of_nonneg_left (bipartite_entropy_three_halves t ht0 ht1) hcoeff_nn
  exact le_trans hstep1 (le_trans hstep2 hstep3)

/-- **Core Bipartite SOS Product Theorem**:
    For `N ≥ 2`, non-negative sequences `X, Y : Fin N → ℝ` with `∑ X_i ≤ T` and `∑ Y_j ≤ T`
    (`T > 0`), and any distinguished index `i0, j0 : Fin N`:
      `max(X i0, Y j0)^(1/2) · ∏_{(i,j) ≠ (i0, j0)} max(X i, Y j) ≤ e · ((3/2) · (T / N))^(N² - 1/2)`. -/
theorem bipartite_max_prod_bound (N : ℕ) (hN : 2 ≤ N)
    (X Y : Fin N → ℝ) (hX : ∀ i, 0 ≤ X i) (hY : ∀ j, 0 ≤ Y j)
    (T : ℝ) (hT : 0 < T) (hSX : ∑ i : Fin N, X i ≤ T) (hSY : ∑ j : Fin N, Y j ≤ T)
    (i0 j0 : Fin N) :
    (max (X i0) (Y j0)) ^ (1 / 2 : ℝ) *
      ∏ p ∈ (Finset.univ : Finset (Fin N × Fin N)).erase (i0, j0), max (X p.1) (Y p.2) ≤
    Real.exp 1 * ((3 / 2 : ℝ) * (T / (N : ℝ))) ^ ((N : ℝ) ^ 2 - 1 / 2) := by
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hN2pos : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
  set α : ℝ := 1 - 1 / (2 * (N : ℝ) ^ 2)
  have hN2_ge4 : (4 : ℝ) ≤ (N : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith
  have hα_pos : 0 < α := by
    simp only [α]
    have : 1 / (2 * (N : ℝ) ^ 2) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hα_le1 : α ≤ 1 := by
    simp only [α]
    have : 0 ≤ 1 / (2 * (N : ℝ) ^ 2) := by positivity
    linarith
  have hN2α : (N : ℝ) ^ 2 * α = (N : ℝ) ^ 2 - 1 / 2 := by
    simp only [α]; field_simp [ne_of_gt hN2pos]
  -- Weight matrix `W i j = if (i, j) = (i0, j0) then 1/2 else 1`
  let W : Fin N → Fin N → ℝ := fun i j => if i = i0 ∧ j = j0 then (1 / 2 : ℝ) else 1
  let M : Fin N → Fin N → ℝ := fun i j => if Y j ≤ X i then W i j else 0
  let C : Fin N → Fin N → ℝ := fun i j => W i j - M i j
  have hW_nn : ∀ i j, 0 ≤ W i j := fun i j => by simp only [W]; split_ifs <;> norm_num
  have hW_le1 : ∀ i j, W i j ≤ 1 := fun i j => by simp only [W]; split_ifs <;> norm_num
  have hM0 : ∀ i j, 0 ≤ M i j := fun i j => by simp only [M]; split_ifs; exact hW_nn i j; norm_num
  have hM1 : ∀ i j, M i j ≤ 1 := fun i j => by simp only [M]; split_ifs; exact hW_le1 i j; norm_num
  have hC0 : ∀ i j, 0 ≤ C i j := fun i j => by simp only [C, M]; split_ifs <;> linarith [hW_nn i j]
  have hC1 : ∀ i j, C i j ≤ 1 := fun i j => by simp only [C, M]; split_ifs <;> linarith [hW_le1 i j]
  -- Exact sum of `W i j` is `N² - 1/2 = N² α`
  have hsum_W : ∑ i : Fin N, ∑ j : Fin N, W i j = (N : ℝ) ^ 2 * α := by
    have hsplit : ∑ p : Fin N × Fin N, W p.1 p.2 = (N : ℝ) ^ 2 - 1 / 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (i0, j0))]
      have h0 : W i0 j0 = 1 / 2 := by simp [W]
      have hrest : ∑ p ∈ Finset.univ.erase (i0, j0), W p.1 p.2 = ((N : ℝ) ^ 2 - 1) := by
        have h1 : ∀ p ∈ Finset.univ.erase (i0, j0), W p.1 p.2 = 1 := by
          intro p hp
          have hne : p ≠ (i0, j0) := (Finset.mem_erase.mp hp).1
          simp only [W]; split_ifs with h
          · exfalso; apply hne; exact Prod.ext h.1 h.2
          · rfl
        rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, mul_one]
        have h1le : 1 ≤ N * N := by nlinarith
        rw [Nat.cast_sub h1le]; push_cast; ring
      rw [h0, hrest]; ring
    rw [← Fintype.sum_prod_type', hsplit, hN2α]
  -- Step 1: Rewrite LHS as `(∏_i X_i^{wX_i}) * (∏_j Y_j^{wY_j})`
  let wX : Fin N → ℝ := fun i => ∑ j : Fin N, M i j
  let wY : Fin N → ℝ := fun j => ∑ i : Fin N, C i j
  have hwX_nn : ∀ i, 0 ≤ wX i := fun i => Finset.sum_nonneg (fun j _ => hM0 i j)
  have hwY_nn : ∀ j, 0 ≤ wY j := fun j => Finset.sum_nonneg (fun i _ => hC0 i j)
  have hlhs_eq : (max (X i0) (Y j0)) ^ (1 / 2 : ℝ) *
      ∏ p ∈ (Finset.univ : Finset (Fin N × Fin N)).erase (i0, j0), max (X p.1) (Y p.2) =
      (∏ i : Fin N, (X i) ^ (wX i)) * (∏ j : Fin N, (Y j) ^ (wY j)) := by
    have hpt : ∀ p : Fin N × Fin N,
        (max (X p.1) (Y p.2)) ^ (W p.1 p.2) = (X p.1) ^ (M p.1 p.2) * (Y p.2) ^ (C p.1 p.2) := by
      intro ⟨i, j⟩
      by_cases h : Y j ≤ X i
      · simp only [M, C, h, ↓reduceIte, sub_self, Real.rpow_zero, mul_one, max_eq_left h]
      · simp only [M, C, h, ↓reduceIte, sub_zero, Real.rpow_zero, one_mul,
          max_eq_right (le_of_not_ge h)]
    have hprod_all : (max (X i0) (Y j0)) ^ (1 / 2 : ℝ) *
        ∏ p ∈ (Finset.univ : Finset (Fin N × Fin N)).erase (i0, j0), max (X p.1) (Y p.2) =
        ∏ p : Fin N × Fin N, (max (X p.1) (Y p.2)) ^ (W p.1 p.2) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun p : Fin N × Fin N => (max (X p.1) (Y p.2)) ^ (W p.1 p.2))
          (Finset.mem_univ (i0, j0))]
      congr 1
      · simp [W]
      · refine Finset.prod_congr rfl (fun p hp => ?_)
        have hne : p ≠ (i0, j0) := (Finset.mem_erase.mp hp).1
        have hW1 : W p.1 p.2 = 1 := by
          simp only [W]; split_ifs with h
          · exfalso; apply hne; exact Prod.ext h.1 h.2
          · rfl
        rw [hW1, Real.rpow_one]
    rw [hprod_all]
    simp_rw [hpt, Finset.prod_mul_distrib, Fintype.prod_prod_type]
    congr 1
    · refine Finset.prod_congr rfl (fun i _ => ?_)
      simp only [wX]
      exact (Real.rpow_sum_of_nonneg (hX i) (fun j _ => hM0 i j)).symm
    · rw [Finset.prod_comm]
      refine Finset.prod_congr rfl (fun j _ => ?_)
      simp only [wY]
      exact (Real.rpow_sum_of_nonneg (hY j) (fun i _ => hC0 i j)).symm
  rw [hlhs_eq]
  -- Define normalized marginals `r_i, s_j, c_j` and global densities `p, q`
  set r : Fin N → ℝ := fun i => wX i / (N : ℝ)
  set s : Fin N → ℝ := fun j => (∑ i : Fin N, M i j) / (N : ℝ)
  set c : Fin N → ℝ := fun j => wY j / (N : ℝ)
  set p : ℝ := (∑ i : Fin N, ∑ j : Fin N, M i j) / (N : ℝ) ^ 2
  set q : ℝ := (∑ i : Fin N, ∑ j : Fin N, C i j) / (N : ℝ) ^ 2
  have hp_nn : 0 ≤ p := div_nonneg (Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hM0 i j))) (sq_nonneg _)
  have hq_nn : 0 ≤ q := div_nonneg (Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hC0 i j))) (sq_nonneg _)
  have hpq : p + q = α := by
    simp only [p, q, ← add_div, ← Finset.sum_add_distrib]
    have hMC : ∀ i j : Fin N, M i j + C i j = W i j := fun i j => by simp only [C]; ring
    simp_rw [hMC, hsum_W]
    field_simp [ne_of_gt hN2pos]
  have hsum_wX : ∑ i : Fin N, wX i = (N : ℝ) ^ 2 * p := by
    simp only [wX, p]; field_simp [ne_of_gt hN2pos]
  have hsum_wY : ∑ j : Fin N, wY j = (N : ℝ) ^ 2 * q := by
    simp only [wY, q]
    rw [Finset.sum_comm]; field_simp [ne_of_gt hN2pos]
  -- Symmetrized Bipartite SOS bound: `R₂ + C₂ ≤ 1 - α(1 - α)/2 - p q`
  set R2 : ℝ := (∑ i : Fin N, (r i) ^ 2) / (N : ℝ)
  set C2 : ℝ := (∑ j : Fin N, (c j) ^ 2) / (N : ℝ)
  have hR2_nn : 0 ≤ R2 := div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (le_of_lt hNpos)
  have hC2_nn : 0 ≤ C2 := div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (le_of_lt hNpos)
  have hSOS_M := bipartite_sos_matrix_ineq N hN1 M hM0 hM1
  have hSOS_C := bipartite_sos_matrix_ineq N hN1 C hC0 hC1
  -- From `M`: `c j ≤ 1 - s j`, so `C2 ≤ 1 - 2 p + S2`, hence `R2 + C2 ≤ 1 - p + p²`
  have hRC_1 : R2 + C2 ≤ 1 - p + p ^ 2 := by
    have hc_le : ∀ j : Fin N, c j ≤ 1 - s j := by
      intro j
      simp only [c, s, wY]
      have h1 : ∑ i : Fin N, C i j ≤ ∑ i : Fin N, (1 - M i j) :=
        Finset.sum_le_sum (fun i _ => by simp only [C]; linarith [hW_le1 i j])
      have h2 : ∑ i : Fin N, (1 - M i j) = (N : ℝ) - ∑ i : Fin N, M i j := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      have h3 : (∑ i : Fin N, C i j) / (N : ℝ) ≤ ((N : ℝ) - ∑ i : Fin N, M i j) / (N : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) (le_of_lt hNpos)
      have h4 : ((N : ℝ) - ∑ i : Fin N, M i j) / (N : ℝ) = 1 - (∑ i : Fin N, M i j) / (N : ℝ) := by
        field_simp [ne_of_gt hNpos]
      linarith
    have hC2_le : C2 ≤ 1 - 2 * p + (∑ j : Fin N, (s j) ^ 2) / (N : ℝ) := by
      have hsq : ∀ j : Fin N, (c j) ^ 2 ≤ (1 - s j) ^ 2 := fun j =>
        pow_le_pow_left₀ (div_nonneg (hwY_nn j) (le_of_lt hNpos)) (hc_le j) 2
      have hsum_sq : ∑ j : Fin N, (c j) ^ 2 ≤ ∑ j : Fin N, (1 - s j) ^ 2 :=
        Finset.sum_le_sum (fun j _ => hsq j)
      have hexp : ∑ j : Fin N, (1 - s j) ^ 2 = (N : ℝ) - 2 * (N : ℝ) * p + ∑ j : Fin N, (s j) ^ 2 := by
        have hpt : ∀ j : Fin N, (1 - s j) ^ 2 = 1 - 2 * s j + (s j) ^ 2 := fun j => by ring
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        have hs_sum : ∑ j : Fin N, s j = (N : ℝ) * p := by
          simp only [s, p, ← Finset.sum_div]; rw [Finset.sum_comm]; field_simp [ne_of_gt hNpos]
        rw [hs_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]; ring
      have hdiv : (∑ j : Fin N, (c j) ^ 2) / (N : ℝ) ≤ ((N : ℝ) - 2 * (N : ℝ) * p + ∑ j : Fin N, (s j) ^ 2) / (N : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) (le_of_lt hNpos)
      have hrhs : ((N : ℝ) - 2 * (N : ℝ) * p + ∑ j : Fin N, (s j) ^ 2) / (N : ℝ) =
          1 - 2 * p + (∑ j : Fin N, (s j) ^ 2) / (N : ℝ) := by field_simp [ne_of_gt hNpos]
      simpa only [C2] using le_trans hdiv (le_of_eq hrhs)
    linarith [hSOS_M, hC2_le]
  -- Symmetrically from `C`: `r i ≤ 1 - r'_i`, so `R2 + C2 ≤ 1 - q + q²`
  have hRC_2 : R2 + C2 ≤ 1 - q + q ^ 2 := by
    let r' : Fin N → ℝ := fun i => (∑ j : Fin N, C i j) / (N : ℝ)
    have hr_le : ∀ i : Fin N, r i ≤ 1 - r' i := by
      intro i
      simp only [r, r', wX]
      have h1 : ∑ j : Fin N, M i j ≤ ∑ j : Fin N, (1 - C i j) :=
        Finset.sum_le_sum (fun j _ => by simp only [C]; linarith [hW_le1 i j])
      have h2 : ∑ j : Fin N, (1 - C i j) = (N : ℝ) - ∑ j : Fin N, C i j := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      have h3 : (∑ j : Fin N, M i j) / (N : ℝ) ≤ ((N : ℝ) - ∑ j : Fin N, C i j) / (N : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) (le_of_lt hNpos)
      have h4 : ((N : ℝ) - ∑ j : Fin N, C i j) / (N : ℝ) = 1 - (∑ j : Fin N, C i j) / (N : ℝ) := by
        field_simp [ne_of_gt hNpos]
      linarith
    have hR2_le : R2 ≤ 1 - 2 * q + (∑ i : Fin N, (r' i) ^ 2) / (N : ℝ) := by
      have hsq : ∀ i : Fin N, (r i) ^ 2 ≤ (1 - r' i) ^ 2 := fun i =>
        pow_le_pow_left₀ (div_nonneg (hwX_nn i) (le_of_lt hNpos)) (hr_le i) 2
      have hsum_sq : ∑ i : Fin N, (r i) ^ 2 ≤ ∑ i : Fin N, (1 - r' i) ^ 2 :=
        Finset.sum_le_sum (fun i _ => hsq i)
      have hexp : ∑ i : Fin N, (1 - r' i) ^ 2 = (N : ℝ) - 2 * (N : ℝ) * q + ∑ i : Fin N, (r' i) ^ 2 := by
        have hpt : ∀ i : Fin N, (1 - r' i) ^ 2 = 1 - 2 * r' i + (r' i) ^ 2 := fun i => by ring
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        have hr'_sum : ∑ i : Fin N, r' i = (N : ℝ) * q := by
          simp only [r', q, ← Finset.sum_div]; field_simp [ne_of_gt hNpos]
        rw [hr'_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]; ring
      have hdiv : (∑ i : Fin N, (r i) ^ 2) / (N : ℝ) ≤ ((N : ℝ) - 2 * (N : ℝ) * q + ∑ i : Fin N, (r' i) ^ 2) / (N : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) (le_of_lt hNpos)
      have hrhs : ((N : ℝ) - 2 * (N : ℝ) * q + ∑ i : Fin N, (r' i) ^ 2) / (N : ℝ) =
          1 - 2 * q + (∑ i : Fin N, (r' i) ^ 2) / (N : ℝ) := by field_simp [ne_of_gt hNpos]
      simpa only [R2] using le_trans hdiv (le_of_eq hrhs)
    have hC2_eq : (∑ j : Fin N, ((∑ i : Fin N, C i j) / (N : ℝ)) ^ 2) / (N : ℝ) = C2 := rfl
    linarith [hSOS_C, hR2_le, hC2_eq]
  -- Average: `R2 + C2 ≤ 1 - α(1 - α)/2 - p q`
  have hRC_sym : R2 + C2 ≤ 1 - α * (1 - α) / 2 - p * q := by
    have havg : (1 - p + p ^ 2 + (1 - q + q ^ 2)) / 2 = 1 - α * (1 - α) / 2 - p * q := by
      rw [← hpq]; ring
    linarith [hRC_1, hRC_2, havg]
  -- Case split on `p = 0`, `q = 0`, or `0 < p ∧ 0 < q`
  by_cases hp0 : p = 0
  · -- `p = 0 ⇒ wX i = 0` for all `i`, `q = α`
    have hwX0 : ∀ i : Fin N, wX i = 0 := by
      have hsum0 : ∑ i : Fin N, wX i = 0 := by rw [hsum_wX, hp0, mul_zero]
      exact fun i => (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hwX_nn j)).mp hsum0 i (Finset.mem_univ i)
    have hprodX : ∏ i : Fin N, (X i) ^ (wX i) = 1 :=
      Finset.prod_eq_one (fun i _ => by rw [hwX0 i, Real.rpow_zero])
    rw [hprodX, one_mul]
    have hq_eq : q = α := by linarith
    have hWY_pos : 0 < ∑ j : Fin N, wY j := by rw [hsum_wY, hq_eq]; positivity
    have hbd := weighted_rpow_prod_le_l2_sum N Y wY hY hwY_nn hWY_pos
    have hC2_le1 : C2 ≤ 1 := by
      have : ∀ j : Fin N, c j ≤ 1 := fun j => by
        simp only [c, wY]
        have h1 : ∑ i : Fin N, C i j ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum (fun i _ => hC1 i j)
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h1
        exact (div_le_one hNpos).mpr h1
      have hsq : ∑ j : Fin N, (c j) ^ 2 ≤ ∑ _j : Fin N, (1 : ℝ) :=
        Finset.sum_le_sum (fun j _ => by nlinarith [div_nonneg (hwY_nn j) (le_of_lt hNpos), this j])
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hsq
      exact (div_le_one hNpos).mpr hsq
    have hratio_eq : ((∑ j : Fin N, (wY j) ^ 2) / (∑ j : Fin N, wY j) ^ 2) * (∑ j : Fin N, Y j) =
        (C2 / α ^ 2) * ((∑ j : Fin N, Y j) / (N : ℝ)) := by
      rw [hsum_wY, hq_eq]
      have hC2_rw : C2 = (∑ j : Fin N, (wY j) ^ 2) / (N : ℝ) ^ 3 := by
        simp only [C2, c, div_pow, ← Finset.sum_div]; field_simp [ne_of_gt hNpos]
      rw [hC2_rw]; field_simp [ne_of_gt hNpos, ne_of_gt hα_pos]
    rw [hratio_eq, hsum_wY, hq_eq] at hbd
    have hbase_le : (C2 / α ^ 2) * ((∑ j : Fin N, Y j) / (N : ℝ)) ≤
        (1 / α ^ 2) * ((3 / 2 : ℝ) * (T / (N : ℝ))) := by
      have h1 : C2 / α ^ 2 ≤ 1 / α ^ 2 := div_le_div_of_nonneg_right hC2_le1 (sq_nonneg _)
      have h2 : (∑ j : Fin N, Y j) / (N : ℝ) ≤ (3 / 2 : ℝ) * (T / (N : ℝ)) := by
        have := div_le_div_of_nonneg_right hSY (le_of_lt hNpos)
        linarith [div_pos hT hNpos]
      exact mul_le_mul h1 h2 (div_nonneg (Finset.sum_nonneg (fun j _ => hY j)) (le_of_lt hNpos)) (by positivity)
    calc ∏ j : Fin N, (Y j) ^ (wY j)
        ≤ ((C2 / α ^ 2) * ((∑ j : Fin N, Y j) / (N : ℝ))) ^ ((N : ℝ) ^ 2 * α) := hbd
      _ ≤ ((1 / α ^ 2) * ((3 / 2 : ℝ) * (T / (N : ℝ)))) ^ ((N : ℝ) ^ 2 * α) :=
          Real.rpow_le_rpow
            (mul_nonneg (by positivity) (div_nonneg (Finset.sum_nonneg (fun j _ => hY j)) (le_of_lt hNpos)))
            hbase_le (by positivity)
      _ = (1 / α ^ 2) ^ ((N : ℝ) ^ 2 * α) * ((3 / 2 : ℝ) * (T / (N : ℝ))) ^ ((N : ℝ) ^ 2 * α) :=
          Real.mul_rpow (by positivity) (by positivity)
      _ ≤ Real.exp 1 * ((3 / 2 : ℝ) * (T / (N : ℝ))) ^ ((N : ℝ) ^ 2 * α) :=
          mul_le_mul_of_nonneg_right (bipartite_alpha_endpoint_bound N hN) (by positivity)
      _ = Real.exp 1 * ((3 / 2 : ℝ) * (T / (N : ℝ))) ^ ((N : ℝ) ^ 2 - 1 / 2) := by rw [hN2α]
  · by_cases hq0 : q = 0
    · -- `q = 0 ⇒ wY j = 0` for all `j`, `p = α`
      have hwY0 : ∀ j : Fin N, wY j = 0 := by
        have hsum0 : ∑ j : Fin N, wY j = 0 := by rw [hsum_wY, hq0, mul_zero]
        exact fun j => (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hwY_nn i)).mp hsum0 j (Finset.mem_univ j)
      have hprodY : ∏ j : Fin N, (Y j) ^ (wY j) = 1 :=
        Finset.prod_eq_one (fun j _ => by rw [hwY0 j, Real.rpow_zero])
      rw [hprodY, mul_one]
      have hp_eq : p = α := by linarith
      have hWX_pos : 0 < ∑ i : Fin N, wX i := by rw [hsum_wX, hp_eq]; positivity
      have hbd := weighted_rpow_prod_le_l2_sum N X wX hX hwX_nn hWX_pos
      have hR2_le1 : R2 ≤ 1 := by
        have : ∀ i : Fin N, r i ≤ 1 := fun i => by
          simp only [r, wX]
          have h1 : ∑ j : Fin N, M i j ≤ ∑ _j : Fin N, (1 : ℝ) := Finset.sum_le_sum (fun j _ => hM1 i j)
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h1
          exact (div_le_one hNpos).mpr h1
        have hsq : ∑ i : Fin N, (r i) ^ 2 ≤ ∑ _i : Fin N, (1 : ℝ) :=
          Finset.sum_le_sum (fun i _ => by nlinarith [div_nonneg (hwX_nn i) (le_of_lt hNpos), this i])
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hsq
        exact (div_le_one hNpos).mpr hsq
      have hratio_eq : ((∑ i : Fin N, (wX i) ^ 2) / (∑ i : Fin N, wX i) ^ 2) * (∑ i : Fin N, X i) =
          (R2 / α ^ 2) * ((∑ i : Fin N, X i) / (N : ℝ)) := by
        rw [hsum_wX, hp_eq]
        have hR2_rw : R2 = (∑ i : Fin N, (wX i) ^ 2) / (N : ℝ) ^ 3 := by
          simp only [R2, r, div_pow, ← Finset.sum_div]; field_simp [ne_of_gt hNpos]
        rw [hR2_rw]; field_simp [ne_of_gt hNpos, ne_of_gt hα_pos]
      rw [hratio_eq, hsum_wX, hp_eq] at hbd
      have hbase_le : (R2 / α ^ 2) * ((∑ i : Fin N, X i) / (N : ℝ)) ≤
          (1 / α ^ 2) * ((3 / 2 : ℝ) * (T / (N : ℝ))) := by
        have h1 : R2 / α ^ 2 ≤ 1 / α ^ 2 := div_le_div_of_nonneg_right hR2_le1 (sq_nonneg _)
        have h2 : (∑ i : Fin N, X i) / (N : ℝ) ≤ (3 / 2 : ℝ) * (T / (N : ℝ)) := by
          have := div_le_div_of_nonneg_right hSX (le_of_lt hNpos)
          linarith [div_pos hT hNpos]
        exact mul_le_mul h1 h2 (div_nonneg (Finset.sum_nonneg (fun i _ => hX i)) (le_of_lt hNpos)) (by positivity)
      calc ∏ i : Fin N, (X i) ^ (wX i)
          ≤ ((R2 / α ^ 2) * ((∑ i : Fin N, X i) / (N : ℝ))) ^ ((N : ℝ) ^ 2 * α) := hbd
        _ ≤ ((1 / α ^ 2) * ((3 / 2 : ℝ) * (T / (N : ℝ)))) ^ ((N : ℝ) ^ 2 * α) :=
            Real.rpow_le_rpow
              (mul_nonneg (by positivity) (div_nonneg (Finset.sum_nonneg (fun i _ => hX i)) (le_of_lt hNpos)))
              hbase_le (by positivity)
        _ = (1 / α ^ 2) ^ ((N : ℝ) ^ 2 * α) * ((3 / 2 : ℝ) * (T / (N : ℝ))) ^ ((N : ℝ) ^ 2 * α) :=
            Real.mul_rpow (by positivity) (by positivity)
        _ ≤ Real.exp 1 * ((3 / 2 : ℝ) * (T / (N : ℝ))) ^ ((N : ℝ) ^ 2 * α) :=
            mul_le_mul_of_nonneg_right (bipartite_alpha_endpoint_bound N hN) (by positivity)
        _ = Real.exp 1 * ((3 / 2 : ℝ) * (T / (N : ℝ))) ^ ((N : ℝ) ^ 2 - 1 / 2) := by rw [hN2α]
    · -- Interior case: `0 < p` and `0 < q`, with `p + q = α`
      have hp_pos : 0 < p := lt_of_le_of_ne hp_nn (Ne.symm hp0)
      have hq_pos : 0 < q := lt_of_le_of_ne hq_nn (Ne.symm hq0)
      have hWX_pos : 0 < ∑ i : Fin N, wX i := by rw [hsum_wX]; positivity
      have hWY_pos : 0 < ∑ j : Fin N, wY j := by rw [hsum_wY]; positivity
      have hbdX := weighted_rpow_prod_le_l2_sum N X wX hX hwX_nn hWX_pos
      have hbdY := weighted_rpow_prod_le_l2_sum N Y wY hY hwY_nn hWY_pos
      have hX_eq : ((∑ i : Fin N, (wX i) ^ 2) / (∑ i : Fin N, wX i) ^ 2) * (∑ i : Fin N, X i) ≤
          (R2 / p ^ 2) * (T / (N : ℝ)) := by
        rw [hsum_wX]
        have hR2_rw : R2 = (∑ i : Fin N, (wX i) ^ 2) / (N : ℝ) ^ 3 := by
          simp only [R2, r, div_pow, ← Finset.sum_div]; field_simp [ne_of_gt hNpos]
        have heq : ((∑ i : Fin N, (wX i) ^ 2) / ((N : ℝ) ^ 2 * p) ^ 2) * (∑ i : Fin N, X i) =
            (R2 / p ^ 2) * ((∑ i : Fin N, X i) / (N : ℝ)) := by
          rw [hR2_rw]; field_simp [ne_of_gt hNpos, ne_of_gt hp_pos]
        rw [heq]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hSX (le_of_lt hNpos)) (by positivity)
      have hY_eq : ((∑ j : Fin N, (wY j) ^ 2) / (∑ j : Fin N, wY j) ^ 2) * (∑ j : Fin N, Y j) ≤
          (C2 / q ^ 2) * (T / (N : ℝ)) := by
        rw [hsum_wY]
        have hC2_rw : C2 = (∑ j : Fin N, (wY j) ^ 2) / (N : ℝ) ^ 3 := by
          simp only [C2, c, div_pow, ← Finset.sum_div]; field_simp [ne_of_gt hNpos]
        have heq : ((∑ j : Fin N, (wY j) ^ 2) / ((N : ℝ) ^ 2 * q) ^ 2) * (∑ j : Fin N, Y j) =
            (C2 / q ^ 2) * ((∑ j : Fin N, Y j) / (N : ℝ)) := by
          rw [hC2_rw]; field_simp [ne_of_gt hNpos, ne_of_gt hq_pos]
        rw [heq]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hSY (le_of_lt hNpos)) (by positivity)
      have hPX : ∏ i : Fin N, (X i) ^ (wX i) ≤
          ((R2 / p ^ 2) * (T / (N : ℝ))) ^ ((N : ℝ) ^ 2 * p) := by
        have hbase_nn : 0 ≤ ((∑ i : Fin N, (wX i) ^ 2) / (∑ i : Fin N, wX i) ^ 2) * (∑ i : Fin N, X i) :=
          mul_nonneg (div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (sq_nonneg _))
            (Finset.sum_nonneg (fun i _ => hX i))
        have hle := le_trans hbdX (Real.rpow_le_rpow hbase_nn hX_eq (le_of_lt hWX_pos))
        rwa [hsum_wX] at hle
      have hPY : ∏ j : Fin N, (Y j) ^ (wY j) ≤
          ((C2 / q ^ 2) * (T / (N : ℝ))) ^ ((N : ℝ) ^ 2 * q) := by
        have hbase_nn : 0 ≤ ((∑ j : Fin N, (wY j) ^ 2) / (∑ j : Fin N, wY j) ^ 2) * (∑ j : Fin N, Y j) :=
          mul_nonneg (div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (sq_nonneg _))
            (Finset.sum_nonneg (fun j _ => hY j))
        have hle := le_trans hbdY (Real.rpow_le_rpow hbase_nn hY_eq (le_of_lt hWY_pos))
        rwa [hsum_wY] at hle
      have hcore := bipartite_interior_core R2 C2 p q α hR2_nn hC2_nn hp_pos hq_pos hα_pos hα_le1 hpq hRC_sym
      have hprod_bound : (∏ i : Fin N, (X i) ^ (wX i)) * (∏ j : Fin N, (Y j) ^ (wY j)) ≤
          (((R2 / p ^ 2) ^ (p / α) * (C2 / q ^ 2) ^ (q / α)) * (T / (N : ℝ))) ^ ((N : ℝ) ^ 2 * α) := by
        have hmul_XY : (∏ i : Fin N, (X i) ^ (wX i)) * (∏ j : Fin N, (Y j) ^ (wY j)) ≤
            ((R2 / p ^ 2) * (T / (N : ℝ))) ^ ((N : ℝ) ^ 2 * p) *
            ((C2 / q ^ 2) * (T / (N : ℝ))) ^ ((N : ℝ) ^ 2 * q) :=
          mul_le_mul hPX hPY (Finset.prod_nonneg (fun j _ => Real.rpow_nonneg (hY j) _)) (by positivity)
        have hrewrite : ((R2 / p ^ 2) * (T / (N : ℝ))) ^ ((N : ℝ) ^ 2 * p) *
            ((C2 / q ^ 2) * (T / (N : ℝ))) ^ ((N : ℝ) ^ 2 * q) =
            (((R2 / p ^ 2) ^ (p / α) * (C2 / q ^ 2) ^ (q / α)) * (T / (N : ℝ))) ^ ((N : ℝ) ^ 2 * α) := by
          have hp_mul : (N : ℝ) ^ 2 * p = (p / α) * ((N : ℝ) ^ 2 * α) := by field_simp [ne_of_gt hα_pos]
          have hq_mul : (N : ℝ) ^ 2 * q = (q / α) * ((N : ℝ) ^ 2 * α) := by field_simp [ne_of_gt hα_pos]
          rw [Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (by positivity) (by positivity),
              ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
              ← hp_mul, ← hq_mul]
          have hT_comb : (T / (N : ℝ)) ^ ((N : ℝ) ^ 2 * p) * (T / (N : ℝ)) ^ ((N : ℝ) ^ 2 * q) =
              (T / (N : ℝ)) ^ ((N : ℝ) ^ 2 * α) := by
            rw [← Real.rpow_add (div_pos hT hNpos)]
            congr 1; rw [← hpq]; ring
          calc (R2 / p ^ 2) ^ ((N : ℝ) ^ 2 * p) * (T / (N : ℝ)) ^ ((N : ℝ) ^ 2 * p) *
                ((C2 / q ^ 2) ^ ((N : ℝ) ^ 2 * q) * (T / (N : ℝ)) ^ ((N : ℝ) ^ 2 * q))
              = (R2 / p ^ 2) ^ ((N : ℝ) ^ 2 * p) * (C2 / q ^ 2) ^ ((N : ℝ) ^ 2 * q) *
                ((T / (N : ℝ)) ^ ((N : ℝ) ^ 2 * p) * (T / (N : ℝ)) ^ ((N : ℝ) ^ 2 * q)) := by ring
            _ = _ := by rw [hT_comb]
        linarith
      have hnn_base : 0 ≤ ((R2 / p ^ 2) ^ (p / α) * (C2 / q ^ 2) ^ (q / α)) * (T / (N : ℝ)) :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg (div_nonneg hR2_nn (sq_nonneg _)) _)
          (Real.rpow_nonneg (div_nonneg hC2_nn (sq_nonneg _)) _)) (div_nonneg (le_of_lt hT) (le_of_lt hNpos))
      have hα_quad_nn : 0 ≤ (α ^ 2 - 2 * α + 4) / (3 * α ^ 2) := by
        have hq : α ^ 2 - 2 * α + 4 = (α - 1) ^ 2 + 3 := by ring
        have hnum : 0 ≤ α ^ 2 - 2 * α + 4 := by rw [hq]; linarith [sq_nonneg (α - 1)]
        exact div_nonneg hnum (mul_nonneg (by norm_num) (sq_nonneg α))
      have hN2α_nn : 0 ≤ (N : ℝ) ^ 2 * α := mul_nonneg (sq_nonneg _) (le_of_lt hα_pos)
      have h32TN_nn : 0 ≤ (3 / 2 : ℝ) * (T / (N : ℝ)) := mul_nonneg (by norm_num) (div_nonneg (le_of_lt hT) (le_of_lt hNpos))
      calc (∏ i : Fin N, (X i) ^ (wX i)) * (∏ j : Fin N, (Y j) ^ (wY j))
          ≤ (((R2 / p ^ 2) ^ (p / α) * (C2 / q ^ 2) ^ (q / α)) * (T / (N : ℝ))) ^ ((N : ℝ) ^ 2 * α) := hprod_bound
        _ ≤ ((((α ^ 2 - 2 * α + 4) / (3 * α ^ 2)) * (3 / 2 : ℝ)) * (T / (N : ℝ))) ^ ((N : ℝ) ^ 2 * α) :=
            Real.rpow_le_rpow hnn_base (mul_le_mul_of_nonneg_right hcore (div_nonneg (le_of_lt hT) (le_of_lt hNpos))) hN2α_nn
        _ = ((α ^ 2 - 2 * α + 4) / (3 * α ^ 2)) ^ ((N : ℝ) ^ 2 * α) *
            ((3 / 2 : ℝ) * (T / (N : ℝ))) ^ ((N : ℝ) ^ 2 * α) := by
            rw [mul_assoc, Real.mul_rpow hα_quad_nn h32TN_nn]
        _ ≤ Real.exp 1 * ((3 / 2 : ℝ) * (T / (N : ℝ))) ^ ((N : ℝ) ^ 2 * α) :=
            mul_le_mul_of_nonneg_right (bipartite_alpha_exp_bound N hN) (Real.rpow_nonneg h32TN_nn _)
        _ = Real.exp 1 * ((3 / 2 : ℝ) * (T / (N : ℝ))) ^ ((N : ℝ) ^ 2 - 1 / 2) := by rw [hN2α]

/-! ### Part 4: Theorems 2A & 2B — Universal All-k Bipartite SOS Separation Bounds -/

/-- Factor the degree-`2^(2k - 1)` half-norm of `(a, b)` into the `N × N` bipartite difference-of-squares
    product `∏_{ε, δ : Fin (k-1) → Bool} (A(ε)² - B(δ)²)` (`N = 2^(k-1)`). -/
lemma half_norm_eq_bipartite_prod (k : ℕ) (hk : 2 ≤ k) (a b : Fin k → ℕ) :
    let e : Fin (2 * k) ≃ Fin k ⊕ Fin k :=
      (finCongr (by omega : 2 * k = k + k)).trans finSumFinEquiv.symm
    let e' : Fin ((2 * k - 1) + 1) ≃ Fin (2 * k) := finCongr (by omega)
    let c : Fin ((2 * k - 1) + 1) → ℕ := fun i => Sum.elim a b (e (e' i))
    let A : (Fin (k - 1) → Bool) → ℝ := fun ε =>
      Real.sqrt (a ⟨0, by omega⟩) +
        ∑ i : Fin (k - 1), bsign (ε i) * Real.sqrt (a ⟨i.1 + 1, by omega⟩)
    let B : (Fin (k - 1) → Bool) → ℝ := fun δ =>
      Real.sqrt (b ⟨0, by omega⟩) +
        ∑ j : Fin (k - 1), bsign (δ j) * Real.sqrt (b ⟨j.1 + 1, by omega⟩)
    |∏ τ : Fin (2 * k - 1) → Bool,
        (Real.sqrt (c 0) + ∑ i : Fin (2 * k - 1), bsign (τ i) * Real.sqrt (c i.succ))| =
    ∏ p : (Fin (k - 1) → Bool) × (Fin (k - 1) → Bool), |(A p.1) ^ 2 - (B p.2) ^ 2| := by
  intro e e' c A B
  -- Build equivalence `Fin (2k - 1) ≃ (Fin (k - 1) ⊕ Unit ⊕ Fin (k - 1))`
  -- mapping `0..(k-2)` to `a_1..a_{k-1}`, `k-1` to `b_0`, and `k..(2k-2)` to `b_1..b_{k-1}`
  let split : (Fin (2 * k - 1) → Bool) ≃
      ((Fin (k - 1) → Bool) × (Fin (k - 1) → Bool)) × Bool :=
    { toFun := fun τ =>
        ((fun i : Fin (k - 1) => τ ⟨i.1, by omega⟩,
          fun j : Fin (k - 1) => if τ ⟨k - 1, by omega⟩ then τ ⟨k + j.1, by omega⟩
                                  else !(τ ⟨k + j.1, by omega⟩)),
         τ ⟨k - 1, by omega⟩)
      invFun := fun ⟨⟨ε, δ⟩, s⟩ i =>
        if h1 : i.1 < k - 1 then ε ⟨i.1, h1⟩
        else if h2 : i.1 = k - 1 then s
        else if s then δ ⟨i.1 - k, by omega⟩ else !(δ ⟨i.1 - k, by omega⟩)
      left_inv := fun τ => by
        ext ⟨idx, hidx⟩
        dsimp only
        split_ifs with h1 h2 h3
        · rfl
        · congr 1; exact Fin.ext (by dsimp only; omega)
        · congr 1; exact Fin.ext (by dsimp only; omega)
        · simp only [Bool.not_not]; congr 1; exact Fin.ext (by dsimp only; omega)
      right_inv := fun ⟨⟨ε, δ⟩, s⟩ => by
        ext
        · rename_i i
          have h1 : i.1 < k - 1 := i.2
          simp [h1]
        · rename_i j
          have h1 : ¬ (k - 1 < k - 1) := lt_irrefl _
          have h2 : ¬ (k + j.1 < k - 1) := by omega
          have h3 : ¬ (k + j.1 = k - 1) := by omega
          have hsub : k + j.1 - k = j.1 := by omega
          cases s <;> simp [h1, h2, h3, hsub]
        · have h1 : ¬ (k - 1 < k - 1) := lt_irrefl _
          simp [h1] }
  -- Check `c 0 = a 0` and values of `c i.succ`
  have hc0 : c 0 = a ⟨0, by omega⟩ := by
    simp only [c, e, e', Equiv.trans_apply, finCongr_apply]
    have h0 : Fin.cast (by omega : 2 * k = k + k) (Fin.cast (by omega : 2 * k - 1 + 1 = 2 * k) 0) =
        ⟨0, by omega⟩ := Fin.ext rfl
    rw [h0]
    have : finSumFinEquiv.symm (⟨0, by omega⟩ : Fin (k + k)) = Sum.inl ⟨0, by omega⟩ := by
      apply finSumFinEquiv.injective; simp [finSumFinEquiv_apply_left]
    rw [this]; rfl
  have hterm : ∀ τ : Fin (2 * k - 1) → Bool,
      Real.sqrt (c 0) + ∑ i : Fin (2 * k - 1), bsign (τ i) * Real.sqrt (c i.succ) =
      A (split τ).1.1 + bsign (split τ).2 * B (split τ).1.2 := by
    intro τ
    -- Split `∑ i : Fin (2k - 1)` into `Fin (k - 1)` + `{k - 1}` + `Fin (k - 1)`
    let idxEquiv : Fin (2 * k - 1) ≃ (Fin (k - 1) ⊕ Unit) ⊕ Fin (k - 1) :=
      { toFun := fun i =>
          if h1 : i.1 < k - 1 then Sum.inl (Sum.inl ⟨i.1, h1⟩)
          else if h2 : i.1 = k - 1 then Sum.inl (Sum.inr ())
          else Sum.inr ⟨i.1 - k, by omega⟩
        invFun := fun s => match s with
          | Sum.inl (Sum.inl i) => ⟨i.1, by omega⟩
          | Sum.inl (Sum.inr ()) => ⟨k - 1, by omega⟩
          | Sum.inr j => ⟨k + j.1, by omega⟩
        left_inv := fun ⟨idx, hidx⟩ => by
          dsimp only; split_ifs with h1 h2
          · rfl
          · exact Fin.ext (by dsimp only; omega)
          · exact Fin.ext (by dsimp only; omega)
        right_inv := fun s => by
          rcases s with (⟨i⟩ | ⟨⟩) | ⟨j⟩
          · simp [i.2]
          · simp
          · have h1 : ¬ (k + j.1 < k - 1) := by omega
            have h2 : ¬ (k + j.1 = k - 1) := by omega
            have h3 : k + j.1 - k = j.1 := by omega
            simp [h1, h2, h3] }
    rw [Fintype.sum_equiv idxEquiv _
      (fun s => bsign (τ (idxEquiv.symm s)) * Real.sqrt (c (idxEquiv.symm s).succ))
      (fun i => by rw [idxEquiv.symm_apply_apply])]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    have hunit : ∑ u : Unit,
        bsign (τ (idxEquiv.symm (Sum.inl (Sum.inr u)))) * Real.sqrt (c (idxEquiv.symm (Sum.inl (Sum.inr u))).succ) =
        bsign (τ (idxEquiv.symm (Sum.inl (Sum.inr ())))) * Real.sqrt (c (idxEquiv.symm (Sum.inl (Sum.inr ()))).succ) := by
      simp
    rw [hunit]
    have hc_a : ∀ i : Fin (k - 1), c (idxEquiv.symm (Sum.inl (Sum.inl i))).succ = a ⟨i.1 + 1, by omega⟩ := by
      intro i
      simp only [c, e, e', idxEquiv, Equiv.coe_fn_symm_mk, Equiv.trans_apply, finCongr_apply]
      have hcast : Fin.cast (by omega : 2 * k = k + k)
          (Fin.cast (by omega : 2 * k - 1 + 1 = 2 * k) (⟨i.1, by omega⟩ : Fin (2 * k - 1)).succ) =
          ⟨i.1 + 1, by omega⟩ := Fin.ext rfl
      rw [hcast]
      have : finSumFinEquiv.symm (⟨i.1 + 1, by omega⟩ : Fin (k + k)) = Sum.inl ⟨i.1 + 1, by omega⟩ := by
        apply finSumFinEquiv.injective; simp [finSumFinEquiv_apply_left]
      rw [this]; rfl
    have hc_b0 : c (idxEquiv.symm (Sum.inl (Sum.inr ()))).succ = b ⟨0, by omega⟩ := by
      simp only [c, e, e', idxEquiv, Equiv.coe_fn_symm_mk, Equiv.trans_apply, finCongr_apply]
      have hcast : Fin.cast (by omega : 2 * k = k + k)
          (Fin.cast (by omega : 2 * k - 1 + 1 = 2 * k) (⟨k - 1, by omega⟩ : Fin (2 * k - 1)).succ) =
          ⟨k, by omega⟩ := Fin.ext (by simp only [Fin.val_cast, Fin.val_succ]; omega)
      rw [hcast]
      have : finSumFinEquiv.symm (⟨k, by omega⟩ : Fin (k + k)) = Sum.inr ⟨0, by omega⟩ := by
        apply finSumFinEquiv.injective; simp [finSumFinEquiv_apply_right]
      rw [this]; rfl
    have hc_b : ∀ j : Fin (k - 1), c (idxEquiv.symm (Sum.inr j)).succ = b ⟨j.1 + 1, by omega⟩ := by
      intro j
      simp only [c, e, e', idxEquiv, Equiv.coe_fn_symm_mk, Equiv.trans_apply, finCongr_apply]
      have hcast : Fin.cast (by omega : 2 * k = k + k)
          (Fin.cast (by omega : 2 * k - 1 + 1 = 2 * k) (⟨k + j.1, by omega⟩ : Fin (2 * k - 1)).succ) =
          ⟨k + (j.1 + 1), by omega⟩ := Fin.ext (by simp only [Fin.val_cast, Fin.val_succ]; omega)
      rw [hcast]
      have : finSumFinEquiv.symm (⟨k + (j.1 + 1), by omega⟩ : Fin (k + k)) = Sum.inr ⟨j.1 + 1, by omega⟩ := by
        apply finSumFinEquiv.injective; simp [finSumFinEquiv_apply_right, Fin.ext_iff]; omega
      rw [this]; rfl
    simp_rw [hc0, hc_a, hc_b0, hc_b]
    simp only [A, B, split, idxEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, mul_add, Finset.mul_sum]
    have hmul_b : ∀ j : Fin (k - 1),
        bsign (τ ⟨k - 1, by omega⟩) *
          (bsign (if τ ⟨k - 1, by omega⟩ = true then τ ⟨k + j.1, by omega⟩ else !τ ⟨k + j.1, by omega⟩) *
            Real.sqrt (b ⟨j.1 + 1, by omega⟩)) =
        bsign (τ ⟨k + j.1, by omega⟩) * Real.sqrt (b ⟨j.1 + 1, by omega⟩) := by
      intro j
      cases τ ⟨k - 1, by omega⟩ <;> cases τ ⟨k + j.1, by omega⟩ <;> simp [bsign]
    simp_rw [hmul_b]
    ring
  rw [Fintype.prod_equiv split _ (fun q => A q.1.1 + bsign q.2 * B q.1.2) hterm]
  rw [Fintype.prod_prod_type, Finset.abs_prod]
  refine Finset.prod_congr rfl (fun p _ => ?_)
  rw [Fintype.prod_bool]
  simp only [bsign, ↓reduceIte, Bool.false_eq_true, one_mul, neg_mul]
  rw [show (A p.1 + B p.2) * (A p.1 + -B p.2) = (A p.1) ^ 2 - (B p.2) ^ 2 by ring]

/-- Non-degenerate Bipartite SOS lower bound for a general norm floor `M_floor > 0`. -/
private lemma all_k_bipartite_sos_nondeg (k n : ℕ) (hk : 2 ≤ k) (hn : 1 ≤ n)
    (a b : Fin k → ℕ)
    (ha : ∀ i, 1 ≤ a i ∧ a i ≤ n) (hb : ∀ j, 1 ≤ b j ∧ b j ≤ n)
    (M_floor : ℝ)
    (hN_ge : let e : Fin (2 * k) ≃ Fin k ⊕ Fin k :=
              (finCongr (by omega : 2 * k = k + k)).trans finSumFinEquiv.symm
            let e' : Fin ((2 * k - 1) + 1) ≃ Fin (2 * k) := finCongr (by omega)
            let c : Fin ((2 * k - 1) + 1) → ℕ := fun i => Sum.elim a b (e (e' i))
            M_floor ≤ |∏ τ : Fin (2 * k - 1) → Bool,
              (Real.sqrt (c 0) + ∑ i : Fin (2 * k - 1), bsign (τ i) * Real.sqrt (c i.succ))|) :
    M_floor / (2 * Real.exp 1 * ((3 / 2 : ℝ) * (k : ℝ) * (n : ℝ)) ^ (((2 : ℕ) ^ (2 * k - 1) - 1 : ℕ) / 2 : ℝ)) ≤
    |(∑ i : Fin k, Real.sqrt (a i)) - (∑ j : Fin k, Real.sqrt (b j))| := by
  dsimp only at hN_ge
  rw [half_norm_eq_bipartite_prod k hk a b] at hN_ge
  set A : (Fin (k - 1) → Bool) → ℝ := fun ε =>
    Real.sqrt (a ⟨0, by omega⟩) +
      ∑ i : Fin (k - 1), bsign (ε i) * Real.sqrt (a ⟨i.1 + 1, by omega⟩)
  set B : (Fin (k - 1) → Bool) → ℝ := fun δ =>
    Real.sqrt (b ⟨0, by omega⟩) +
      ∑ j : Fin (k - 1), bsign (δ j) * Real.sqrt (b ⟨j.1 + 1, by omega⟩)
  set allTrue : Fin (k - 1) → Bool := fun _ => true
  have hA0 : A allTrue = ∑ i : Fin k, Real.sqrt (a i) := by
    have hk_eq : k = (k - 1) + 1 := by omega
    let eqk : Fin k ≃ Fin ((k - 1) + 1) := finCongr hk_eq
    rw [Fintype.sum_equiv eqk _ (fun i => Real.sqrt (a (eqk.symm i))) (fun i => by rw [eqk.symm_apply_apply]),
        Fin.sum_univ_succ]
    simp only [A, allTrue, bsign, ↓reduceIte, one_mul, eqk, finCongr_symm, finCongr_apply, Fin.cast_zero,
      Fin.val_succ]
    rfl
  have hB0 : B allTrue = ∑ j : Fin k, Real.sqrt (b j) := by
    have hk_eq : k = (k - 1) + 1 := by omega
    let eqk : Fin k ≃ Fin ((k - 1) + 1) := finCongr hk_eq
    rw [Fintype.sum_equiv eqk _ (fun j => Real.sqrt (b (eqk.symm j))) (fun j => by rw [eqk.symm_apply_apply]),
        Fin.sum_univ_succ]
    simp only [B, allTrue, bsign, ↓reduceIte, one_mul, eqk, finCongr_symm, finCongr_apply, Fin.cast_zero,
      Fin.val_succ]
    rfl
  have hA0_nn : 0 ≤ A allTrue := by rw [hA0]; exact Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _)
  have hB0_nn : 0 ≤ B allTrue := by rw [hB0]; exact Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _)
  -- Reindex `Fin (k - 1) → Bool` by `Fin N` where `N = 2^(k - 1) ≥ 2`
  set N : ℕ := 2 ^ (k - 1)
  have hN2 : 2 ≤ N := by
    have : 2 ^ 1 ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    simpa [N] using this
  have hcardN : Fintype.card (Fin (k - 1) → Bool) = N := by
    simp [N, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  let idx : (Fin (k - 1) → Bool) ≃ Fin N := Fintype.equivFinOfCardEq hcardN
  let X : Fin N → ℝ := fun i => (A (idx.symm i)) ^ 2
  let Y : Fin N → ℝ := fun j => (B (idx.symm j)) ^ 2
  set i0 : Fin N := idx allTrue
  -- Parseval upper bounds `∑ X_i ≤ N k n` and `∑ Y_j ≤ N k n`
  have hparseval_X : ∑ i : Fin N, X i ≤ (N : ℝ) * ((k : ℝ) * (n : ℝ)) := by
    have h1 : ∑ i : Fin N, X i = ∑ ε : Fin (k - 1) → Bool, (A ε) ^ 2 :=
      Fintype.sum_equiv idx.symm _ _ (fun _ => rfl)
    rw [h1]
    have hk_eq : (k - 1) + 1 = k := by omega
    let eqk : Fin ((k - 1) + 1) ≃ Fin k := finCongr hk_eq
    have hp := parseval_half_sign_sum (k - 1) (fun i => Real.sqrt (a (eqk i)))
    have hA_eq : ∀ ε : Fin (k - 1) → Bool,
        A ε = Real.sqrt (a (eqk 0)) + ∑ i : Fin (k - 1), bsign (ε i) * Real.sqrt (a (eqk i.succ)) := by
      intro ε; simp only [A, eqk, finCongr_apply]; rfl
    simp_rw [hA_eq, hp]
    have hsum_a : ∑ i : Fin ((k - 1) + 1), (Real.sqrt (a (eqk i))) ^ 2 ≤ (k : ℝ) * (n : ℝ) := by
      have hsq : ∀ i : Fin ((k - 1) + 1), (Real.sqrt (a (eqk i))) ^ 2 = (a (eqk i) : ℝ) :=
        fun i => Real.sq_sqrt (Nat.cast_nonneg _)
      simp_rw [hsq]
      calc ∑ i : Fin ((k - 1) + 1), (a (eqk i) : ℝ)
          ≤ ∑ _i : Fin ((k - 1) + 1), (n : ℝ) := Finset.sum_le_sum (fun i _ => by exact_mod_cast (ha (eqk i)).2)
        _ = ((k - 1 + 1 : ℕ) : ℝ) * (n : ℝ) := by simp
        _ = (k : ℝ) * (n : ℝ) := by rw [hk_eq]
    have hNcast : (2 : ℝ) ^ (k - 1) = (N : ℝ) := by simp [N]
    rw [hNcast]
    exact mul_le_mul_of_nonneg_left hsum_a (Nat.cast_nonneg N)
  have hparseval_Y : ∑ j : Fin N, Y j ≤ (N : ℝ) * ((k : ℝ) * (n : ℝ)) := by
    have h1 : ∑ j : Fin N, Y j = ∑ δ : Fin (k - 1) → Bool, (B δ) ^ 2 :=
      Fintype.sum_equiv idx.symm _ _ (fun _ => rfl)
    rw [h1]
    have hk_eq : (k - 1) + 1 = k := by omega
    let eqk : Fin ((k - 1) + 1) ≃ Fin k := finCongr hk_eq
    have hp := parseval_half_sign_sum (k - 1) (fun j => Real.sqrt (b (eqk j)))
    have hB_eq : ∀ δ : Fin (k - 1) → Bool,
        B δ = Real.sqrt (b (eqk 0)) + ∑ j : Fin (k - 1), bsign (δ j) * Real.sqrt (b (eqk j.succ)) := by
      intro δ; simp only [B, eqk, finCongr_apply]; rfl
    simp_rw [hB_eq, hp]
    have hsum_b : ∑ j : Fin ((k - 1) + 1), (Real.sqrt (b (eqk j))) ^ 2 ≤ (k : ℝ) * (n : ℝ) := by
      have hsq : ∀ j : Fin ((k - 1) + 1), (Real.sqrt (b (eqk j))) ^ 2 = (b (eqk j) : ℝ) :=
        fun j => Real.sq_sqrt (Nat.cast_nonneg _)
      simp_rw [hsq]
      calc ∑ j : Fin ((k - 1) + 1), (b (eqk j) : ℝ)
          ≤ ∑ _j : Fin ((k - 1) + 1), (n : ℝ) := Finset.sum_le_sum (fun j _ => by exact_mod_cast (hb (eqk j)).2)
        _ = ((k - 1 + 1 : ℕ) : ℝ) * (n : ℝ) := by simp
        _ = (k : ℝ) * (n : ℝ) := by rw [hk_eq]
    have hNcast : (2 : ℝ) ^ (k - 1) = (N : ℝ) := by simp [N]
    rw [hNcast]
    exact mul_le_mul_of_nonneg_left hsum_b (Nat.cast_nonneg N)
  -- Split off `(allTrue, allTrue)` and bound cofactor product via `bipartite_max_prod_bound`
  have hprod_reindex : ∏ p : (Fin (k - 1) → Bool) × (Fin (k - 1) → Bool), |(A p.1) ^ 2 - (B p.2) ^ 2| =
      |X i0 - Y i0| * ∏ p ∈ (Finset.univ : Finset (Fin N × Fin N)).erase (i0, i0), |X p.1 - Y p.2| := by
    let eP : ((Fin (k - 1) → Bool) × (Fin (k - 1) → Bool)) ≃ (Fin N × Fin N) := Equiv.prodCongr idx idx
    rw [Fintype.prod_equiv eP _ (fun p => |X p.1 - Y p.2|) (fun p => by simp [eP, X, Y])]
    rw [← Finset.mul_prod_erase Finset.univ (fun p : Fin N × Fin N => |X p.1 - Y p.2|)
        (Finset.mem_univ (i0, i0))]
  rw [hprod_reindex] at hN_ge
  have hmain_fac : |X i0 - Y i0| = |(∑ i : Fin k, Real.sqrt (a i)) - (∑ j : Fin k, Real.sqrt (b j))| *
      (A allTrue + B allTrue) := by
    simp only [X, Y, i0, Equiv.symm_apply_apply]
    rw [show (A allTrue) ^ 2 - (B allTrue) ^ 2 = (A allTrue - B allTrue) * (A allTrue + B allTrue) by ring,
        abs_mul, abs_of_nonneg (add_nonneg hA0_nn hB0_nn), hA0, hB0]
  have hA0B0_le : A allTrue + B allTrue ≤ 2 * (max (X i0) (Y i0)) ^ (1 / 2 : ℝ) := by
    have h1 : A allTrue ≤ (max (X i0) (Y i0)) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq hA0_nn]
      apply Real.sqrt_le_sqrt
      simp only [X, i0, Equiv.symm_apply_apply]; exact le_max_left _ _
    have h2 : B allTrue ≤ (max (X i0) (Y i0)) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq hB0_nn]
      apply Real.sqrt_le_sqrt
      simp only [Y, i0, Equiv.symm_apply_apply]; exact le_max_right _ _
    linarith
  have hrest_le : ∏ p ∈ (Finset.univ : Finset (Fin N × Fin N)).erase (i0, i0), |X p.1 - Y p.2| ≤
      ∏ p ∈ (Finset.univ : Finset (Fin N × Fin N)).erase (i0, i0), max (X p.1) (Y p.2) := by
    gcongr with p _
    have hXp : 0 ≤ X p.1 := sq_nonneg _
    have hYp : 0 ≤ Y p.2 := sq_nonneg _
    rw [abs_le]; constructor <;> linarith [le_max_left (X p.1) (Y p.2), le_max_right (X p.1) (Y p.2)]
  have hT_pos : (0 : ℝ) < (N : ℝ) * ((k : ℝ) * (n : ℝ)) := by
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    positivity
  have hmax_bd := bipartite_max_prod_bound N hN2 X Y (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
    ((N : ℝ) * ((k : ℝ) * (n : ℝ))) hT_pos hparseval_X hparseval_Y i0 i0
  have hTN : ((N : ℝ) * ((k : ℝ) * (n : ℝ))) / (N : ℝ) = (k : ℝ) * (n : ℝ) := by
    have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    field_simp [hNne]
  have hexp_eq : (N : ℝ) ^ 2 - 1 / 2 = (((2 : ℕ) ^ (2 * k - 1) - 1 : ℕ) / 2 : ℝ) := by
    have h2pow : 2 ^ (2 * k - 1) = 2 * N ^ 2 := by
      simp only [N, ← pow_mul, ← pow_succ']
      congr 1; omega
    have h1le : 1 ≤ 2 ^ (2 * k - 1) := Nat.one_le_pow _ 2 (by norm_num)
    rw [Nat.cast_sub h1le, h2pow]; push_cast; ring
  rw [hTN, hexp_eq] at hmax_bd
  have hcof_le : (A allTrue + B allTrue) *
      ∏ p ∈ (Finset.univ : Finset (Fin N × Fin N)).erase (i0, i0), |X p.1 - Y p.2| ≤
      2 * Real.exp 1 * ((3 / 2 : ℝ) * (k : ℝ) * (n : ℝ)) ^ (((2 : ℕ) ^ (2 * k - 1) - 1 : ℕ) / 2 : ℝ) := by
    have hmul := mul_le_mul hA0B0_le hrest_le
      (Finset.prod_nonneg (fun _ _ => abs_nonneg _)) (by positivity)
    have hmul_assoc : (3 / 2 : ℝ) * ((k : ℝ) * (n : ℝ)) = (3 / 2 : ℝ) * (k : ℝ) * (n : ℝ) := by ring
    rw [hmul_assoc] at hmax_bd
    linarith
  have hden_pos : (0 : ℝ) <
      2 * Real.exp 1 * ((3 / 2 : ℝ) * (k : ℝ) * (n : ℝ)) ^ (((2 : ℕ) ^ (2 * k - 1) - 1 : ℕ) / 2 : ℝ) := by
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  rw [div_le_iff₀ hden_pos]
  rw [hmain_fac, mul_assoc] at hN_ge
  calc M_floor
      ≤ |(∑ i : Fin k, Real.sqrt (a i)) - (∑ j : Fin k, Real.sqrt (b j))| *
        ((A allTrue + B allTrue) *
          ∏ p ∈ (Finset.univ : Finset (Fin N × Fin N)).erase (i0, i0), |X p.1 - Y p.2|) := hN_ge
    _ ≤ |(∑ i : Fin k, Real.sqrt (a i)) - (∑ j : Fin k, Real.sqrt (b j))| *
        (2 * Real.exp 1 * ((3 / 2 : ℝ) * (k : ℝ) * (n : ℝ)) ^ (((2 : ℕ) ^ (2 * k - 1) - 1 : ℕ) / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hcof_le (abs_nonneg _)

/-- Helper comparing the degenerate Hamming-halving bound (`|S| ≤ k`) to the even-parity
    Bipartite SOS bound `1 / (√2 · e · ((3/4) k n)^((2^(2k-1)-1)/2))` for ALL `k ≥ 2, n ≥ 1`. -/
private lemma deg_beats_bipartite_even (k n s : ℕ) (hk : 2 ≤ k) (hn : 1 ≤ n)
    (hs1 : 1 ≤ s) (hsk : s ≤ k) :
    1 / (Real.sqrt 2 * Real.exp 1 * ((3 / 4 : ℝ) * (k : ℝ) * (n : ℝ)) ^ (((2 : ℕ) ^ (2 * k - 1) - 1 : ℕ) / 2 : ℝ)) ≤
    2 * (1 / (Real.sqrt (Real.exp 1) * ((s : ℝ) * (n : ℝ)) ^ (((2 : ℕ) ^ (s - 1) - 1 : ℕ) / 2 : ℝ))) := by
  have hk_r : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hn_r : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs_r : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  have hsk_r : (s : ℝ) ≤ k := by exact_mod_cast hsk
  set E1 : ℝ := (((2 : ℕ) ^ (s - 1) - 1 : ℕ) / 2 : ℝ)
  set E2 : ℝ := (((2 : ℕ) ^ (2 * k - 1) - 1 : ℕ) / 2 : ℝ)
  have hE1_nn : 0 ≤ E1 := by positivity
  have hE2_nn : 0 ≤ E2 := by positivity
  have hsn_le : (s : ℝ) * (n : ℝ) ≤ (4 / 3 : ℝ) * ((3 / 4 : ℝ) * (k : ℝ) * (n : ℝ)) := by nlinarith
  set B : ℝ := (3 / 4 : ℝ) * (k : ℝ) * (n : ℝ)
  have hB_ge : (3 / 2 : ℝ) ≤ B := by simp only [B]; nlinarith
  have hB_pos : 0 < B := by linarith
  have hpow_cmp : ((s : ℝ) * (n : ℝ)) ^ E1 ≤ B ^ E2 := by
    have hstep1 : ((s : ℝ) * (n : ℝ)) ^ E1 ≤ ((4 / 3 : ℝ) * B) ^ E1 :=
      Real.rpow_le_rpow (by positivity) hsn_le hE1_nn
    have hdiff_ge : E1 ≤ E2 - E1 := by
      -- Need `2 * (2^(s-1) - 1) ≤ 2^(2k-1) - 1`, i.e., `2^s ≤ 2^(2k-1) + 1`, true since `s ≤ k ≤ 2k - 1`!
      have hpow : 2 ^ s ≤ 2 ^ (2 * k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h1 : 2 * (2 ^ (s - 1) - 1) ≤ 2 ^ (2 * k - 1) - 1 := by
        have hs2 : 2 ^ s = 2 * 2 ^ (s - 1) := by
          obtain ⟨s', rfl⟩ := Nat.exists_eq_add_of_le' hs1
          simp [pow_succ, mul_comm]
        have h1le : 1 ≤ 2 ^ (2 * k - 1) := Nat.one_le_pow _ 2 (by norm_num)
        omega
      have hr : (2 : ℝ) * ((2 ^ (s - 1) - 1 : ℕ) : ℝ) ≤ ((2 ^ (2 * k - 1) - 1 : ℕ) : ℝ) := by
        exact_mod_cast h1
      simp only [E1, E2]; linarith
    have h43_le_B : (4 / 3 : ℝ) ≤ B := by linarith
    calc ((s : ℝ) * (n : ℝ)) ^ E1
        ≤ ((4 / 3 : ℝ) * B) ^ E1 := hstep1
      _ = (4 / 3 : ℝ) ^ E1 * B ^ E1 := Real.mul_rpow (by norm_num) (le_of_lt hB_pos)
      _ ≤ B ^ E1 * B ^ E1 := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by norm_num) h43_le_B hE1_nn) (by positivity)
      _ = B ^ (E1 + E1) := (Real.rpow_add hB_pos E1 E1).symm
      _ ≤ B ^ E2 := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hconst_le : Real.sqrt (Real.exp 1) ≤ 2 * (Real.sqrt 2 * Real.exp 1) := by
    have he1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hsqe : Real.sqrt (Real.exp 1) ≤ Real.exp 1 := by
      have : Real.sqrt (Real.exp 1) ≤ Real.sqrt ((Real.exp 1) ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith)
      rwa [Real.sqrt_sq (by positivity)] at this
    have hs2 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    nlinarith
  have hden_le : Real.sqrt (Real.exp 1) * ((s : ℝ) * (n : ℝ)) ^ E1 ≤
      2 * (Real.sqrt 2 * Real.exp 1 * B ^ E2) := by
    have := mul_le_mul hconst_le hpow_cmp (by positivity) (by positivity)
    linarith
  have hpos1 : 0 < Real.sqrt (Real.exp 1) * ((s : ℝ) * (n : ℝ)) ^ E1 := by positivity
  have hpos2 : 0 < Real.sqrt 2 * Real.exp 1 * B ^ E2 := by positivity
  rw [show 2 * (1 / (Real.sqrt (Real.exp 1) * ((s : ℝ) * (n : ℝ)) ^ E1)) =
      2 / (Real.sqrt (Real.exp 1) * ((s : ℝ) * (n : ℝ)) ^ E1) by ring]
  rw [div_le_div_iff₀ hpos2 hpos1]
  linarith

/-- **GRAND THEOREM 2A (Universal All-k Bipartite SOS Separation Bound)**:
    For EVERY `k ≥ 2`, EVERY `n ≥ 1`, and all `a, b : Fin k → ℕ` with `1 ≤ a_i, b_j ≤ n`
    and `Δ = ∑ √a_i - ∑ √b_j ≠ 0`:
      `|Δ| ≥ 1 / (2 e) · ((3/2) k n)^(-(2^(2k - 2) - 1/2))`.
    Drops the universal base from v2's `2 k n` to `(3/2) k n`, yielding a doubly-exponential
    improvement of `~(4/3)^(2^(2k-2))` over v2 (`26×` at `k=3`, `2.57×10⁷×` at `k=4`, `2.46×10³¹×` at `k=5`). -/
theorem all_k_bipartite_sos_lower_bound (k n : ℕ) (hk : 2 ≤ k) (hn : 1 ≤ n)
    (a b : Fin k → ℕ)
    (ha : ∀ i, 1 ≤ a i ∧ a i ≤ n) (hb : ∀ j, 1 ≤ b j ∧ b j ≤ n)
    (hne : (∑ i : Fin k, Real.sqrt (a i)) - (∑ j : Fin k, Real.sqrt (b j)) ≠ 0) :
    1 / (2 * Real.exp 1 * ((3 / 2 : ℝ) * (k : ℝ) * (n : ℝ)) ^ (((2 : ℕ) ^ (2 * k - 1) - 1 : ℕ) / 2 : ℝ)) ≤
    |(∑ i : Fin k, Real.sqrt (a i)) - (∑ j : Fin k, Real.sqrt (b j))| := by
  let e : Fin (2 * k) ≃ Fin k ⊕ Fin k :=
    (finCongr (by omega : 2 * k = k + k)).trans finSumFinEquiv.symm
  let e' : Fin ((2 * k - 1) + 1) ≃ Fin (2 * k) := finCongr (by omega)
  let c : Fin ((2 * k - 1) + 1) → ℕ := fun i => Sum.elim a b (e (e' i))
  let v : Fin ((2 * k - 1) + 1) → Bool := fun i => Sum.elim (fun _ => true) (fun _ => false) (e (e' i))
  have hc : ∀ i, 1 ≤ c i ∧ c i ≤ n := by
    intro i; simp only [c]; cases e (e' i) with | inl j => exact ha j | inr j => exact hb j
  have hsum : ∑ i : Fin ((2 * k - 1) + 1), bsign (v i) * Real.sqrt (c i) =
      (∑ i : Fin k, Real.sqrt (a i)) - (∑ j : Fin k, Real.sqrt (b j)) := by
    rw [Fintype.sum_equiv e' _ (fun j => bsign (Sum.elim (fun _ => true) (fun _ => false) (e j)) *
        Real.sqrt ((Sum.elim a b (e j) : ℕ) : ℝ)) (fun _ => rfl)]
    rw [Fintype.sum_equiv e _ (fun s => bsign (Sum.elim (fun _ => true) (fun _ => false) s) *
        Real.sqrt ((Sum.elim a b s : ℕ) : ℝ)) (fun _ => rfl)]
    rw [Fintype.sum_sum_type]; simp [bsign, sub_eq_add_neg]
  by_cases hN0 : ∏ τ : Fin (2 * k - 1) → Bool,
      (Real.sqrt (c 0) + ∑ i : Fin (2 * k - 1), bsign (τ i) * Real.sqrt (c i.succ)) = 0
  · -- Degenerate case: Hamming halving gives `|Δ| = 2 |∑_{i ∈ S} ± √c_i|` with `1 ≤ |S| ≤ k`
    rw [Finset.prod_eq_zero_iff] at hN0
    rcases hN0 with ⟨τ, _, hτ0⟩
    let σ : Fin ((2 * k - 1) + 1) → Bool := Fin.cons true τ
    have hσ0 : ∑ i : Fin ((2 * k - 1) + 1), bsign (σ i) * Real.sqrt (c i) = 0 := by
      rw [Fin.sum_univ_succ]; simp only [σ, Fin.cons_zero, Fin.cons_succ]
      rw [show bsign true = 1 from rfl, one_mul]; exact hτ0
    set S1 := Finset.univ.filter (fun i : Fin ((2 * k - 1) + 1) => v i ≠ σ i)
    set S2 := Finset.univ.filter (fun i : Fin ((2 * k - 1) + 1) => v i = σ i)
    have hsum1 : ∑ i : Fin ((2 * k - 1) + 1), bsign (v i) * Real.sqrt (c i) =
        2 * ∑ i ∈ S1, bsign (v i) * Real.sqrt (c i) := by
      have : ∑ i : Fin ((2 * k - 1) + 1), bsign (v i) * Real.sqrt (c i) -
          ∑ i : Fin ((2 * k - 1) + 1), bsign (σ i) * Real.sqrt (c i) =
          2 * ∑ i ∈ S1, bsign (v i) * Real.sqrt (c i) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        cases v i <;> cases σ i <;> simp [bsign] <;> ring
      linarith
    have hsum2 : ∑ i : Fin ((2 * k - 1) + 1), bsign (v i) * Real.sqrt (c i) =
        2 * ∑ i ∈ S2, bsign (v i) * Real.sqrt (c i) := by
      have : ∑ i : Fin ((2 * k - 1) + 1), bsign (v i) * Real.sqrt (c i) +
          ∑ i : Fin ((2 * k - 1) + 1), bsign (σ i) * Real.sqrt (c i) =
          2 * ∑ i ∈ S2, bsign (v i) * Real.sqrt (c i) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        cases v i <;> cases σ i <;> simp [bsign] <;> ring
      linarith
    have hcard_sum : S1.card + S2.card = 2 * k := by
      have hdisj : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]; intro i h1 h2
        simp only [S1, S2, Finset.mem_filter] at h1 h2; exact h1.2 h2.2
      have hunion : S1 ∪ S2 = Finset.univ := by
        ext i; simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact iff_true_intro (ne_or_eq (v i) (σ i))
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]; omega
    have hchoose : ∃ S : Finset (Fin ((2 * k - 1) + 1)), S.card ≤ k ∧
        ∑ i : Fin ((2 * k - 1) + 1), bsign (v i) * Real.sqrt (c i) = 2 * ∑ i ∈ S, bsign (v i) * Real.sqrt (c i) := by
      by_cases h1 : S1.card ≤ k
      · exact ⟨S1, h1, hsum1⟩
      · exact ⟨S2, by omega, hsum2⟩
    rcases hchoose with ⟨S, hS_le, hS_eq⟩
    have hS_pos : 1 ≤ S.card := by
      by_contra h0
      have hemp : S = ∅ := Finset.card_eq_zero.mp (by omega)
      apply hne; rw [← hsum, hS_eq, hemp]; simp
    let eS : Fin S.card ≃ {i : Fin ((2 * k - 1) + 1) // i ∈ S} := (Fintype.equivFinOfCardEq (by simp)).symm
    let cS : Fin S.card → ℕ := fun j => c (eS j).1
    let vS : Fin S.card → Bool := fun j => v (eS j).1
    have hreidx : ∑ j : Fin S.card, bsign (vS j) * Real.sqrt (cS j) =
        ∑ i ∈ S, bsign (v i) * Real.sqrt (c i) := by
      rw [← Finset.sum_attach S]; exact Fintype.sum_equiv eS _ _ (fun _ => rfl)
    have hneS : ∑ j : Fin S.card, bsign (vS j) * Real.sqrt (cS j) ≠ 0 := by
      intro h; apply hne; rw [← hsum, hS_eq, ← hreidx, h, mul_zero]
    have hparS := all_m_parseval_lower_bound S.card hS_pos n hn cS (fun j => hc (eS j).1) vS hneS
    rw [← hsum, hS_eq, ← hreidx, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 := deg_beats_bipartite_even k n S.card hk hn hS_pos hS_le
    have h2 : 1 / (2 * Real.exp 1 * ((3 / 2 : ℝ) * (k : ℝ) * (n : ℝ)) ^ (((2 : ℕ) ^ (2 * k - 1) - 1 : ℕ) / 2 : ℝ)) ≤
        1 / (Real.sqrt 2 * Real.exp 1 * ((3 / 4 : ℝ) * (k : ℝ) * (n : ℝ)) ^ (((2 : ℕ) ^ (2 * k - 1) - 1 : ℕ) / 2 : ℝ)) := by
      apply one_div_le_one_div_of_le
      · have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
        positivity
      · have hs2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
        have hkn_nn : (0 : ℝ) ≤ (k : ℝ) * (n : ℝ) := by positivity
        have hbase : ((3 / 4 : ℝ) * (k : ℝ) * (n : ℝ)) ^ (((2 : ℕ) ^ (2 * k - 1) - 1 : ℕ) / 2 : ℝ) ≤
            ((3 / 2 : ℝ) * (k : ℝ) * (n : ℝ)) ^ (((2 : ℕ) ^ (2 * k - 1) - 1 : ℕ) / 2 : ℝ) :=
          Real.rpow_le_rpow (by positivity) (by nlinarith) (by positivity)
        have hconst : Real.sqrt 2 * Real.exp 1 ≤ 2 * Real.exp 1 :=
          mul_le_mul_of_nonneg_right hs2 (le_of_lt (Real.exp_pos 1))
        exact mul_le_mul hconst hbase (by positivity) (by positivity)
    linarith [h1, h2, hparS]
  · -- Non-degenerate: integer half-norm `|N_half| ≥ 1`
    rcases all_m_half_norm_is_int (2 * k - 1) (by omega) c with ⟨zInt, hzInt⟩
    have hz_ne : zInt ≠ 0 := by intro h; apply hN0; rw [hzInt, h]; simp
    have hN_ge1 : (1 : ℝ) ≤ |∏ τ : Fin (2 * k - 1) → Bool,
        (Real.sqrt (c 0) + ∑ i : Fin (2 * k - 1), bsign (τ i) * Real.sqrt (c i.succ))| := by
      rw [hzInt]; exact_mod_cast Int.one_le_abs hz_ne
    exact all_k_bipartite_sos_nondeg k n hk hn a b ha hb 1 hN_ge1

/-- Helper cancellation identity:
    `2^(2^(2k-2)) / (2 e · ((3/2) k n)^((2^(2k-1)-1)/2)) = 1 / (√2 · e · ((3/4) k n)^((2^(2k-1)-1)/2))`. -/
private lemma two_pow_bipartite_cancel (k : ℕ) (hk : 2 ≤ k) (X : ℝ) (hX : 0 < X) :
    (2 : ℝ) ^ (2 ^ (2 * k - 2)) /
      (2 * Real.exp 1 * (2 * X) ^ (((2 : ℕ) ^ (2 * k - 1) - 1 : ℕ) / 2 : ℝ)) =
    1 / (Real.sqrt 2 * Real.exp 1 * X ^ (((2 : ℕ) ^ (2 * k - 1) - 1 : ℕ) / 2 : ℝ)) := by
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hXpow : 0 < X ^ (((2 : ℕ) ^ (2 * k - 1) - 1 : ℕ) / 2 : ℝ) := Real.rpow_pos_of_pos hX _
  have hsplit : (2 * X) ^ (((2 : ℕ) ^ (2 * k - 1) - 1 : ℕ) / 2 : ℝ) =
      (2 : ℝ) ^ (((2 : ℕ) ^ (2 * k - 1) - 1 : ℕ) / 2 : ℝ) *
      X ^ (((2 : ℕ) ^ (2 * k - 1) - 1 : ℕ) / 2 : ℝ) :=
    Real.mul_rpow (by norm_num) (le_of_lt hX)
  have h2pow : (2 : ℝ) ^ (2 ^ (2 * k - 2)) =
      Real.sqrt 2 * (2 : ℝ) ^ (((2 : ℕ) ^ (2 * k - 1) - 1 : ℕ) / 2 : ℝ) := by
    have h2M : 2 ^ (2 * k - 1) = 2 * 2 ^ (2 * k - 2) := by
      have : 2 * k - 1 = (2 * k - 2) + 1 := by omega
      rw [this, pow_succ, mul_comm]
    have h1le : 1 ≤ 2 ^ (2 * k - 1) := Nat.one_le_pow _ 2 (by norm_num)
    have hexp_eq : (1 / 2 : ℝ) + (((2 : ℕ) ^ (2 * k - 1) - 1 : ℕ) / 2 : ℝ) =
        ((2 ^ (2 * k - 2) : ℕ) : ℝ) := by
      rw [Nat.cast_sub h1le, h2M]; push_cast; ring
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), hexp_eq, Real.rpow_natCast]
  have h2sq : (2 : ℝ) = Real.sqrt 2 * Real.sqrt 2 := (Real.mul_self_sqrt (by norm_num)).symm
  rw [hsplit, h2pow]
  have hs2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ (((2 : ℕ) ^ (2 * k - 1) - 1 : ℕ) / 2 : ℝ) :=
    Real.rpow_pos_of_pos (by norm_num) _
  field_simp [ne_of_gt he, ne_of_gt hXpow, ne_of_gt hs2_pos, ne_of_gt h2r_pos]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- **GRAND THEOREM 2B (Universal All-k Even-Parity Bipartite SOS Separation Bound)**:
    For EVERY `k ≥ 2`, EVERY `n ≥ 1`, and `a, b : Fin k → ℕ` (`1 ≤ a_i, b_j ≤ n`) with
    `∑ a_i ≡ ∑ b_j (mod 2)` and `Δ = ∑ √a_i - ∑ √b_j ≠ 0`:
      `|Δ| ≥ 1 / (√2 · e) · ((3/4) k n)^(-(2^(2k - 2) - 1/2))`,
    improving the classical half-norm / BFMS bound by `(1/(√2 e)) · ((16/3) k)^(2^(2k-2) - 1/2)`
    (`> 10⁸³×` at `k = 4`!). -/
theorem all_k_bipartite_sos_even_parity_lower_bound (k n : ℕ) (hk : 2 ≤ k) (hn : 1 ≤ n)
    (a b : Fin k → ℕ)
    (ha : ∀ i, 1 ≤ a i ∧ a i ≤ n) (hb : ∀ j, 1 ≤ b j ∧ b j ≤ n)
    (hpar : (∑ i : Fin k, a i) % 2 = (∑ j : Fin k, b j) % 2)
    (hne : (∑ i : Fin k, Real.sqrt (a i)) - (∑ j : Fin k, Real.sqrt (b j)) ≠ 0) :
    1 / (Real.sqrt 2 * Real.exp 1 * ((3 / 4 : ℝ) * (k : ℝ) * (n : ℝ)) ^ (((2 : ℕ) ^ (2 * k - 1) - 1 : ℕ) / 2 : ℝ)) ≤
    |(∑ i : Fin k, Real.sqrt (a i)) - (∑ j : Fin k, Real.sqrt (b j))| := by
  let e : Fin (2 * k) ≃ Fin k ⊕ Fin k :=
    (finCongr (by omega : 2 * k = k + k)).trans finSumFinEquiv.symm
  let e' : Fin ((2 * k - 1) + 1) ≃ Fin (2 * k) := finCongr (by omega)
  let c : Fin ((2 * k - 1) + 1) → ℕ := fun i => Sum.elim a b (e (e' i))
  let v : Fin ((2 * k - 1) + 1) → Bool := fun i => Sum.elim (fun _ => true) (fun _ => false) (e (e' i))
  have hc : ∀ i, 1 ≤ c i ∧ c i ≤ n := by
    intro i; simp only [c]; cases e (e' i) with | inl j => exact ha j | inr j => exact hb j
  have hsum : ∑ i : Fin ((2 * k - 1) + 1), bsign (v i) * Real.sqrt (c i) =
      (∑ i : Fin k, Real.sqrt (a i)) - (∑ j : Fin k, Real.sqrt (b j)) := by
    rw [Fintype.sum_equiv e' _ (fun j => bsign (Sum.elim (fun _ => true) (fun _ => false) (e j)) *
        Real.sqrt ((Sum.elim a b (e j) : ℕ) : ℝ)) (fun _ => rfl)]
    rw [Fintype.sum_equiv e _ (fun s => bsign (Sum.elim (fun _ => true) (fun _ => false) s) *
        Real.sqrt ((Sum.elim a b s : ℕ) : ℝ)) (fun _ => rfl)]
    rw [Fintype.sum_sum_type]; simp [bsign, sub_eq_add_neg]
  have heven : Even (∑ i : Fin ((2 * k - 1) + 1), c i) := by
    have hsum_c : ∑ i : Fin ((2 * k - 1) + 1), c i = (∑ i : Fin k, a i) + (∑ j : Fin k, b j) := by
      rw [Fintype.sum_equiv e' _ (fun j => Sum.elim a b (e j)) (fun _ => rfl),
          Fintype.sum_equiv e _ (fun s => Sum.elim a b s) (fun _ => rfl),
          Fintype.sum_sum_type]; simp
    rw [hsum_c, Nat.even_iff]; omega
  by_cases hN0 : ∏ τ : Fin (2 * k - 1) → Bool,
      (Real.sqrt (c 0) + ∑ i : Fin (2 * k - 1), bsign (τ i) * Real.sqrt (c i.succ)) = 0
  · -- Degenerate case: Hamming halving gives `|Δ| = 2 |∑_{i ∈ S} ± √c_i|` with `1 ≤ |S| ≤ k`
    rw [Finset.prod_eq_zero_iff] at hN0
    rcases hN0 with ⟨τ, _, hτ0⟩
    let σ : Fin ((2 * k - 1) + 1) → Bool := Fin.cons true τ
    have hσ0 : ∑ i : Fin ((2 * k - 1) + 1), bsign (σ i) * Real.sqrt (c i) = 0 := by
      rw [Fin.sum_univ_succ]; simp only [σ, Fin.cons_zero, Fin.cons_succ]
      rw [show bsign true = 1 from rfl, one_mul]; exact hτ0
    set S1 := Finset.univ.filter (fun i : Fin ((2 * k - 1) + 1) => v i ≠ σ i)
    set S2 := Finset.univ.filter (fun i : Fin ((2 * k - 1) + 1) => v i = σ i)
    have hsum1 : ∑ i : Fin ((2 * k - 1) + 1), bsign (v i) * Real.sqrt (c i) =
        2 * ∑ i ∈ S1, bsign (v i) * Real.sqrt (c i) := by
      have : ∑ i : Fin ((2 * k - 1) + 1), bsign (v i) * Real.sqrt (c i) -
          ∑ i : Fin ((2 * k - 1) + 1), bsign (σ i) * Real.sqrt (c i) =
          2 * ∑ i ∈ S1, bsign (v i) * Real.sqrt (c i) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        cases v i <;> cases σ i <;> simp [bsign] <;> ring
      linarith
    have hsum2 : ∑ i : Fin ((2 * k - 1) + 1), bsign (v i) * Real.sqrt (c i) =
        2 * ∑ i ∈ S2, bsign (v i) * Real.sqrt (c i) := by
      have : ∑ i : Fin ((2 * k - 1) + 1), bsign (v i) * Real.sqrt (c i) +
          ∑ i : Fin ((2 * k - 1) + 1), bsign (σ i) * Real.sqrt (c i) =
          2 * ∑ i ∈ S2, bsign (v i) * Real.sqrt (c i) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        cases v i <;> cases σ i <;> simp [bsign] <;> ring
      linarith
    have hcard_sum : S1.card + S2.card = 2 * k := by
      have hdisj : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]; intro i h1 h2
        simp only [S1, S2, Finset.mem_filter] at h1 h2; exact h1.2 h2.2
      have hunion : S1 ∪ S2 = Finset.univ := by
        ext i; simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact iff_true_intro (ne_or_eq (v i) (σ i))
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]; omega
    have hchoose : ∃ S : Finset (Fin ((2 * k - 1) + 1)), S.card ≤ k ∧
        ∑ i : Fin ((2 * k - 1) + 1), bsign (v i) * Real.sqrt (c i) = 2 * ∑ i ∈ S, bsign (v i) * Real.sqrt (c i) := by
      by_cases h1 : S1.card ≤ k
      · exact ⟨S1, h1, hsum1⟩
      · exact ⟨S2, by omega, hsum2⟩
    rcases hchoose with ⟨S, hS_le, hS_eq⟩
    have hS_pos : 1 ≤ S.card := by
      by_contra h0
      have hemp : S = ∅ := Finset.card_eq_zero.mp (by omega)
      apply hne; rw [← hsum, hS_eq, hemp]; simp
    let eS : Fin S.card ≃ {i : Fin ((2 * k - 1) + 1) // i ∈ S} := (Fintype.equivFinOfCardEq (by simp)).symm
    let cS : Fin S.card → ℕ := fun j => c (eS j).1
    let vS : Fin S.card → Bool := fun j => v (eS j).1
    have hreidx : ∑ j : Fin S.card, bsign (vS j) * Real.sqrt (cS j) =
        ∑ i ∈ S, bsign (v i) * Real.sqrt (c i) := by
      rw [← Finset.sum_attach S]; exact Fintype.sum_equiv eS _ _ (fun _ => rfl)
    have hneS : ∑ j : Fin S.card, bsign (vS j) * Real.sqrt (cS j) ≠ 0 := by
      intro h; apply hne; rw [← hsum, hS_eq, ← hreidx, h, mul_zero]
    have hparS := all_m_parseval_lower_bound S.card hS_pos n hn cS (fun j => hc (eS j).1) vS hneS
    rw [← hsum, hS_eq, ← hreidx, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 := deg_beats_bipartite_even k n S.card hk hn hS_pos hS_le
    linarith [h1, hparS]
  · -- Non-degenerate: `2^(2^(2k - 2)) | N_half`, cancelling factor of `2` in `(3/2) k n`!
    rcases all_m_even_parity_half_norm_div (2 * k - 1) (by omega) c heven with ⟨z, hz⟩
    have hz_ne : z ≠ 0 := by intro h; apply hN0; rw [hz, h]; simp
    have hexp_sub : 2 * k - 1 - 1 = 2 * k - 2 := by omega
    rw [hexp_sub] at hz
    have hN_ge : (2 : ℝ) ^ (2 ^ (2 * k - 2)) ≤
        |∏ τ : Fin (2 * k - 1) → Bool,
          (Real.sqrt (c 0) + ∑ i : Fin (2 * k - 1), bsign (τ i) * Real.sqrt (c i.succ))| := by
      rw [hz, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 ^ (2 * k - 2)))]
      have h1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz_ne
      nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (2 ^ (2 * k - 2)) by positivity]
    have hbd := all_k_bipartite_sos_nondeg k n hk hn a b ha hb ((2 : ℝ) ^ (2 ^ (2 * k - 2))) hN_ge
    have hkn_pos : (0 : ℝ) < (3 / 4 : ℝ) * (k : ℝ) * (n : ℝ) := by
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      positivity
    have h2X : (3 / 2 : ℝ) * (k : ℝ) * (n : ℝ) = 2 * ((3 / 4 : ℝ) * (k : ℝ) * (n : ℝ)) := by ring
    rw [h2X, two_pow_bipartite_cancel k hk ((3 / 4 : ℝ) * (k : ℝ) * (n : ℝ)) hkn_pos] at hbd
    exact hbd

end SSRK3
