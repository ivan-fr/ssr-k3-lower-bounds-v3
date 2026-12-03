import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic
import SSRK3.NormAndDegeneracy
import SSRK3.AllKParseval

/-!
# Clustered Spread-L Bounds & Universal Galois Exponent-Halving for SSR

This module proves two structural exponent-breaking theorems for the Sum-of-Square-Roots problem:

1. **Theorem 3A (`k3_spread_lower_bound`)**: For `k = 3`, whenever all six integers lie in a
   window `[m, m + L]` (`m ≥ 1`, `L ≥ 1`, `n = m + L`), all 9 inner conjugate factors satisfy
   `|A_i^2 - B_j^2| ≤ 6 L` unconditionally for ALL `m ≥ 1, L ≥ 1`, yielding
   `|Δ| ≥ 1 / (3^12 · 6^10 · n^(13/2) · L^9)` — breaking the generic `-31/2` exponent by
   **9 full powers of `n`** at bounded spread `L = O(1)` (`Ω(n^(-13/2))`) and by **4.5 powers**
   at `L = O(√n)` (`Ω(n^(-11))`).

2. **Theorem 3B (`all_k_spread_collapsed_count`)**: Exact general-`k` combinatorial count of
   collapsed inner factors in the spread-`L` regime:
   `N_small(k) = choose(2k, k) / 2 - (if Even k then choose(k, k/2)^2 / 4 else 0) - 1`
   (`1, 9, 25, 125, ...` powers of `n` saved).

3. **Theorem 4 (`all_m_even_subset_square_lower_bound`, `all_k_subfield_collapse_lower_bound`,
   `k3_subfield_collapse_lower_bound`, plus even-parity boosts)**: Universal Galois Exponent-Halving Theorem —
   for EVERY `k ≥ 2`, whenever ANY non-empty even-cardinality subset `S` of the `2k` integers
   has square product `∏_{i ∈ S} c_i = d^2`, the half-norm splits into two integer quarter-norms
   of degree `2^(2k - 2)` (proved purely via `ℤ[X]` polynomial algebra, zero Galois theory!),
   halving the algebraic degree and reducing the separation exponent of `n` from
   `-(2^(2k-2) - 1/2)` to `-(2^(2k-3) - 1/2)`. For `k = 3`, ANY pair relation (`a_i a_j = □`,
   `b_i b_j = □`, `a_i b_j = □`), ANY 4-term relation (`a_i a_j b_p b_q = □`, `a_1 a_2 a_3 b_p = □`,
   `a_i b_1 b_2 b_3 = □`), or the 6-term relation (`a_1 a_2 a_3 b_1 b_2 b_3 = □`) yields
   `|Δ| ≥ 1 / (√e · (8n)^(15/2))` (and `1 / (√e · (6n)^(15/2))` whenever `|S| ∈ {4, 6}`),
   reducing `-31/2` to `-15/2` (and boosting by `2^(2^(2k-3))` — `256×` at `k = 3` — under even parity!).
-/

namespace SSRK3

open scoped BigOperators
open Polynomial

set_option maxHeartbeats 400000

/-! ### Part 1: Theorem 3A — Clustered / Spread-L Bound for k = 3 -/

/-- For any x, y, z ∈ [m, m + L] (m ≥ 1, L ≥ 1, n = m + L), every signed combination
    A = √x + √y - √z and B = √u + √v - √w satisfies |A^2 - B^2| ≤ 6 L unconditionally. -/
private lemma inner_factor_le_six_L (m L : ℕ) (hm : 1 ≤ m) (hL : 1 ≤ L)
    (a1 a2 a3 b1 b2 b3 : ℕ)
    (ha1 : m ≤ a1 ∧ a1 ≤ m + L) (ha2 : m ≤ a2 ∧ a2 ≤ m + L) (ha3 : m ≤ a3 ∧ a3 ≤ m + L)
    (hb1 : m ≤ b1 ∧ b1 ≤ m + L) (hb2 : m ≤ b2 ∧ b2 ≤ m + L) (hb3 : m ≤ b3 ∧ b3 ≤ m + L) :
    |(Real.sqrt a1 + Real.sqrt a2 - Real.sqrt a3)^2 -
     (Real.sqrt b1 + Real.sqrt b2 - Real.sqrt b3)^2| ≤ 6 * (L : ℝ) := by
  set n : ℕ := m + L
  have hm_r : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hL_r : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hn_eq : (n : ℝ) = (m : ℝ) + (L : ℝ) := by simp [n]
  have hsm : 0 ≤ Real.sqrt m := Real.sqrt_nonneg _
  have hsn : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
  have hbound : ∀ x : ℕ, m ≤ x → x ≤ n → Real.sqrt m ≤ Real.sqrt x ∧ Real.sqrt x ≤ Real.sqrt n := by
    intro x h1 h2
    exact ⟨Real.sqrt_le_sqrt (by exact_mod_cast h1), Real.sqrt_le_sqrt (by exact_mod_cast h2)⟩
  have hA1 := hbound a1 ha1.1 ha1.2
  have hA2 := hbound a2 ha2.1 ha2.2
  have hA3 := hbound a3 ha3.1 ha3.2
  have hB1 := hbound b1 hb1.1 hb1.2
  have hB2 := hbound b2 hb2.1 hb2.2
  have hB3 := hbound b3 hb3.1 hb3.2
  set A := Real.sqrt a1 + Real.sqrt a2 - Real.sqrt a3
  set B := Real.sqrt b1 + Real.sqrt b2 - Real.sqrt b3
  have hAlo : 2 * Real.sqrt m - Real.sqrt n ≤ A := by linarith
  have hAhi : A ≤ 2 * Real.sqrt n - Real.sqrt m := by linarith
  have hBlo : 2 * Real.sqrt m - Real.sqrt n ≤ B := by linarith
  have hBhi : B ≤ 2 * Real.sqrt n - Real.sqrt m := by linarith
  by_cases hcase : L ≤ 3 * m
  · -- Case 1: L ≤ 3m ⇒ n ≤ 4m ⇒ √n ≤ 2√m ⇒ A, B ≥ 0, |A - B| ≤ 3(√n - √m), A + B ≤ 2(√n + √m)
    have hn4m : (n : ℝ) ≤ 4 * (m : ℝ) := by
      have : (L : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast hcase
      linarith
    have hsq_le : Real.sqrt n ≤ 2 * Real.sqrt m := by
      have h1 : (Real.sqrt n)^2 ≤ (2 * Real.sqrt m)^2 := by
        rw [Real.sq_sqrt (Nat.cast_nonneg n), mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
        linarith
      nlinarith
    have hA0 : 0 ≤ A := by linarith
    have hB0 : 0 ≤ B := by linarith
    have hdiff_le : |A - B| ≤ 3 * (Real.sqrt n - Real.sqrt m) := by
      rw [abs_le]; constructor <;> linarith
    have hsum_le : |A + B| ≤ 2 * (Real.sqrt n + Real.sqrt m) := by
      rw [abs_of_nonneg (by linarith)]; linarith
    have hfac : |A^2 - B^2| = |A - B| * |A + B| := by
      rw [show A^2 - B^2 = (A - B) * (A + B) by ring, abs_mul]
    rw [hfac]
    have hmul : |A - B| * |A + B| ≤ (3 * (Real.sqrt n - Real.sqrt m)) * (2 * (Real.sqrt n + Real.sqrt m)) :=
      mul_le_mul hdiff_le hsum_le (abs_nonneg _) (by linarith [Real.sqrt_le_sqrt (by linarith : (m : ℝ) ≤ (n : ℝ))])
    have hprod : (3 * (Real.sqrt n - Real.sqrt m)) * (2 * (Real.sqrt n + Real.sqrt m)) = 6 * (L : ℝ) := by
      have hsqn : (Real.sqrt n)^2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
      have hsqm : (Real.sqrt m)^2 = (m : ℝ) := Real.sq_sqrt (Nat.cast_nonneg m)
      nlinarith
    linarith
  · -- Case 2: L > 3m ⇒ 4n = 4m + 4L < (16/3) L < 6 L, and 0 ≤ A^2, B^2 ≤ 4n
    have h3m_lt : 3 * (m : ℝ) < (L : ℝ) := by exact_mod_cast (Nat.lt_of_not_ge hcase)
    have hsq_bound : ∀ x s : ℝ, 0 ≤ s → -s ≤ x → x ≤ 2 * s → x^2 ≤ 4 * s^2 := fun _ _ _ _ _ => by nlinarith
    have hsqn : (Real.sqrt n)^2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
    have hA_sq : A^2 ≤ 4 * (n : ℝ) := by
      have := hsq_bound A (Real.sqrt n) hsn (by linarith) (by linarith); linarith
    have hB_sq : B^2 ≤ 4 * (n : ℝ) := by
      have := hsq_bound B (Real.sqrt n) hsn (by linarith) (by linarith); linarith
    have habs : |A^2 - B^2| ≤ 4 * (n : ℝ) := by
      rw [abs_le]; constructor <;> linarith [sq_nonneg A, sq_nonneg B]
    linarith

/-- Helper: for any x, y, z ≤ n, |(√x + √y ± √z)^2 - (√u + √v ± √w)^2| ≤ 9 n. -/
private lemma outer_factor_le_nine_n (n a1 a2 a3 b1 b2 b3 : ℕ)
    (ha1 : a1 ≤ n) (ha2 : a2 ≤ n) (ha3 : a3 ≤ n)
    (hb1 : b1 ≤ n) (hb2 : b2 ≤ n) (hb3 : b3 ≤ n)
    (s1 s2 : ℝ) (hs1 : s1 = 1 ∨ s1 = -1) (hs2 : s2 = 1 ∨ s2 = -1) :
    |(Real.sqrt a1 + Real.sqrt a2 + s1 * Real.sqrt a3)^2 -
     (Real.sqrt b1 + Real.sqrt b2 + s2 * Real.sqrt b3)^2| ≤ 9 * (n : ℝ) := by
  have hsq : ∀ (x y z : ℕ) (s : ℝ), x ≤ n → y ≤ n → z ≤ n → (s = 1 ∨ s = -1) →
      (Real.sqrt x + Real.sqrt y + s * Real.sqrt z)^2 ≤ 9 * (n : ℝ) := by
    intro x y z s hx hy hz hs
    have h1 : Real.sqrt x ≤ Real.sqrt n := Real.sqrt_le_sqrt (by exact_mod_cast hx)
    have h2 : Real.sqrt y ≤ Real.sqrt n := Real.sqrt_le_sqrt (by exact_mod_cast hy)
    have h3 : Real.sqrt z ≤ Real.sqrt n := Real.sqrt_le_sqrt (by exact_mod_cast hz)
    have hsqn : (Real.sqrt n)^2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
    rcases hs with rfl | rfl
    · have hlo : 0 ≤ Real.sqrt x + Real.sqrt y + 1 * Real.sqrt z := by positivity
      have hhi : Real.sqrt x + Real.sqrt y + 1 * Real.sqrt z ≤ 3 * Real.sqrt n := by linarith
      nlinarith
    · have hlo : -3 * Real.sqrt n ≤ Real.sqrt x + Real.sqrt y + (-1) * Real.sqrt z := by
        linarith [Real.sqrt_nonneg x, Real.sqrt_nonneg y]
      have hhi : Real.sqrt x + Real.sqrt y + (-1) * Real.sqrt z ≤ 3 * Real.sqrt n := by
        linarith [Real.sqrt_nonneg z]
      nlinarith
  have hA := hsq a1 a2 a3 s1 ha1 ha2 ha3 hs1
  have hB := hsq b1 b2 b3 s2 hb1 hb2 hb3 hs2
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (Real.sqrt a1 + Real.sqrt a2 + s1 * Real.sqrt a3),
    sq_nonneg (Real.sqrt b1 + Real.sqrt b2 + s2 * Real.sqrt b3)]

/-- GRAND THEOREM 3A (Clustered / Spread-L Exponent-Breaking Bound for k = 3):
    Whenever all six integers lie in `[m, m + L]` (`m ≥ 1`, `L ≥ 1`, `n = m + L`) and `Δ ≠ 0`:
      `|Δ| ≥ 1 / (3^12 · 6^10 · n^(13/2) · L^9)`.
    At `L = O(1)` this gives `Ω(n^(-13/2))` (saving 9 full powers of `n` over `-31/2`);
    at `L = O(√n)` it gives `Ω(n^(-11))` (saving 4.5 full powers of `n`). -/
theorem k3_spread_lower_bound (m L a1 a2 a3 b1 b2 b3 : ℕ)
    (hm : 1 ≤ m) (hL : 1 ≤ L)
    (ha1 : m ≤ a1 ∧ a1 ≤ m + L) (ha2 : m ≤ a2 ∧ a2 ≤ m + L) (ha3 : m ≤ a3 ∧ a3 ≤ m + L)
    (hb1 : m ≤ b1 ∧ b1 ≤ m + L) (hb2 : m ≤ b2 ∧ b2 ≤ m + L) (hb3 : m ≤ b3 ∧ b3 ≤ m + L)
    (hne : diff3 a1 a2 a3 b1 b2 b3 ≠ 0) :
    1 / ((3 : ℝ)^12 * (6 : ℝ)^10 * ((m + L : ℕ) : ℝ)^6 * Real.sqrt (m + L) * (L : ℝ)^9) ≤
    |diff3 a1 a2 a3 b1 b2 b3| := by
  set n : ℕ := m + L
  have hsqrt_eq : Real.sqrt ((m : ℝ) + (L : ℝ)) = Real.sqrt (n : ℝ) := by simp [n]
  rw [hsqrt_eq]
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast hL
  have h1n : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have h1L : (1 : ℝ) ≤ L := by exact_mod_cast hL
  by_cases hM0 : M3 a1 a2 a3 b1 b2 b3 = 0
  · -- Degenerate case: M3 = 0 ⇒ |Δ| ≥ 1 / (2 n √n) ≥ target!
    have hdeg := k3_degenerate_lower_bound n a1 a2 a3 b1 b2 b3 hn1
      (by omega) ha1.2 (by omega) ha2.2 (by omega) ha3.2
      (by omega) hb1.2 (by omega) hb2.2 (by omega) hb3.2 hne hM0
    refine le_trans ?_ hdeg
    apply one_div_le_one_div_of_le (by positivity)
    have hn6 : (n : ℝ) ≤ (n : ℝ)^6 := by
      have : (n : ℝ)^1 ≤ (n : ℝ)^6 := pow_le_pow_right₀ h1n (by norm_num)
      simpa using this
    have hL9 : (1 : ℝ) ≤ (L : ℝ)^9 := one_le_pow₀ h1L
    have hconst : (2 : ℝ) ≤ (3 : ℝ)^12 * (6 : ℝ)^10 := by norm_num
    have h1 : 2 * (n : ℝ) ≤ (3 : ℝ)^12 * (6 : ℝ)^10 * (n : ℝ)^6 :=
      mul_le_mul hconst hn6 (by positivity) (by positivity)
    have h2 : 2 * (n : ℝ) * Real.sqrt n ≤ (3 : ℝ)^12 * (6 : ℝ)^10 * (n : ℝ)^6 * Real.sqrt n :=
      mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
    have h3 : (3 : ℝ)^12 * (6 : ℝ)^10 * (n : ℝ)^6 * Real.sqrt n ≤
        (3 : ℝ)^12 * (6 : ℝ)^10 * (n : ℝ)^6 * Real.sqrt n * (L : ℝ)^9 :=
      le_mul_of_one_le_right (by positivity) hL9
    exact le_trans h2 h3
  · -- Non-degenerate case: |M3| ≥ 1!
    rcases M3_is_int a1 a2 a3 b1 b2 b3 with ⟨zInt, hzInt⟩
    have hz_ne : zInt ≠ 0 := by intro h; apply hM0; rw [hzInt, h]; simp
    have hM_ge1 : (1 : ℝ) ≤ |M3 a1 a2 a3 b1 b2 b3| := by
      rw [hzInt]; exact_mod_cast Int.one_le_abs hz_ne
    set x1 := Real.sqrt a1; set x2 := Real.sqrt a2; set x3 := Real.sqrt a3
    set y1 := Real.sqrt b1; set y2 := Real.sqrt b2; set y3 := Real.sqrt b3
    -- Bound the main factor |A0^2 - B0^2| ≤ 6 √n |Δ|
    have hmain : |(A0 x1 x2 x3)^2 - (A0 y1 y2 y3)^2| ≤ 6 * Real.sqrt n * |diff3 a1 a2 a3 b1 b2 b3| := by
      have hfac : (A0 x1 x2 x3)^2 - (A0 y1 y2 y3)^2 =
          (A0 x1 x2 x3 + A0 y1 y2 y3) * diff3 a1 a2 a3 b1 b2 b3 := by
        unfold A0 diff3; simp only [x1, x2, x3, y1, y2, y3]; ring
      rw [hfac, abs_mul]
      have hsum_le : |A0 x1 x2 x3 + A0 y1 y2 y3| ≤ 6 * Real.sqrt n := by
        unfold A0; simp only [x1, x2, x3, y1, y2, y3]
        rw [abs_of_nonneg (by positivity)]
        have := Real.sqrt_le_sqrt (by exact_mod_cast ha1.2 : (a1 : ℝ) ≤ n)
        have := Real.sqrt_le_sqrt (by exact_mod_cast ha2.2 : (a2 : ℝ) ≤ n)
        have := Real.sqrt_le_sqrt (by exact_mod_cast ha3.2 : (a3 : ℝ) ≤ n)
        have := Real.sqrt_le_sqrt (by exact_mod_cast hb1.2 : (b1 : ℝ) ≤ n)
        have := Real.sqrt_le_sqrt (by exact_mod_cast hb2.2 : (b2 : ℝ) ≤ n)
        have := Real.sqrt_le_sqrt (by exact_mod_cast hb3.2 : (b3 : ℝ) ≤ n)
        linarith
      exact mul_le_mul_of_nonneg_right hsum_le (abs_nonneg _)
    -- Bound the 6 mixed factors by 9n each
    have h01 : |(A0 x1 x2 x3)^2 - (A1 y1 y2 y3)^2| ≤ 9 * (n : ℝ) := by
      have := outer_factor_le_nine_n n a1 a2 a3 b1 b2 b3 ha1.2 ha2.2 ha3.2 hb1.2 hb2.2 hb3.2 1 (-1) (Or.inl rfl) (Or.inr rfl)
      convert this using 2; unfold A0 A1; simp only [x1, x2, x3, y1, y2, y3]; ring
    have h02 : |(A0 x1 x2 x3)^2 - (A2 y1 y2 y3)^2| ≤ 9 * (n : ℝ) := by
      have := outer_factor_le_nine_n n a1 a2 a3 b1 b3 b2 ha1.2 ha2.2 ha3.2 hb1.2 hb3.2 hb2.2 1 (-1) (Or.inl rfl) (Or.inr rfl)
      convert this using 2; unfold A0 A2; simp only [x1, x2, x3, y1, y2, y3]; ring
    have h03 : |(A0 x1 x2 x3)^2 - (A3 y1 y2 y3)^2| ≤ 9 * (n : ℝ) := by
      have := outer_factor_le_nine_n n a1 a2 a3 b2 b3 b1 ha1.2 ha2.2 ha3.2 hb2.2 hb3.2 hb1.2 1 (-1) (Or.inl rfl) (Or.inr rfl)
      convert this using 2; unfold A0 A3; simp only [x1, x2, x3, y1, y2, y3]; ring
    have h10 : |(A1 x1 x2 x3)^2 - (A0 y1 y2 y3)^2| ≤ 9 * (n : ℝ) := by
      have := outer_factor_le_nine_n n a1 a2 a3 b1 b2 b3 ha1.2 ha2.2 ha3.2 hb1.2 hb2.2 hb3.2 (-1) 1 (Or.inr rfl) (Or.inl rfl)
      convert this using 2; unfold A0 A1; simp only [x1, x2, x3, y1, y2, y3]; ring
    have h20 : |(A2 x1 x2 x3)^2 - (A0 y1 y2 y3)^2| ≤ 9 * (n : ℝ) := by
      have := outer_factor_le_nine_n n a1 a3 a2 b1 b2 b3 ha1.2 ha3.2 ha2.2 hb1.2 hb2.2 hb3.2 (-1) 1 (Or.inr rfl) (Or.inl rfl)
      convert this using 2; unfold A0 A2; simp only [x1, x2, x3, y1, y2, y3]; ring
    have h30 : |(A3 x1 x2 x3)^2 - (A0 y1 y2 y3)^2| ≤ 9 * (n : ℝ) := by
      have := outer_factor_le_nine_n n a2 a3 a1 b1 b2 b3 ha2.2 ha3.2 ha1.2 hb1.2 hb2.2 hb3.2 (-1) 1 (Or.inr rfl) (Or.inl rfl)
      convert this using 2; unfold A0 A3; simp only [x1, x2, x3, y1, y2, y3]; ring
    -- Bound the 9 inner factors by 6L each
    have h11 : |(A1 x1 x2 x3)^2 - (A1 y1 y2 y3)^2| ≤ 6 * (L : ℝ) := by
      have := inner_factor_le_six_L m L hm hL a1 a2 a3 b1 b2 b3 ha1 ha2 ha3 hb1 hb2 hb3
      convert this using 2; unfold A1; simp only [x1, x2, x3, y1, y2, y3]
    have h12 : |(A1 x1 x2 x3)^2 - (A2 y1 y2 y3)^2| ≤ 6 * (L : ℝ) := by
      have := inner_factor_le_six_L m L hm hL a1 a2 a3 b1 b3 b2 ha1 ha2 ha3 hb1 hb3 hb2
      convert this using 2; unfold A1 A2; simp only [x1, x2, x3, y1, y2, y3]; ring
    have h13 : |(A1 x1 x2 x3)^2 - (A3 y1 y2 y3)^2| ≤ 6 * (L : ℝ) := by
      have := inner_factor_le_six_L m L hm hL a1 a2 a3 b2 b3 b1 ha1 ha2 ha3 hb2 hb3 hb1
      convert this using 2; unfold A1 A3; simp only [x1, x2, x3, y1, y2, y3]; ring
    have h21 : |(A2 x1 x2 x3)^2 - (A1 y1 y2 y3)^2| ≤ 6 * (L : ℝ) := by
      have := inner_factor_le_six_L m L hm hL a1 a3 a2 b1 b2 b3 ha1 ha3 ha2 hb1 hb2 hb3
      convert this using 2; unfold A1 A2; simp only [x1, x2, x3, y1, y2, y3]; ring
    have h22 : |(A2 x1 x2 x3)^2 - (A2 y1 y2 y3)^2| ≤ 6 * (L : ℝ) := by
      have := inner_factor_le_six_L m L hm hL a1 a3 a2 b1 b3 b2 ha1 ha3 ha2 hb1 hb3 hb2
      convert this using 2; unfold A2; simp only [x1, x2, x3, y1, y2, y3]; ring
    have h23 : |(A2 x1 x2 x3)^2 - (A3 y1 y2 y3)^2| ≤ 6 * (L : ℝ) := by
      have := inner_factor_le_six_L m L hm hL a1 a3 a2 b2 b3 b1 ha1 ha3 ha2 hb2 hb3 hb1
      convert this using 2; unfold A2 A3; simp only [x1, x2, x3, y1, y2, y3]; ring
    have h31 : |(A3 x1 x2 x3)^2 - (A1 y1 y2 y3)^2| ≤ 6 * (L : ℝ) := by
      have := inner_factor_le_six_L m L hm hL a2 a3 a1 b1 b2 b3 ha2 ha3 ha1 hb1 hb2 hb3
      convert this using 2; unfold A1 A3; simp only [x1, x2, x3, y1, y2, y3]; ring
    have h32 : |(A3 x1 x2 x3)^2 - (A2 y1 y2 y3)^2| ≤ 6 * (L : ℝ) := by
      have := inner_factor_le_six_L m L hm hL a2 a3 a1 b1 b3 b2 ha2 ha3 ha1 hb1 hb3 hb2
      convert this using 2; unfold A2 A3; simp only [x1, x2, x3, y1, y2, y3]; ring
    have h33 : |(A3 x1 x2 x3)^2 - (A3 y1 y2 y3)^2| ≤ 6 * (L : ℝ) := by
      have := inner_factor_le_six_L m L hm hL a2 a3 a1 b2 b3 b1 ha2 ha3 ha1 hb2 hb3 hb1
      convert this using 2; unfold A3; simp only [x1, x2, x3, y1, y2, y3]; ring
    -- Multiply all 16 factor bounds cleanly
    have hM_ub : |M3 a1 a2 a3 b1 b2 b3| ≤
        (3 : ℝ)^12 * (6 : ℝ)^10 * (n : ℝ)^6 * Real.sqrt n * (L : ℝ)^9 * |diff3 a1 a2 a3 b1 b2 b3| := by
      have mul2 : ∀ {a b c d : ℝ}, 0 ≤ a → a ≤ b → 0 ≤ c → c ≤ d → a * c ≤ b * d :=
        fun ha hab hc hcd => mul_le_mul hab hcd hc (le_trans ha hab)
      have mul4 : ∀ {a1 b1 a2 b2 a3 b3 a4 b4 : ℝ},
          0 ≤ a1 → a1 ≤ b1 → 0 ≤ a2 → a2 ≤ b2 → 0 ≤ a3 → a3 ≤ b3 → 0 ≤ a4 → a4 ≤ b4 →
          a1 * a2 * a3 * a4 ≤ b1 * b2 * b3 * b4 := fun h1 h1' h2 h2' h3 h3' h4 h4' =>
        mul2 (mul_nonneg (mul_nonneg h1 h2) h3) (mul2 (mul_nonneg h1 h2) (mul2 h1 h1' h2 h2') h3 h3') h4 h4'
      have hG0 := mul4 (abs_nonneg _) hmain (abs_nonneg _) h10 (abs_nonneg _) h20 (abs_nonneg _) h30
      have hG1 := mul4 (abs_nonneg _) h01 (abs_nonneg _) h11 (abs_nonneg _) h21 (abs_nonneg _) h31
      have hG2 := mul4 (abs_nonneg _) h02 (abs_nonneg _) h12 (abs_nonneg _) h22 (abs_nonneg _) h32
      have hG3 := mul4 (abs_nonneg _) h03 (abs_nonneg _) h13 (abs_nonneg _) h23 (abs_nonneg _) h33
      have hM_eq : |M3 a1 a2 a3 b1 b2 b3| =
          (|(A0 x1 x2 x3)^2 - (A0 y1 y2 y3)^2| * |(A1 x1 x2 x3)^2 - (A0 y1 y2 y3)^2| *
           |(A2 x1 x2 x3)^2 - (A0 y1 y2 y3)^2| * |(A3 x1 x2 x3)^2 - (A0 y1 y2 y3)^2|) *
          (|(A0 x1 x2 x3)^2 - (A1 y1 y2 y3)^2| * |(A1 x1 x2 x3)^2 - (A1 y1 y2 y3)^2| *
           |(A2 x1 x2 x3)^2 - (A1 y1 y2 y3)^2| * |(A3 x1 x2 x3)^2 - (A1 y1 y2 y3)^2|) *
          (|(A0 x1 x2 x3)^2 - (A2 y1 y2 y3)^2| * |(A1 x1 x2 x3)^2 - (A2 y1 y2 y3)^2| *
           |(A2 x1 x2 x3)^2 - (A2 y1 y2 y3)^2| * |(A3 x1 x2 x3)^2 - (A2 y1 y2 y3)^2|) *
          (|(A0 x1 x2 x3)^2 - (A3 y1 y2 y3)^2| * |(A1 x1 x2 x3)^2 - (A3 y1 y2 y3)^2| *
           |(A2 x1 x2 x3)^2 - (A3 y1 y2 y3)^2| * |(A3 x1 x2 x3)^2 - (A3 y1 y2 y3)^2|) := by
        unfold M3 M3_real; simp only [x1, x2, x3, y1, y2, y3, abs_mul]
      rw [hM_eq]
      have hprod := mul4 (by positivity) hG0 (by positivity) hG1 (by positivity) hG2 (by positivity) hG3
      have hrhs : (6 * Real.sqrt n * |diff3 a1 a2 a3 b1 b2 b3| * (9 * (n : ℝ)) * (9 * (n : ℝ)) * (9 * (n : ℝ))) *
          (9 * (n : ℝ) * (6 * (L : ℝ)) * (6 * (L : ℝ)) * (6 * (L : ℝ))) *
          (9 * (n : ℝ) * (6 * (L : ℝ)) * (6 * (L : ℝ)) * (6 * (L : ℝ))) *
          (9 * (n : ℝ) * (6 * (L : ℝ)) * (6 * (L : ℝ)) * (6 * (L : ℝ))) =
          (3 : ℝ)^12 * (6 : ℝ)^10 * (n : ℝ)^6 * Real.sqrt n * (L : ℝ)^9 * |diff3 a1 a2 a3 b1 b2 b3| := by ring
      linarith
    rw [div_le_iff₀ (by positivity)]
    have hmul_comm : |diff3 a1 a2 a3 b1 b2 b3| * ((3 : ℝ)^12 * (6 : ℝ)^10 * (n : ℝ)^6 * Real.sqrt n * (L : ℝ)^9) =
        (3 : ℝ)^12 * (6 : ℝ)^10 * (n : ℝ)^6 * Real.sqrt n * (L : ℝ)^9 * |diff3 a1 a2 a3 b1 b2 b3| := by ring
    linarith

/-- **GRAND THEOREM 3A' (Even-Parity Clustered / Spread-L `65536×` Boost for `k = 3`)**:
    Whenever `a_i, b_j ∈ [m, m + L]` (`m ≥ 1`, `L ≥ 1`, `n = m + L`),
    `a1 + a2 + a3 ≡ b1 + b2 + b3 (mod 2)`, and `Δ ≠ 0`:
      `|Δ| ≥ 65536 / (3^12 · 6^10 · n^(13/2) · L^9) = 64 / (3^22 · n^(13/2) · L^9)`. -/
theorem k3_spread_even_parity_lower_bound (m L a1 a2 a3 b1 b2 b3 : ℕ)
    (hm : 1 ≤ m) (hL : 1 ≤ L)
    (ha1 : m ≤ a1 ∧ a1 ≤ m + L) (ha2 : m ≤ a2 ∧ a2 ≤ m + L) (ha3 : m ≤ a3 ∧ a3 ≤ m + L)
    (hb1 : m ≤ b1 ∧ b1 ≤ m + L) (hb2 : m ≤ b2 ∧ b2 ≤ m + L) (hb3 : m ≤ b3 ∧ b3 ≤ m + L)
    (hpar : (a1 + a2 + a3) % 2 = (b1 + b2 + b3) % 2)
    (hne : diff3 a1 a2 a3 b1 b2 b3 ≠ 0) :
    64 / ((3 : ℝ)^22 * ((m + L : ℕ) : ℝ)^6 * Real.sqrt (m + L) * (L : ℝ)^9) ≤
    |diff3 a1 a2 a3 b1 b2 b3| := by
  set n : ℕ := m + L
  have hsqrt_eq : Real.sqrt ((m : ℝ) + (L : ℝ)) = Real.sqrt (n : ℝ) := by simp [n]
  rw [hsqrt_eq]
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast hL
  have h1n : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have h1L : (1 : ℝ) ≤ L := by exact_mod_cast hL
  by_cases hM0 : M3 a1 a2 a3 b1 b2 b3 = 0
  · have hdeg := k3_degenerate_lower_bound n a1 a2 a3 b1 b2 b3 hn1
      (by omega) ha1.2 (by omega) ha2.2 (by omega) ha3.2
      (by omega) hb1.2 (by omega) hb2.2 (by omega) hb3.2 hne hM0
    refine le_trans ?_ hdeg
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hn6 : (n : ℝ) ≤ (n : ℝ)^6 := by
      have : (n : ℝ)^1 ≤ (n : ℝ)^6 := pow_le_pow_right₀ h1n (by norm_num)
      simpa using this
    have hL9 : (1 : ℝ) ≤ (L : ℝ)^9 := one_le_pow₀ h1L
    have hconst : (128 : ℝ) ≤ (3 : ℝ)^22 := by norm_num
    have h1 : 128 * (n : ℝ) ≤ (3 : ℝ)^22 * (n : ℝ)^6 :=
      mul_le_mul hconst hn6 (by positivity) (by positivity)
    have h2 : 128 * (n : ℝ) * Real.sqrt n ≤ (3 : ℝ)^22 * (n : ℝ)^6 * Real.sqrt n :=
      mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
    have h3 : (3 : ℝ)^22 * (n : ℝ)^6 * Real.sqrt n ≤
        (3 : ℝ)^22 * (n : ℝ)^6 * Real.sqrt n * (L : ℝ)^9 :=
      le_mul_of_one_le_right (by positivity) hL9
    linarith
  · rcases M3_even_parity_div_65536 a1 a2 a3 b1 b2 b3 hpar with ⟨zInt, hzInt⟩
    have hz_ne : zInt ≠ 0 := by intro h; apply hM0; rw [hzInt, h]; simp
    have hM_ge : (65536 : ℝ) ≤ |M3 a1 a2 a3 b1 b2 b3| := by
      rw [hzInt, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 65536)]
      have : (1 : ℝ) ≤ |(zInt : ℝ)| := by exact_mod_cast Int.one_le_abs hz_ne
      linarith
    set x1 := Real.sqrt a1; set x2 := Real.sqrt a2; set x3 := Real.sqrt a3
    set y1 := Real.sqrt b1; set y2 := Real.sqrt b2; set y3 := Real.sqrt b3
    have hmain : |(A0 x1 x2 x3)^2 - (A0 y1 y2 y3)^2| ≤ 6 * Real.sqrt n * |diff3 a1 a2 a3 b1 b2 b3| := by
      have hfac : (A0 x1 x2 x3)^2 - (A0 y1 y2 y3)^2 =
          (A0 x1 x2 x3 + A0 y1 y2 y3) * diff3 a1 a2 a3 b1 b2 b3 := by
        unfold A0 diff3; simp only [x1, x2, x3, y1, y2, y3]; ring
      rw [hfac, abs_mul]
      have hsum_le : |A0 x1 x2 x3 + A0 y1 y2 y3| ≤ 6 * Real.sqrt n := by
        unfold A0; simp only [x1, x2, x3, y1, y2, y3]
        rw [abs_of_nonneg (by positivity)]
        have := Real.sqrt_le_sqrt (by exact_mod_cast ha1.2 : (a1 : ℝ) ≤ n)
        have := Real.sqrt_le_sqrt (by exact_mod_cast ha2.2 : (a2 : ℝ) ≤ n)
        have := Real.sqrt_le_sqrt (by exact_mod_cast ha3.2 : (a3 : ℝ) ≤ n)
        have := Real.sqrt_le_sqrt (by exact_mod_cast hb1.2 : (b1 : ℝ) ≤ n)
        have := Real.sqrt_le_sqrt (by exact_mod_cast hb2.2 : (b2 : ℝ) ≤ n)
        have := Real.sqrt_le_sqrt (by exact_mod_cast hb3.2 : (b3 : ℝ) ≤ n)
        linarith
      exact mul_le_mul_of_nonneg_right hsum_le (abs_nonneg _)
    have h01 : |(A0 x1 x2 x3)^2 - (A1 y1 y2 y3)^2| ≤ 9 * (n : ℝ) := by
      have := outer_factor_le_nine_n n a1 a2 a3 b1 b2 b3 ha1.2 ha2.2 ha3.2 hb1.2 hb2.2 hb3.2 1 (-1) (Or.inl rfl) (Or.inr rfl)
      convert this using 2; unfold A0 A1; simp only [x1, x2, x3, y1, y2, y3]; ring
    have h02 : |(A0 x1 x2 x3)^2 - (A2 y1 y2 y3)^2| ≤ 9 * (n : ℝ) := by
      have := outer_factor_le_nine_n n a1 a2 a3 b1 b3 b2 ha1.2 ha2.2 ha3.2 hb1.2 hb3.2 hb2.2 1 (-1) (Or.inl rfl) (Or.inr rfl)
      convert this using 2; unfold A0 A2; simp only [x1, x2, x3, y1, y2, y3]; ring
    have h03 : |(A0 x1 x2 x3)^2 - (A3 y1 y2 y3)^2| ≤ 9 * (n : ℝ) := by
      have := outer_factor_le_nine_n n a1 a2 a3 b2 b3 b1 ha1.2 ha2.2 ha3.2 hb2.2 hb3.2 hb1.2 1 (-1) (Or.inl rfl) (Or.inr rfl)
      convert this using 2; unfold A0 A3; simp only [x1, x2, x3, y1, y2, y3]; ring
    have h10 : |(A1 x1 x2 x3)^2 - (A0 y1 y2 y3)^2| ≤ 9 * (n : ℝ) := by
      have := outer_factor_le_nine_n n a1 a2 a3 b1 b2 b3 ha1.2 ha2.2 ha3.2 hb1.2 hb2.2 hb3.2 (-1) 1 (Or.inr rfl) (Or.inl rfl)
      convert this using 2; unfold A0 A1; simp only [x1, x2, x3, y1, y2, y3]; ring
    have h20 : |(A2 x1 x2 x3)^2 - (A0 y1 y2 y3)^2| ≤ 9 * (n : ℝ) := by
      have := outer_factor_le_nine_n n a1 a3 a2 b1 b2 b3 ha1.2 ha3.2 ha2.2 hb1.2 hb2.2 hb3.2 (-1) 1 (Or.inr rfl) (Or.inl rfl)
      convert this using 2; unfold A0 A2; simp only [x1, x2, x3, y1, y2, y3]; ring
    have h30 : |(A3 x1 x2 x3)^2 - (A0 y1 y2 y3)^2| ≤ 9 * (n : ℝ) := by
      have := outer_factor_le_nine_n n a2 a3 a1 b1 b2 b3 ha2.2 ha3.2 ha1.2 hb1.2 hb2.2 hb3.2 (-1) 1 (Or.inr rfl) (Or.inl rfl)
      convert this using 2; unfold A0 A3; simp only [x1, x2, x3, y1, y2, y3]; ring
    have h11 : |(A1 x1 x2 x3)^2 - (A1 y1 y2 y3)^2| ≤ 6 * (L : ℝ) := by
      have := inner_factor_le_six_L m L hm hL a1 a2 a3 b1 b2 b3 ha1 ha2 ha3 hb1 hb2 hb3
      convert this using 2; unfold A1; simp only [x1, x2, x3, y1, y2, y3]
    have h12 : |(A1 x1 x2 x3)^2 - (A2 y1 y2 y3)^2| ≤ 6 * (L : ℝ) := by
      have := inner_factor_le_six_L m L hm hL a1 a2 a3 b1 b3 b2 ha1 ha2 ha3 hb1 hb3 hb2
      convert this using 2; unfold A1 A2; simp only [x1, x2, x3, y1, y2, y3]; ring
    have h13 : |(A1 x1 x2 x3)^2 - (A3 y1 y2 y3)^2| ≤ 6 * (L : ℝ) := by
      have := inner_factor_le_six_L m L hm hL a1 a2 a3 b2 b3 b1 ha1 ha2 ha3 hb2 hb3 hb1
      convert this using 2; unfold A1 A3; simp only [x1, x2, x3, y1, y2, y3]; ring
    have h21 : |(A2 x1 x2 x3)^2 - (A1 y1 y2 y3)^2| ≤ 6 * (L : ℝ) := by
      have := inner_factor_le_six_L m L hm hL a1 a3 a2 b1 b2 b3 ha1 ha3 ha2 hb1 hb2 hb3
      convert this using 2; unfold A1 A2; simp only [x1, x2, x3, y1, y2, y3]; ring
    have h22 : |(A2 x1 x2 x3)^2 - (A2 y1 y2 y3)^2| ≤ 6 * (L : ℝ) := by
      have := inner_factor_le_six_L m L hm hL a1 a3 a2 b1 b3 b2 ha1 ha3 ha2 hb1 hb3 hb2
      convert this using 2; unfold A2; simp only [x1, x2, x3, y1, y2, y3]; ring
    have h23 : |(A2 x1 x2 x3)^2 - (A3 y1 y2 y3)^2| ≤ 6 * (L : ℝ) := by
      have := inner_factor_le_six_L m L hm hL a1 a3 a2 b2 b3 b1 ha1 ha3 ha2 hb2 hb3 hb1
      convert this using 2; unfold A2 A3; simp only [x1, x2, x3, y1, y2, y3]; ring
    have h31 : |(A3 x1 x2 x3)^2 - (A1 y1 y2 y3)^2| ≤ 6 * (L : ℝ) := by
      have := inner_factor_le_six_L m L hm hL a2 a3 a1 b1 b2 b3 ha2 ha3 ha1 hb1 hb2 hb3
      convert this using 2; unfold A1 A3; simp only [x1, x2, x3, y1, y2, y3]; ring
    have h32 : |(A3 x1 x2 x3)^2 - (A2 y1 y2 y3)^2| ≤ 6 * (L : ℝ) := by
      have := inner_factor_le_six_L m L hm hL a2 a3 a1 b1 b3 b2 ha2 ha3 ha1 hb1 hb3 hb2
      convert this using 2; unfold A2 A3; simp only [x1, x2, x3, y1, y2, y3]; ring
    have h33 : |(A3 x1 x2 x3)^2 - (A3 y1 y2 y3)^2| ≤ 6 * (L : ℝ) := by
      have := inner_factor_le_six_L m L hm hL a2 a3 a1 b2 b3 b1 ha2 ha3 ha1 hb2 hb3 hb1
      convert this using 2; unfold A3; simp only [x1, x2, x3, y1, y2, y3]; ring
    have hM_ub : |M3 a1 a2 a3 b1 b2 b3| ≤
        (3 : ℝ)^12 * (6 : ℝ)^10 * (n : ℝ)^6 * Real.sqrt n * (L : ℝ)^9 * |diff3 a1 a2 a3 b1 b2 b3| := by
      have mul2 : ∀ {a b c d : ℝ}, 0 ≤ a → a ≤ b → 0 ≤ c → c ≤ d → a * c ≤ b * d :=
        fun ha hab hc hcd => mul_le_mul hab hcd hc (le_trans ha hab)
      have mul4 : ∀ {a1 b1 a2 b2 a3 b3 a4 b4 : ℝ},
          0 ≤ a1 → a1 ≤ b1 → 0 ≤ a2 → a2 ≤ b2 → 0 ≤ a3 → a3 ≤ b3 → 0 ≤ a4 → a4 ≤ b4 →
          a1 * a2 * a3 * a4 ≤ b1 * b2 * b3 * b4 := fun h1 h1' h2 h2' h3 h3' h4 h4' =>
        mul2 (mul_nonneg (mul_nonneg h1 h2) h3) (mul2 (mul_nonneg h1 h2) (mul2 h1 h1' h2 h2') h3 h3') h4 h4'
      have hG0 := mul4 (abs_nonneg _) hmain (abs_nonneg _) h10 (abs_nonneg _) h20 (abs_nonneg _) h30
      have hG1 := mul4 (abs_nonneg _) h01 (abs_nonneg _) h11 (abs_nonneg _) h21 (abs_nonneg _) h31
      have hG2 := mul4 (abs_nonneg _) h02 (abs_nonneg _) h12 (abs_nonneg _) h22 (abs_nonneg _) h32
      have hG3 := mul4 (abs_nonneg _) h03 (abs_nonneg _) h13 (abs_nonneg _) h23 (abs_nonneg _) h33
      have hM_eq : |M3 a1 a2 a3 b1 b2 b3| =
          (|(A0 x1 x2 x3)^2 - (A0 y1 y2 y3)^2| * |(A1 x1 x2 x3)^2 - (A0 y1 y2 y3)^2| *
           |(A2 x1 x2 x3)^2 - (A0 y1 y2 y3)^2| * |(A3 x1 x2 x3)^2 - (A0 y1 y2 y3)^2|) *
          (|(A0 x1 x2 x3)^2 - (A1 y1 y2 y3)^2| * |(A1 x1 x2 x3)^2 - (A1 y1 y2 y3)^2| *
           |(A2 x1 x2 x3)^2 - (A1 y1 y2 y3)^2| * |(A3 x1 x2 x3)^2 - (A1 y1 y2 y3)^2|) *
          (|(A0 x1 x2 x3)^2 - (A2 y1 y2 y3)^2| * |(A1 x1 x2 x3)^2 - (A2 y1 y2 y3)^2| *
           |(A2 x1 x2 x3)^2 - (A2 y1 y2 y3)^2| * |(A3 x1 x2 x3)^2 - (A2 y1 y2 y3)^2|) *
          (|(A0 x1 x2 x3)^2 - (A3 y1 y2 y3)^2| * |(A1 x1 x2 x3)^2 - (A3 y1 y2 y3)^2| *
           |(A2 x1 x2 x3)^2 - (A3 y1 y2 y3)^2| * |(A3 x1 x2 x3)^2 - (A3 y1 y2 y3)^2|) := by
        unfold M3 M3_real; simp only [x1, x2, x3, y1, y2, y3, abs_mul]
      rw [hM_eq]
      have hprod := mul4 (by positivity) hG0 (by positivity) hG1 (by positivity) hG2 (by positivity) hG3
      have hrhs : (6 * Real.sqrt n * |diff3 a1 a2 a3 b1 b2 b3| * (9 * (n : ℝ)) * (9 * (n : ℝ)) * (9 * (n : ℝ))) *
          (9 * (n : ℝ) * (6 * (L : ℝ)) * (6 * (L : ℝ)) * (6 * (L : ℝ))) *
          (9 * (n : ℝ) * (6 * (L : ℝ)) * (6 * (L : ℝ)) * (6 * (L : ℝ))) *
          (9 * (n : ℝ) * (6 * (L : ℝ)) * (6 * (L : ℝ)) * (6 * (L : ℝ))) =
          (3 : ℝ)^12 * (6 : ℝ)^10 * (n : ℝ)^6 * Real.sqrt n * (L : ℝ)^9 * |diff3 a1 a2 a3 b1 b2 b3| := by ring
      linarith
    rw [div_le_iff₀ (by positivity)]
    have hcancel : (65536 : ℝ) ≤ 1024 * (|diff3 a1 a2 a3 b1 b2 b3| * ((3 : ℝ)^22 * (n : ℝ)^6 * Real.sqrt n * (L : ℝ)^9)) := by
      have heq : (3 : ℝ)^12 * (6 : ℝ)^10 * (n : ℝ)^6 * Real.sqrt n * (L : ℝ)^9 * |diff3 a1 a2 a3 b1 b2 b3| =
          1024 * (|diff3 a1 a2 a3 b1 b2 b3| * ((3 : ℝ)^22 * (n : ℝ)^6 * Real.sqrt n * (L : ℝ)^9)) := by ring
      linarith
    linarith

/-! ### Part 2: Theorem 3B — Exact General-k Combinatorial Count of Spread-Collapsed Factors -/

/-- Number of `false` entries (minus signs) in a sign vector `ε : Fin m → Bool`. -/
def minusCount {m : ℕ} (ε : Fin m → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin m => ε i = false)).card

/-- Signed weight `1 + ∑_{i < k-1} (±1) = k - 2 * minusCount ε` for a `k`-term conjugate
    with leading sign `+1`. -/
def sgnWeight (k : ℕ) (ε : Fin (k - 1) → Bool) : ℤ :=
  (k : ℤ) - 2 * (minusCount ε : ℤ)

/-- Cardinality of `{ε : Fin m → Bool | minusCount ε = r}` equals `m.choose r`. -/
private lemma card_minusCount_eq (m r : ℕ) :
    ((Finset.univ : Finset (Fin m → Bool)).filter (fun ε => minusCount ε = r)).card =
    Nat.choose m r := by
  let f : (Fin m → Bool) ≃ Finset (Fin m) :=
    { toFun := fun ε => Finset.univ.filter (fun i => ε i = false)
      invFun := fun s i => !(decide (i ∈ s))
      left_inv := fun ε => by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
        cases ε i <;> simp
      right_inv := fun s => by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_false',
          decide_eq_true_eq] }
  have hcard : ((Finset.univ : Finset (Fin m → Bool)).filter (fun ε => minusCount ε = r)).card =
      ((Finset.univ : Finset (Finset (Fin m))).filter (fun s => s.card = r)).card := by
    refine Finset.card_bij (fun ε _ => f ε) ?_ ?_ ?_
    · intro ε hε; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hε ⊢
      exact hε
    · intro ε1 _ ε2 _ h; exact f.injective h
    · intro s hs; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      refine ⟨f.symm s, ?_, f.apply_symm_apply s⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      change (f (f.symm s)).card = r
      rw [f.apply_symm_apply]; exact hs
  rw [hcard]
  have hpow : (Finset.univ : Finset (Finset (Fin m))).filter (fun s => s.card = r) =
      Finset.powersetCard r (Finset.univ : Finset (Fin m)) := by
    ext s; simp [Finset.mem_powersetCard]
  rw [hpow, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Vandermonde sum of squared binomials: `∑ r ∈ range (m+1), C(m, r)^2 = C(2m, m)`. -/
private lemma sum_choose_sq (m : ℕ) :
    ∑ r ∈ Finset.range (m + 1), (Nat.choose m r)^2 = Nat.choose (2 * m) m := by
  have hv2 : Nat.choose (m + m) m = ∑ r ∈ Finset.range (m + 1), Nat.choose m r * Nat.choose m (m - r) := by
    rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => Nat.choose m i * Nat.choose m j) m]
  rw [show 2 * m = m + m by omega, hv2]
  refine Finset.sum_congr rfl (fun r hr => ?_)
  have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rw [Nat.choose_symm hrm, sq]

/-- Off-diagonal Vandermonde sum: `∑ r ∈ range (m+1), C(m, r) * C(m, m + 1 - r) = C(2m, m + 1)`. -/
private lemma sum_choose_shifted (m : ℕ) :
    ∑ r ∈ Finset.range (m + 1), Nat.choose m r * Nat.choose m (m + 1 - r) = Nat.choose (2 * m) (m + 1) := by
  have hv : Nat.choose (m + m) (m + 1) =
      ∑ r ∈ Finset.range (m + 2), Nat.choose m r * Nat.choose m (m + 1 - r) := by
    rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => Nat.choose m i * Nat.choose m j) (m + 1)]
  conv_rhs => rw [show 2 * m = m + m by omega, hv, Finset.sum_range_succ]
  have hzero : Nat.choose m (m + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
  simp [hzero]

/-- GRAND THEOREM 3B (Exact General-k Count of Spread-Collapsed Inner Factors):
    For every `k ≥ 2`, the number of non-main sign pairs `(ε, δ)` with `|sgnWeight k ε| = |sgnWeight k δ|`
    (which all collapse from `O(n)` to `O(L)` when `a_i, b_j ∈ [m, m + L]`) is exactly:
      `N_small(k) = C(2k, k) / 2 - (if Even k then C(k, k/2)^2 / 4 else 0) - 1`. -/
theorem all_k_spread_collapsed_count (k : ℕ) (hk : 2 ≤ k) :
    ((Finset.univ : Finset ((Fin (k - 1) → Bool) × (Fin (k - 1) → Bool))).filter
      (fun p => |sgnWeight k p.1| = |sgnWeight k p.2| ∧
                p ≠ (fun _ => true, fun _ => true))).card =
    Nat.choose (2 * k) k / 2 - (if Even k then (Nat.choose k (k / 2))^2 / 4 else 0) - 1 := by
  let U := (Finset.univ : Finset ((Fin (k - 1) → Bool) × (Fin (k - 1) → Bool)))
  let S_eq := U.filter (fun p => sgnWeight k p.1 = sgnWeight k p.2)
  let S_neg := U.filter (fun p => sgnWeight k p.1 = -sgnWeight k p.2)
  let S_all := U.filter (fun p => |sgnWeight k p.1| = |sgnWeight k p.2|)
  have hunion : S_all = S_eq ∪ S_neg := by
    ext p; simp only [S_all, S_eq, S_neg, U, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
    exact @abs_eq_abs ℤ _ _ _ _
  have hinter : S_eq ∩ S_neg = U.filter (fun p => sgnWeight k p.1 = 0 ∧ sgnWeight k p.2 = 0) := by
    ext p; simp only [S_eq, S_neg, U, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hmain_mem : (fun _ : Fin (k - 1) => true, fun _ : Fin (k - 1) => true) ∈ S_all := by
    simp [S_all, U]
  have hfilt : U.filter (fun p => |sgnWeight k p.1| = |sgnWeight k p.2| ∧
      p ≠ (fun _ => true, fun _ => true)) = S_all.erase (fun _ => true, fun _ => true) := by
    ext p; dsimp only [S_all, U]; simp [Finset.mem_erase, and_comm]
  rw [hfilt, Finset.card_erase_of_mem hmain_mem]
  have hcard_eq : S_eq.card = Nat.choose (2 * (k - 1)) (k - 1) := by
    have hbi : S_eq = Finset.biUnion (Finset.range (k - 1 + 1)) (fun r =>
        ((Finset.univ : Finset (Fin (k - 1) → Bool)).filter (fun ε => minusCount ε = r)) ×ˢ
        ((Finset.univ : Finset (Fin (k - 1) → Bool)).filter (fun δ => minusCount δ = r))) := by
      ext ⟨ε, δ⟩
      dsimp only [S_eq, U]
      rw [Finset.mem_filter, Finset.mem_biUnion]
      simp only [Finset.mem_univ, true_and, Finset.mem_range, Finset.mem_product, Finset.mem_filter, sgnWeight]
      constructor
      · intro h
        have hmc : minusCount ε = minusCount δ := by omega
        refine ⟨minusCount ε, ?_, rfl, hmc.symm⟩
        have : minusCount ε ≤ k - 1 := by
          simpa [minusCount] using Finset.card_le_univ (Finset.univ.filter (fun i : Fin (k - 1) => ε i = false))
        omega
      · rintro ⟨r, _, h1, h2⟩; rw [h1, h2]
    rw [hbi, Finset.card_biUnion]
    · simp_rw [Finset.card_product, card_minusCount_eq, ← sq]
      exact sum_choose_sq (k - 1)
    · intro r1 _ r2 _ hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro ⟨ε, δ⟩ h1 h2
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.1.symm.trans h2.1)
  have hcard_neg : S_neg.card = Nat.choose (2 * (k - 1)) (k - 1 + 1) := by
    have hbi : S_neg = Finset.biUnion (Finset.range (k - 1 + 1)) (fun r =>
        ((Finset.univ : Finset (Fin (k - 1) → Bool)).filter (fun ε => minusCount ε = r)) ×ˢ
        ((Finset.univ : Finset (Fin (k - 1) → Bool)).filter (fun δ => minusCount δ = k - 1 + 1 - r))) := by
      ext ⟨ε, δ⟩
      dsimp only [S_neg, U]
      rw [Finset.mem_filter, Finset.mem_biUnion]
      simp only [Finset.mem_univ, true_and, Finset.mem_range, Finset.mem_product, Finset.mem_filter, sgnWeight]
      constructor
      · intro h
        have hsum : minusCount ε + minusCount δ = k := by omega
        have hle : minusCount ε ≤ k - 1 := by
          simpa [minusCount] using Finset.card_le_univ (Finset.univ.filter (fun i : Fin (k - 1) => ε i = false))
        exact ⟨minusCount ε, by omega, rfl, by omega⟩
      · rintro ⟨r, hr, h1, h2⟩
        have hsum : minusCount ε + minusCount δ = k := by omega
        omega
    rw [hbi, Finset.card_biUnion]
    · simp_rw [Finset.card_product, card_minusCount_eq]
      exact sum_choose_shifted (k - 1)
    · intro r1 _ r2 _ hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro ⟨ε, δ⟩ h1 h2
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.1.symm.trans h2.1)
  have hcard_inter : (S_eq ∩ S_neg).card =
      if Even k then (Nat.choose k (k / 2))^2 / 4 else 0 := by
    rw [hinter]
    split_ifs with hev
    · obtain ⟨t, rfl⟩ := hev
      have hprod : U.filter (fun p => sgnWeight (t + t) p.1 = 0 ∧ sgnWeight (t + t) p.2 = 0) =
          ((Finset.univ : Finset (Fin (t + t - 1) → Bool)).filter (fun ε => minusCount ε = t)) ×ˢ
          ((Finset.univ : Finset (Fin (t + t - 1) → Bool)).filter (fun δ => minusCount δ = t)) := by
        ext ⟨ε, δ⟩
        dsimp only [U]
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, sgnWeight]
        constructor <;> (intro ⟨h1, h2⟩; constructor <;> omega)
      rw [hprod, Finset.card_product, card_minusCount_eq]
      have h2c : 2 * Nat.choose (t + t - 1) t = Nat.choose (t + t) t := by
        have hpas : Nat.choose (t + t) t = Nat.choose (t + t - 1) (t - 1) + Nat.choose (t + t - 1) t := by
          have hm_eq : (t + t - 1).succ = t + t := by omega
          have ht1 : (t - 1).succ = t := by omega
          have h := Nat.choose_succ_succ (t + t - 1) (t - 1)
          rw [hm_eq, ht1] at h
          exact h
        have hsym : Nat.choose (t + t - 1) (t - 1) = Nat.choose (t + t - 1) t := by
          rw [← Nat.choose_symm (show t ≤ t + t - 1 by omega), show t + t - 1 - t = t - 1 by omega]
        omega
      have hdiv : (t + t) / 2 = t := by omega
      rw [hdiv, ← h2c]
      have hsq4 : (2 * Nat.choose (t + t - 1) t)^2 = 4 * (Nat.choose (t + t - 1) t * Nat.choose (t + t - 1) t) := by ring
      rw [hsq4]
      omega
    · have hempty : U.filter (fun p => sgnWeight k p.1 = 0 ∧ sgnWeight k p.2 = 0) = ∅ := by
        ext ⟨ε, δ⟩
        dsimp only [U]
        rw [Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, sgnWeight, not_and]
        intro h1 _
        apply hev
        exact ⟨minusCount ε, by omega⟩
      rw [hempty, Finset.card_empty]
  have hinc_exc : S_all.card + (S_eq ∩ S_neg).card = S_eq.card + S_neg.card := by
    rw [hunion]; exact Finset.card_union_add_card_inter S_eq S_neg
  have hbin_half : Nat.choose (2 * (k - 1)) (k - 1) + Nat.choose (2 * (k - 1)) (k - 1 + 1) =
      Nat.choose (2 * k) k / 2 := by
    have h1 : Nat.choose (2 * (k - 1)) (k - 1) + Nat.choose (2 * (k - 1)) (k - 1 + 1) =
        Nat.choose (2 * (k - 1) + 1) (k - 1 + 1) :=
      (Nat.choose_succ_succ (2 * (k - 1)) (k - 1)).symm
    have h2 : 2 * Nat.choose (2 * (k - 1) + 1) (k - 1 + 1) = Nat.choose (2 * k) k := by
      have hpas : Nat.choose (2 * k) k =
          Nat.choose (2 * (k - 1) + 1) (k - 1) + Nat.choose (2 * (k - 1) + 1) (k - 1 + 1) := by
        have hk1 : (2 * (k - 1) + 1).succ = 2 * k := by omega
        have h := Nat.choose_succ_succ (2 * (k - 1) + 1) (k - 1)
        rw [hk1] at h
        convert h using 1
        congr 1; omega
      have hsym : Nat.choose (2 * (k - 1) + 1) (k - 1) = Nat.choose (2 * (k - 1) + 1) (k - 1 + 1) := by
        rw [← Nat.choose_symm (show k - 1 + 1 ≤ 2 * (k - 1) + 1 by omega),
            show 2 * (k - 1) + 1 - (k - 1 + 1) = k - 1 by omega]
      omega
    omega
  omega

/-! ### Part 3: Theorem 4 — Universal All-k Galois Exponent-Halving Theorem (Zero Galois Theory!) -/

/-- Sign-product parity of a boolean vector `τ : Fin r → Bool`:
    `bsign (bprod τ) = ∏ i, bsign (τ i)`. -/
def bprod : ∀ {r : ℕ}, (Fin r → Bool) → Bool
  | 0, _ => true
  | _ + 1, τ => (τ 0 == bprod (fun i => τ i.succ))

private lemma bsign_beq (a b : Bool) : bsign (a == b) = bsign a * bsign b := by
  cases a <;> cases b <;> simp [bsign]

private lemma bsign_bprod : ∀ {r : ℕ} (τ : Fin r → Bool),
    bsign (bprod τ) = ∏ i : Fin r, bsign (τ i)
  | 0, _ => by simp [bprod, bsign]
  | r + 1, τ => by
    rw [bprod, bsign_beq, Fin.prod_univ_succ, bsign_bprod]

/-- Helper: coefficient of `P(-X)` equals `(-1)^j * P.coeff j` over `ℤ`. -/
private lemma coeff_comp_neg_X_int (P : ℤ[X]) (j : ℕ) :
    (P.comp (-X)).coeff j = (-1 : ℤ)^j * P.coeff j := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.add_comp, Polynomial.coeff_add, hp, hq]; ring
  | monomial n a =>
    rw [Polynomial.monomial_comp, show (-X : ℤ[X]) = C (-1) * X by simp, mul_pow,
        ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul, Polynomial.C_mul_X_pow_eq_monomial,
        Polynomial.coeff_monomial, Polynomial.coeff_monomial]
    simp only [Finsupp.single_apply]
    split_ifs with h
    · subst h; ring
    · ring

private noncomputable def shiftPair (d : ℕ) : ℕ → ℤ[X] × ℤ[X]
  | 0 => (1, 0)
  | n + 1 =>
    let p := shiftPair d n
    (X * p.1 + C (d : ℤ) * p.2, p.1 + X * p.2)

/-- Clean parity-preserving shift-splitting of `P(x ± √d) = E(x) ± O(x) √d` constructed via
    `P.support`, so `P(-X) = ±P` directly implies `E(-X) = ±E` and `O(-X) = ∓O`. -/
private lemma poly_shift_sqrt_split' (P : ℤ[X]) (d : ℕ) :
    ∃ E O : ℤ[X],
      (∀ x : ℝ, aeval (x + Real.sqrt d) P = aeval x E + aeval x O * Real.sqrt d) ∧
      (∀ x : ℝ, aeval (x - Real.sqrt d) P = aeval x E - aeval x O * Real.sqrt d) ∧
      (P.comp (-X) = P → E.comp (-X) = E ∧ O.comp (-X) = -O) ∧
      (P.comp (-X) = -P → E.comp (-X) = -E ∧ O.comp (-X) = O) := by
  have hep : ∀ n : ℕ,
      (∀ x : ℝ, (x + Real.sqrt d)^n = aeval x (shiftPair d n).1 + aeval x (shiftPair d n).2 * Real.sqrt d) ∧
      (∀ x : ℝ, (x - Real.sqrt d)^n = aeval x (shiftPair d n).1 - aeval x (shiftPair d n).2 * Real.sqrt d) ∧
      (shiftPair d n).1.comp (-X) = (-1 : ℤ[X])^n * (shiftPair d n).1 ∧
      (shiftPair d n).2.comp (-X) = (-1 : ℤ[X])^(n + 1) * (shiftPair d n).2 := by
    intro n
    induction n with
    | zero => exact ⟨fun _ => by simp [shiftPair], fun _ => by simp [shiftPair], by simp [shiftPair], by simp [shiftPair]⟩
    | succ n ih =>
      rcases ih with ⟨h1, h2, hE, hO⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro x; rw [pow_succ, h1 x]
        simp only [shiftPair, map_add, map_mul, aeval_X, aeval_C]
        simp only [eq_intCast, Int.cast_natCast]
        have hsq : Real.sqrt d * Real.sqrt d = (d : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg d)
        set e := aeval x (shiftPair d n).1; set o := aeval x (shiftPair d n).2; set r := Real.sqrt d
        calc (e + o * r) * (x + r) = x * e + (r * r) * o + (e + x * o) * r := by ring
          _ = x * e + (d : ℝ) * o + (e + x * o) * r := by rw [hsq]
      · intro x; rw [pow_succ, h2 x]
        simp only [shiftPair, map_add, map_mul, aeval_X, aeval_C]
        simp only [eq_intCast, Int.cast_natCast]
        have hsq : Real.sqrt d * Real.sqrt d = (d : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg d)
        set e := aeval x (shiftPair d n).1; set o := aeval x (shiftPair d n).2; set r := Real.sqrt d
        calc (e - o * r) * (x - r) = x * e + (r * r) * o - (e + x * o) * r := by ring
          _ = x * e + (d : ℝ) * o - (e + x * o) * r := by rw [hsq]
      · simp only [shiftPair, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.X_comp, Polynomial.C_comp, hE, hO]
        ring
      · simp only [shiftPair, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.X_comp, hE, hO]
        ring
  refine ⟨∑ n ∈ P.support, C (P.coeff n) * (shiftPair d n).1, ∑ n ∈ P.support, C (P.coeff n) * (shiftPair d n).2,
    ?_, ?_, ?_, ?_⟩
  · intro x
    conv_lhs => rw [P.as_sum_support_C_mul_X_pow]
    rw [map_sum, map_sum, map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [map_mul, aeval_C, map_pow, aeval_X, map_mul, aeval_C, map_mul, aeval_C, (hep n).1 x]
    ring
  · intro x
    conv_lhs => rw [P.as_sum_support_C_mul_X_pow]
    rw [map_sum, map_sum, map_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [map_mul, aeval_C, map_pow, aeval_X, map_mul, aeval_C, map_mul, aeval_C, (hep n).2.1 x]
    ring
  · intro hpar
    have hcoeff : ∀ n, P.coeff n = (-1 : ℤ)^n * P.coeff n := by
      intro n
      have h := congrArg (fun Q => Q.coeff n) hpar
      rw [coeff_comp_neg_X_int] at h
      linarith [h]
    constructor
    · rw [Polynomial.sum_comp]
      refine Finset.sum_congr rfl (fun n _ => ?_)
      rw [Polynomial.mul_comp, Polynomial.C_comp, (hep n).2.2.1]
      have hc : C (P.coeff n) * (-1 : ℤ[X])^n = C (P.coeff n) := by
        rw [show (-1 : ℤ[X])^n = C ((-1 : ℤ)^n) by simp, ← map_mul, mul_comm, ← hcoeff n]
      calc C (P.coeff n) * ((-1 : ℤ[X]) ^ n * (shiftPair d n).1)
          = (C (P.coeff n) * (-1 : ℤ[X]) ^ n) * (shiftPair d n).1 := by ring
        _ = C (P.coeff n) * (shiftPair d n).1 := by rw [hc]
    · rw [Polynomial.sum_comp, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun n _ => ?_)
      rw [Polynomial.mul_comp, Polynomial.C_comp, (hep n).2.2.2]
      have hc : C (P.coeff n) * (-1 : ℤ[X])^(n + 1) = -C (P.coeff n) := by
        rw [pow_succ, show (-1 : ℤ[X])^n = C ((-1 : ℤ)^n) by simp, ← mul_assoc, ← map_mul,
            mul_comm (P.coeff n), ← hcoeff n]; ring
      calc C (P.coeff n) * ((-1 : ℤ[X]) ^ (n + 1) * (shiftPair d n).2)
          = (C (P.coeff n) * (-1 : ℤ[X]) ^ (n + 1)) * (shiftPair d n).2 := by ring
        _ = -(C (P.coeff n) * (shiftPair d n).2) := by rw [hc]; ring
  · intro hpar
    have hcoeff : ∀ n, (-1 : ℤ)^n * P.coeff n = -P.coeff n := by
      intro n
      have h := congrArg (fun Q => Q.coeff n) hpar
      rw [coeff_comp_neg_X_int, Polynomial.coeff_neg] at h
      exact h
    constructor
    · rw [Polynomial.sum_comp, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun n _ => ?_)
      rw [Polynomial.mul_comp, Polynomial.C_comp, (hep n).2.2.1]
      have hc : C (P.coeff n) * (-1 : ℤ[X])^n = -C (P.coeff n) := by
        rw [show (-1 : ℤ[X])^n = C ((-1 : ℤ)^n) by simp, ← map_mul, mul_comm, hcoeff n, map_neg]
      calc C (P.coeff n) * ((-1 : ℤ[X]) ^ n * (shiftPair d n).1)
          = (C (P.coeff n) * (-1 : ℤ[X]) ^ n) * (shiftPair d n).1 := by ring
        _ = -(C (P.coeff n) * (shiftPair d n).1) := by rw [hc]; ring
    · rw [Polynomial.sum_comp]
      refine Finset.sum_congr rfl (fun n _ => ?_)
      rw [Polynomial.mul_comp, Polynomial.C_comp, (hep n).2.2.2]
      have hc : C (P.coeff n) * (-1 : ℤ[X])^(n + 1) = C (P.coeff n) := by
        rw [pow_succ, show (-1 : ℤ[X])^n = C ((-1 : ℤ)^n) by simp, ← mul_assoc, ← map_mul,
            mul_comm (P.coeff n), hcoeff n, map_neg]; ring
      calc C (P.coeff n) * ((-1 : ℤ[X]) ^ (n + 1) * (shiftPair d n).2)
          = (C (P.coeff n) * (-1 : ℤ[X]) ^ (n + 1)) * (shiftPair d n).2 := by ring
        _ = C (P.coeff n) * (shiftPair d n).2 := by rw [hc]

/-- Exact parity-split polynomial representation over `r ≥ 1` square roots `s : Fin r → ℕ`:
    `∏_{bprod τ = true} (x + ∑ bsign(τ_i) √s_i) = A(x) + B(x) ∏ √s_i`,
    `∏_{bprod τ = false} (x + ∑ bsign(τ_i) √s_i) = A(x) - B(x) ∏ √s_i`,
    with exact parity:
    - `r = 1`: `A` odd, `B` even;
    - `r ≥ 2` even: `A` even, `B` even;
    - `r ≥ 3` odd: `A` even, `B` odd. -/
private lemma poly_prod_parity_split : ∀ (r : ℕ) (hr : 1 ≤ r) (s : Fin r → ℕ),
    ∃ A B : ℤ[X],
      (∀ x : ℝ, ∏ τ ∈ Finset.univ.filter (fun τ : Fin r → Bool => bprod τ = true),
          (x + ∑ i : Fin r, bsign (τ i) * Real.sqrt (s i)) =
        aeval x A + aeval x B * ∏ i : Fin r, Real.sqrt (s i)) ∧
      (∀ x : ℝ, ∏ τ ∈ Finset.univ.filter (fun τ : Fin r → Bool => bprod τ = false),
          (x + ∑ i : Fin r, bsign (τ i) * Real.sqrt (s i)) =
        aeval x A - aeval x B * ∏ i : Fin r, Real.sqrt (s i)) ∧
      (r = 1 → A.comp (-X) = -A ∧ B.comp (-X) = B) ∧
      (2 ≤ r → Even r → A.comp (-X) = A ∧ B.comp (-X) = B) ∧
      (3 ≤ r → Odd r → A.comp (-X) = A ∧ B.comp (-X) = -B) := by
  intro r
  induction r with
  | zero => intro h; omega
  | succ r ih =>
    intro _ s
    by_cases hr0 : r = 0
    · subst hr0
      refine ⟨X, 1, ?_, ?_, ?_, ?_, ?_⟩
      · intro x
        have hfilt : Finset.univ.filter (fun τ : Fin 1 → Bool => bprod τ = true) = {fun _ => true} := by
          ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, bprod]
          constructor
          · intro h; ext i; fin_cases i; simpa using h
          · intro h; subst h; simp
        rw [hfilt, Finset.prod_singleton, Fin.sum_univ_one, Fin.prod_univ_one]
        simp [bsign]
      · intro x
        have hfilt : Finset.univ.filter (fun τ : Fin 1 → Bool => bprod τ = false) = {fun _ => false} := by
          ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, bprod]
          constructor
          · intro h; ext i; fin_cases i; simpa using h
          · intro h; subst h; simp
        rw [hfilt, Finset.prod_singleton, Fin.sum_univ_one, Fin.prod_univ_one]
        simp [bsign, sub_eq_add_neg]
      · intro _; exact ⟨by simp, by simp⟩
      · intro h; omega
      · intro h; omega
    · have hr1 : 1 ≤ r := by omega
      rcases ih hr1 (fun i => s i.succ) with ⟨A, B, hpos, hneg, hpar1, hparE, hparO⟩
      rcases poly_shift_sqrt_split' A (s 0) with ⟨EA, OA, hA1, hA2, hAE, hAO⟩
      rcases poly_shift_sqrt_split' B (s 0) with ⟨EB, OB, hB1, hB2, hBE, hBO⟩
      set Psq : ℤ := ∏ i : Fin r, (s i.succ : ℤ)
      have hPsq_real : (∏ i : Fin r, Real.sqrt (s i.succ))^2 = (Psq : ℝ) := by
        rw [← Finset.prod_pow]
        simp only [Psq, Int.cast_prod, Int.cast_natCast]
        exact Finset.prod_congr rfl (fun i _ => Real.sq_sqrt (Nat.cast_nonneg _))
      let A' : ℤ[X] := EA^2 + C ((s 0 : ℤ) * Psq) * OB^2 - C (s 0 : ℤ) * OA^2 - C Psq * EB^2
      let B' : ℤ[X] := C 2 * (EA * OB - OA * EB)
      have hsplit_prod : ∀ (π : Bool) (x : ℝ),
          ∏ τ ∈ Finset.univ.filter (fun τ : Fin (r + 1) → Bool => bprod τ = π),
            (x + ∑ i : Fin (r + 1), bsign (τ i) * Real.sqrt (s i)) =
          (∏ τ' ∈ Finset.univ.filter (fun τ' : Fin r → Bool => bprod τ' = π),
            ((x + Real.sqrt (s 0)) + ∑ i : Fin r, bsign (τ' i) * Real.sqrt (s i.succ))) *
          (∏ τ' ∈ Finset.univ.filter (fun τ' : Fin r → Bool => bprod τ' = !π),
            ((x - Real.sqrt (s 0)) + ∑ i : Fin r, bsign (τ' i) * Real.sqrt (s i.succ))) := by
        intro π x
        set S_all := Finset.univ.filter (fun τ : Fin (r + 1) → Bool => bprod τ = π)
        set S_t := S_all.filter (fun τ => τ 0 = true)
        set S_f := S_all.filter (fun τ => τ 0 = false)
        have hdisj : Disjoint S_t S_f := by
          rw [Finset.disjoint_left]; intro τ ht hf
          simp only [S_t, S_f, Finset.mem_filter] at ht hf; rw [ht.2] at hf; exact Bool.noConfusion hf.2
        have hunion : S_all = S_t ∪ S_f := by
          ext τ; simp only [S_t, S_f, Finset.mem_union, Finset.mem_filter]
          cases h0 : τ 0 <;> simp
        rw [hunion, Finset.prod_union hdisj]
        congr 1
        · refine Finset.prod_bij (fun τ _ => fun i => τ i.succ) ?_ ?_ ?_ ?_
          · intro τ hτ; simp only [S_t, S_all, Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
            rw [bprod, hτ.2] at hτ; simpa using hτ.1
          · intro τ1 h1 τ2 h2 heq
            simp only [S_t, Finset.mem_filter] at h1 h2
            ext i; refine Fin.cases ?_ (fun j => congrFun heq j) i; rw [h1.2, h2.2]
          · intro τ' hτ'; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ'
            refine ⟨Fin.cons true τ', ?_, by ext i; simp⟩
            simp only [S_t, S_all, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨?_, rfl⟩
            simp only [bprod, Fin.cons_zero, Fin.cons_succ]
            simpa using hτ'
          · intro τ hτ; simp only [S_t, Finset.mem_filter] at hτ
            rw [Fin.sum_univ_succ, hτ.2]; simp [bsign]; ring
        · refine Finset.prod_bij (fun τ _ => fun i => τ i.succ) ?_ ?_ ?_ ?_
          · intro τ hτ; simp only [S_f, S_all, Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
            rw [bprod, hτ.2] at hτ
            cases π <;> cases h : bprod (fun i => τ i.succ) <;> simp_all
          · intro τ1 h1 τ2 h2 heq
            simp only [S_f, Finset.mem_filter] at h1 h2
            ext i; refine Fin.cases ?_ (fun j => congrFun heq j) i; rw [h1.2, h2.2]
          · intro τ' hτ'; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ'
            refine ⟨Fin.cons false τ', ?_, by ext i; simp⟩
            simp only [S_f, S_all, Finset.mem_filter, Finset.mem_univ, true_and, bprod, Fin.cons_zero, Fin.cons_succ]
            exact ⟨by cases π <;> simp_all, trivial⟩
          · intro τ hτ; simp only [S_f, Finset.mem_filter] at hτ
            rw [Fin.sum_univ_succ, hτ.2]; simp [bsign]; ring
      refine ⟨A', B', ?_, ?_, ?_, ?_, ?_⟩
      · intro x
        rw [hsplit_prod true x, Bool.not_true, hpos (x + Real.sqrt (s 0)), hneg (x - Real.sqrt (s 0)),
            hA1 x, hA2 x, hB1 x, hB2 x, Fin.prod_univ_succ]
        simp only [A', B', map_sub, map_add, map_mul, map_pow, aeval_C]
        simp only [eq_intCast, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]
        have hs0 : Real.sqrt (s 0) * Real.sqrt (s 0) = (s 0 : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
        set ea := aeval x EA; set oa := aeval x OA; set eb := aeval x EB; set ob := aeval x OB
        set r0 := Real.sqrt (s 0); set Pprod := ∏ i : Fin r, Real.sqrt (s i.succ)
        have hkey : (ea + oa * r0 + (eb + ob * r0) * Pprod) * (ea - oa * r0 - (eb - ob * r0) * Pprod) =
            (ea^2 + (r0 * r0) * Pprod^2 * ob^2 - (r0 * r0) * oa^2 - Pprod^2 * eb^2) +
            2 * (ea * ob - oa * eb) * (r0 * Pprod) := by ring
        rw [hkey, hs0, hPsq_real]
      · intro x
        rw [hsplit_prod false x, Bool.not_false, hneg (x + Real.sqrt (s 0)), hpos (x - Real.sqrt (s 0)),
            hA1 x, hA2 x, hB1 x, hB2 x, Fin.prod_univ_succ]
        simp only [A', B', map_sub, map_add, map_mul, map_pow, aeval_C]
        simp only [eq_intCast, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]
        have hs0 : Real.sqrt (s 0) * Real.sqrt (s 0) = (s 0 : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
        set ea := aeval x EA; set oa := aeval x OA; set eb := aeval x EB; set ob := aeval x OB
        set r0 := Real.sqrt (s 0); set Pprod := ∏ i : Fin r, Real.sqrt (s i.succ)
        have hkey : (ea + oa * r0 - (eb + ob * r0) * Pprod) * (ea - oa * r0 + (eb - ob * r0) * Pprod) =
            (ea^2 + (r0 * r0) * Pprod^2 * ob^2 - (r0 * r0) * oa^2 - Pprod^2 * eb^2) -
            2 * (ea * ob - oa * eb) * (r0 * Pprod) := by ring
        rw [hkey, hs0, hPsq_real]
      · intro h; omega
      · intro _ hev
        -- r + 1 is even ⇒ r is odd (either r = 1 or r ≥ 3 odd)
        have hrodd : Odd r := by rcases hev with ⟨t, ht⟩; exact ⟨t - 1, by omega⟩
        by_cases hr1' : r = 1
        · rcases hpar1 hr1' with ⟨hAp, hBp⟩
          rcases hAO hAp with ⟨hEAp, hOAp⟩
          rcases hBE hBp with ⟨hEBp, hOBp⟩
          constructor <;> (simp only [A', B', Polynomial.sub_comp, Polynomial.add_comp,
            Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.C_comp, hEAp, hOAp, hEBp, hOBp]; ring)
        · rcases hrodd with ⟨k, hk⟩
          rcases hparO (by omega) ⟨k, hk⟩ with ⟨hAp, hBp⟩
          rcases hAE hAp with ⟨hEAp, hOAp⟩
          rcases hBO hBp with ⟨hEBp, hOBp⟩
          constructor <;> (simp only [A', B', Polynomial.sub_comp, Polynomial.add_comp,
            Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.C_comp, hEAp, hOAp, hEBp, hOBp]; ring)
      · intro _ hodd
        -- r + 1 ≥ 3 is odd ⇒ r ≥ 2 is even!
        have hrev : Even r := by rcases hodd with ⟨t, ht⟩; exact ⟨t, by omega⟩
        rcases hparE (by omega) hrev with ⟨hAp, hBp⟩
        rcases hAE hAp with ⟨hEAp, hOAp⟩
        rcases hBE hBp with ⟨hEBp, hOBp⟩
        constructor <;> (simp only [A', B', Polynomial.sub_comp, Polynomial.add_comp,
          Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.C_comp, hEAp, hOAp, hEBp, hOBp]; ring)

/-- Extending `(A, B)` over `t` unconstrained extra square roots `y : Fin t → ℕ`
    (multiplying over ALL `ρ : Fin t → Bool` while holding the parity `π` on `S'` fixed!).
    Whenever `r` is odd and `r + t ≥ 2`, the resulting polynomials `A', B'` ALWAYS satisfy
    `A'(-X) = A'` (even) and `B'(-X) = -B'` (odd)! -/
private lemma poly_prod_parity_with_extra (r : ℕ) (hr : 1 ≤ r) (hrodd : Odd r) (s : Fin r → ℕ) :
    ∀ (t : ℕ) (y : Fin t → ℕ),
    ∃ A B : ℤ[X],
      (∀ x : ℝ,
        ∏ τ ∈ Finset.univ.filter (fun τ : Fin r → Bool => bprod τ = true),
          ∏ ρ : Fin t → Bool, (x + ∑ i : Fin r, bsign (τ i) * Real.sqrt (s i) +
            ∑ j : Fin t, bsign (ρ j) * Real.sqrt (y j)) =
        aeval x A + aeval x B * ∏ i : Fin r, Real.sqrt (s i)) ∧
      (∀ x : ℝ,
        ∏ τ ∈ Finset.univ.filter (fun τ : Fin r → Bool => bprod τ = false),
          ∏ ρ : Fin t → Bool, (x + ∑ i : Fin r, bsign (τ i) * Real.sqrt (s i) +
            ∑ j : Fin t, bsign (ρ j) * Real.sqrt (y j)) =
        aeval x A - aeval x B * ∏ i : Fin r, Real.sqrt (s i)) ∧
      (r = 1 → t = 0 → A.comp (-X) = -A ∧ B.comp (-X) = B) ∧
      (2 ≤ r + t → A.comp (-X) = A ∧ B.comp (-X) = -B) := by
  intro t
  induction t with
  | zero =>
    intro y
    rcases poly_prod_parity_split r hr s with ⟨A, B, hpos, hneg, h1, _, hO⟩
    refine ⟨A, B, ?_, ?_, fun hr1 _ => h1 hr1, fun hge => hO (by rcases hrodd with ⟨k, hk⟩; omega) hrodd⟩
    · intro x
      have : ∀ τ : Fin r → Bool, ∏ ρ : Fin 0 → Bool, (x + ∑ i : Fin r, bsign (τ i) * Real.sqrt (s i) +
          ∑ j : Fin 0, bsign (ρ j) * Real.sqrt (y j)) = x + ∑ i : Fin r, bsign (τ i) * Real.sqrt (s i) := by
        intro τ; simp
      simp_rw [this]; exact hpos x
    · intro x
      have : ∀ τ : Fin r → Bool, ∏ ρ : Fin 0 → Bool, (x + ∑ i : Fin r, bsign (τ i) * Real.sqrt (s i) +
          ∑ j : Fin 0, bsign (ρ j) * Real.sqrt (y j)) = x + ∑ i : Fin r, bsign (τ i) * Real.sqrt (s i) := by
        intro τ; simp
      simp_rw [this]; exact hneg x
  | succ t ih =>
    intro y
    rcases ih (fun j => y j.succ) with ⟨A, B, hpos, hneg, h10, hge⟩
    rcases poly_shift_sqrt_split' A (y 0) with ⟨EA, OA, hA1, hA2, hAE, hAO⟩
    rcases poly_shift_sqrt_split' B (y 0) with ⟨EB, OB, hB1, hB2, hBE, hBO⟩
    set Psq : ℤ := ∏ i : Fin r, (s i : ℤ)
    have hPsq_real : (∏ i : Fin r, Real.sqrt (s i))^2 = (Psq : ℝ) := by
      rw [← Finset.prod_pow]
      simp only [Psq, Int.cast_prod, Int.cast_natCast]
      exact Finset.prod_congr rfl (fun i _ => Real.sq_sqrt (Nat.cast_nonneg _))
    let A' : ℤ[X] := EA^2 + C Psq * EB^2 - C (y 0 : ℤ) * OA^2 - C ((y 0 : ℤ) * Psq) * OB^2
    let B' : ℤ[X] := C 2 * (EA * EB - C (y 0 : ℤ) * OA * OB)
    have hsplit_t : ∀ (π : Bool) (x : ℝ),
        ∏ τ ∈ Finset.univ.filter (fun τ : Fin r → Bool => bprod τ = π),
          ∏ ρ : Fin (t + 1) → Bool, (x + ∑ i : Fin r, bsign (τ i) * Real.sqrt (s i) +
            ∑ j : Fin (t + 1), bsign (ρ j) * Real.sqrt (y j)) =
        (∏ τ ∈ Finset.univ.filter (fun τ : Fin r → Bool => bprod τ = π),
          ∏ ρ' : Fin t → Bool, ((x + Real.sqrt (y 0)) + ∑ i : Fin r, bsign (τ i) * Real.sqrt (s i) +
            ∑ j : Fin t, bsign (ρ' j) * Real.sqrt (y j.succ))) *
        (∏ τ ∈ Finset.univ.filter (fun τ : Fin r → Bool => bprod τ = π),
          ∏ ρ' : Fin t → Bool, ((x - Real.sqrt (y 0)) + ∑ i : Fin r, bsign (τ i) * Real.sqrt (s i) +
            ∑ j : Fin t, bsign (ρ' j) * Real.sqrt (y j.succ))) := by
      intro π x
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun τ _ => ?_)
      let e : (Fin (t + 1) → Bool) ≃ Bool × (Fin t → Bool) :=
        { toFun := fun ρ => (ρ 0, fun j => ρ j.succ)
          invFun := fun p => Fin.cons p.1 p.2
          left_inv := fun ρ => by ext j; refine Fin.cases ?_ ?_ j <;> simp
          right_inv := fun ⟨b, ρ'⟩ => by ext <;> simp }
      rw [Fintype.prod_equiv e _ (fun p => x + ∑ i : Fin r, bsign (τ i) * Real.sqrt (s i) +
          (bsign p.1 * Real.sqrt (y 0) + ∑ j : Fin t, bsign (p.2 j) * Real.sqrt (y j.succ)))
        (fun ρ => by simp [e, Fin.sum_univ_succ])]
      rw [Fintype.prod_prod_type, Fintype.prod_bool]
      congr 1
      · refine Finset.prod_congr rfl (fun ρ' _ => ?_); simp [bsign]; ring
      · refine Finset.prod_congr rfl (fun ρ' _ => ?_); simp [bsign]; ring
    refine ⟨A', B', ?_, ?_, fun _ h => by omega, ?_⟩
    · intro x
      rw [hsplit_t true x, hpos (x + Real.sqrt (y 0)), hpos (x - Real.sqrt (y 0)),
          hA1 x, hA2 x, hB1 x, hB2 x]
      simp only [A', B', map_sub, map_add, map_mul, map_pow, aeval_C]
      simp only [eq_intCast, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]
      have hy0 : Real.sqrt (y 0) * Real.sqrt (y 0) = (y 0 : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
      set ea := aeval x EA; set oa := aeval x OA; set eb := aeval x EB; set ob := aeval x OB
      set r0 := Real.sqrt (y 0); set Pprod := ∏ i : Fin r, Real.sqrt (s i)
      have hkey : (ea + oa * r0 + (eb + ob * r0) * Pprod) * (ea - oa * r0 + (eb - ob * r0) * Pprod) =
          (ea^2 + Pprod^2 * eb^2 - (r0 * r0) * oa^2 - (r0 * r0) * Pprod^2 * ob^2) +
          2 * (ea * eb - (r0 * r0) * oa * ob) * Pprod := by ring
      rw [hkey, hy0, hPsq_real]
    · intro x
      rw [hsplit_t false x, hneg (x + Real.sqrt (y 0)), hneg (x - Real.sqrt (y 0)),
          hA1 x, hA2 x, hB1 x, hB2 x]
      simp only [A', B', map_sub, map_add, map_mul, map_pow, aeval_C]
      simp only [eq_intCast, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]
      have hy0 : Real.sqrt (y 0) * Real.sqrt (y 0) = (y 0 : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
      set ea := aeval x EA; set oa := aeval x OA; set eb := aeval x EB; set ob := aeval x OB
      set r0 := Real.sqrt (y 0); set Pprod := ∏ i : Fin r, Real.sqrt (s i)
      have hkey : (ea + oa * r0 - (eb + ob * r0) * Pprod) * (ea - oa * r0 - (eb - ob * r0) * Pprod) =
          (ea^2 + Pprod^2 * eb^2 - (r0 * r0) * oa^2 - (r0 * r0) * Pprod^2 * ob^2) -
          2 * (ea * eb - (r0 * r0) * oa * ob) * Pprod := by ring
      rw [hkey, hy0, hPsq_real]
    · intro _
      by_cases h1 : r = 1 ∧ t = 0
      · rcases h10 h1.1 h1.2 with ⟨hAp, hBp⟩
        rcases hAO hAp with ⟨hEAp, hOAp⟩
        rcases hBE hBp with ⟨hEBp, hOBp⟩
        constructor <;> (simp only [A', B', Polynomial.sub_comp, Polynomial.add_comp,
          Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.C_comp, hEAp, hOAp, hEBp, hOBp]; ring)
      · rcases hge (by omega) with ⟨hAp, hBp⟩
        rcases hAE hAp with ⟨hEAp, hOAp⟩
        rcases hBO hBp with ⟨hEBp, hOBp⟩
        constructor <;> (simp only [A', B', Polynomial.sub_comp, Polynomial.add_comp,
          Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.C_comp, hEAp, hOAp, hEBp, hOBp]; ring)

/-- Any odd polynomial `B ∈ ℤ[X]` satisfies `B(x) = x · B2(x^2)` for some `B2 ∈ ℤ[X]`. -/
private lemma exists_odd_comp_poly (B : ℤ[X]) (hB : B.comp (-X) = -B) :
    ∃ B2 : ℤ[X], ∀ x : ℝ, aeval x B = x * aeval (x^2) B2 := by
  refine ⟨∑ k ∈ Finset.range (B.natDegree / 2 + 1), C (B.coeff (2 * k + 1)) * X ^ k, ?_⟩
  intro x
  have heven_zero : ∀ j : ℕ, Even j → B.coeff j = 0 := by
    intro j ⟨k, hk⟩
    subst hk
    have h := congrArg (fun R => R.coeff (k + k)) hB
    rw [coeff_comp_neg_X_int, Polynomial.coeff_neg, show k + k = 2 * k by omega, pow_mul,
        show (-1 : ℤ)^2 = 1 by norm_num, one_pow, one_mul] at h
    rw [show k + k = 2 * k by omega]
    omega
  have hdeg : B.natDegree + 1 ≤ 2 * (B.natDegree / 2 + 1) := by omega
  have hsum : aeval x B = ∑ j ∈ Finset.range (2 * (B.natDegree / 2 + 1)), (B.coeff j : ℝ) * x ^ j := by
    rw [Polynomial.aeval_eq_sum_range' (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hdeg)]
    refine Finset.sum_congr rfl (fun i _ => ?_); simp [zsmul_eq_mul]
  rw [hsum, map_sum, Finset.mul_sum]
  have hpair : ∀ N : ℕ, ∀ f : ℕ → ℝ,
      ∑ j ∈ Finset.range (2 * N), f j = ∑ k ∈ Finset.range N, (f (2 * k) + f (2 * k + 1)) := by
    intro N f
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show 2 * (N + 1) = (2 * N + 1) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
          ih, Finset.sum_range_succ]
      ring
  rw [hpair]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have hz : B.coeff (2 * k) = 0 := heven_zero (2 * k) ⟨k, by omega⟩
  rw [hz, Int.cast_zero, zero_mul, zero_add, map_mul (aeval (x^2)), aeval_C, map_pow, aeval_X, ← pow_mul]
  simp only [eq_intCast, pow_succ]
  ring

/-- Quarter-norm integrality (the core algebraic miracle):
    If `c0 * ∏_{i < r} s_i = d^2` with `r` ODD and `r + t ≥ 2`, then BOTH parity-restricted products
    over `2^(r - 1 + t)` conjugates are EXACT INTEGERS! -/
theorem quarter_norm_is_int (r t c0 d : ℕ) (hr : 1 ≤ r) (hrodd : Odd r) (hrt : 2 ≤ r + t)
    (s : Fin r → ℕ) (y : Fin t → ℕ) (hsq : c0 * ∏ i : Fin r, s i = d^2) (π : Bool) :
    ∃ z : ℤ,
      ∏ τ ∈ Finset.univ.filter (fun τ : Fin r → Bool => bprod τ = π),
        ∏ ρ : Fin t → Bool, (Real.sqrt c0 + ∑ i : Fin r, bsign (τ i) * Real.sqrt (s i) +
          ∑ j : Fin t, bsign (ρ j) * Real.sqrt (y j)) = (z : ℝ) := by
  rcases poly_prod_parity_with_extra r hr hrodd s t y with ⟨A, B, hpos, hneg, _, hpar⟩
  rcases hpar hrt with ⟨hA_even, hB_odd⟩
  -- Build A2 from even A and B2 from odd B
  have hA2_ex : ∃ A2 : ℤ[X], ∀ x : ℝ, aeval x A = aeval (x^2) A2 := by
    refine ⟨∑ k ∈ Finset.range (A.natDegree / 2 + 1), C (A.coeff (2 * k)) * X ^ k, ?_⟩
    intro x
    have hodd_zero : ∀ j : ℕ, Odd j → A.coeff j = 0 := by
      intro j ⟨k, hk⟩
      subst hk
      have h := congrArg (fun R => R.coeff (2 * k + 1)) hA_even
      rw [coeff_comp_neg_X_int, pow_add, pow_mul,
          show (-1 : ℤ)^2 = 1 by norm_num, one_pow, one_mul, pow_one, neg_one_mul] at h
      omega
    have hdeg : A.natDegree + 1 ≤ 2 * (A.natDegree / 2 + 1) := by omega
    have hsum : aeval x A = ∑ j ∈ Finset.range (2 * (A.natDegree / 2 + 1)), (A.coeff j : ℝ) * x ^ j := by
      rw [Polynomial.aeval_eq_sum_range' (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hdeg)]
      refine Finset.sum_congr rfl (fun i _ => ?_); simp [zsmul_eq_mul]
    rw [hsum, map_sum]
    have hpair : ∀ N : ℕ, ∀ f : ℕ → ℝ,
        ∑ j ∈ Finset.range (2 * N), f j = ∑ k ∈ Finset.range N, (f (2 * k) + f (2 * k + 1)) := by
      intro N f; induction N with
      | zero => simp
      | succ N ih =>
        rw [show 2 * (N + 1) = (2 * N + 1) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
            ih, Finset.sum_range_succ]; ring
    rw [hpair]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have hz : A.coeff (2 * k + 1) = 0 := hodd_zero (2 * k + 1) ⟨k, rfl⟩
    rw [hz, Int.cast_zero, zero_mul, add_zero, map_mul (aeval (x^2)), aeval_C, map_pow, aeval_X, ← pow_mul]
    rfl
  rcases hA2_ex with ⟨A2, hA2⟩
  rcases exists_odd_comp_poly B hB_odd with ⟨B2, hB2⟩
  have hcast : ∀ (p : ℤ[X]) (z : ℤ), aeval (z : ℝ) p = ((p.eval z : ℤ) : ℝ) := by
    intro p z
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [map_add, hp, hq]
    | monomial n a => simp [Polynomial.aeval_monomial, Polynomial.eval_monomial]
  have hsqrt_prod : Real.sqrt c0 * ∏ i : Fin r, Real.sqrt (s i) = (d : ℝ) := by
    have h1 : (Real.sqrt c0 * ∏ i : Fin r, Real.sqrt (s i))^2 = (d : ℝ)^2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg c0), ← Finset.prod_pow]
      have hsqi : ∏ i : Fin r, (Real.sqrt (s i))^2 = ((∏ i : Fin r, s i : ℕ) : ℝ) := by
        rw [Nat.cast_prod]; exact Finset.prod_congr rfl (fun i _ => Real.sq_sqrt (Nat.cast_nonneg _))
      rw [hsqi]
      exact_mod_cast hsq
    have hnn1 : 0 ≤ Real.sqrt c0 * ∏ i : Fin r, Real.sqrt (s i) :=
      mul_nonneg (Real.sqrt_nonneg _) (Finset.prod_nonneg (fun _ _ => Real.sqrt_nonneg _))
    have hnn2 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    nlinarith
  cases π
  · refine ⟨A2.eval (c0 : ℤ) - B2.eval (c0 : ℤ) * (d : ℤ), ?_⟩
    rw [hneg (Real.sqrt c0), hA2 (Real.sqrt c0), hB2 (Real.sqrt c0), Real.sq_sqrt (Nat.cast_nonneg c0)]
    have h1 := hcast A2 (c0 : ℤ)
    have h2 := hcast B2 (c0 : ℤ)
    simp only [Int.cast_natCast] at h1 h2
    rw [h1, h2, show Real.sqrt c0 * ((B2.eval (c0 : ℤ) : ℤ) : ℝ) * ∏ i, Real.sqrt (s i) =
        ((B2.eval (c0 : ℤ) : ℤ) : ℝ) * (Real.sqrt c0 * ∏ i, Real.sqrt (s i)) by ring, hsqrt_prod]
    push_cast; ring
  · refine ⟨A2.eval (c0 : ℤ) + B2.eval (c0 : ℤ) * (d : ℤ), ?_⟩
    rw [hpos (Real.sqrt c0), hA2 (Real.sqrt c0), hB2 (Real.sqrt c0), Real.sq_sqrt (Nat.cast_nonneg c0)]
    have h1 := hcast A2 (c0 : ℤ)
    have h2 := hcast B2 (c0 : ℤ)
    simp only [Int.cast_natCast] at h1 h2
    rw [h1, h2, show Real.sqrt c0 * ((B2.eval (c0 : ℤ) : ℤ) : ℝ) * ∏ i, Real.sqrt (s i) =
        ((B2.eval (c0 : ℤ) : ℤ) : ℝ) * (Real.sqrt c0 * ∏ i, Real.sqrt (s i)) by ring, hsqrt_prod]
    push_cast; ring

/-- Cardinality of `{τ : Fin r → Bool | bprod τ = π}` equals `2^(r - 1)` for `r ≥ 1`. -/
private lemma card_bprod_eq : ∀ (r : ℕ) (hr : 1 ≤ r) (π : Bool),
    (Finset.univ.filter (fun τ : Fin r → Bool => bprod τ = π)).card = 2 ^ (r - 1) := by
  intro r
  induction r with
  | zero => intro h; omega
  | succ r ih =>
    intro _ π
    by_cases hr0 : r = 0
    · subst hr0
      have : Finset.univ.filter (fun τ : Fin 1 → Bool => bprod τ = π) = {fun _ => π} := by
        ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, bprod]
        constructor
        · intro h; ext i; fin_cases i; simpa using h
        · intro h; subst h; simp
      rw [this, Finset.card_singleton]; norm_num
    · have hr1 : 1 ≤ r := by omega
      set S_all := Finset.univ.filter (fun τ : Fin (r + 1) → Bool => bprod τ = π)
      set S_t := S_all.filter (fun τ => τ 0 = true)
      set S_f := S_all.filter (fun τ => τ 0 = false)
      have hdisj : Disjoint S_t S_f := by
        rw [Finset.disjoint_left]; intro τ ht hf
        simp only [S_t, S_f, Finset.mem_filter] at ht hf; rw [ht.2] at hf; exact Bool.noConfusion hf.2
      have hunion : S_all = S_t ∪ S_f := by
        ext τ; simp only [S_t, S_f, Finset.mem_union, Finset.mem_filter]
        cases τ 0 <;> simp
      have hct : S_t.card = (Finset.univ.filter (fun τ' : Fin r → Bool => bprod τ' = π)).card := by
        refine Finset.card_bij (fun τ _ => fun i => τ i.succ) ?_ ?_ ?_
        · intro τ hτ; simp only [S_t, S_all, Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
          rw [bprod, hτ.2] at hτ; simpa using hτ.1
        · intro τ1 h1 τ2 h2 heq; simp only [S_t, Finset.mem_filter] at h1 h2
          ext i; refine Fin.cases ?_ (fun j => congrFun heq j) i; rw [h1.2, h2.2]
        · intro τ' hτ'; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ'
          refine ⟨Fin.cons true τ', ?_, by ext i; simp⟩
          simp only [S_t, S_all, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨?_, rfl⟩
          simp only [bprod, Fin.cons_zero, Fin.cons_succ]
          simpa using hτ'
      have hcf : S_f.card = (Finset.univ.filter (fun τ' : Fin r → Bool => bprod τ' = !π)).card := by
        refine Finset.card_bij (fun τ _ => fun i => τ i.succ) ?_ ?_ ?_
        · intro τ hτ; simp only [S_f, S_all, Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
          rw [bprod, hτ.2] at hτ; cases π <;> cases h : bprod (fun i => τ i.succ) <;> simp_all
        · intro τ1 h1 τ2 h2 heq; simp only [S_f, Finset.mem_filter] at h1 h2
          ext i; refine Fin.cases ?_ (fun j => congrFun heq j) i; rw [h1.2, h2.2]
        · intro τ' hτ'; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ'
          refine ⟨Fin.cons false τ', ?_, by ext i; simp⟩
          simp only [S_f, S_all, Finset.mem_filter, Finset.mem_univ, true_and, bprod, Fin.cons_zero, Fin.cons_succ]
          exact ⟨by cases π <;> simp_all, trivial⟩
      rw [hunion, Finset.card_union_of_disjoint hdisj, hct, hcf, ih hr1 π, ih hr1 (!π)]
      rw [show r + 1 - 1 = (r - 1) + 1 by omega, pow_succ]; omega

/-- Parseval identity on parity-restricted `r ≥ 3` sign vectors:
    `∑_{bprod τ = π} (u + ∑ bsign(τ_i) x_i)^2 = 2^(r - 1) · (u^2 + ∑ x_i^2)`. -/
private lemma parseval_bprod_ge3 (r : ℕ) (hr : 3 ≤ r) (π : Bool) (u : ℝ) (x : Fin r → ℝ) :
    ∑ τ ∈ Finset.univ.filter (fun τ : Fin r → Bool => bprod τ = π),
      (u + ∑ i : Fin r, bsign (τ i) * x i)^2 =
    (2 : ℝ)^(r - 1) * (u^2 + ∑ i : Fin r, (x i)^2) := by
  set H := Finset.univ.filter (fun τ : Fin r → Bool => bprod τ = π)
  -- Zero-mean helper for any single coordinate i (flip i and some j ≠ i)
  have hsum1 : ∀ i : Fin r, ∑ τ ∈ H, bsign (τ i) = 0 := by
    intro i
    obtain ⟨j, hij⟩ : ∃ j : Fin r, j ≠ i := by
      by_cases hi0 : i = ⟨0, by omega⟩
      · exact ⟨⟨1, by omega⟩, by intro h; subst hi0; simp at h⟩
      · exact ⟨⟨0, by omega⟩, fun h => hi0 h.symm⟩
    let flip2 : (Fin r → Bool) → (Fin r → Bool) := fun τ k => if k = i ∨ k = j then !(τ k) else τ k
    have hinv : ∀ τ, flip2 (flip2 τ) = τ := by
      intro τ; ext k; simp only [flip2]; split_ifs <;> simp
    have hbprod : ∀ τ, bprod (flip2 τ) = bprod τ := by
      intro τ
      have h1 : bsign (bprod (flip2 τ)) = bsign (bprod τ) := by
        rw [bsign_bprod, bsign_bprod]
        have hsplit : ∀ f : Fin r → ℝ, ∏ k : Fin r, f k =
            f i * f j * ∏ k ∈ (Finset.univ.erase i).erase j, f k := by
          intro f
          rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i),
              ← Finset.mul_prod_erase (Finset.univ.erase i) f (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩),
              mul_assoc]
        rw [hsplit, hsplit]
        have hfl_i : bsign (flip2 τ i) = -bsign (τ i) := by simp [flip2]; cases τ i <;> simp [bsign]
        have hfl_j : bsign (flip2 τ j) = -bsign (τ j) := by simp [flip2]; cases τ j <;> simp [bsign]
        have hrest : ∏ k ∈ (Finset.univ.erase i).erase j, bsign (flip2 τ k) =
            ∏ k ∈ (Finset.univ.erase i).erase j, bsign (τ k) := by
          refine Finset.prod_congr rfl (fun k hk => ?_)
          have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
          have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          simp [flip2, hki, hkj]
        rw [hfl_i, hfl_j, hrest]; ring
      cases h2 : bprod (flip2 τ) <;> cases h3 : bprod τ <;> (try rfl) <;> (simp [h2, h3, bsign] at h1; norm_num at h1)
    have hneg : ∑ τ ∈ H, bsign (τ i) = -(∑ τ ∈ H, bsign (τ i)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun τ _ => flip2 τ) ?_ ?_ ?_ ?_
      · intro τ hτ; simp only [H, Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢; rw [hbprod, hτ]
      · intro τ1 _ τ2 _ h; rw [← hinv τ1, ← hinv τ2, h]
      · intro τ hτ; refine ⟨flip2 τ, ?_, hinv τ⟩
        simp only [H, Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢; rw [hbprod, hτ]
      · intro τ _; simp [flip2]; cases τ i <;> simp [bsign]
    linarith
  -- Zero-correlation helper for any pair i ≠ j (flip j and some k ∉ {i, j}!)
  have hsum2 : ∀ i j : Fin r, i ≠ j → ∑ τ ∈ H, bsign (τ i) * bsign (τ j) = 0 := by
    intro i j hij
    obtain ⟨k, hki, hkj⟩ : ∃ k : Fin r, k ≠ i ∧ k ≠ j := by
      have hlt : ({i, j} : Finset (Fin r)).card < (Finset.univ : Finset (Fin r)).card := by
        rw [Finset.card_univ, Fintype.card_fin]
        have := Finset.card_le_two (a := i) (b := j); omega
      obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      exact ⟨k, hk.1, hk.2⟩
    let flip2 : (Fin r → Bool) → (Fin r → Bool) := fun τ l => if l = j ∨ l = k then !(τ l) else τ l
    have hinv : ∀ τ, flip2 (flip2 τ) = τ := by
      intro τ; ext l; simp only [flip2]; split_ifs <;> simp
    have hbprod : ∀ τ, bprod (flip2 τ) = bprod τ := by
      intro τ
      have h1 : bsign (bprod (flip2 τ)) = bsign (bprod τ) := by
        rw [bsign_bprod, bsign_bprod]
        have hsplit : ∀ f : Fin r → ℝ, ∏ l : Fin r, f l =
            f j * f k * ∏ l ∈ (Finset.univ.erase j).erase k, f l := by
          intro f
          rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ j),
              ← Finset.mul_prod_erase (Finset.univ.erase j) f (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩),
              mul_assoc]
        rw [hsplit, hsplit]
        have hfl_j : bsign (flip2 τ j) = -bsign (τ j) := by simp [flip2]; cases τ j <;> simp [bsign]
        have hfl_k : bsign (flip2 τ k) = -bsign (τ k) := by simp [flip2]; cases τ k <;> simp [bsign]
        have hrest : ∏ l ∈ (Finset.univ.erase j).erase k, bsign (flip2 τ l) =
            ∏ l ∈ (Finset.univ.erase j).erase k, bsign (τ l) := by
          refine Finset.prod_congr rfl (fun l hl => ?_)
          have hlk : l ≠ k := (Finset.mem_erase.mp hl).1
          have hlj : l ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
          simp [flip2, hlj, hlk]
        rw [hfl_j, hfl_k, hrest]; ring
      cases h2 : bprod (flip2 τ) <;> cases h3 : bprod τ <;> (try rfl) <;> (simp [h2, h3, bsign] at h1; norm_num at h1)
    have hneg : ∑ τ ∈ H, bsign (τ i) * bsign (τ j) = -(∑ τ ∈ H, bsign (τ i) * bsign (τ j)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun τ _ => flip2 τ) ?_ ?_ ?_ ?_
      · intro τ hτ; simp only [H, Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢; rw [hbprod, hτ]
      · intro τ1 _ τ2 _ h; rw [← hinv τ1, ← hinv τ2, h]
      · intro τ hτ; refine ⟨flip2 τ, ?_, hinv τ⟩
        simp only [H, Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢; rw [hbprod, hτ]
      · intro τ _
        have hfi : flip2 τ i = τ i := by simp [flip2, hij, hki.symm]
        have hfj : bsign (flip2 τ j) = -bsign (τ j) := by simp [flip2]; cases τ j <;> simp [bsign]
        rw [hfi, hfj]; ring
    linarith
  -- Expand (u + ∑ bsign(τ_i) x_i)^2 and swap sums!
  have hexp : ∀ τ : Fin r → Bool, (u + ∑ i : Fin r, bsign (τ i) * x i)^2 =
      u^2 + 2 * u * (∑ i : Fin r, bsign (τ i) * x i) +
      ∑ i : Fin r, ∑ j : Fin r, (bsign (τ i) * bsign (τ j)) * (x i * x j) := by
    intro τ
    rw [add_sq, sq (∑ i : Fin r, bsign (τ i) * x i), Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    congr 1; ring
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
  simp_rw [hexp, Finset.sum_add_distrib]
  have h1 : ∑ _τ ∈ H, u^2 = (2 : ℝ)^(r - 1) * u^2 := by
    rw [Finset.sum_const, nsmul_eq_mul, card_bprod_eq r (by omega) π]; push_cast; ring
  have h2 : ∑ τ ∈ H, 2 * u * ∑ i : Fin r, bsign (τ i) * x i = 0 := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    have : ∑ i : Fin r, ∑ τ ∈ H, bsign (τ i) * x i = 0 := by
      refine Finset.sum_eq_zero (fun i _ => ?_)
      rw [← Finset.sum_mul, hsum1 i, zero_mul]
    rw [this, mul_zero]
  have h3 : ∑ τ ∈ H, ∑ i : Fin r, ∑ j : Fin r, (bsign (τ i) * bsign (τ j)) * (x i * x j) =
      (2 : ℝ)^(r - 1) * ∑ i : Fin r, (x i)^2 := by
    rw [Finset.sum_comm]
    have hinner : ∀ i : Fin r, ∑ τ ∈ H, ∑ j : Fin r, (bsign (τ i) * bsign (τ j)) * (x i * x j) =
        (2 : ℝ)^(r - 1) * (x i)^2 := by
      intro i
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single i]
      · have hsq1 : ∀ τ : Fin r → Bool, bsign (τ i) * bsign (τ i) = 1 := fun τ => by cases τ i <;> simp [bsign]
        simp_rw [hsq1, one_mul]
        rw [Finset.sum_const, nsmul_eq_mul, card_bprod_eq r (by omega) π]
        push_cast; ring
      · intro j _ hji
        rw [← Finset.sum_mul, hsum2 i j hji.symm, zero_mul]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp_rw [hinner, ← Finset.mul_sum]
  rw [h1, h2, h3]; ring

/-- Shifted Parseval identity over `Fin t → Bool`:
    `∑_ρ (u + ∑ bsign(ρ_j) z_j)^2 = 2^t * (u^2 + ∑ z_j^2)`. -/
private lemma parseval_sign_sum_shift : ∀ (t : ℕ) (u : ℝ) (z : Fin t → ℝ),
    ∑ ρ : Fin t → Bool, (u + ∑ j : Fin t, bsign (ρ j) * z j)^2 =
    (2 : ℝ)^t * (u^2 + ∑ j : Fin t, (z j)^2)
  | 0, u, _ => by simp
  | t + 1, u, z => by
    let e : (Fin (t + 1) → Bool) ≃ Bool × (Fin t → Bool) :=
      { toFun := fun ρ => (ρ 0, fun j => ρ j.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun ρ => by ext j; refine Fin.cases ?_ ?_ j <;> simp
        right_inv := fun ⟨b, ρ'⟩ => by ext <;> simp }
    rw [Fintype.sum_equiv e _ (fun p => (u + (bsign p.1 * z 0 + ∑ j : Fin t, bsign (p.2 j) * z j.succ))^2)
      (fun ρ => by simp [e, Fin.sum_univ_succ])]
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    have ht : ∑ ρ' : Fin t → Bool, (u + (bsign true * z 0 + ∑ j : Fin t, bsign (ρ' j) * z j.succ))^2 =
        (2 : ℝ)^t * ((u + z 0)^2 + ∑ j : Fin t, (z j.succ)^2) := by
      rw [← parseval_sign_sum_shift t (u + z 0) (fun j => z j.succ)]
      refine Finset.sum_congr rfl (fun ρ' _ => by simp [bsign]; ring)
    have hf : ∑ ρ' : Fin t → Bool, (u + (bsign false * z 0 + ∑ j : Fin t, bsign (ρ' j) * z j.succ))^2 =
        (2 : ℝ)^t * ((u - z 0)^2 + ∑ j : Fin t, (z j.succ)^2) := by
      rw [← parseval_sign_sum_shift t (u - z 0) (fun j => z j.succ)]
      refine Finset.sum_congr rfl (fun ρ' _ => by simp [bsign]; ring)
    rw [ht, hf, Fin.sum_univ_succ]; ring

/-- Parseval–AM–GM lower bound for the parity-restricted quarter-norm with general norm floor `B`:
    with `c0 * ∏ s_i = d^2`, `r` odd, `r + t ≥ 2`, `M = 2^(r - 1 + t) - 1`, and
    `B_coeff = (r + t + 1)` if `r ≥ 3` else `(r + t + 3)`. -/
private lemma quarter_norm_nondeg_bound_of_norm_ge (r t n c0 : ℕ) (hr : 1 ≤ r) (hrodd : Odd r)
    (hrt : 2 ≤ r + t) (hn : 1 ≤ n)
    (s : Fin r → ℕ) (y : Fin t → ℕ)
    (hc0 : 1 ≤ c0 ∧ c0 ≤ n) (hs : ∀ i, 1 ≤ s i ∧ s i ≤ n) (hy : ∀ j, 1 ≤ y j ∧ y j ≤ n)
    (τ0 : Fin r → Bool) (ρ0 : Fin t → Bool) (B : ℝ)
    (hN_ge : B ≤ |∏ τ ∈ Finset.univ.filter (fun τ : Fin r → Bool => bprod τ = bprod τ0),
        ∏ ρ : Fin t → Bool, (Real.sqrt c0 + ∑ i : Fin r, bsign (τ i) * Real.sqrt (s i) +
          ∑ j : Fin t, bsign (ρ j) * Real.sqrt (y j))|) :
    B / (Real.sqrt (Real.exp 1) *
      (((if 3 ≤ r then (r + t + 1 : ℕ) else (r + t + 3 : ℕ)) : ℝ) * (n : ℝ)) ^
        (((2 : ℕ)^(r - 1 + t) - 1 : ℕ) / 2 : ℝ)) ≤
    |Real.sqrt c0 + ∑ i : Fin r, bsign (τ0 i) * Real.sqrt (s i) +
      ∑ j : Fin t, bsign (ρ0 j) * Real.sqrt (y j)| := by
  set π := bprod τ0
  set H := Finset.univ.filter (fun τ : Fin r → Bool => bprod τ = π)
  set P : Finset ((Fin r → Bool) × (Fin t → Bool)) := H ×ˢ Finset.univ
  let g : (Fin r → Bool) × (Fin t → Bool) → ℝ := fun p =>
    Real.sqrt c0 + ∑ i : Fin r, bsign (p.1 i) * Real.sqrt (s i) +
    ∑ j : Fin t, bsign (p.2 j) * Real.sqrt (y j)
  have hprod_eq : ∏ p ∈ P, g p = ∏ τ ∈ H, ∏ ρ : Fin t → Bool, g (τ, ρ) := Finset.prod_product H _ g
  have hN_ge1 : B ≤ |∏ p ∈ P, g p| := by rwa [hprod_eq]
  -- Split P into (τ0, ρ0) and S := P.erase (τ0, ρ0)
  have hp0_mem : (τ0, ρ0) ∈ P := by simp [P, H, π]
  set S := P.erase (τ0, ρ0)
  have hcardP : P.card = 2^(r - 1 + t) := by
    rw [Finset.card_product, card_bprod_eq r hr π, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, pow_add]
  have h2pow_ge2 : 2 ≤ 2^(r - 1 + t) := by
    have : 2^1 ≤ 2^(r - 1 + t) := Nat.pow_le_pow_right (by norm_num) (by omega)
    simpa using this
  have hcardS : S.card = 2^(r - 1 + t) - 1 := by
    rw [Finset.card_erase_of_mem hp0_mem, hcardP]
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hprod_split : |∏ p ∈ P, g p| = |g (τ0, ρ0)| * ∏ p ∈ S, |g p| := by
    rw [← Finset.mul_prod_erase P g hp0_mem, abs_mul, Finset.abs_prod]
  -- Parseval bound on ∑_{p ∈ P} g(p)^2
  set C_fac : ℕ := if 3 ≤ r then r + t + 1 else r + t + 3
  have hsumP : ∑ p ∈ P, (g p)^2 ≤ (2 : ℝ)^(r - 1 + t) * ((C_fac : ℝ) * (n : ℝ)) := by
    rw [Finset.sum_product]
    have hinner : ∀ τ ∈ H, ∑ ρ : Fin t → Bool, (g (τ, ρ))^2 =
        (2 : ℝ)^t * ((Real.sqrt c0 + ∑ i : Fin r, bsign (τ i) * Real.sqrt (s i))^2 +
                     ∑ j : Fin t, (y j : ℝ)) := by
      intro τ _
      have hp := parseval_sign_sum_shift t (Real.sqrt c0 + ∑ i : Fin r, bsign (τ i) * Real.sqrt (s i))
        (fun j => Real.sqrt (y j))
      have hsqj : ∀ j : Fin t, (Real.sqrt (y j))^2 = (y j : ℝ) := fun j => Real.sq_sqrt (Nat.cast_nonneg _)
      simp_rw [hsqj] at hp; exact hp
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, Finset.sum_add_distrib]
    have hsum_y : ∑ _τ ∈ H, ∑ j : Fin t, (y j : ℝ) ≤ (2 : ℝ)^(r - 1) * ((t : ℝ) * (n : ℝ)) := by
      rw [Finset.sum_const, nsmul_eq_mul, card_bprod_eq r hr π]
      push_cast
      have hy_le : ∑ j : Fin t, (y j : ℝ) ≤ (t : ℝ) * (n : ℝ) := by
        calc ∑ j : Fin t, (y j : ℝ) ≤ ∑ _j : Fin t, (n : ℝ) :=
              Finset.sum_le_sum (fun j _ => by exact_mod_cast (hy j).2)
          _ = (t : ℝ) * (n : ℝ) := by simp
      gcongr
    have hsum_s : ∑ τ ∈ H, (Real.sqrt c0 + ∑ i : Fin r, bsign (τ i) * Real.sqrt (s i))^2 ≤
        (2 : ℝ)^(r - 1) * (((if 3 ≤ r then r + 1 else r + 3 : ℕ) : ℝ) * (n : ℝ)) := by
      split_ifs with hr3
      · rw [parseval_bprod_ge3 r hr3 π (Real.sqrt c0) (fun i => Real.sqrt (s i)),
            Real.sq_sqrt (Nat.cast_nonneg c0)]
        have hsqi : ∀ i : Fin r, (Real.sqrt (s i))^2 = (s i : ℝ) := fun i => Real.sq_sqrt (Nat.cast_nonneg _)
        simp_rw [hsqi]
        have hs_le : (c0 : ℝ) + ∑ i : Fin r, (s i : ℝ) ≤ ((r + 1 : ℕ) : ℝ) * (n : ℝ) := by
          have h1 : ∑ i : Fin r, (s i : ℝ) ≤ (r : ℝ) * (n : ℝ) := by
            calc ∑ i : Fin r, (s i : ℝ) ≤ ∑ _i : Fin r, (n : ℝ) :=
                  Finset.sum_le_sum (fun i _ => by exact_mod_cast (hs i).2)
              _ = (r : ℝ) * (n : ℝ) := by simp
          have hc0_le : (c0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hc0.2
          push_cast; linarith
        gcongr
      · -- r is odd and < 3 ⇒ r = 1!
        have hr1 : r = 1 := by rcases hrodd with ⟨k, hk⟩; omega
        subst hr1
        have hH1 : H = {fun _ => π} := by
          ext τ; simp only [H, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, bprod]
          constructor
          · intro h; ext i; fin_cases i; simpa using h
          · intro h; subst h; simp
        rw [hH1, Finset.sum_singleton, Fin.sum_univ_one]
        norm_num
        have h1 : (Real.sqrt c0 + bsign π * Real.sqrt (s 0))^2 ≤ 2 * (c0 : ℝ) + 2 * (s 0 : ℝ) := by
          have hsq0 : (Real.sqrt c0)^2 = (c0 : ℝ) := Real.sq_sqrt (Nat.cast_nonneg c0)
          have hsqs : (Real.sqrt (s 0))^2 = (s 0 : ℝ) := Real.sq_sqrt (Nat.cast_nonneg (s 0))
          have hbs : (bsign π)^2 = 1 := by cases π <;> simp [bsign]
          nlinarith [sq_nonneg (Real.sqrt c0 - bsign π * Real.sqrt (s 0)), hsq0, hsqs, hbs]
        have hc0_le : (c0 : ℝ) ≤ n := by exact_mod_cast hc0.2
        have hs0_le : (s 0 : ℝ) ≤ n := by exact_mod_cast (hs 0).2
        linarith
    have hC_eq : (C_fac : ℝ) = ((if 3 ≤ r then r + 1 else r + 3 : ℕ) : ℝ) + (t : ℝ) := by
      simp only [C_fac]; split_ifs <;> push_cast <;> ring
    rw [hC_eq, pow_add]
    have hpow2 : (2 : ℝ)^(r - 1) * (2 : ℝ)^t = (2 : ℝ)^t * (2 : ℝ)^(r - 1) := by ring
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) t]
  -- AM–GM on S (identical to AllKParseval.all_m_nondeg_parseval!)
  have hsumS : ∑ p ∈ S, (g p)^2 ≤ (2 : ℝ)^(r - 1 + t) * ((C_fac : ℝ) * (n : ℝ)) :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => sq_nonneg _)) hsumP
  set M : ℕ := 2^(r - 1 + t) - 1
  have hM_pos : 0 < M := by omega
  have hMr_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
  have hcard_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS_ne.card_pos
  have ham : ∏ p ∈ S, (g p)^2 ≤ ((∑ p ∈ S, (g p)^2) / (S.card : ℝ)) ^ S.card := by
    have hsum_w : ∑ _p ∈ S, (1 / (S.card : ℝ)) = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul]; field_simp
    have h1 := Real.geom_mean_le_arith_mean_weighted S (fun _ => 1 / (S.card : ℝ)) (fun p => (g p)^2)
      (fun _ _ => by positivity) hsum_w (fun _ _ => sq_nonneg _)
    have hnn : 0 ≤ ∏ p ∈ S, ((g p)^2) ^ (1 / (S.card : ℝ)) :=
      Finset.prod_nonneg (fun _ _ => Real.rpow_nonneg (sq_nonneg _) _)
    have hpow := pow_le_pow_left₀ hnn h1 S.card
    have hlhs : (∏ p ∈ S, ((g p)^2) ^ (1 / (S.card : ℝ))) ^ S.card = ∏ p ∈ S, (g p)^2 := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl (fun p _ => ?_)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (sq_nonneg _)]
      have : (1 / (S.card : ℝ)) * (S.card : ℝ) = 1 := by field_simp
      rw [this, Real.rpow_one]
    have hrhs : (∑ p ∈ S, (1 / (S.card : ℝ)) * (g p)^2) = (∑ p ∈ S, (g p)^2) / (S.card : ℝ) := by
      rw [← Finset.mul_sum]; ring
    rwa [hlhs, hrhs] at hpow
  have h2m_eq : (2 : ℝ)^(r - 1 + t) = (M : ℝ) + 1 := by
    have : 2^(r - 1 + t) = M + 1 := by omega
    exact_mod_cast this
  have hratio : ((2 : ℝ)^(r - 1 + t) / (M : ℝ)) ^ M ≤ Real.exp 1 := by
    have h1 : (2 : ℝ)^(r - 1 + t) / (M : ℝ) = 1 + 1 / (M : ℝ) := by rw [h2m_eq]; field_simp
    rw [h1]
    have hexp : 1 + 1 / (M : ℝ) ≤ Real.exp (1 / (M : ℝ)) := by
      have := Real.add_one_le_exp (1 / (M : ℝ)); linarith
    calc (1 + 1 / (M : ℝ)) ^ M ≤ (Real.exp (1 / (M : ℝ))) ^ M := pow_le_pow_left₀ (by positivity) hexp M
      _ = Real.exp ((M : ℝ) * (1 / (M : ℝ))) := (Real.exp_nat_mul _ M).symm
      _ = Real.exp 1 := by congr 1; field_simp
  have hprod_sq : (∏ p ∈ S, |g p|)^2 ≤ Real.exp 1 * ((C_fac : ℝ) * (n : ℝ)) ^ M := by
    have hlhs : (∏ p ∈ S, |g p|)^2 = ∏ p ∈ S, (g p)^2 := by
      rw [← Finset.prod_pow]; refine Finset.prod_congr rfl (fun p _ => sq_abs _)
    rw [hlhs]
    have havg : (∑ p ∈ S, (g p)^2) / (S.card : ℝ) ≤ ((2 : ℝ)^(r - 1 + t) / (M : ℝ)) * ((C_fac : ℝ) * (n : ℝ)) := by
      rw [hcardS, show ((2 : ℝ)^(r - 1 + t) / (M : ℝ)) * ((C_fac : ℝ) * (n : ℝ)) =
          ((2 : ℝ)^(r - 1 + t) * ((C_fac : ℝ) * (n : ℝ))) / (M : ℝ) by ring]
      exact div_le_div_of_nonneg_right hsumS (le_of_lt hMr_pos)
    have hsum_nn : 0 ≤ (∑ p ∈ S, (g p)^2) / (S.card : ℝ) :=
      div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg _)
    have hpow_le : ((∑ p ∈ S, (g p)^2) / (S.card : ℝ)) ^ S.card ≤
        (((2 : ℝ)^(r - 1 + t) / (M : ℝ)) * ((C_fac : ℝ) * (n : ℝ))) ^ S.card :=
      pow_le_pow_left₀ hsum_nn havg S.card
    have hpow_eq : (((2 : ℝ)^(r - 1 + t) / (M : ℝ)) * ((C_fac : ℝ) * (n : ℝ))) ^ S.card =
        (((2 : ℝ)^(r - 1 + t) / (M : ℝ)) * ((C_fac : ℝ) * (n : ℝ))) ^ M :=
      congrArg (fun k => (((2 : ℝ)^(r - 1 + t) / (M : ℝ)) * ((C_fac : ℝ) * (n : ℝ))) ^ k) hcardS
    calc ∏ p ∈ S, (g p)^2 ≤ ((∑ p ∈ S, (g p)^2) / (S.card : ℝ)) ^ S.card := ham
      _ ≤ (((2 : ℝ)^(r - 1 + t) / (M : ℝ)) * ((C_fac : ℝ) * (n : ℝ))) ^ M := hpow_eq ▸ hpow_le
      _ = ((2 : ℝ)^(r - 1 + t) / (M : ℝ)) ^ M * ((C_fac : ℝ) * (n : ℝ)) ^ M := mul_pow _ _ M
      _ ≤ Real.exp 1 * ((C_fac : ℝ) * (n : ℝ)) ^ M := by gcongr
  have hC_pos : (0 : ℝ) < C_fac := by simp only [C_fac]; split_ifs <;> positivity
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hprod_abs : ∏ p ∈ S, |g p| ≤ Real.sqrt (Real.exp 1) * ((C_fac : ℝ) * (n : ℝ)) ^ ((M : ℝ) / 2) := by
    set A : ℝ := ∏ p ∈ S, |g p|
    set B : ℝ := Real.sqrt (Real.exp 1) * ((C_fac : ℝ) * (n : ℝ)) ^ ((M : ℝ) / 2)
    have hA_nn : 0 ≤ A := Finset.prod_nonneg (fun _ _ => abs_nonneg _)
    have hB_nn : 0 ≤ B := by positivity
    have hB_sq : B^2 = Real.exp 1 * ((C_fac : ℝ) * (n : ℝ)) ^ M := by
      simp only [B]
      rw [mul_pow, Real.sq_sqrt (le_of_lt (Real.exp_pos 1)),
          ← Real.rpow_natCast (((C_fac : ℝ) * (n : ℝ)) ^ ((M : ℝ) / 2)) 2,
          ← Real.rpow_mul (by positivity)]
      have : ((M : ℝ) / 2) * ((2 : ℕ) : ℝ) = (M : ℝ) := by norm_num
      rw [this, Real.rpow_natCast]
    nlinarith [hprod_sq, hB_sq]
  rw [hprod_split] at hN_ge1
  have hC_push : (if 3 ≤ r then ((r + t + 1 : ℕ) : ℝ) else ((r + t + 3 : ℕ) : ℝ)) = (C_fac : ℝ) := by
    simp only [C_fac]; split_ifs <;> rfl
  rw [hC_push, div_le_iff₀ (by positivity)]
  calc B ≤ |g (τ0, ρ0)| * ∏ p ∈ S, |g p| := hN_ge1
    _ ≤ |g (τ0, ρ0)| * (Real.sqrt (Real.exp 1) * ((C_fac : ℝ) * (n : ℝ)) ^ ((M : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hprod_abs (abs_nonneg _)

private lemma quarter_norm_nondeg_bound (r t n c0 d : ℕ) (hr : 1 ≤ r) (hrodd : Odd r)
    (hrt : 2 ≤ r + t) (hn : 1 ≤ n)
    (s : Fin r → ℕ) (y : Fin t → ℕ)
    (hc0 : 1 ≤ c0 ∧ c0 ≤ n) (hs : ∀ i, 1 ≤ s i ∧ s i ≤ n) (hy : ∀ j, 1 ≤ y j ∧ y j ≤ n)
    (hsq : c0 * ∏ i : Fin r, s i = d^2)
    (τ0 : Fin r → Bool) (ρ0 : Fin t → Bool)
    (hN_ne : ∏ τ ∈ Finset.univ.filter (fun τ : Fin r → Bool => bprod τ = bprod τ0),
        ∏ ρ : Fin t → Bool, (Real.sqrt c0 + ∑ i : Fin r, bsign (τ i) * Real.sqrt (s i) +
          ∑ j : Fin t, bsign (ρ j) * Real.sqrt (y j)) ≠ 0) :
    1 / (Real.sqrt (Real.exp 1) *
      (((if 3 ≤ r then (r + t + 1 : ℕ) else (r + t + 3 : ℕ)) : ℝ) * (n : ℝ)) ^
        (((2 : ℕ)^(r - 1 + t) - 1 : ℕ) / 2 : ℝ)) ≤
    |Real.sqrt c0 + ∑ i : Fin r, bsign (τ0 i) * Real.sqrt (s i) +
      ∑ j : Fin t, bsign (ρ0 j) * Real.sqrt (y j)| := by
  rcases quarter_norm_is_int r t c0 d hr hrodd hrt s y hsq (bprod τ0) with ⟨zInt, hzInt⟩
  have hz_ne : zInt ≠ 0 := by intro h; apply hN_ne; rw [hzInt, h]; simp
  have hN_ge1 : (1 : ℝ) ≤ |∏ τ ∈ Finset.univ.filter (fun τ : Fin r → Bool => bprod τ = bprod τ0),
      ∏ ρ : Fin t → Bool, (Real.sqrt c0 + ∑ i : Fin r, bsign (τ i) * Real.sqrt (s i) +
        ∑ j : Fin t, bsign (ρ j) * Real.sqrt (y j))| := by
    rw [hzInt]; exact_mod_cast Int.one_le_abs hz_ne
  exact quarter_norm_nondeg_bound_of_norm_ge r t n c0 hr hrodd hrt hn s y hc0 hs hy τ0 ρ0 1 hN_ge1

/-- **Universal Even-Parity Quarter-Norm Divisibility**:
    Whenever `r ≥ 1` is odd, `r + t ≥ 2`, `c0 * ∏ s_i = d^2`, AND `c0 + ∑ s_i + ∑ y_j` is even,
    `2^(2^(r + t - 2))` divides the integer quarter-norm `Q_π` (`256` at `k = 3`, `2^32` at `k = 4`)! -/
theorem quarter_norm_even_parity_div (r t c0 d : ℕ) (hr : 1 ≤ r) (hrodd : Odd r)
    (hrt : 2 ≤ r + t) (s : Fin r → ℕ) (y : Fin t → ℕ)
    (hsq : c0 * ∏ i : Fin r, s i = d^2)
    (heven : Even (c0 + (∑ i : Fin r, s i) + (∑ j : Fin t, y j)))
    (π : Bool) :
    ∃ z : ℤ,
      ∏ τ ∈ Finset.univ.filter (fun τ : Fin r → Bool => bprod τ = π),
        ∏ ρ : Fin t → Bool,
          (Real.sqrt c0 + ∑ i : Fin r, bsign (τ i) * Real.sqrt (s i) +
            ∑ j : Fin t, bsign (ρ j) * Real.sqrt (y j)) =
      (2 : ℝ) ^ (2 ^ (r + t - 2)) * (z : ℝ) := by
  rcases quarter_norm_is_int r t c0 d hr hrodd hrt s y hsq π with ⟨z0, hz0⟩
  set H := Finset.univ.filter (fun τ : Fin r → Bool => bprod τ = π)
  set P : Finset ((Fin r → Bool) × (Fin t → Bool)) := H ×ˢ Finset.univ
  let eIdx : Fin (1 + r + t) ≃ (Fin 1 ⊕ Fin r) ⊕ Fin t :=
    (finSumFinEquiv (m := 1 + r) (n := t)).symm.trans (Equiv.sumCongr (finSumFinEquiv (m := 1) (n := r)).symm (Equiv.refl _))
  let cAll : Fin (1 + r + t) → ℕ := fun i =>
    Sum.elim (Sum.elim (fun _ => c0) s) y (eIdx i)
  let σAll : ((Fin r → Bool) × (Fin t → Bool)) → Fin (1 + r + t) → Bool := fun p i =>
    Sum.elim (Sum.elim (fun _ => true) p.1) p.2 (eIdx i)
  have heven_all : Even (∑ i : Fin (1 + r + t), cAll i) := by
    have hsum_all : ∑ i : Fin (1 + r + t), cAll i = c0 + (∑ i : Fin r, s i) + (∑ j : Fin t, y j) := by
      rw [Fintype.sum_equiv eIdx _ (fun x => Sum.elim (Sum.elim (fun _ => c0) s) y x) (fun _ => rfl)]
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp
    rwa [hsum_all]
  have hprod_eq : ∏ p ∈ P, (∑ i : Fin (1 + r + t), bsign (σAll p i) * Real.sqrt (cAll i)) = (z0 : ℝ) := by
    rw [← hz0, show P = H ×ˢ (Finset.univ : Finset (Fin t → Bool)) from rfl,
        Finset.prod_product H Finset.univ]
    refine Finset.prod_congr rfl (fun τ _ => Finset.prod_congr rfl (fun ρ _ => ?_))
    rw [Fintype.sum_equiv eIdx _ (fun x => bsign (Sum.elim (Sum.elim (fun _ => true) τ) ρ x) *
        Real.sqrt ((Sum.elim (Sum.elim (fun _ => c0) s) y x : ℕ) : ℝ)) (fun _ => rfl)]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Fin.sum_univ_one]
    rw [show bsign true = 1 from rfl, one_mul]
  have hcard : P.card = 2 * 2 ^ (r + t - 2) := by
    rw [Finset.card_product, card_bprod_eq r hr π, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, ← pow_add]
    have hexp : r - 1 + t = (r + t - 2) + 1 := by omega
    rw [hexp, pow_succ, mul_comm]
  have hdvd : (2 : ℤ) ^ (2 ^ (r + t - 2)) ∣ z0 :=
    prod_signed_sqrt_even_sum_div P (1 + r + t) (2 ^ (r + t - 2)) hcard cAll heven_all σAll z0 hprod_eq
  rcases hdvd with ⟨z, rfl⟩
  refine ⟨z, ?_⟩
  rw [hz0]; push_cast; ring

/-- GRAND THEOREM 4A (Universal All-m Even-Subset Galois Exponent-Halving Theorem):
    For EVERY `m ≥ 3`, EVERY `n ≥ 1`, `c : Fin m → ℕ` (`1 ≤ c_i ≤ n`), and `v : Fin m → Bool`
    with `Δ = ∑ bsign(v_i) √c_i ≠ 0`:
    whenever ANY non-empty even-cardinality subset `S ⊆ Fin m` has square product
    `∏_{i ∈ S} c_i = d^2`, the separation exponent is **CUT IN HALF** from `-(2^(m-1) - 1)/2`
    to `-(2^(m-2) - 1)/2`:
      `|Δ| ≥ 1 / (√e · ((if 4 ≤ S.card then m else m + 2) · n)^((2^(m-2) - 1)/2))`! -/
theorem all_m_even_subset_square_lower_bound (m n d : ℕ) (hm : 3 ≤ m) (hn : 1 ≤ n)
    (c : Fin m → ℕ) (hc : ∀ i, 1 ≤ c i ∧ c i ≤ n)
    (S : Finset (Fin m)) (hS_ne : S.Nonempty) (hS_even : Even S.card)
    (hsq : ∏ i ∈ S, c i = d^2)
    (v : Fin m → Bool) (hne : (∑ i : Fin m, bsign (v i) * Real.sqrt (c i)) ≠ 0) :
    1 / (Real.sqrt (Real.exp 1) *
      (((if 4 ≤ S.card then m else m + 2) : ℝ) * (n : ℝ)) ^ (((2 : ℕ)^(m - 2) - 1 : ℕ) / 2 : ℝ)) ≤
    |∑ i : Fin m, bsign (v i) * Real.sqrt (c i)| := by
  -- Pick i0 ∈ S, set S' = S.erase i0 (size r = S.card - 1, ODD!), T = univ \ S (size t = m - S.card)
  rcases hS_ne with ⟨i0, hi0⟩
  set S' := S.erase i0
  set T := Finset.univ \ S
  set r := S'.card
  set t := T.card
  have hS_ge2 : 2 ≤ S.card := by
    have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨i0, hi0⟩
    rcases hS_even with ⟨k, hk⟩; omega
  have hr_eq : r = S.card - 1 := Finset.card_erase_of_mem hi0
  have hr1 : 1 ≤ r := by omega
  have hrodd : Odd r := by rcases hS_even with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
  have ht_eq : t = m - S.card := by
    rw [show t = (Finset.univ \ S).card from rfl, Finset.card_sdiff, Finset.inter_univ,
        Finset.card_univ, Fintype.card_fin]
  have hrt_eq : r + t = m - 1 := by
    have hle : S.card ≤ m := by simpa using Finset.card_le_univ S
    omega
  have hrt2 : 2 ≤ r + t := by omega
  -- Equivalence Fin 1 ⊕ Fin r ⊕ Fin t ≃ Fin m (via S' and T)
  let eS' : Fin r ≃ {i : Fin m // i ∈ S'} := (Fintype.equivFinOfCardEq (by simp [r])).symm
  let eT : Fin t ≃ {i : Fin m // i ∈ T} := (Fintype.equivFinOfCardEq (by simp [t])).symm
  let c0 : ℕ := c i0
  let s : Fin r → ℕ := fun j => c (eS' j).1
  let y : Fin t → ℕ := fun j => c (eT j).1
  have hsq' : c0 * ∏ j : Fin r, s j = d^2 := by
    have hprod_S' : ∏ j : Fin r, s j = ∏ i ∈ S', c i := by
      rw [← Finset.prod_attach S']
      exact Fintype.prod_equiv eS' _ _ (fun _ => rfl)
    rw [hprod_S']
    simpa [c0, S', Finset.mul_prod_erase S c hi0] using hsq
  -- Normalize leading sign at i0 to +1
  let τ0 : Fin r → Bool := fun j => if v i0 then v (eS' j).1 else !(v (eS' j).1)
  let ρ0 : Fin t → Bool := fun j => if v i0 then v (eT j).1 else !(v (eT j).1)
  have hpart : ∀ f : Fin m → ℝ, ∑ i : Fin m, f i = f i0 + (∑ i ∈ S', f i) + (∑ i ∈ T, f i) := by
    intro f
    have hunion : S ∪ T = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ S)
    have hdisj : Disjoint S T := Finset.disjoint_sdiff
    rw [← hunion, Finset.sum_union hdisj, ← Finset.add_sum_erase S f hi0]
  have hsum_eq : |Real.sqrt c0 + ∑ j : Fin r, bsign (τ0 j) * Real.sqrt (s j) +
      ∑ j : Fin t, bsign (ρ0 j) * Real.sqrt (y j)| =
      |∑ i : Fin m, bsign (v i) * Real.sqrt (c i)| := by
    rw [hpart (fun i => bsign (v i) * Real.sqrt (c i))]
    have hS'_sum : ∑ j : Fin r, bsign (τ0 j) * Real.sqrt (s j) =
        (if v i0 then 1 else -1) * ∑ i ∈ S', bsign (v i) * Real.sqrt (c i) := by
      rw [Finset.mul_sum, ← Finset.sum_attach S']
      refine Fintype.sum_equiv eS' _ _ (fun j => ?_)
      cases hv0 : v i0 <;> cases hvj : v (eS' j).1 <;> simp [τ0, s, bsign, hv0, hvj]
    have hT_sum : ∑ j : Fin t, bsign (ρ0 j) * Real.sqrt (y j) =
        (if v i0 then 1 else -1) * ∑ i ∈ T, bsign (v i) * Real.sqrt (c i) := by
      rw [Finset.mul_sum, ← Finset.sum_attach T]
      refine Fintype.sum_equiv eT _ _ (fun j => ?_)
      cases hv0 : v i0 <;> cases hvj : v (eT j).1 <;> simp [ρ0, y, bsign, hv0, hvj]
    rw [hS'_sum, hT_sum]
    cases hv0 : v i0
    · simp only [Bool.false_eq_true, ↓reduceIte, bsign, c0]; rw [← abs_neg]; congr 1; ring
    · simp only [↓reduceIte, bsign, c0, one_mul]
  -- Split into non-degenerate (quarter-norm ≠ 0) and degenerate (quarter-norm = 0)
  by_cases hN0 : ∏ τ ∈ Finset.univ.filter (fun τ : Fin r → Bool => bprod τ = bprod τ0),
      ∏ ρ : Fin t → Bool, (Real.sqrt c0 + ∑ j : Fin r, bsign (τ j) * Real.sqrt (s j) +
        ∑ j : Fin t, bsign (ρ j) * Real.sqrt (y j)) = 0
  · -- Degenerate: some conjugate σ · √c = 0 ⇒ universal Hamming halving to ≤ m/2 roots!
    rw [Finset.prod_eq_zero_iff] at hN0
    rcases hN0 with ⟨τ, _, hτ0⟩
    rw [Finset.prod_eq_zero_iff] at hτ0
    rcases hτ0 with ⟨ρ, _, hρ0⟩
    -- Reconstruct full sign vector σ : Fin m → Bool with ∑ bsign(σ i) √(c i) = 0
    let σ : Fin m → Bool := fun i =>
      if h1 : i ∈ S' then τ (eS'.symm ⟨i, h1⟩)
      else if h2 : i ∈ T then ρ (eT.symm ⟨i, h2⟩)
      else true
    have hσ0 : ∑ i : Fin m, bsign (σ i) * Real.sqrt (c i) = 0 := by
      rw [hpart (fun i => bsign (σ i) * Real.sqrt (c i))]
      have hi0_notS' : i0 ∉ S' := Finset.notMem_erase i0 S
      have hi0_notT : i0 ∉ T := by simp [T, hi0]
      have h0 : bsign (σ i0) * Real.sqrt (c i0) = Real.sqrt c0 := by
        simp [σ, hi0_notS', hi0_notT, bsign, c0]
      have h1 : ∑ i ∈ S', bsign (σ i) * Real.sqrt (c i) = ∑ j : Fin r, bsign (τ j) * Real.sqrt (s j) := by
        rw [← Finset.sum_attach S' (fun i => bsign (σ i) * Real.sqrt (c i))]
        exact (Fintype.sum_equiv eS' (fun j => bsign (τ j) * Real.sqrt (s j))
          (fun x => bsign (σ x.1) * Real.sqrt (c x.1)) (fun j => by
            simp only [σ, s, (eS' j).2, ↓reduceDIte, Subtype.eta, Equiv.symm_apply_apply])).symm
      have h2 : ∑ i ∈ T, bsign (σ i) * Real.sqrt (c i) = ∑ j : Fin t, bsign (ρ j) * Real.sqrt (y j) := by
        rw [← Finset.sum_attach T (fun i => bsign (σ i) * Real.sqrt (c i))]
        exact (Fintype.sum_equiv eT (fun j => bsign (ρ j) * Real.sqrt (y j))
          (fun x => bsign (σ x.1) * Real.sqrt (c x.1)) (fun j => by
            have hnotS' : (eT j).1 ∉ S' := by
              intro h; exact (Finset.mem_sdiff.mp (eT j).2).2 (Finset.mem_of_mem_erase h)
            simp only [σ, y, hnotS', (eT j).2, ↓reduceDIte, Subtype.eta, Equiv.symm_apply_apply])).symm
      rw [h0, h1, h2]; exact hρ0
    -- Hamming halving: pick the smaller of {i | v i ≠ σ i} and {i | v i = σ i}, size ≤ m / 2!
    set S1 := Finset.univ.filter (fun i : Fin m => v i ≠ σ i)
    set S2 := Finset.univ.filter (fun i : Fin m => v i = σ i)
    have hsum1 : ∑ i : Fin m, bsign (v i) * Real.sqrt (c i) = 2 * ∑ i ∈ S1, bsign (v i) * Real.sqrt (c i) := by
      have : ∑ i : Fin m, bsign (v i) * Real.sqrt (c i) - ∑ i : Fin m, bsign (σ i) * Real.sqrt (c i) =
          2 * ∑ i ∈ S1, bsign (v i) * Real.sqrt (c i) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        cases hv : v i <;> cases hσ : σ i <;> simp [bsign] <;> ring
      linarith
    have hsum2 : ∑ i : Fin m, bsign (v i) * Real.sqrt (c i) = 2 * ∑ i ∈ S2, bsign (v i) * Real.sqrt (c i) := by
      have : ∑ i : Fin m, bsign (v i) * Real.sqrt (c i) + ∑ i : Fin m, bsign (σ i) * Real.sqrt (c i) =
          2 * ∑ i ∈ S2, bsign (v i) * Real.sqrt (c i) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        cases hv : v i <;> cases hσ : σ i <;> simp [bsign] <;> ring
      linarith
    have hcard_sum : S1.card + S2.card = m := by
      have hdisj : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]; intro i h1 h2
        simp only [S1, S2, Finset.mem_filter] at h1 h2; exact h1.2 h2.2
      have hunion : S1 ∪ S2 = Finset.univ := by
        ext i; simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact iff_true_intro (ne_or_eq (v i) (σ i))
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    have hchoose : ∃ Q : Finset (Fin m), Q.card ≤ m / 2 ∧
        ∑ i : Fin m, bsign (v i) * Real.sqrt (c i) = 2 * ∑ i ∈ Q, bsign (v i) * Real.sqrt (c i) := by
      by_cases h1 : S1.card ≤ m / 2
      · exact ⟨S1, h1, hsum1⟩
      · exact ⟨S2, by omega, hsum2⟩
    rcases hchoose with ⟨Q, hQ_le, hQ_eq⟩
    have hQ_pos : 1 ≤ Q.card := by
      by_contra h0
      have hemp : Q = ∅ := Finset.card_eq_zero.mp (by omega)
      apply hne; rw [hQ_eq, hemp]; simp
    let eQ : Fin Q.card ≃ {i : Fin m // i ∈ Q} := (Fintype.equivFinOfCardEq (by simp)).symm
    let cQ : Fin Q.card → ℕ := fun j => c (eQ j).1
    let vQ : Fin Q.card → Bool := fun j => v (eQ j).1
    have hQ_reidx : ∑ j : Fin Q.card, bsign (vQ j) * Real.sqrt (cQ j) =
        ∑ i ∈ Q, bsign (v i) * Real.sqrt (c i) := by
      rw [← Finset.sum_attach Q]; exact Fintype.sum_equiv eQ _ _ (fun _ => rfl)
    have hneQ : ∑ j : Fin Q.card, bsign (vQ j) * Real.sqrt (cQ j) ≠ 0 := by
      intro h; apply hne; rw [hQ_eq, ← hQ_reidx, h, mul_zero]
    have hpar := all_m_parseval_lower_bound Q.card hQ_pos n hn cQ (fun j => hc (eQ j).1) vQ hneQ
    rw [hQ_eq, ← hQ_reidx, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    set C_fac : ℕ := if 4 ≤ S.card then m else m + 2
    have hQ_le_C : (Q.card : ℝ) ≤ (C_fac : ℝ) := by
      exact_mod_cast (show Q.card ≤ C_fac by simp only [C_fac]; split_ifs <;> omega)
    have hexp_le : (((2 : ℕ)^(Q.card - 1) - 1 : ℕ) / 2 : ℝ) ≤ (((2 : ℕ)^(m - 2) - 1 : ℕ) / 2 : ℝ) := by
      have hpow : 2^(Q.card - 1) ≤ 2^(m - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hsub : 2^(Q.card - 1) - 1 ≤ 2^(m - 2) - 1 := Nat.sub_le_sub_right hpow 1
      have hr : ((2^(Q.card - 1) - 1 : ℕ) : ℝ) ≤ ((2^(m - 2) - 1 : ℕ) : ℝ) := by exact_mod_cast hsub
      linarith
    have h1le : (1 : ℝ) ≤ (Q.card : ℝ) * (n : ℝ) := by
      have h1q : (1 : ℝ) ≤ Q.card := by exact_mod_cast hQ_pos
      have h1n : (1 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    have hbase_le : (Q.card : ℝ) * (n : ℝ) ≤ (C_fac : ℝ) * (n : ℝ) := by gcongr
    have hQn_pos : (0 : ℝ) < (Q.card : ℝ) * (n : ℝ) := by linarith
    have hden_pos : (0 : ℝ) < Real.sqrt (Real.exp 1) * ((Q.card : ℝ) * (n : ℝ)) ^ (((2 : ℕ)^(Q.card - 1) - 1 : ℕ) / 2 : ℝ) :=
      mul_pos (Real.sqrt_pos.mpr (Real.exp_pos 1)) (Real.rpow_pos_of_pos hQn_pos _)
    have hden : Real.sqrt (Real.exp 1) * ((Q.card : ℝ) * (n : ℝ)) ^ (((2 : ℕ)^(Q.card - 1) - 1 : ℕ) / 2 : ℝ) ≤
        Real.sqrt (Real.exp 1) * ((C_fac : ℝ) * (n : ℝ)) ^ (((2 : ℕ)^(m - 2) - 1 : ℕ) / 2 : ℝ) := by
      have hexp_nn : (0 : ℝ) ≤ (((2 : ℕ)^(Q.card - 1) - 1 : ℕ) / 2 : ℝ) :=
        div_nonneg (Nat.cast_nonneg _) (by norm_num)
      have h1 := Real.rpow_le_rpow (le_of_lt hQn_pos) hbase_le hexp_nn
      have h2 := Real.rpow_le_rpow_of_exponent_le (le_trans h1le hbase_le) hexp_le
      exact mul_le_mul_of_nonneg_left (le_trans h1 h2) (Real.sqrt_nonneg _)
    have hinv : 1 / (Real.sqrt (Real.exp 1) * ((C_fac : ℝ) * (n : ℝ)) ^ (((2 : ℕ)^(m - 2) - 1 : ℕ) / 2 : ℝ)) ≤
        1 / (Real.sqrt (Real.exp 1) * ((Q.card : ℝ) * (n : ℝ)) ^ (((2 : ℕ)^(Q.card - 1) - 1 : ℕ) / 2 : ℝ)) :=
      one_div_le_one_div_of_le hden_pos hden
    have hpos_par : 0 ≤ 1 / (Real.sqrt (Real.exp 1) * ((Q.card : ℝ) * (n : ℝ)) ^ (((2 : ℕ)^(Q.card - 1) - 1 : ℕ) / 2 : ℝ)) :=
      div_nonneg (by norm_num) (le_of_lt hden_pos)
    have hC_cast : ((if 4 ≤ S.card then (m : ℝ) else (m : ℝ) + 2)) = (C_fac : ℝ) := by
      simp only [C_fac]; split_ifs <;> push_cast <;> rfl
    rw [hC_cast]; linarith
  · -- Non-degenerate: apply quarter_norm_nondeg_bound directly!
    have hq := quarter_norm_nondeg_bound r t n c0 d hr1 hrodd hrt2 hn s y
      (hc i0) (fun j => hc (eS' j).1) (fun j => hc (eT j).1) hsq' τ0 ρ0 hN0
    rw [hsum_eq] at hq
    have hpow_eq : r - 1 + t = m - 2 := by omega
    have hC_eq : (if 3 ≤ r then ((r + t + 1 : ℕ) : ℝ) else ((r + t + 3 : ℕ) : ℝ)) =
        if 4 ≤ S.card then (m : ℝ) else (m : ℝ) + 2 := by
      by_cases h4 : 4 ≤ S.card
      · have h3 : 3 ≤ r := by omega
        simp only [h4, h3, ↓reduceIte]; exact_mod_cast (show r + t + 1 = m by omega)
      · have hnot3 : ¬(3 ≤ r) := by omega
        simp only [h4, hnot3, ↓reduceIte]
        have : r + t + 3 = m + 2 := by omega
        rw [this]; push_cast; ring
    rw [hpow_eq, hC_eq] at hq
    exact hq

/-- GRAND THEOREM 4B (Universal All-k Subfield-Collapse Exponent-Halving Theorem):
    For EVERY `k ≥ 2`, EVERY `n ≥ 1`, and `a, b : Fin k → ℕ` (`1 ≤ a_i, b_j ≤ n`) with
    `∑ √a_i ≠ ∑ √b_j`: whenever ANY non-empty even-cardinality subset `S ⊆ Fin k ⊕ Fin k`
    has square product `∏_{x ∈ S} (Sum.elim a b x) = d^2`, the algebraic degree halves from
    `2^(2k-1)` to `2^(2k-2)`, reducing the separation exponent of `n` from `-(2^(2k-2) - 1/2)`
    to `-(2^(2k-3) - 1/2)`:
      `|∑ √a_i - ∑ √b_j| ≥ 1 / (√e · ((if 4 ≤ S.card then 2k else 2k + 2) · n)^((2^(2k-2) - 1)/2))`! -/
theorem all_k_subfield_collapse_lower_bound (k n d : ℕ) (hk : 2 ≤ k) (hn : 1 ≤ n)
    (a b : Fin k → ℕ)
    (ha : ∀ i, 1 ≤ a i ∧ a i ≤ n) (hb : ∀ j, 1 ≤ b j ∧ b j ≤ n)
    (S : Finset (Fin k ⊕ Fin k)) (hS_ne : S.Nonempty) (hS_even : Even S.card)
    (hsq : ∏ x ∈ S, Sum.elim a b x = d^2)
    (hne : (∑ i : Fin k, Real.sqrt (a i)) - (∑ j : Fin k, Real.sqrt (b j)) ≠ 0) :
    1 / (Real.sqrt (Real.exp 1) *
      (((if 4 ≤ S.card then (2 * k : ℕ) else (2 * k + 2 : ℕ)) : ℝ) * (n : ℝ)) ^
        (((2 : ℕ)^(2 * k - 2) - 1 : ℕ) / 2 : ℝ)) ≤
    |(∑ i : Fin k, Real.sqrt (a i)) - (∑ j : Fin k, Real.sqrt (b j))| := by
  let e : Fin (2 * k) ≃ Fin k ⊕ Fin k :=
    (finCongr (by omega : 2 * k = k + k)).trans finSumFinEquiv.symm
  let c : Fin (2 * k) → ℕ := fun i => Sum.elim a b (e i)
  let v : Fin (2 * k) → Bool := fun i => Sum.elim (fun _ => true) (fun _ => false) (e i)
  let S' : Finset (Fin (2 * k)) := S.map e.symm.toEmbedding
  have hS'_card : S'.card = S.card := Finset.card_map _
  have hS'_ne : S'.Nonempty := by simpa [S'] using hS_ne
  have hS'_even : Even S'.card := by rwa [hS'_card]
  have hsq' : ∏ i ∈ S', c i = d^2 := by
    simp only [S', c, Finset.prod_map, Equiv.toEmbedding_apply, Equiv.apply_symm_apply]
    exact hsq
  have hsum : ∑ i : Fin (2 * k), bsign (v i) * Real.sqrt (c i) =
      (∑ i : Fin k, Real.sqrt (a i)) - (∑ j : Fin k, Real.sqrt (b j)) := by
    rw [Fintype.sum_equiv e _ (fun s => bsign (Sum.elim (fun _ => true) (fun _ => false) s) *
          Real.sqrt ((Sum.elim a b s : ℕ) : ℝ)) (fun _ => rfl),
        Fintype.sum_sum_type]
    simp [bsign, sub_eq_add_neg]
  have hc : ∀ i : Fin (2 * k), 1 ≤ c i ∧ c i ≤ n := by
    intro i; simp only [c]; cases h : e i with | inl j => exact ha j | inr j => exact hb j
  have hres := all_m_even_subset_square_lower_bound (2 * k) n d (by omega) hn c hc
    S' hS'_ne hS'_even hsq' v (by rw [hsum]; exact hne)
  rw [hsum, hS'_card] at hres
  convert hres using 2
  split_ifs <;> push_cast <;> rfl

/-- GRAND THEOREM 4C (`k = 3` Subfield-Collapse Exponent-Halving Corollary):
    For `k = 3`, whenever ANY non-empty even-cardinality subset of `{a1, a2, a3, b1, b2, b3}`
    (any pair `a_i a_j = □`, `b_i b_j = □`, `a_i b_j = □`; any 4-term product `a_i a_j b_p b_q = □`,
    `a_1 a_2 a_3 b_p = □`, `a_i b_1 b_2 b_3 = □`; or the 6-term product `a_1 a_2 a_3 b_1 b_2 b_3 = □`)
    is a perfect square and `Δ ≠ 0`:
      `|Δ| ≥ 1 / (√e · (8 n)^(15/2))` (and `1 / (√e · (6 n)^(15/2))` whenever `|S| ∈ {4, 6}`),
    reducing the generic separation exponent from `-31/2` to `-15/2`! -/
theorem k3_subfield_collapse_lower_bound (n d : ℕ) (hn : 1 ≤ n)
    (a b : Fin 3 → ℕ)
    (ha : ∀ i, 1 ≤ a i ∧ a i ≤ n) (hb : ∀ j, 1 ≤ b j ∧ b j ≤ n)
    (S : Finset (Fin 3 ⊕ Fin 3)) (hS_ne : S.Nonempty) (hS_even : Even S.card)
    (hsq : ∏ x ∈ S, Sum.elim a b x = d^2)
    (hne : (∑ i : Fin 3, Real.sqrt (a i)) - (∑ j : Fin 3, Real.sqrt (b j)) ≠ 0) :
    1 / (Real.sqrt (Real.exp 1) *
      (((if 4 ≤ S.card then (6 : ℕ) else (8 : ℕ)) : ℝ) * (n : ℝ)) ^ ((15 : ℝ) / 2)) ≤
    |(∑ i : Fin 3, Real.sqrt (a i)) - (∑ j : Fin 3, Real.sqrt (b j))| := by
  have h := all_k_subfield_collapse_lower_bound 3 n d (by norm_num) hn a b ha hb S hS_ne hS_even hsq hne
  simpa using h

/-- **GRAND THEOREM 4D (Universal All-k Even-Parity Subfield-Collapse `2^(2^(2k-3))`-Fold Boost)**:
    Whenever an even-cardinality subset `S ⊆ Fin k ⊕ Fin k` has square product AND
    `∑ a_i ≡ ∑ b_j (mod 2)`, the integer quarter-norm is divisible by `2^(2^(2k-3))`,
    cancelling the factor of `2` in `(2k · n)` (resp. `((2k+2) · n)`):
      `|Δ| ≥ √(2/e) · ((if 4 ≤ |S| then k else k + 1) · n)^(-(2^(2k-3) - 1/2))`! -/
theorem all_k_subfield_even_parity_lower_bound (k n d : ℕ) (hk : 2 ≤ k) (hn : 1 ≤ n)
    (a b : Fin k → ℕ)
    (ha : ∀ i, 1 ≤ a i ∧ a i ≤ n) (hb : ∀ j, 1 ≤ b j ∧ b j ≤ n)
    (S : Finset (Fin k ⊕ Fin k)) (hS_ne : S.Nonempty) (hS_even : Even S.card)
    (hsq : ∏ x ∈ S, Sum.elim a b x = d^2)
    (hpar : (∑ i : Fin k, a i) % 2 = (∑ j : Fin k, b j) % 2)
    (hne : (∑ i : Fin k, Real.sqrt (a i)) - (∑ j : Fin k, Real.sqrt (b j)) ≠ 0) :
    Real.sqrt 2 / (Real.sqrt (Real.exp 1) *
      (((if 4 ≤ S.card then (k : ℕ) else (k + 1 : ℕ)) : ℝ) * (n : ℝ)) ^
        (((2 : ℕ)^(2 * k - 2) - 1 : ℕ) / 2 : ℝ)) ≤
    |(∑ i : Fin k, Real.sqrt (a i)) - (∑ j : Fin k, Real.sqrt (b j))| := by
  let e : Fin (2 * k) ≃ Fin k ⊕ Fin k :=
    (finCongr (by omega : 2 * k = k + k)).trans finSumFinEquiv.symm
  let c : Fin (2 * k) → ℕ := fun i => Sum.elim a b (e i)
  let v : Fin (2 * k) → Bool := fun i => Sum.elim (fun _ => true) (fun _ => false) (e i)
  let S0 : Finset (Fin (2 * k)) := S.map e.symm.toEmbedding
  have hS0_card : S0.card = S.card := Finset.card_map _
  have hS0_ne : S0.Nonempty := by simpa [S0] using hS_ne
  have hS0_even : Even S0.card := by rwa [hS0_card]
  have hsq0 : ∏ i ∈ S0, c i = d^2 := by
    simp only [S0, c, Finset.prod_map, Equiv.toEmbedding_apply, Equiv.apply_symm_apply]
    exact hsq
  have hsum : ∑ i : Fin (2 * k), bsign (v i) * Real.sqrt (c i) =
      (∑ i : Fin k, Real.sqrt (a i)) - (∑ j : Fin k, Real.sqrt (b j)) := by
    rw [Fintype.sum_equiv e _ (fun s => bsign (Sum.elim (fun _ => true) (fun _ => false) s) *
          Real.sqrt ((Sum.elim a b s : ℕ) : ℝ)) (fun _ => rfl),
        Fintype.sum_sum_type]
    simp [bsign, sub_eq_add_neg]
  have hc : ∀ i : Fin (2 * k), 1 ≤ c i ∧ c i ≤ n := by
    intro i; simp only [c]; cases h : e i with | inl j => exact ha j | inr j => exact hb j
  have heven_all : Even (∑ i : Fin (2 * k), c i) := by
    have hsum_c : ∑ i : Fin (2 * k), c i = (∑ i : Fin k, a i) + (∑ j : Fin k, b j) := by
      rw [Fintype.sum_equiv e _ (fun s => Sum.elim a b s) (fun _ => rfl), Fintype.sum_sum_type]
      simp
    rw [hsum_c, Nat.even_iff]; omega
  rw [← hsum]
  rcases hS0_ne with ⟨i0, hi0⟩
  set S' := S0.erase i0
  set T := Finset.univ \ S0
  set r := S'.card
  set t := T.card
  have hS0_ge2 : 2 ≤ S0.card := by
    have hpos : 1 ≤ S0.card := Finset.card_pos.mpr ⟨i0, hi0⟩
    rcases hS0_even with ⟨k', hk'⟩; omega
  have hr_eq : r = S0.card - 1 := Finset.card_erase_of_mem hi0
  have hr1 : 1 ≤ r := by omega
  have hrodd : Odd r := by rcases hS0_even with ⟨k', hk'⟩; exact ⟨k' - 1, by omega⟩
  have ht_eq : t = 2 * k - S0.card := by
    rw [show t = (Finset.univ \ S0).card from rfl, Finset.card_sdiff, Finset.inter_univ,
        Finset.card_univ, Fintype.card_fin]
  have hrt_eq : r + t = 2 * k - 1 := by
    have hle : S0.card ≤ 2 * k := by simpa using Finset.card_le_univ S0
    omega
  have hrt2 : 2 ≤ r + t := by omega
  let eS' : Fin r ≃ {i : Fin (2 * k) // i ∈ S'} := (Fintype.equivFinOfCardEq (by simp [r])).symm
  let eT : Fin t ≃ {i : Fin (2 * k) // i ∈ T} := (Fintype.equivFinOfCardEq (by simp [t])).symm
  let c0 : ℕ := c i0
  let s : Fin r → ℕ := fun j => c (eS' j).1
  let y : Fin t → ℕ := fun j => c (eT j).1
  have hsq' : c0 * ∏ j : Fin r, s j = d^2 := by
    have hprod_S' : ∏ j : Fin r, s j = ∏ i ∈ S', c i := by
      rw [← Finset.prod_attach S']; exact Fintype.prod_equiv eS' _ _ (fun _ => rfl)
    rw [hprod_S']
    simpa [c0, S', Finset.mul_prod_erase S0 c hi0] using hsq0
  let τ0 : Fin r → Bool := fun j => if v i0 then v (eS' j).1 else !(v (eS' j).1)
  let ρ0 : Fin t → Bool := fun j => if v i0 then v (eT j).1 else !(v (eT j).1)
  have hpart : ∀ {α : Type} [AddCommMonoid α] (f : Fin (2 * k) → α),
      ∑ i : Fin (2 * k), f i = f i0 + (∑ i ∈ S', f i) + (∑ i ∈ T, f i) := by
    intro α _ f
    have hunion : S0 ∪ T = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ S0)
    have hdisj : Disjoint S0 T := Finset.disjoint_sdiff
    rw [← hunion, Finset.sum_union hdisj, ← Finset.add_sum_erase S0 f hi0]
  have heven_split : Even (c0 + (∑ j : Fin r, s j) + (∑ j : Fin t, y j)) := by
    have hs_eq : ∑ j : Fin r, s j = ∑ i ∈ S', c i := by
      rw [← Finset.sum_attach S']; exact Fintype.sum_equiv eS' _ _ (fun _ => rfl)
    have hy_eq : ∑ j : Fin t, y j = ∑ i ∈ T, c i := by
      rw [← Finset.sum_attach T]; exact Fintype.sum_equiv eT _ _ (fun _ => rfl)
    rw [hs_eq, hy_eq]; dsimp only [c0]; rw [← hpart c]; exact heven_all
  have hsum_eq : |Real.sqrt c0 + ∑ j : Fin r, bsign (τ0 j) * Real.sqrt (s j) +
      ∑ j : Fin t, bsign (ρ0 j) * Real.sqrt (y j)| =
      |∑ i : Fin (2 * k), bsign (v i) * Real.sqrt (c i)| := by
    rw [hpart (fun i => bsign (v i) * Real.sqrt (c i))]
    have hS'_sum : ∑ j : Fin r, bsign (τ0 j) * Real.sqrt (s j) =
        (if v i0 then 1 else -1) * ∑ i ∈ S', bsign (v i) * Real.sqrt (c i) := by
      rw [Finset.mul_sum, ← Finset.sum_attach S']
      refine Fintype.sum_equiv eS' _ _ (fun j => ?_)
      cases hv0 : v i0 <;> cases hvj : v (eS' j).1 <;> simp [τ0, s, bsign, hv0, hvj]
    have hT_sum : ∑ j : Fin t, bsign (ρ0 j) * Real.sqrt (y j) =
        (if v i0 then 1 else -1) * ∑ i ∈ T, bsign (v i) * Real.sqrt (c i) := by
      rw [Finset.mul_sum, ← Finset.sum_attach T]
      refine Fintype.sum_equiv eT _ _ (fun j => ?_)
      cases hv0 : v i0 <;> cases hvj : v (eT j).1 <;> simp [ρ0, y, bsign, hv0, hvj]
    rw [hS'_sum, hT_sum]
    cases hv0 : v i0
    · simp only [Bool.false_eq_true, ↓reduceIte, bsign, c0]; rw [← abs_neg]; congr 1; ring
    · simp only [↓reduceIte, bsign, c0, one_mul]
  by_cases hN0 : ∏ τ ∈ Finset.univ.filter (fun τ : Fin r → Bool => bprod τ = bprod τ0),
      ∏ ρ : Fin t → Bool, (Real.sqrt c0 + ∑ j : Fin r, bsign (τ j) * Real.sqrt (s j) +
        ∑ j : Fin t, bsign (ρ j) * Real.sqrt (y j)) = 0
  · -- Degenerate: Hamming halving reduces Δ to `2 * ∑_{i ∈ Q}` with `1 ≤ Q.card ≤ k`!
    rw [Finset.prod_eq_zero_iff] at hN0
    rcases hN0 with ⟨τ, _, hτ0⟩
    rw [Finset.prod_eq_zero_iff] at hτ0
    rcases hτ0 with ⟨ρ, _, hρ0⟩
    let σ : Fin (2 * k) → Bool := fun i =>
      if h1 : i ∈ S' then τ (eS'.symm ⟨i, h1⟩)
      else if h2 : i ∈ T then ρ (eT.symm ⟨i, h2⟩)
      else true
    have hσ0 : ∑ i : Fin (2 * k), bsign (σ i) * Real.sqrt (c i) = 0 := by
      rw [hpart (fun i => bsign (σ i) * Real.sqrt (c i))]
      have hi0_notS' : i0 ∉ S' := Finset.notMem_erase i0 S0
      have hi0_notT : i0 ∉ T := by simp [T, hi0]
      have h0 : bsign (σ i0) * Real.sqrt (c i0) = Real.sqrt c0 := by
        simp [σ, hi0_notS', hi0_notT, bsign, c0]
      have h1 : ∑ i ∈ S', bsign (σ i) * Real.sqrt (c i) = ∑ j : Fin r, bsign (τ j) * Real.sqrt (s j) := by
        rw [← Finset.sum_attach S' (fun i => bsign (σ i) * Real.sqrt (c i))]
        exact (Fintype.sum_equiv eS' (fun j => bsign (τ j) * Real.sqrt (s j))
          (fun x => bsign (σ x.1) * Real.sqrt (c x.1)) (fun j => by
            simp only [σ, s, (eS' j).2, ↓reduceDIte, Subtype.eta, Equiv.symm_apply_apply])).symm
      have h2 : ∑ i ∈ T, bsign (σ i) * Real.sqrt (c i) = ∑ j : Fin t, bsign (ρ j) * Real.sqrt (y j) := by
        rw [← Finset.sum_attach T (fun i => bsign (σ i) * Real.sqrt (c i))]
        exact (Fintype.sum_equiv eT (fun j => bsign (ρ j) * Real.sqrt (y j))
          (fun x => bsign (σ x.1) * Real.sqrt (c x.1)) (fun j => by
            have hnotS' : (eT j).1 ∉ S' := by
              intro h; exact (Finset.mem_sdiff.mp (eT j).2).2 (Finset.mem_of_mem_erase h)
            simp only [σ, y, hnotS', (eT j).2, ↓reduceDIte, Subtype.eta, Equiv.symm_apply_apply])).symm
      rw [h0, h1, h2]; exact hρ0
    set S1 := Finset.univ.filter (fun i : Fin (2 * k) => v i ≠ σ i)
    set S2 := Finset.univ.filter (fun i : Fin (2 * k) => v i = σ i)
    have hsum1 : ∑ i : Fin (2 * k), bsign (v i) * Real.sqrt (c i) = 2 * ∑ i ∈ S1, bsign (v i) * Real.sqrt (c i) := by
      have : ∑ i : Fin (2 * k), bsign (v i) * Real.sqrt (c i) - ∑ i : Fin (2 * k), bsign (σ i) * Real.sqrt (c i) =
          2 * ∑ i ∈ S1, bsign (v i) * Real.sqrt (c i) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        cases hv : v i <;> cases hσ : σ i <;> simp [bsign] <;> ring
      linarith
    have hsum2 : ∑ i : Fin (2 * k), bsign (v i) * Real.sqrt (c i) = 2 * ∑ i ∈ S2, bsign (v i) * Real.sqrt (c i) := by
      have : ∑ i : Fin (2 * k), bsign (v i) * Real.sqrt (c i) + ∑ i : Fin (2 * k), bsign (σ i) * Real.sqrt (c i) =
          2 * ∑ i ∈ S2, bsign (v i) * Real.sqrt (c i) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        cases hv : v i <;> cases hσ : σ i <;> simp [bsign] <;> ring
      linarith
    have hcard_sum : S1.card + S2.card = 2 * k := by
      have hdisj : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]; intro i h1 h2
        simp only [S1, S2, Finset.mem_filter] at h1 h2; exact h1.2 h2.2
      have hunion : S1 ∪ S2 = Finset.univ := by
        ext i; simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact iff_true_intro (ne_or_eq (v i) (σ i))
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    have hchoose : ∃ Q : Finset (Fin (2 * k)), Q.card ≤ k ∧
        ∑ i : Fin (2 * k), bsign (v i) * Real.sqrt (c i) = 2 * ∑ i ∈ Q, bsign (v i) * Real.sqrt (c i) := by
      by_cases h1 : S1.card ≤ k
      · exact ⟨S1, h1, hsum1⟩
      · exact ⟨S2, by omega, hsum2⟩
    rcases hchoose with ⟨Q, hQ_le, hQ_eq⟩
    have hQ_pos : 1 ≤ Q.card := by
      by_contra h0
      have hemp : Q = ∅ := Finset.card_eq_zero.mp (by omega)
      apply hne; rw [← hsum, hQ_eq, hemp]; simp
    let eQ : Fin Q.card ≃ {i : Fin (2 * k) // i ∈ Q} := (Fintype.equivFinOfCardEq (by simp)).symm
    let cQ : Fin Q.card → ℕ := fun j => c (eQ j).1
    let vQ : Fin Q.card → Bool := fun j => v (eQ j).1
    have hQ_reidx : ∑ j : Fin Q.card, bsign (vQ j) * Real.sqrt (cQ j) =
        ∑ i ∈ Q, bsign (v i) * Real.sqrt (c i) := by
      rw [← Finset.sum_attach Q]; exact Fintype.sum_equiv eQ _ _ (fun _ => rfl)
    have hneQ : ∑ j : Fin Q.card, bsign (vQ j) * Real.sqrt (cQ j) ≠ 0 := by
      intro h; apply hne; rw [← hsum, hQ_eq, ← hQ_reidx, h, mul_zero]
    have hparQ := all_m_parseval_lower_bound Q.card hQ_pos n hn cQ (fun j => hc (eQ j).1) vQ hneQ
    rw [hQ_eq, ← hQ_reidx, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    set C_fac : ℕ := if 4 ≤ S.card then k else k + 1
    have hQ_le_C : (Q.card : ℝ) ≤ (C_fac : ℝ) := by
      exact_mod_cast (show Q.card ≤ C_fac by simp only [C_fac]; split_ifs <;> omega)
    have hexp_le : (((2 : ℕ)^(Q.card - 1) - 1 : ℕ) / 2 : ℝ) ≤ (((2 : ℕ)^(2 * k - 2) - 1 : ℕ) / 2 : ℝ) := by
      have hpow : 2^(Q.card - 1) ≤ 2^(2 * k - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hsub : 2^(Q.card - 1) - 1 ≤ 2^(2 * k - 2) - 1 := Nat.sub_le_sub_right hpow 1
      have hr : ((2^(Q.card - 1) - 1 : ℕ) : ℝ) ≤ ((2^(2 * k - 2) - 1 : ℕ) : ℝ) := by exact_mod_cast hsub
      linarith
    have h1le : (1 : ℝ) ≤ (Q.card : ℝ) * (n : ℝ) := by
      have h1q : (1 : ℝ) ≤ Q.card := by exact_mod_cast hQ_pos
      have h1n : (1 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    have hbase_le : (Q.card : ℝ) * (n : ℝ) ≤ (C_fac : ℝ) * (n : ℝ) := by gcongr
    have hQn_pos : (0 : ℝ) < (Q.card : ℝ) * (n : ℝ) := by linarith
    have hden_pos : (0 : ℝ) < Real.sqrt (Real.exp 1) * ((Q.card : ℝ) * (n : ℝ)) ^ (((2 : ℕ)^(Q.card - 1) - 1 : ℕ) / 2 : ℝ) :=
      mul_pos (Real.sqrt_pos.mpr (Real.exp_pos 1)) (Real.rpow_pos_of_pos hQn_pos _)
    have hden : Real.sqrt (Real.exp 1) * ((Q.card : ℝ) * (n : ℝ)) ^ (((2 : ℕ)^(Q.card - 1) - 1 : ℕ) / 2 : ℝ) ≤
        Real.sqrt (Real.exp 1) * ((C_fac : ℝ) * (n : ℝ)) ^ (((2 : ℕ)^(2 * k - 2) - 1 : ℕ) / 2 : ℝ) := by
      have hexp_nn : (0 : ℝ) ≤ (((2 : ℕ)^(Q.card - 1) - 1 : ℕ) / 2 : ℝ) :=
        div_nonneg (Nat.cast_nonneg _) (by norm_num)
      have h1 := Real.rpow_le_rpow (le_of_lt hQn_pos) hbase_le hexp_nn
      have h2 := Real.rpow_le_rpow_of_exponent_le (le_trans h1le hbase_le) hexp_le
      exact mul_le_mul_of_nonneg_left (le_trans h1 h2) (Real.sqrt_nonneg _)
    have hinv : 1 / (Real.sqrt (Real.exp 1) * ((C_fac : ℝ) * (n : ℝ)) ^ (((2 : ℕ)^(2 * k - 2) - 1 : ℕ) / 2 : ℝ)) ≤
        1 / (Real.sqrt (Real.exp 1) * ((Q.card : ℝ) * (n : ℝ)) ^ (((2 : ℕ)^(Q.card - 1) - 1 : ℕ) / 2 : ℝ)) :=
      one_div_le_one_div_of_le hden_pos hden
    have hs2_le2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hdenC_pos : (0 : ℝ) < Real.sqrt (Real.exp 1) * ((C_fac : ℝ) * (n : ℝ)) ^ (((2 : ℕ)^(2 * k - 2) - 1 : ℕ) / 2 : ℝ) :=
      lt_of_lt_of_le hden_pos hden
    have hC_cast : (((if 4 ≤ S.card then (k : ℕ) else (k + 1 : ℕ)) : ℝ)) = (C_fac : ℝ) := by
      simp only [C_fac]; split_ifs <;> rfl
    rw [hC_cast]
    calc Real.sqrt 2 / (Real.sqrt (Real.exp 1) * ((C_fac : ℝ) * (n : ℝ)) ^ (((2 : ℕ)^(2 * k - 2) - 1 : ℕ) / 2 : ℝ))
        ≤ 2 / (Real.sqrt (Real.exp 1) * ((C_fac : ℝ) * (n : ℝ)) ^ (((2 : ℕ)^(2 * k - 2) - 1 : ℕ) / 2 : ℝ)) :=
          div_le_div_of_nonneg_right hs2_le2 (le_of_lt hdenC_pos)
      _ = 2 * (1 / (Real.sqrt (Real.exp 1) * ((C_fac : ℝ) * (n : ℝ)) ^ (((2 : ℕ)^(2 * k - 2) - 1 : ℕ) / 2 : ℝ))) := by ring
      _ ≤ 2 * (1 / (Real.sqrt (Real.exp 1) * ((Q.card : ℝ) * (n : ℝ)) ^ (((2 : ℕ)^(Q.card - 1) - 1 : ℕ) / 2 : ℝ))) := by linarith
      _ ≤ 2 * |∑ j : Fin Q.card, bsign (vQ j) * Real.sqrt (cQ j)| := by linarith
  · -- Non-degenerate: |Q_π| ≥ 2^(2^(2k - 3)), cancelling the 2 in (2k * n) / ((2k+2) * n)!
    rcases quarter_norm_even_parity_div r t c0 d hr1 hrodd hrt2 s y hsq' heven_split (bprod τ0) with ⟨z, hz⟩
    have hz_ne : z ≠ 0 := by intro h; apply hN0; rw [hz, h]; simp
    have hN_ge : (2 : ℝ) ^ (2 ^ (r + t - 2)) ≤
        |∏ τ ∈ Finset.univ.filter (fun τ : Fin r → Bool => bprod τ = bprod τ0),
          ∏ ρ : Fin t → Bool, (Real.sqrt c0 + ∑ j : Fin r, bsign (τ j) * Real.sqrt (s j) +
            ∑ j : Fin t, bsign (ρ j) * Real.sqrt (y j))| := by
      rw [hz, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 ^ (r + t - 2)))]
      have h1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz_ne
      nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (2 ^ (r + t - 2)) by positivity]
    have hq := quarter_norm_nondeg_bound_of_norm_ge r t n c0 hr1 hrodd hrt2 hn s y
      (hc i0) (fun j => hc (eS' j).1) (fun j => hc (eT j).1) τ0 ρ0 ((2 : ℝ) ^ (2 ^ (r + t - 2))) hN_ge
    rw [hsum_eq] at hq
    have hM_eq : r - 1 + t = 2 * k - 2 := by omega
    have hM1 : 1 ≤ 2 * k - 2 := by omega
    have hD_eq : r + t - 2 = (2 * k - 2) - 1 := by omega
    set C_half : ℕ := if 4 ≤ S.card then k else k + 1
    have hC_eq : (((if 3 ≤ r then (r + t + 1 : ℕ) else (r + t + 3 : ℕ)) : ℝ) * (n : ℝ)) =
        2 * ((C_half : ℝ) * (n : ℝ)) := by
      have hnat : (if 3 ≤ r then ((r + t + 1 : ℕ) : ℝ) else ((r + t + 3 : ℕ) : ℝ)) = 2 * (C_half : ℝ) := by
        simp only [C_half]
        by_cases h4 : 4 ≤ S.card
        · have h3 : 3 ≤ r := by omega
          simp only [h4, h3, ↓reduceIte]
          exact_mod_cast (show r + t + 1 = 2 * k by omega)
        · have hnot3 : ¬(3 ≤ r) := by omega
          simp only [h4, hnot3, ↓reduceIte]
          exact_mod_cast (show r + t + 3 = 2 * (k + 1) by omega)
      rw [hnat]; ring
    have hCn_pos : (0 : ℝ) < (C_half : ℝ) * (n : ℝ) := by
      have hC_pos : 0 < C_half := by simp only [C_half]; split_ifs <;> omega
      have hCr : (0 : ℝ) < C_half := by exact_mod_cast hC_pos
      have hnr : (0 : ℝ) < n := by exact_mod_cast hn
      positivity
    rw [hM_eq, hD_eq, hC_eq, two_pow_even_cancel (2 * k - 2) hM1 ((C_half : ℝ) * (n : ℝ)) hCn_pos] at hq
    have hC_half_cast : (((if 4 ≤ S.card then (k : ℕ) else (k + 1 : ℕ)) : ℝ)) = (C_half : ℝ) := by
      simp only [C_half]; split_ifs <;> rfl
    rw [hC_half_cast]
    exact hq

/-- **GRAND THEOREM 4E (`k = 3` Even-Parity Subfield-Collapse `256×` Boost)**:
    For `k = 3`, whenever an even-cardinality subset `S` has square product AND
    `∑ a_i ≡ ∑ b_j (mod 2)` with `Δ ≠ 0`:
      `|Δ| ≥ √(2/e) · (3 n)^(-15/2)` (if `|S| ∈ {4, 6}`) and `√(2/e) · (4 n)^(-15/2)` (if `|S| = 2`). -/
theorem k3_subfield_even_parity_lower_bound (n d : ℕ) (hn : 1 ≤ n)
    (a b : Fin 3 → ℕ)
    (ha : ∀ i, 1 ≤ a i ∧ a i ≤ n) (hb : ∀ j, 1 ≤ b j ∧ b j ≤ n)
    (S : Finset (Fin 3 ⊕ Fin 3)) (hS_ne : S.Nonempty) (hS_even : Even S.card)
    (hsq : ∏ x ∈ S, Sum.elim a b x = d^2)
    (hpar : (∑ i : Fin 3, a i) % 2 = (∑ j : Fin 3, b j) % 2)
    (hne : (∑ i : Fin 3, Real.sqrt (a i)) - (∑ j : Fin 3, Real.sqrt (b j)) ≠ 0) :
    Real.sqrt 2 / (Real.sqrt (Real.exp 1) *
      (((if 4 ≤ S.card then (3 : ℕ) else (4 : ℕ)) : ℝ) * (n : ℝ)) ^ ((15 : ℝ) / 2)) ≤
    |(∑ i : Fin 3, Real.sqrt (a i)) - (∑ j : Fin 3, Real.sqrt (b j))| := by
  have h := all_k_subfield_even_parity_lower_bound 3 n d (by norm_num) hn a b ha hb S hS_ne hS_even hsq hpar hne
  simpa using h

end SSRK3
