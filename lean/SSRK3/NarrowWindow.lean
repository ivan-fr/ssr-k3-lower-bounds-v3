import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic

/-!
# Optimal Narrow-Window Separation via Newton Identities and Alternating Taylor Bounds

This module proves **optimal linear-exponent** (`-(k - 1/2)`) lower bounds — with **zero**
dependence on the window width `L` — whenever all `2k` integers lie in a narrow window
`[m, m + L]`, together with matching sharp upper witnesses for `k = 2` and `k = 3`:

1. **Exact `k = 2` Narrow-Window Theorem (`k2_narrow_window_exact_quarter`,
   `k2_narrow_window_upper_sharp`)**:
   For ALL `m ≥ 1`, `L ≥ 1` with `L² ≤ m` (up to `L = ⌊√m⌋`!), and all `a₁, a₂, b₁, b₂ ∈ [m, m + L]`
   with `Δ = √a₁ + √a₂ - √b₁ - √b₂ ≠ 0`:
     `1 / (4 · (m + L)^(3/2)) ≤ |Δ|`,
   with **no `L⁻²` loss**, matching the exact asymptotic constant `1/4` attained by
     `1 / (4 · (m + 2)^(3/2)) ≤ 2√(m + 1) - √m - √(m + 2) ≤ 1 / (4 · m^(3/2))` (`∀ m ≥ 1`).

2. **Universal All-`k` Newton–Taylor Narrow-Window Theorem (`all_k_narrow_window_newton_taylor`)**:
   For EVERY `k ≥ 1`, `m ≥ 1`, `L ≥ 1` with `2k · L^(k + 1) ≤ m`, and all `a_i, b_j ∈ [m, m + L]`
   with `Δ ≠ 0`:
     `(k / 2) · |binom(1/2, k)| · m^(-(k - 1/2)) ≤ |Δ|`.
   This breaks the generic exponential norm exponent `-(2^(2k - 2) - 1/2)` all the way down to
   the **optimal linear exponent** `-(k - 1/2)` with **zero dependence on `L`**, proving an
   unconditional window-width threshold `L = Ω_k(n^(1/(k+1)))` required for any construction
   seeking separation smaller than `n^(-(k - 1/2))`.

3. **Two-Sided `k = 3` Sharpness (`k3_narrow_window_two_sided_sharp`)**:
   For `k = 3` and `4 ≤ L` with `6 · L⁴ ≤ m`:
     - Lower bound for every nonzero `Δ` in `[m, m + L]`: `(3/32) · m^(-5/2) ≤ |Δ|`.
     - Upper witness in `[m, m + 4] ⊆ [m, m + L]`:
       `(3/4) · (m + 4)^(-5/2) < 2√(m + 1) + √(m + 4) - √m - 2√(m + 3) < (3/4) · m^(-5/2)`.
   Hence `r_{[m, m+L]}(3) = Θ(n^(-5/2))` is proved from **both sides** in Lean 4.
-/

namespace SSRK3

open Polynomial

/-! ### Part 1: Pure `ℤ[X]` Newton Identities and Divisibility `r ∣ (p_r(u) - p_r(v))` -/

/-- Power sum `p_r(u) = ∑_{i : Fin k} (u i)^r` in `ℤ`. -/
def powerSum {k : ℕ} (u : Fin k → ℤ) (r : ℕ) : ℤ :=
  ∑ i : Fin k, (u i) ^ r

/-- Monic root polynomial `∏_{i : Fin k} (X - C (u i))` in `ℤ[X]`. -/
noncomputable def rootPoly {k : ℕ} (u : Fin k → ℤ) : ℤ[X] :=
  ∏ i : Fin k, (X - C (u i))

private lemma rootPoly_monic {k : ℕ} (u : Fin k → ℤ) : (rootPoly u).Monic :=
  Polynomial.monic_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C (u i))

private lemma prod_X_sub_C_natDegree {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℤ) :
    (∏ i ∈ s, (X - C (f i) : ℤ[X])).natDegree = s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have hm1 : (X - C (f a) : ℤ[X]).Monic := Polynomial.monic_X_sub_C (f a)
    have hm2 : (∏ i ∈ s, (X - C (f i) : ℤ[X])).Monic :=
      Polynomial.monic_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C (f i))
    rw [Polynomial.natDegree_mul hm1.ne_zero hm2.ne_zero, Polynomial.natDegree_X_sub_C, ih]
    omega

private lemma rootPoly_natDegree {k : ℕ} (u : Fin k → ℤ) : (rootPoly u).natDegree = k := by
  unfold rootPoly
  rw [prod_X_sub_C_natDegree, Finset.card_univ, Fintype.card_fin]

/-- Signed elementary coefficient `s_j(u) = (rootPoly u).coeff (k - j)` (`s_0 = 1`, `s_j = (-1)^j e_j`). -/
noncomputable def signedElem {k : ℕ} (u : Fin k → ℤ) (j : ℕ) : ℤ :=
  (rootPoly u).coeff (k - j)

private lemma signedElem_zero {k : ℕ} (u : Fin k → ℤ) : signedElem u 0 = 1 := by
  unfold signedElem
  rw [Nat.sub_zero]
  calc (rootPoly u).coeff k = (rootPoly u).coeff (rootPoly u).natDegree := by
        rw [rootPoly_natDegree u]
    _ = 1 := (rootPoly_monic u).leadingCoeff

/-- Quotient polynomial `Q_i(X) = ∏_{j ≠ i} (X - C (u j))` in `ℤ[X]`. -/
private noncomputable def quotPoly {k : ℕ} (u : Fin k → ℤ) (i : Fin k) : ℤ[X] :=
  ∏ j ∈ Finset.univ.erase i, (X - C (u j))

private lemma rootPoly_eq_mul_quotPoly {k : ℕ} (u : Fin k → ℤ) (i : Fin k) :
    rootPoly u = (X - C (u i)) * quotPoly u i := by
  unfold rootPoly quotPoly
  rw [← Finset.mul_prod_erase Finset.univ (fun j => X - C (u j)) (Finset.mem_univ i)]

private lemma derivative_prod_X_sub_C {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℤ) :
    Polynomial.derivative (∏ i ∈ s, (X - C (f i) : ℤ[X])) =
    ∑ i ∈ s, ∏ j ∈ s.erase i, (X - C (f j) : ℤ[X]) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Polynomial.derivative_mul, Polynomial.derivative_X_sub_C, one_mul, ih,
        Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hne : a ≠ i := fun h => ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (mt Finset.mem_of_mem_erase ha)]

private lemma derivative_rootPoly {k : ℕ} (u : Fin k → ℤ) :
    Polynomial.derivative (rootPoly u) = ∑ i : Fin k, quotPoly u i := by
  unfold rootPoly quotPoly
  exact derivative_prod_X_sub_C Finset.univ u

private lemma quotPoly_natDegree {k : ℕ} (u : Fin k → ℤ) (i : Fin k) :
    (quotPoly u i).natDegree = k - 1 := by
  unfold quotPoly
  rw [prod_X_sub_C_natDegree, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]

private lemma quotPoly_monic {k : ℕ} (u : Fin k → ℤ) (i : Fin k) :
    (quotPoly u i).Monic :=
  Polynomial.monic_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C (u j))

/-- Exact recurrence for coefficients of `Q_i(X)`: for `m < k`,
    `(quotPoly u i).coeff (k - 1 - m) = ∑ j ∈ Finset.range (m + 1), signedElem u j * (u i)^(m - j)`. -/
private lemma quotPoly_coeff_formula {k : ℕ} (u : Fin k → ℤ) (i : Fin k) :
    ∀ m : ℕ, m < k →
      (quotPoly u i).coeff (k - 1 - m) =
      ∑ j ∈ Finset.range (m + 1), signedElem u j * (u i) ^ (m - j) := by
  intro m
  induction m with
  | zero =>
    intro _
    simp only [Nat.sub_zero, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, signedElem_zero]
    calc (quotPoly u i).coeff (k - 1) = (quotPoly u i).coeff (quotPoly u i).natDegree := by
          rw [quotPoly_natDegree u i]
      _ = 1 := (quotPoly_monic u i).leadingCoeff
  | succ m ih =>
    intro hmk
    have hm_lt : m < k := by omega
    have hprev := ih hm_lt
    have hcoeff : (rootPoly u).coeff (k - (m + 1)) =
        (quotPoly u i).coeff (k - 1 - (m + 1)) - u i * (quotPoly u i).coeff (k - 1 - m) := by
      have h1 := congrArg (fun p : ℤ[X] => p.coeff (k - (m + 1))) (rootPoly_eq_mul_quotPoly u i)
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul] at h1
      have hidx1 : k - (m + 1) = (k - 1 - (m + 1)) + 1 := by omega
      have hidx2 : k - (m + 1) = k - 1 - m := by omega
      have hxmul : (X * quotPoly u i).coeff (k - (m + 1)) = (quotPoly u i).coeff (k - 1 - (m + 1)) := by
        rw [hidx1, Polynomial.coeff_X_mul]
      rw [hxmul] at h1
      conv_rhs at h1 => rw [hidx2]
      exact h1
    have hq_eq : (quotPoly u i).coeff (k - 1 - (m + 1)) =
        signedElem u (m + 1) + u i * (quotPoly u i).coeff (k - 1 - m) := by
      unfold signedElem; linarith
    rw [hq_eq, hprev, Finset.sum_range_succ _ (m + 1), Nat.sub_self, pow_zero, mul_one, add_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hexp : m + 1 - j = (m - j) + 1 := by omega
    rw [hexp, pow_succ]
    ring

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

/-- **Newton's Identity in pure `ℤ[X]`** for all `1 ≤ m ≤ k`:
    `∑ j ∈ Finset.range m, signedElem u j * powerSum u (m - j) + (m : ℤ) * signedElem u m = 0`. -/
theorem newton_identity_int {k : ℕ} (u : Fin k → ℤ) (m : ℕ) (hm1 : 1 ≤ m) (hmk : m ≤ k) :
    (∑ j ∈ Finset.range m, signedElem u j * powerSum u (m - j)) + (m : ℤ) * signedElem u m = 0 := by
  by_cases hlt : m < k
  · have hderiv := congrArg (fun p : ℤ[X] => p.coeff (k - 1 - m)) (derivative_rootPoly u)
    rw [Polynomial.coeff_derivative, coeff_finset_sum] at hderiv
    have hidx : k - 1 - m + 1 = k - m := by omega
    rw [hidx] at hderiv
    have hsum_q : ∑ i : Fin k, (quotPoly u i).coeff (k - 1 - m) =
        ∑ j ∈ Finset.range (m + 1), signedElem u j * powerSum u (m - j) := by
      calc ∑ i : Fin k, (quotPoly u i).coeff (k - 1 - m)
          = ∑ i : Fin k, ∑ j ∈ Finset.range (m + 1), signedElem u j * (u i) ^ (m - j) :=
            Finset.sum_congr rfl (fun i _ => quotPoly_coeff_formula u i m hlt)
        _ = ∑ j ∈ Finset.range (m + 1), ∑ i : Fin k, signedElem u j * (u i) ^ (m - j) :=
            Finset.sum_comm
        _ = ∑ j ∈ Finset.range (m + 1), signedElem u j * powerSum u (m - j) := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [← Finset.mul_sum]; rfl
    rw [hsum_q, Finset.sum_range_succ] at hderiv
    have hp0 : powerSum u (m - m) = (k : ℤ) := by
      simp [powerSum, Nat.sub_self]
    rw [hp0] at hderiv
    have hcast : ((k - 1 - m : ℕ) : ℤ) + 1 = (k : ℤ) - (m : ℤ) := by omega
    have hderiv' : ((k : ℤ) - (m : ℤ)) * signedElem u m =
        (∑ j ∈ Finset.range m, signedElem u j * powerSum u (m - j)) + signedElem u m * (k : ℤ) := by
      unfold signedElem at hderiv ⊢
      rw [← hcast]
      have hmul : (rootPoly u).coeff (k - m) * (((k - 1 - m : ℕ) : ℤ) + 1) =
          (((k - 1 - m : ℕ) : ℤ) + 1) * (rootPoly u).coeff (k - m) := by ring
      rw [← hmul]
      simpa only [Nat.cast_add, Nat.cast_one] using hderiv
    linarith
  · have hmk_eq : m = k := by omega
    subst m
    have heval0 : ∀ i : Fin k, (rootPoly u).eval (u i) = 0 := by
      intro i
      rw [rootPoly_eq_mul_quotPoly u i, Polynomial.eval_mul, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul]
    have hsum_eval : ∑ i : Fin k, (rootPoly u).eval (u i) = 0 :=
      Finset.sum_eq_zero (fun i _ => heval0 i)
    have heval_exp : ∀ i : Fin k, (rootPoly u).eval (u i) =
        ∑ j ∈ Finset.range (k + 1), signedElem u j * (u i) ^ (k - j) := by
      intro i
      rw [Polynomial.eval_eq_sum_range' (n := k + 1) (by rw [rootPoly_natDegree]; omega)]
      rw [← Finset.sum_range_reflect (fun t => (rootPoly u).coeff t * (u i) ^ t) (k + 1)]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hsub : k + 1 - 1 - j = k - j := by omega
      rw [hsub]; rfl
    have hsum_re : ∑ i : Fin k, (rootPoly u).eval (u i) =
        (∑ j ∈ Finset.range k, signedElem u j * powerSum u (k - j)) + (k : ℤ) * signedElem u k := by
      calc ∑ i : Fin k, (rootPoly u).eval (u i)
          = ∑ i : Fin k, ∑ j ∈ Finset.range (k + 1), signedElem u j * (u i) ^ (k - j) :=
            Finset.sum_congr rfl (fun i _ => heval_exp i)
        _ = ∑ j ∈ Finset.range (k + 1), ∑ i : Fin k, signedElem u j * (u i) ^ (k - j) :=
            Finset.sum_comm
        _ = ∑ j ∈ Finset.range (k + 1), signedElem u j * powerSum u (k - j) := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [← Finset.mul_sum]; rfl
        _ = (∑ j ∈ Finset.range k, signedElem u j * powerSum u (k - j)) +
            signedElem u k * powerSum u (k - k) := Finset.sum_range_succ _ k
        _ = (∑ j ∈ Finset.range k, signedElem u j * powerSum u (k - j)) + (k : ℤ) * signedElem u k := by
            simp only [Nat.sub_self, powerSum, pow_zero, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, smul_eq_mul, mul_one]; ring
    linarith

/-- If `rootPoly u = rootPoly v`, then `u` and `v` induce identical multisets, hence identical sums
    under any function `f : ℤ → ℝ`. -/
lemma sum_eq_of_rootPoly_eq {k : ℕ} (u v : Fin k → ℤ) (h : rootPoly u = rootPoly v) (f : ℤ → ℝ) :
    ∑ i : Fin k, f (u i) = ∑ j : Fin k, f (v j) := by
  have hroots : (rootPoly u).roots = (rootPoly v).roots := congrArg Polynomial.roots h
  have hru : (rootPoly u).roots = Finset.univ.val.map u := by
    unfold rootPoly
    have hmap : (∏ i : Fin k, (X - C (u i)) : ℤ[X]) =
        ((Finset.univ.val.map u).map (fun a => X - C a)).prod := by
      rw [Multiset.map_map]; rfl
    rw [hmap, Polynomial.roots_multiset_prod_X_sub_C]
  have hrv : (rootPoly v).roots = Finset.univ.val.map v := by
    unfold rootPoly
    have hmap : (∏ j : Fin k, (X - C (v j)) : ℤ[X]) =
        ((Finset.univ.val.map v).map (fun a => X - C a)).prod := by
      rw [Multiset.map_map]; rfl
    rw [hmap, Polynomial.roots_multiset_prod_X_sub_C]
  rw [hru, hrv] at hroots
  have hmapf := congrArg (fun M : Multiset ℤ => (M.map f).sum) hroots
  rw [Multiset.map_map, Multiset.map_map] at hmapf
  exact hmapf

/-- **Newton First-Nonzero-Moment Theorem**:
    If `∑ i, f (u i) ≠ ∑ j, f (v j)`, then there exists a smallest `r ∈ {1, ..., k}` such that
    `powerSum u s = powerSum v s` for all `1 ≤ s < r`, `powerSum u r ≠ powerSum v r`, AND
    `(r : ℤ) ∣ (powerSum u r - powerSum v r)` (hence `|(powerSum u r - powerSum v r : ℝ)| ≥ r`). -/
theorem newton_first_nonzero_power_sum {k : ℕ} (hk : 1 ≤ k) (u v : Fin k → ℤ) (f : ℤ → ℝ)
    (hne : ∑ i : Fin k, f (u i) ≠ ∑ j : Fin k, f (v j)) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ k ∧
      (∀ s : ℕ, 1 ≤ s → s < r → powerSum u s = powerSum v s) ∧
      powerSum u r ≠ powerSum v r ∧
      (r : ℤ) ∣ (powerSum u r - powerSum v r) := by
  have hne_poly : rootPoly u ≠ rootPoly v := fun h => hne (sum_eq_of_rootPoly_eq u v h f)
  -- There exists `j ∈ {1, ..., k}` with `signedElem u j ≠ signedElem v j`
  have hex_j : ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ signedElem u j ≠ signedElem v j := by
    by_contra hall
    push_neg at hall
    apply hne_poly
    ext d
    by_cases hdk : d < k
    · have hj1 : 1 ≤ k - d := by omega
      have hjk : k - d ≤ k := by omega
      have heq := hall (k - d) hj1 hjk
      unfold signedElem at heq
      rwa [show k - (k - d) = d by omega] at heq
    · by_cases hdeq : d = k
      · subst d
        have hu : (rootPoly u).coeff k = 1 := by
          calc (rootPoly u).coeff k = (rootPoly u).coeff (rootPoly u).natDegree := by rw [rootPoly_natDegree u]
            _ = 1 := (rootPoly_monic u).leadingCoeff
        have hv : (rootPoly v).coeff k = 1 := by
          calc (rootPoly v).coeff k = (rootPoly v).coeff (rootPoly v).natDegree := by rw [rootPoly_natDegree v]
            _ = 1 := (rootPoly_monic v).leadingCoeff
        rw [hu, hv]
      · have hgt : k < d := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [rootPoly_natDegree]; exact hgt),
            Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [rootPoly_natDegree]; exact hgt)]
  classical
  let r := Nat.find hex_j
  have hr_spec := Nat.find_spec hex_j
  have hr1 : 1 ≤ r := hr_spec.1
  have hrk : r ≤ k := hr_spec.2.1
  have hr_ne : signedElem u r ≠ signedElem v r := hr_spec.2.2
  have hs_eq : ∀ j : ℕ, j < r → signedElem u j = signedElem v j := by
    intro j hj
    by_cases hj0 : j = 0
    · subst hj0; rw [signedElem_zero, signedElem_zero]
    · have hnot := Nat.find_min hex_j hj
      push_neg at hnot
      exact hnot (by omega) (by omega)
  -- Strong induction: `powerSum u s = powerSum v s` for all `1 ≤ s < r`
  have hp_lt : ∀ s : ℕ, 1 ≤ s → s < r → powerSum u s = powerSum v s := by
    intro s
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      intro hs1 hsr
      have hnu := newton_identity_int u s hs1 (by omega)
      have hnv := newton_identity_int v s hs1 (by omega)
      -- Split `range s` into `j = 0` (`signedElem 0 * powerSum s`) and `1 ≤ j < s`
      have hsplit : ∀ w : Fin k → ℤ,
          ∑ j ∈ Finset.range s, signedElem w j * powerSum w (s - j) =
          powerSum w s + ∑ j ∈ Finset.Ico 1 s, signedElem w j * powerSum w (s - j) := by
        intro w
        have h0 : (0 : ℕ) ∈ Finset.range s := Finset.mem_range.mpr (by omega)
        rw [← Finset.add_sum_erase _ _ h0, signedElem_zero, one_mul, Nat.sub_zero]
        congr 1
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext j; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]; omega
      rw [hsplit u] at hnu
      rw [hsplit v] at hnv
      have hmid : ∑ j ∈ Finset.Ico 1 s, signedElem u j * powerSum u (s - j) =
          ∑ j ∈ Finset.Ico 1 s, signedElem v j * powerSum v (s - j) := by
        refine Finset.sum_congr rfl (fun j hj => ?_)
        have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
        have hjs : j < s := (Finset.mem_Ico.mp hj).2
        rw [hs_eq j (by omega), ih (s - j) (by omega) (by omega) (by omega)]
      have hse : signedElem u s = signedElem v s := hs_eq s hsr
      rw [hmid, hse] at hnu
      linarith
  -- Now at `m = r`: `powerSum u r - powerSum v r = -(r : ℤ) * (signedElem u r - signedElem v r)`!
  have hnu := newton_identity_int u r hr1 hrk
  have hnv := newton_identity_int v r hr1 hrk
  have hsplit : ∀ w : Fin k → ℤ,
      ∑ j ∈ Finset.range r, signedElem w j * powerSum w (r - j) =
      powerSum w r + ∑ j ∈ Finset.Ico 1 r, signedElem w j * powerSum w (r - j) := by
    intro w
    have h0 : (0 : ℕ) ∈ Finset.range r := Finset.mem_range.mpr (by omega)
    rw [← Finset.add_sum_erase _ _ h0, signedElem_zero, one_mul, Nat.sub_zero]
    congr 1
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext j; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]; omega
  rw [hsplit u] at hnu
  rw [hsplit v] at hnv
  have hmid : ∑ j ∈ Finset.Ico 1 r, signedElem u j * powerSum u (r - j) =
      ∑ j ∈ Finset.Ico 1 r, signedElem v j * powerSum v (r - j) := by
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
    have hjr : j < r := (Finset.mem_Ico.mp hj).2
    rw [hs_eq j (by omega), hp_lt (r - j) (by omega) (by omega)]
  have hdiff : powerSum u r - powerSum v r = (r : ℤ) * (signedElem v r - signedElem u r) := by
    linarith
  refine ⟨r, hr1, hrk, hp_lt, ?_, ⟨signedElem v r - signedElem u r, hdiff⟩⟩
  intro heq
  have h0 : (r : ℤ) * (signedElem v r - signedElem u r) = 0 := by linarith
  rcases mul_eq_zero.mp h0 with hr0 | hse0
  · omega
  · exact hr_ne (by linarith)

/-! ### Part 2: Exact Alternating Taylor Remainder for `√(1 + t)` (All Orders `d ≥ 1`) -/

/-- Generalized binomial coefficient `binom(-α, r)`. -/
noncomputable def negBinom (α : ℝ) : ℕ → ℝ
  | 0 => 1
  | r + 1 => negBinom α r * (-α - (r : ℝ)) / ((r + 1 : ℕ) : ℝ)

/-- Generalized binomial coefficient `binom(1/2, r)`. -/
noncomputable def binomHalf : ℕ → ℝ
  | 0 => 1
  | r + 1 => binomHalf r * (1 / 2 - (r : ℝ)) / ((r + 1 : ℕ) : ℝ)

private lemma negBinom_deriv_relation (α : ℝ) (r : ℕ) :
    ((r + 1 : ℕ) : ℝ) * negBinom α (r + 1) = -α * negBinom (α + 1) r := by
  induction r with
  | zero =>
    simp [negBinom]
  | succ r ih =>
    have h1 : ((r + 2 : ℕ) : ℝ) * negBinom α (r + 2) = negBinom α (r + 1) * (-α - ((r + 1 : ℕ) : ℝ)) := by
      change ((r + 2 : ℕ) : ℝ) * (negBinom α (r + 1) * (-α - ((r + 1 : ℕ) : ℝ)) / ((r + 2 : ℕ) : ℝ)) = _
      have hne : ((r + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hne]
    have h2 : negBinom (α + 1) (r + 1) = negBinom (α + 1) r * (-(α + 1) - (r : ℝ)) / ((r + 1 : ℕ) : ℝ) := rfl
    have hne1 : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [h1, h2]
    have h3 : negBinom α (r + 1) = (-α * negBinom (α + 1) r) / ((r + 1 : ℕ) : ℝ) := by
      rw [← ih]; field_simp [hne1]
    rw [h3]
    push_cast
    ring

private lemma binomHalf_deriv_relation (r : ℕ) :
    ((r + 1 : ℕ) : ℝ) * binomHalf (r + 1) = (1 / 2 : ℝ) * negBinom (1 / 2 : ℝ) r := by
  induction r with
  | zero =>
    simp [binomHalf, negBinom]
  | succ r ih =>
    have h1 : ((r + 2 : ℕ) : ℝ) * binomHalf (r + 2) = binomHalf (r + 1) * (1 / 2 - ((r + 1 : ℕ) : ℝ)) := by
      change ((r + 2 : ℕ) : ℝ) * (binomHalf (r + 1) * (1 / 2 - ((r + 1 : ℕ) : ℝ)) / ((r + 2 : ℕ) : ℝ)) = _
      have hne : ((r + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hne]
    have h2 : negBinom (1 / 2 : ℝ) (r + 1) =
        negBinom (1 / 2 : ℝ) r * (-(1 / 2 : ℝ) - (r : ℝ)) / ((r + 1 : ℕ) : ℝ) := rfl
    have hne1 : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [h1, h2]
    have h3 : binomHalf (r + 1) = ((1 / 2 : ℝ) * negBinom (1 / 2 : ℝ) r) / ((r + 1 : ℕ) : ℝ) := by
      rw [← ih]; field_simp [hne1]
    rw [h3]
    push_cast
    ring

/-- Alternating remainder sign for `(1 + t)^(-α)`: for ALL `d : ℕ`, `α > 0`, `t ≥ 0`:
    `0 ≤ (-1)^d · ((1 + t)^(-α) - ∑_{r < d} binom(-α, r) t^r)`. -/
private lemma neg_rpow_taylor_sign : ∀ (d : ℕ) (α : ℝ), 0 < α → ∀ t : ℝ, 0 ≤ t →
    0 ≤ (-1 : ℝ) ^ d * ((1 + t) ^ (-α) - ∑ r ∈ Finset.range d, negBinom α r * t ^ r) := by
  intro d
  induction d with
  | zero =>
    intro α _ t ht
    simp only [pow_zero, one_mul, Finset.range_zero, Finset.sum_empty, sub_zero]
    exact Real.rpow_nonneg (by linarith) _
  | succ d ih =>
    intro α hα t ht
    set G : ℝ → ℝ := fun x =>
      (-1 : ℝ) ^ (d + 1) * ((1 + x) ^ (-α) - ∑ r ∈ Finset.range (d + 1), negBinom α r * x ^ r)
    have hG0 : G 0 = 0 := by
      simp only [G, add_zero, Real.one_rpow, Finset.sum_range_succ']
      simp [negBinom]
    have hderiv : ∀ x : ℝ, 0 ≤ x →
        HasDerivAt G (α * ((-1 : ℝ) ^ d *
          ((1 + x) ^ (-(α + 1)) - ∑ r ∈ Finset.range d, negBinom (α + 1) r * x ^ r))) x := by
      intro x hx
      have hx1 : 0 < 1 + x := by linarith
      have hd1 : HasDerivAt (fun y => (1 + y) ^ (-α)) ((-α) * (1 + x) ^ (-α - 1)) x := by
        have hlin : HasDerivAt (fun y => 1 + y) 1 x := by
          simpa using (hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_id' x)
        have hrp : HasDerivAt (fun z : ℝ => z ^ (-α)) ((-α) * (1 + x) ^ (-α - 1)) (1 + x) :=
          Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx1))
        simpa [Function.comp_def, mul_one] using hrp.comp x hlin
      have hd2 : HasDerivAt (fun y => ∑ r ∈ Finset.range (d + 1), negBinom α r * y ^ r)
          (∑ r ∈ Finset.range (d + 1), negBinom α r * ((r : ℝ) * x ^ (r - 1))) x := by
        refine HasDerivAt.fun_sum (fun r _ => ?_)
        exact (hasDerivAt_pow r x).const_mul (negBinom α r)
      have hcomb := (hd1.fun_sub hd2).const_mul ((-1 : ℝ) ^ (d + 1))
      refine hcomb.congr_deriv ?_
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.add_sub_cancel]
      have hsum_eq : ∑ r ∈ Finset.range d, negBinom α (r + 1) * (((r + 1 : ℕ) : ℝ) * x ^ r) =
          -α * ∑ r ∈ Finset.range d, negBinom (α + 1) r * x ^ r := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun r _ => ?_)
        have hr := negBinom_deriv_relation α r
        calc negBinom α (r + 1) * (((r + 1 : ℕ) : ℝ) * x ^ r)
            = (((r + 1 : ℕ) : ℝ) * negBinom α (r + 1)) * x ^ r := by ring
          _ = (-α * negBinom (α + 1) r) * x ^ r := by rw [hr]
          _ = -α * (negBinom (α + 1) r * x ^ r) := by ring
      rw [hsum_eq, show (-α - 1 : ℝ) = -(α + 1) by ring, pow_succ]
      ring
    have hmono : MonotoneOn G (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · intro x hx
        exact (hderiv x hx).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Ici] at hx
        exact (hderiv x (le_of_lt hx)).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Ici] at hx
        rw [(hderiv x (le_of_lt hx)).deriv]
        exact mul_nonneg (le_of_lt hα) (ih (α + 1) (by linarith) x (le_of_lt hx))
    have hle := hmono (Set.mem_Ici.mpr le_rfl) ht ht
    rwa [hG0] at hle

/-- Sign of `binomHalf (d + 1)` for `d ≥ 1`: `(-1)^d * binomHalf (d + 1) = |binomHalf (d + 1)|`. -/
lemma binomHalf_sign_pos (d : ℕ) : 0 < (-1 : ℝ) ^ d * binomHalf (d + 1) := by
  induction d with
  | zero =>
    simp [binomHalf]
  | succ d ih =>
    have hstep : (-1 : ℝ) ^ (d + 1) * binomHalf (d + 2) =
        ((-1 : ℝ) ^ d * binomHalf (d + 1)) * ((((d + 1 : ℕ) : ℝ) - 1 / 2) / ((d + 2 : ℕ) : ℝ)) := by
      change (-1 : ℝ) ^ (d + 1) * (binomHalf (d + 1) * (1 / 2 - ((d + 1 : ℕ) : ℝ)) / ((d + 2 : ℕ) : ℝ)) = _
      rw [pow_succ]; ring
    rw [hstep]
    have hf : 0 < (((d + 1 : ℕ) : ℝ) - 1 / 2) / ((d + 2 : ℕ) : ℝ) := by
      have h1 : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos d
      have h2 : (0 : ℝ) < ((d + 2 : ℕ) : ℝ) := by positivity
      exact div_pos (by linarith) h2
    exact mul_pos ih hf

lemma abs_binomHalf_eq (d : ℕ) : |binomHalf (d + 1)| = (-1 : ℝ) ^ d * binomHalf (d + 1) := by
  have hpos := binomHalf_sign_pos d
  have hsq : |(-1 : ℝ) ^ d * binomHalf (d + 1)| = |binomHalf (d + 1)| := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [← hsq, abs_of_pos hpos]

private lemma hasDerivAt_sqrt_pos (x : ℝ) (hx : 0 < x) :
    HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x := by
  have hrp : HasDerivAt (fun y : ℝ => y ^ (1 / 2 : ℝ)) ((1 / 2 : ℝ) * x ^ ((1 / 2 : ℝ) - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx))
  have hfeq : Real.sqrt =ᶠ[nhds x] (fun y : ℝ => y ^ (1 / 2 : ℝ)) :=
    Filter.Eventually.of_forall (fun y => Real.sqrt_eq_rpow y)
  refine (hrp.congr_of_eventuallyEq hfeq).congr_deriv ?_
  rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring, Real.rpow_neg (le_of_lt hx), ← Real.sqrt_eq_rpow]
  field_simp [ne_of_gt (Real.sqrt_pos.mpr hx)]

/-- Exact Taylor remainder `R_d(t) = √(1 + t) - ∑_{r=0}^d binom(1/2, r) t^r`. -/
noncomputable def sqrtTaylorRem (d : ℕ) (t : ℝ) : ℝ :=
  Real.sqrt (1 + t) - ∑ r ∈ Finset.range (d + 1), binomHalf r * t ^ r

/-- **Exact Alternating Taylor Bound for `√(1 + t)`** (for ALL `d ≥ 0` and ALL `t ≥ 0`):
    `0 ≤ (-1)^d · R_d(t) ≤ |binom(1/2, d + 1)| · t^(d + 1)`. -/
theorem sqrt_one_add_taylor_rem_bounds (d : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ (-1 : ℝ) ^ d * sqrtTaylorRem d t ∧
    (-1 : ℝ) ^ d * sqrtTaylorRem d t ≤ |binomHalf (d + 1)| * t ^ (d + 1) := by
  have hnonneg : ∀ m : ℕ, 0 ≤ (-1 : ℝ) ^ m * sqrtTaylorRem m t := by
    intro m
    set F : ℝ → ℝ := fun x => (-1 : ℝ) ^ m * sqrtTaylorRem m x
    have hF0 : F 0 = 0 := by
      simp only [F, sqrtTaylorRem, add_zero, Real.sqrt_one, Finset.sum_range_succ']
      simp [binomHalf]
    have hderiv : ∀ x : ℝ, 0 ≤ x →
        HasDerivAt F ((1 / 2 : ℝ) * ((-1 : ℝ) ^ m *
          ((1 + x) ^ (-(1 / 2 : ℝ)) - ∑ r ∈ Finset.range m, negBinom (1 / 2 : ℝ) r * x ^ r))) x := by
      intro x hx
      have hx1 : 0 < 1 + x := by linarith
      have hd1 : HasDerivAt (fun y => Real.sqrt (1 + y)) ((1 / 2 : ℝ) * (1 + x) ^ (-(1 / 2 : ℝ))) x := by
        have hlin : HasDerivAt (fun y => 1 + y) 1 x := by
          simpa using (hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_id' x)
        have hsq : HasDerivAt (fun y => Real.sqrt (1 + y)) ((1 / (2 * Real.sqrt (1 + x))) * 1) x :=
          (hasDerivAt_sqrt_pos (1 + x) hx1).comp x hlin
        refine hsq.congr_deriv ?_
        rw [Real.rpow_neg (le_of_lt hx1), ← Real.sqrt_eq_rpow]
        field_simp [ne_of_gt (Real.sqrt_pos.mpr hx1)]
      have hd2 : HasDerivAt (fun y => ∑ r ∈ Finset.range (m + 1), binomHalf r * y ^ r)
          (∑ r ∈ Finset.range (m + 1), binomHalf r * ((r : ℝ) * x ^ (r - 1))) x := by
        refine HasDerivAt.fun_sum (fun r _ => ?_)
        exact (hasDerivAt_pow r x).const_mul (binomHalf r)
      have hcomb := (hd1.fun_sub hd2).const_mul ((-1 : ℝ) ^ m)
      refine hcomb.congr_deriv ?_
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.add_sub_cancel]
      have hsum_eq : ∑ r ∈ Finset.range m, binomHalf (r + 1) * (((r + 1 : ℕ) : ℝ) * x ^ r) =
          (1 / 2 : ℝ) * ∑ r ∈ Finset.range m, negBinom (1 / 2 : ℝ) r * x ^ r := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun r _ => ?_)
        have hr := binomHalf_deriv_relation r
        calc binomHalf (r + 1) * (((r + 1 : ℕ) : ℝ) * x ^ r)
            = (((r + 1 : ℕ) : ℝ) * binomHalf (r + 1)) * x ^ r := by ring
          _ = ((1 / 2 : ℝ) * negBinom (1 / 2 : ℝ) r) * x ^ r := by rw [hr]
          _ = (1 / 2 : ℝ) * (negBinom (1 / 2 : ℝ) r * x ^ r) := by ring
      rw [hsum_eq]; ring
    have hmono : MonotoneOn F (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · intro x hx
        exact (hderiv x hx).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Ici] at hx
        exact (hderiv x (le_of_lt hx)).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Ici] at hx
        rw [(hderiv x (le_of_lt hx)).deriv]
        exact mul_nonneg (by norm_num) (neg_rpow_taylor_sign m (1 / 2) (by norm_num) x (le_of_lt hx))
    have hle := hmono (Set.mem_Ici.mpr le_rfl) ht ht
    rwa [hF0] at hle
  refine ⟨hnonneg d, ?_⟩
  have hnext := hnonneg (d + 1)
  have hrel : (-1 : ℝ) ^ d * sqrtTaylorRem d t + (-1 : ℝ) ^ (d + 1) * sqrtTaylorRem (d + 1) t =
      |binomHalf (d + 1)| * t ^ (d + 1) := by
    rw [abs_binomHalf_eq d]
    unfold sqrtTaylorRem
    rw [Finset.sum_range_succ _ (d + 1), pow_succ]
    ring
  linarith

/-- Ratio `|binomHalf (r + 1)| ≤ |binomHalf r|` for all `r ≥ 1`. -/
private lemma abs_binomHalf_succ_le (r : ℕ) (hr : 1 ≤ r) :
    |binomHalf (r + 1)| ≤ |binomHalf r| := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [abs_binomHalf_eq (d + 1), abs_binomHalf_eq d]
  have hstep : (-1 : ℝ) ^ (d + 1) * binomHalf (d + 2) =
      ((-1 : ℝ) ^ d * binomHalf (d + 1)) * ((((d + 1 : ℕ) : ℝ) - 1 / 2) / ((d + 2 : ℕ) : ℝ)) := by
    change (-1 : ℝ) ^ (d + 1) * (binomHalf (d + 1) * (1 / 2 - ((d + 1 : ℕ) : ℝ)) / ((d + 2 : ℕ) : ℝ)) = _
    rw [pow_succ]; ring
  rw [hstep]
  have hpos := binomHalf_sign_pos d
  have hle1 : (((d + 1 : ℕ) : ℝ) - 1 / 2) / ((d + 2 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    push_cast; linarith
  nlinarith

/-- Monotonicity: `(r + 1) * |binomHalf (r + 1)| ≤ r * |binomHalf r|` for all `r ≥ 1`. -/
private lemma mul_abs_binomHalf_antitone : ∀ r k : ℕ, 1 ≤ r → r ≤ k →
    (k : ℝ) * |binomHalf k| ≤ (r : ℝ) * |binomHalf r| := by
  intro r k hr hrk
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : r = k + 1
    · subst h; exact le_rfl
    · have hrk' : r ≤ k := by omega
      have hk1 : 1 ≤ k := by omega
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk1
      have hstep : ((d + 2 : ℕ) : ℝ) * |binomHalf (d + 2)| ≤
          ((d + 1 : ℕ) : ℝ) * |binomHalf (d + 1)| := by
        rw [abs_binomHalf_eq (d + 1), abs_binomHalf_eq d]
        have h1 : (-1 : ℝ) ^ (d + 1) * binomHalf (d + 2) =
            ((-1 : ℝ) ^ d * binomHalf (d + 1)) * ((((d + 1 : ℕ) : ℝ) - 1 / 2) / ((d + 2 : ℕ) : ℝ)) := by
          change (-1 : ℝ) ^ (d + 1) * (binomHalf (d + 1) * (1 / 2 - ((d + 1 : ℕ) : ℝ)) / ((d + 2 : ℕ) : ℝ)) = _
          rw [pow_succ]; ring
        rw [h1]
        have hpos := binomHalf_sign_pos d
        have hne : ((d + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        have hsimp : ((d + 2 : ℕ) : ℝ) * (((-1 : ℝ) ^ d * binomHalf (d + 1)) *
            ((((d + 1 : ℕ) : ℝ) - 1 / 2) / ((d + 2 : ℕ) : ℝ))) =
            ((-1 : ℝ) ^ d * binomHalf (d + 1)) * (((d + 1 : ℕ) : ℝ) - 1 / 2) := by
          field_simp [hne]
        rw [hsimp]
        nlinarith
      exact le_trans hstep (ih hrk')

/-! ### Part 3: Universal All-`k` Newton–Taylor Narrow-Window Theorem (Theorem 3C) -/

/-- **THEOREM 3C (Universal All-`k` Optimal Narrow-Window Lower Bound via Newton–Taylor)**:
    For EVERY `k ≥ 1`, `m ≥ 1`, `L ≥ 1` satisfying `2k · L^(k + 1) ≤ m`, and all
    `a, b : Fin k → ℕ` in `[m, m + L]` with `Δ = ∑ √a_i - ∑ √b_j ≠ 0`:
      `(k / 2) · |binom(1/2, k)| / (m^(k - 1) · √m) ≤ |Δ|`.
    This achieves the **optimal linear exponent** `-(k - 1/2)` with **zero dependence on `L`**. -/
theorem all_k_narrow_window_newton_taylor (k m L : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) (hL : 1 ≤ L)
    (hwin : 2 * k * L ^ (k + 1) ≤ m)
    (a b : Fin k → ℕ)
    (ha : ∀ i, m ≤ a i ∧ a i ≤ m + L) (hb : ∀ j, m ≤ b j ∧ b j ≤ m + L)
    (hne : (∑ i : Fin k, Real.sqrt (a i)) - (∑ j : Fin k, Real.sqrt (b j)) ≠ 0) :
    ((k : ℝ) * |binomHalf k|) / (2 * (m : ℝ) ^ (k - 1) * Real.sqrt m) ≤
    |(∑ i : Fin k, Real.sqrt (a i)) - (∑ j : Fin k, Real.sqrt (b j))| := by
  let u : Fin k → ℤ := fun i => ((a i - m : ℕ) : ℤ)
  let v : Fin k → ℤ := fun j => ((b j - m : ℕ) : ℤ)
  let f : ℤ → ℝ := fun z => Real.sqrt ((m : ℝ) + (z : ℝ))
  have hfa : ∀ i, f (u i) = Real.sqrt (a i) := by
    intro i; simp only [f, u]
    congr 1; exact_mod_cast Nat.add_sub_of_le (ha i).1
  have hfb : ∀ j, f (v j) = Real.sqrt (b j) := by
    intro j; simp only [f, v]
    congr 1; exact_mod_cast Nat.add_sub_of_le (hb j).1
  have hne_f : ∑ i : Fin k, f (u i) ≠ ∑ j : Fin k, f (v j) := by
    intro h; apply hne
    have h1 : ∑ i : Fin k, Real.sqrt (a i) = ∑ i : Fin k, f (u i) :=
      Finset.sum_congr rfl (fun i _ => (hfa i).symm)
    have h2 : ∑ j : Fin k, Real.sqrt (b j) = ∑ j : Fin k, f (v j) :=
      Finset.sum_congr rfl (fun j _ => (hfb j).symm)
    linarith
  rcases newton_first_nonzero_power_sum hk u v f hne_f with ⟨r, hr1, hrk, hp_lt, hp_ne, hr_dvd⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsm_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
  -- Express each `√a_i` and `√b_j` via `√m · (∑_{s ≤ r} binomHalf s · (u_i / m)^s + sqrtTaylorRem r (u_i / m))`
  have hexp_a : ∀ i : Fin k, Real.sqrt (a i) =
      Real.sqrt m * ((∑ s ∈ Finset.range (r + 1), binomHalf s * ((u i : ℝ) / (m : ℝ)) ^ s) +
        sqrtTaylorRem r ((u i : ℝ) / (m : ℝ))) := by
    intro i
    rw [← hfa i]; simp only [f, sqrtTaylorRem, add_sub_cancel]
    have h1 : (m : ℝ) + (u i : ℝ) = (m : ℝ) * (1 + (u i : ℝ) / (m : ℝ)) := by
      field_simp [ne_of_gt hm_pos]
    rw [h1, Real.sqrt_mul (le_of_lt hm_pos)]
  have hexp_b : ∀ j : Fin k, Real.sqrt (b j) =
      Real.sqrt m * ((∑ s ∈ Finset.range (r + 1), binomHalf s * ((v j : ℝ) / (m : ℝ)) ^ s) +
        sqrtTaylorRem r ((v j : ℝ) / (m : ℝ))) := by
    intro j
    rw [← hfb j]; simp only [f, sqrtTaylorRem, add_sub_cancel]
    have h1 : (m : ℝ) + (v j : ℝ) = (m : ℝ) * (1 + (v j : ℝ) / (m : ℝ)) := by
      field_simp [ne_of_gt hm_pos]
    rw [h1, Real.sqrt_mul (le_of_lt hm_pos)]
  -- Polynomial parts cancel for `s = 0, 1, ..., r - 1`, leaving only `s = r`!
  have hpoly_diff :
      (∑ i : Fin k, ∑ s ∈ Finset.range (r + 1), binomHalf s * ((u i : ℝ) / (m : ℝ)) ^ s) -
      (∑ j : Fin k, ∑ s ∈ Finset.range (r + 1), binomHalf s * ((v j : ℝ) / (m : ℝ)) ^ s) =
      binomHalf r * (((powerSum u r - powerSum v r : ℤ) : ℝ) / (m : ℝ) ^ r) := by
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ), ← Finset.sum_sub_distrib,
        Finset.sum_range_succ]
    have hzero : ∑ s ∈ Finset.range r,
        ((∑ i : Fin k, binomHalf s * ((u i : ℝ) / (m : ℝ)) ^ s) -
         (∑ j : Fin k, binomHalf s * ((v j : ℝ) / (m : ℝ)) ^ s)) = 0 := by
      refine Finset.sum_eq_zero (fun s hs => ?_)
      have hsr : s < r := Finset.mem_range.mp hs
      have hps : powerSum u s = powerSum v s := by
        by_cases hs0 : s = 0
        · subst hs0; simp [powerSum]
        · exact hp_lt s (by omega) hsr
      have hcast : (∑ i : Fin k, (u i : ℝ) ^ s) = ∑ j : Fin k, (v j : ℝ) ^ s := by
        have := congrArg (Int.cast : ℤ → ℝ) hps
        simpa [powerSum] using this
      simp_rw [div_pow, ← Finset.mul_sum, ← Finset.sum_div]
      rw [hcast, sub_self]
    rw [hzero, zero_add]
    simp_rw [div_pow, ← Finset.mul_sum, ← Finset.sum_div]
    push_cast [powerSum]
    ring
  set R_diff : ℝ := (∑ i : Fin k, sqrtTaylorRem r ((u i : ℝ) / (m : ℝ))) -
      (∑ j : Fin k, sqrtTaylorRem r ((v j : ℝ) / (m : ℝ)))
  have hDelta_eq : (∑ i : Fin k, Real.sqrt (a i)) - (∑ j : Fin k, Real.sqrt (b j)) =
      Real.sqrt m * (binomHalf r * (((powerSum u r - powerSum v r : ℤ) : ℝ) / (m : ℝ) ^ r) + R_diff) := by
    calc (∑ i : Fin k, Real.sqrt (a i)) - (∑ j : Fin k, Real.sqrt (b j))
        = (∑ i : Fin k, Real.sqrt m *
            ((∑ s ∈ Finset.range (r + 1), binomHalf s * ((u i : ℝ) / (m : ℝ)) ^ s) +
              sqrtTaylorRem r ((u i : ℝ) / (m : ℝ)))) -
          (∑ j : Fin k, Real.sqrt m *
            ((∑ s ∈ Finset.range (r + 1), binomHalf s * ((v j : ℝ) / (m : ℝ)) ^ s) +
              sqrtTaylorRem r ((v j : ℝ) / (m : ℝ)))) := by
          rw [Finset.sum_congr rfl (fun i _ => hexp_a i), Finset.sum_congr rfl (fun j _ => hexp_b j)]
      _ = Real.sqrt m * (
            ((∑ i : Fin k, ∑ s ∈ Finset.range (r + 1), binomHalf s * ((u i : ℝ) / (m : ℝ)) ^ s) -
             (∑ j : Fin k, ∑ s ∈ Finset.range (r + 1), binomHalf s * ((v j : ℝ) / (m : ℝ)) ^ s)) + R_diff) := by
          simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
          simp only [R_diff]; ring
      _ = Real.sqrt m * (binomHalf r * (((powerSum u r - powerSum v r : ℤ) : ℝ) / (m : ℝ) ^ r) + R_diff) := by
          rw [hpoly_diff]
  -- Bound `|R_diff| ≤ k · |binomHalf (r + 1)| · (L / m)^(r + 1)` using same-sign remainders!
  have hB_bound : |R_diff| ≤ (k : ℝ) * |binomHalf (r + 1)| * ((L : ℝ) / (m : ℝ)) ^ (r + 1) := by
    set B : ℝ := |binomHalf (r + 1)| * ((L : ℝ) / (m : ℝ)) ^ (r + 1)
    have hrem_u : ∀ i : Fin k,
        0 ≤ (-1 : ℝ) ^ r * sqrtTaylorRem r ((u i : ℝ) / (m : ℝ)) ∧
        (-1 : ℝ) ^ r * sqrtTaylorRem r ((u i : ℝ) / (m : ℝ)) ≤ B := by
      intro i
      have hui0 : 0 ≤ (u i : ℝ) / (m : ℝ) := by
        apply div_nonneg _ (le_of_lt hm_pos); simp only [u]; positivity
      have huiL : (u i : ℝ) / (m : ℝ) ≤ (L : ℝ) / (m : ℝ) := by
        apply div_le_div_of_nonneg_right _ (le_of_lt hm_pos)
        simp only [u]; norm_cast; have := ha i; omega
      have hbnd := sqrt_one_add_taylor_rem_bounds r ((u i : ℝ) / (m : ℝ)) hui0
      refine ⟨hbnd.1, le_trans hbnd.2 ?_⟩
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hui0 huiL (r + 1)) (abs_nonneg _)
    have hrem_v : ∀ j : Fin k,
        0 ≤ (-1 : ℝ) ^ r * sqrtTaylorRem r ((v j : ℝ) / (m : ℝ)) ∧
        (-1 : ℝ) ^ r * sqrtTaylorRem r ((v j : ℝ) / (m : ℝ)) ≤ B := by
      intro j
      have hvj0 : 0 ≤ (v j : ℝ) / (m : ℝ) := by
        apply div_nonneg _ (le_of_lt hm_pos); simp only [v]; positivity
      have hvjL : (v j : ℝ) / (m : ℝ) ≤ (L : ℝ) / (m : ℝ) := by
        apply div_le_div_of_nonneg_right _ (le_of_lt hm_pos)
        simp only [v]; norm_cast; have := hb j; omega
      have hbnd := sqrt_one_add_taylor_rem_bounds r ((v j : ℝ) / (m : ℝ)) hvj0
      refine ⟨hbnd.1, le_trans hbnd.2 ?_⟩
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hvj0 hvjL (r + 1)) (abs_nonneg _)
    set Su : ℝ := ∑ i : Fin k, (-1 : ℝ) ^ r * sqrtTaylorRem r ((u i : ℝ) / (m : ℝ))
    set Sv : ℝ := ∑ j : Fin k, (-1 : ℝ) ^ r * sqrtTaylorRem r ((v j : ℝ) / (m : ℝ))
    have hSu0 : 0 ≤ Su := Finset.sum_nonneg (fun i _ => (hrem_u i).1)
    have hSv0 : 0 ≤ Sv := Finset.sum_nonneg (fun j _ => (hrem_v j).1)
    have hSuB : Su ≤ (k : ℝ) * B := by
      calc Su ≤ ∑ _i : Fin k, B := Finset.sum_le_sum (fun i _ => (hrem_u i).2)
        _ = (k : ℝ) * B := by simp
    have hSvB : Sv ≤ (k : ℝ) * B := by
      calc Sv ≤ ∑ _j : Fin k, B := Finset.sum_le_sum (fun j _ => (hrem_v j).2)
        _ = (k : ℝ) * B := by simp
    have hR_abs : |R_diff| = |Su - Sv| := by
      have h1 : Su - Sv = (-1 : ℝ) ^ r * R_diff := by
        simp only [Su, Sv, R_diff, ← Finset.mul_sum]; ring
      rw [h1, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [hR_abs, abs_le]
    have : (k : ℝ) * B = (k : ℝ) * |binomHalf (r + 1)| * ((L : ℝ) / (m : ℝ)) ^ (r + 1) := by
      simp only [B]; ring
    rw [← this]
    constructor <;> linarith
  -- Main term lower bound: `|powerSum u r - powerSum v r| ≥ r`
  have hM_ge_r : (r : ℝ) ≤ |((powerSum u r - powerSum v r : ℤ) : ℝ)| := by
    rcases hr_dvd with ⟨q, hq⟩
    have hq_ne : q ≠ 0 := by intro h0; apply hp_ne; rw [h0, mul_zero] at hq; linarith
    have hq_ge1 : (1 : ℤ) ≤ |q| := Int.one_le_abs hq_ne
    have h1 : (r : ℤ) ≤ |powerSum u r - powerSum v r| := by
      rw [hq, abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ (r : ℤ))]
      nlinarith
    exact_mod_cast h1
  -- Show `|R_diff| ≤ (1/2) · |main term|` from `2 * k * L^(k+1) ≤ m`!
  have hL_pow_le : (L : ℝ) ^ (r + 1) ≤ (L : ℝ) ^ (k + 1) := by
    have h1L : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    exact pow_le_pow_right₀ h1L (by omega)
  have hwin_r : (k : ℝ) * (L : ℝ) ^ (r + 1) / (m : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ hm_pos]
    have hwin_real : (2 : ℝ) * (k : ℝ) * (L : ℝ) ^ (k + 1) ≤ (m : ℝ) := by exact_mod_cast hwin
    have hstep : (k : ℝ) * (L : ℝ) ^ (r + 1) ≤ (k : ℝ) * (L : ℝ) ^ (k + 1) :=
      mul_le_mul_of_nonneg_left hL_pow_le (by positivity)
    linarith
  have hR_le_half : |R_diff| ≤ ((r : ℝ) * |binomHalf r|) / (2 * (m : ℝ) ^ r) := by
    have h1 : |binomHalf (r + 1)| ≤ |binomHalf r| := abs_binomHalf_succ_le r hr1
    have h2 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
    calc |R_diff|
        ≤ (k : ℝ) * |binomHalf (r + 1)| * ((L : ℝ) / (m : ℝ)) ^ (r + 1) := hB_bound
      _ = (|binomHalf (r + 1)| / (m : ℝ) ^ r) * ((k : ℝ) * (L : ℝ) ^ (r + 1) / (m : ℝ)) := by
          rw [div_pow, pow_succ (m : ℝ) r]; field_simp [ne_of_gt hm_pos]
      _ ≤ (|binomHalf r| / (m : ℝ) ^ r) * (1 / 2) := by
          refine mul_le_mul ?_ hwin_r (by positivity) (by positivity)
          exact div_le_div_of_nonneg_right h1 (by positivity)
      _ ≤ ((r : ℝ) * |binomHalf r|) / (2 * (m : ℝ) ^ r) := by
          rw [show (|binomHalf r| / (m : ℝ) ^ r) * (1 / 2) = |binomHalf r| / (2 * (m : ℝ) ^ r) by ring]
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact le_mul_of_one_le_left (abs_nonneg _) h2
  -- Reverse triangle inequality: `|main + R_diff| ≥ |main| - |R_diff| ≥ (r * |binomHalf r|) / (2 * m^r)`
  have hmain_ge : ((r : ℝ) * |binomHalf r|) / (m : ℝ) ^ r ≤
      |binomHalf r * (((powerSum u r - powerSum v r : ℤ) : ℝ) / (m : ℝ) ^ r)| := by
    rw [abs_mul, abs_div, abs_of_pos (pow_pos hm_pos r)]
    rw [show |binomHalf r| * (|((powerSum u r - powerSum v r : ℤ) : ℝ)| / (m : ℝ) ^ r) =
        (|((powerSum u r - powerSum v r : ℤ) : ℝ)| * |binomHalf r|) / (m : ℝ) ^ r by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hM_ge_r (abs_nonneg _)) (by positivity)
  have htri : |binomHalf r * (((powerSum u r - powerSum v r : ℤ) : ℝ) / (m : ℝ) ^ r)| - |R_diff| ≤
      |binomHalf r * (((powerSum u r - powerSum v r : ℤ) : ℝ) / (m : ℝ) ^ r) + R_diff| := by
    have := abs_sub_abs_le_abs_sub
      (binomHalf r * (((powerSum u r - powerSum v r : ℤ) : ℝ) / (m : ℝ) ^ r)) (-R_diff)
    simpa [sub_neg_eq_add, abs_neg] using this
  have hinner : ((r : ℝ) * |binomHalf r|) / (2 * (m : ℝ) ^ r) ≤
      |binomHalf r * (((powerSum u r - powerSum v r : ℤ) : ℝ) / (m : ℝ) ^ r) + R_diff| := by
    have : ((r : ℝ) * |binomHalf r|) / (m : ℝ) ^ r - ((r : ℝ) * |binomHalf r|) / (2 * (m : ℝ) ^ r) =
        ((r : ℝ) * |binomHalf r|) / (2 * (m : ℝ) ^ r) := by ring
    linarith
  -- Multiply by `√m` and compare `r * |binomHalf r| / m^r ≥ k * |binomHalf k| / m^k`!
  rw [hDelta_eq, abs_mul, abs_of_pos hsm_pos]
  have hmono_k : (k : ℝ) * |binomHalf k| ≤ (r : ℝ) * |binomHalf r| :=
    mul_abs_binomHalf_antitone r k hr1 hrk
  have hm_pow : (m : ℝ) ^ r ≤ (m : ℝ) ^ k :=
    pow_le_pow_right₀ (by exact_mod_cast hm) hrk
  have hmk_split : (m : ℝ) ^ k = (m : ℝ) ^ (k - 1) * (m : ℝ) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
  have hsq_m : Real.sqrt m * Real.sqrt m = (m : ℝ) := Real.mul_self_sqrt (le_of_lt hm_pos)
  calc ((k : ℝ) * |binomHalf k|) / (2 * (m : ℝ) ^ (k - 1) * Real.sqrt m)
      = Real.sqrt m * (((k : ℝ) * |binomHalf k|) / (2 * (m : ℝ) ^ k)) := by
        rw [hmk_split]
        have hne1 : 2 * (m : ℝ) ^ (k - 1) * Real.sqrt m ≠ 0 := by positivity
        have hne2 : 2 * ((m : ℝ) ^ (k - 1) * (m : ℝ)) ≠ 0 := by positivity
        rw [mul_div_assoc', div_eq_div_iff hne1 hne2]
        linear_combination (2 * (k : ℝ) * |binomHalf k| * (m : ℝ) ^ (k - 1)) * hsq_m.symm
    _ ≤ Real.sqrt m * (((r : ℝ) * |binomHalf r|) / (2 * (m : ℝ) ^ r)) := by
        apply mul_le_mul_of_nonneg_left _ (le_of_lt hsm_pos)
        exact div_le_div₀ (by positivity) hmono_k (by positivity) (by nlinarith)
    _ ≤ Real.sqrt m * |binomHalf r * (((powerSum u r - powerSum v r : ℤ) : ℝ) / (m : ℝ) ^ r) + R_diff| :=
        mul_le_mul_of_nonneg_left hinner (le_of_lt hsm_pos)

/-! ### Part 4: Exact Optimal `k = 2` Narrow-Window Bound (Valid up to `L ≤ √m`, Exact Constant `1/4`) -/

/-- Exact rationalized remainder identity:
    `√(m + t) - √m - t / (2√m) = -t² / (2√m · (√(m + t) + √m)²)`. -/
private lemma sqrt_linear_rem_exact (m t : ℝ) (hm : 0 < m) (ht : 0 ≤ t) :
    Real.sqrt (m + t) - Real.sqrt m - t / (2 * Real.sqrt m) =
    -(t ^ 2) / (2 * Real.sqrt m * (Real.sqrt (m + t) + Real.sqrt m) ^ 2) := by
  have hsm : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
  have hsmt : 0 < Real.sqrt (m + t) := Real.sqrt_pos.mpr (by linarith)
  have hsum : 0 < Real.sqrt (m + t) + Real.sqrt m := by linarith
  have hsq1 : Real.sqrt (m + t) ^ 2 = m + t := Real.sq_sqrt (by linarith)
  have hsq2 : Real.sqrt m ^ 2 = m := Real.sq_sqrt (le_of_lt hm)
  have hrat : Real.sqrt (m + t) - Real.sqrt m = t / (Real.sqrt (m + t) + Real.sqrt m) := by
    rw [eq_div_iff (ne_of_gt hsum)]
    nlinarith [hsq1, hsq2]
  rw [hrat]
  field_simp [ne_of_gt hsm, ne_of_gt hsum]
  nlinarith [hsq1, hsq2]

/-- **THEOREM 3D (Exact Optimal `k = 2` Narrow-Window Lower Bound up to `L ≤ √m`)**:
    For ALL `m ≥ 1`, `L ≥ 1` with `L² ≤ m`, and all `a₁, a₂, b₁, b₂ ∈ [m, m + L]` with `Δ ≠ 0`:
      `1 / (4 · (m + L) · √(m + L)) ≤ |√a₁ + √a₂ - √b₁ - √b₂|`.
    This eliminates the `L⁻²` loss completely and matches the exact asymptotic constant `1/4`
    of `k2_narrow_window_upper_sharp`. -/
theorem k2_narrow_window_exact_quarter (m L a1 a2 b1 b2 : ℕ) (hm : 1 ≤ m) (hL : 1 ≤ L)
    (hL2 : L ^ 2 ≤ m)
    (ha1 : m ≤ a1 ∧ a1 ≤ m + L) (ha2 : m ≤ a2 ∧ a2 ≤ m + L)
    (hb1 : m ≤ b1 ∧ b1 ≤ m + L) (hb2 : m ≤ b2 ∧ b2 ≤ m + L)
    (hne : Real.sqrt a1 + Real.sqrt a2 - Real.sqrt b1 - Real.sqrt b2 ≠ 0) :
    1 / (4 * ((m + L : ℕ) : ℝ) * Real.sqrt (m + L)) ≤
    |Real.sqrt a1 + Real.sqrt a2 - Real.sqrt b1 - Real.sqrt b2| := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsm_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
  have hn_pos : (0 : ℝ) < ((m + L : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsn_pos : 0 < Real.sqrt ((m + L : ℕ) : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsn_cast : Real.sqrt (m + L) = Real.sqrt ((m + L : ℕ) : ℝ) := by norm_cast
  by_cases hsum_eq : a1 + a2 = b1 + b2
  · -- Case 1: `a1 + a2 = b1 + b2` — pure exact algebraic identity (ZERO condition on `L`!)
    have hprod_ne : (a1 * a2 : ℤ) ≠ (b1 * b2 : ℤ) := by
      intro hpeq
      have hpeq_nat : a1 * a2 = b1 * b2 := by exact_mod_cast hpeq
      have hsq_eq : (Real.sqrt a1 + Real.sqrt a2) ^ 2 = (Real.sqrt b1 + Real.sqrt b2) ^ 2 := by
        have h1 : Real.sqrt a1 ^ 2 = (a1 : ℝ) := Real.sq_sqrt (Nat.cast_nonneg a1)
        have h2 : Real.sqrt a2 ^ 2 = (a2 : ℝ) := Real.sq_sqrt (Nat.cast_nonneg a2)
        have h3 : Real.sqrt b1 ^ 2 = (b1 : ℝ) := Real.sq_sqrt (Nat.cast_nonneg b1)
        have h4 : Real.sqrt b2 ^ 2 = (b2 : ℝ) := Real.sq_sqrt (Nat.cast_nonneg b2)
        have ha12 : Real.sqrt a1 * Real.sqrt a2 = Real.sqrt ((a1 * a2 : ℕ) : ℝ) := by
          rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg a1)]
        have hb12 : Real.sqrt b1 * Real.sqrt b2 = Real.sqrt ((b1 * b2 : ℕ) : ℝ) := by
          rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg b1)]
        have hs : (a1 : ℝ) + (a2 : ℝ) = (b1 : ℝ) + (b2 : ℝ) := by exact_mod_cast hsum_eq
        nlinarith [h1, h2, h3, h4, ha12, hb12, hs, congrArg (fun x : ℕ => Real.sqrt (x : ℝ)) hpeq_nat]
      have hposA : 0 ≤ Real.sqrt a1 + Real.sqrt a2 := by positivity
      have hposB : 0 ≤ Real.sqrt b1 + Real.sqrt b2 := by positivity
      have heq_ab : Real.sqrt a1 + Real.sqrt a2 = Real.sqrt b1 + Real.sqrt b2 := by nlinarith
      exact hne (by linarith)
    have hprod_abs : (1 : ℝ) ≤ |((a1 * a2 : ℤ) - (b1 * b2 : ℤ) : ℝ)| := by
      have h1 : (1 : ℤ) ≤ |(a1 * a2 : ℤ) - (b1 * b2 : ℤ)| :=
        Int.one_le_abs (sub_ne_zero.mpr hprod_ne)
      exact_mod_cast h1
    set A : ℝ := Real.sqrt a1 + Real.sqrt a2
    set B : ℝ := Real.sqrt b1 + Real.sqrt b2
    have hA_pos : 0 < A := by
      have : 0 < Real.sqrt a1 := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < a1))
      linarith [Real.sqrt_nonneg (a2 : ℝ)]
    have hB_pos : 0 < B := by
      have : 0 < Real.sqrt b1 := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < b1))
      linarith [Real.sqrt_nonneg (b2 : ℝ)]
    have hAB_le : A + B ≤ 4 * Real.sqrt ((m + L : ℕ) : ℝ) := by
      have hle1 : Real.sqrt a1 ≤ Real.sqrt ((m + L : ℕ) : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast ha1.2)
      have hle2 : Real.sqrt a2 ≤ Real.sqrt ((m + L : ℕ) : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast ha2.2)
      have hle3 : Real.sqrt b1 ≤ Real.sqrt ((m + L : ℕ) : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hb1.2)
      have hle4 : Real.sqrt b2 ≤ Real.sqrt ((m + L : ℕ) : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hb2.2)
      linarith
    have hP_pos : 0 < Real.sqrt ((a1 * a2 : ℕ) : ℝ) + Real.sqrt ((b1 * b2 : ℕ) : ℝ) := by
      have : 0 < Real.sqrt ((a1 * a2 : ℕ) : ℝ) :=
        Real.sqrt_pos.mpr (by exact_mod_cast Nat.mul_pos (by omega : 0 < a1) (by omega : 0 < a2))
      linarith [Real.sqrt_nonneg ((b1 * b2 : ℕ) : ℝ)]
    have hP_le : Real.sqrt ((a1 * a2 : ℕ) : ℝ) + Real.sqrt ((b1 * b2 : ℕ) : ℝ) ≤
        2 * ((m + L : ℕ) : ℝ) := by
      have hpa : Real.sqrt ((a1 * a2 : ℕ) : ℝ) ≤ ((m + L : ℕ) : ℝ) := by
        rw [← Real.sqrt_sq (le_of_lt hn_pos)]
        apply Real.sqrt_le_sqrt
        have hmul_nat : a1 * a2 ≤ (m + L) * (m + L) := Nat.mul_le_mul ha1.2 ha2.2
        have : ((a1 * a2 : ℕ) : ℝ) ≤ (((m + L) * (m + L) : ℕ) : ℝ) := by exact_mod_cast hmul_nat
        simpa [Nat.cast_mul, sq] using this
      have hpb : Real.sqrt ((b1 * b2 : ℕ) : ℝ) ≤ ((m + L : ℕ) : ℝ) := by
        rw [← Real.sqrt_sq (le_of_lt hn_pos)]
        apply Real.sqrt_le_sqrt
        have hmul_nat : b1 * b2 ≤ (m + L) * (m + L) := Nat.mul_le_mul hb1.2 hb2.2
        have : ((b1 * b2 : ℕ) : ℝ) ≤ (((m + L) * (m + L) : ℕ) : ℝ) := by exact_mod_cast hmul_nat
        simpa [Nat.cast_mul, sq] using this
      linarith
    -- Identity: `(A - B) * (A + B) * (√(a1 a2) + √(b1 b2)) = 2 * (a1 a2 - b1 b2)`
    have hid : (A - B) * (A + B) * (Real.sqrt ((a1 * a2 : ℕ) : ℝ) + Real.sqrt ((b1 * b2 : ℕ) : ℝ)) =
        2 * ((a1 * a2 : ℤ) - (b1 * b2 : ℤ) : ℝ) := by
      have h1 : Real.sqrt a1 ^ 2 = (a1 : ℝ) := Real.sq_sqrt (Nat.cast_nonneg a1)
      have h2 : Real.sqrt a2 ^ 2 = (a2 : ℝ) := Real.sq_sqrt (Nat.cast_nonneg a2)
      have h3 : Real.sqrt b1 ^ 2 = (b1 : ℝ) := Real.sq_sqrt (Nat.cast_nonneg b1)
      have h4 : Real.sqrt b2 ^ 2 = (b2 : ℝ) := Real.sq_sqrt (Nat.cast_nonneg b2)
      have h5 : Real.sqrt ((a1 * a2 : ℕ) : ℝ) ^ 2 = (a1 : ℝ) * (a2 : ℝ) := by
        rw [Real.sq_sqrt (Nat.cast_nonneg _), Nat.cast_mul]
      have h6 : Real.sqrt ((b1 * b2 : ℕ) : ℝ) ^ 2 = (b1 : ℝ) * (b2 : ℝ) := by
        rw [Real.sq_sqrt (Nat.cast_nonneg _), Nat.cast_mul]
      have ha12 : Real.sqrt a1 * Real.sqrt a2 = Real.sqrt ((a1 * a2 : ℕ) : ℝ) := by
        rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg a1)]
      have hb12 : Real.sqrt b1 * Real.sqrt b2 = Real.sqrt ((b1 * b2 : ℕ) : ℝ) := by
        rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg b1)]
      have hs : (a1 : ℝ) + (a2 : ℝ) = (b1 : ℝ) + (b2 : ℝ) := by exact_mod_cast hsum_eq
      have hAB_diff : (A - B) * (A + B) = 2 * (Real.sqrt ((a1 * a2 : ℕ) : ℝ) - Real.sqrt ((b1 * b2 : ℕ) : ℝ)) := by
        have hA2 : A ^ 2 = (a1 : ℝ) + (a2 : ℝ) + 2 * Real.sqrt ((a1 * a2 : ℕ) : ℝ) := by
          simp only [A]; linear_combination h1 + h2 + 2 * ha12
        have hB2 : B ^ 2 = (b1 : ℝ) + (b2 : ℝ) + 2 * Real.sqrt ((b1 * b2 : ℕ) : ℝ) := by
          simp only [B]; linear_combination h3 + h4 + 2 * hb12
        have hsqdiff : (A - B) * (A + B) = A ^ 2 - B ^ 2 := by ring
        rw [hsqdiff, hA2, hB2]; linarith
      rw [hAB_diff]
      have hsqprod : (Real.sqrt ((a1 * a2 : ℕ) : ℝ) - Real.sqrt ((b1 * b2 : ℕ) : ℝ)) *
          (Real.sqrt ((a1 * a2 : ℕ) : ℝ) + Real.sqrt ((b1 * b2 : ℕ) : ℝ)) =
          Real.sqrt ((a1 * a2 : ℕ) : ℝ) ^ 2 - Real.sqrt ((b1 * b2 : ℕ) : ℝ) ^ 2 := by ring
      calc 2 * (Real.sqrt ((a1 * a2 : ℕ) : ℝ) - Real.sqrt ((b1 * b2 : ℕ) : ℝ)) *
            (Real.sqrt ((a1 * a2 : ℕ) : ℝ) + Real.sqrt ((b1 * b2 : ℕ) : ℝ))
          = 2 * ((Real.sqrt ((a1 * a2 : ℕ) : ℝ) - Real.sqrt ((b1 * b2 : ℕ) : ℝ)) *
              (Real.sqrt ((a1 * a2 : ℕ) : ℝ) + Real.sqrt ((b1 * b2 : ℕ) : ℝ))) := by ring
        _ = 2 * (Real.sqrt ((a1 * a2 : ℕ) : ℝ) ^ 2 - Real.sqrt ((b1 * b2 : ℕ) : ℝ) ^ 2) := by rw [hsqprod]
        _ = 2 * ((a1 : ℝ) * (a2 : ℝ) - (b1 : ℝ) * (b2 : ℝ)) := by rw [h5, h6]
        _ = 2 * ((a1 * a2 : ℤ) - (b1 * b2 : ℤ) : ℝ) := by push_cast; ring
    have habs_id : |A - B| * ((A + B) * (Real.sqrt ((a1 * a2 : ℕ) : ℝ) + Real.sqrt ((b1 * b2 : ℕ) : ℝ))) =
        2 * |((a1 * a2 : ℤ) - (b1 * b2 : ℤ) : ℝ)| := by
      have h := congrArg abs hid
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by linarith : 0 < A + B),
          abs_of_pos hP_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
      linarith
    have hden_le : (A + B) * (Real.sqrt ((a1 * a2 : ℕ) : ℝ) + Real.sqrt ((b1 * b2 : ℕ) : ℝ)) ≤
        8 * ((m + L : ℕ) : ℝ) * Real.sqrt ((m + L : ℕ) : ℝ) := by
      have := mul_le_mul hAB_le hP_le (le_of_lt hP_pos) (by positivity)
      linarith
    have hAB_eq : Real.sqrt a1 + Real.sqrt a2 - Real.sqrt b1 - Real.sqrt b2 = A - B := by
      simp only [A, B]; ring
    rw [hAB_eq, hsn_cast, div_le_iff₀ (by positivity)]
    have hmul : 2 ≤ |A - B| * (8 * ((m + L : ℕ) : ℝ) * Real.sqrt ((m + L : ℕ) : ℝ)) := by
      calc (2 : ℝ) ≤ 2 * |((a1 * a2 : ℤ) - (b1 * b2 : ℤ) : ℝ)| := by linarith
        _ = |A - B| * ((A + B) * (Real.sqrt ((a1 * a2 : ℕ) : ℝ) + Real.sqrt ((b1 * b2 : ℕ) : ℝ))) :=
            habs_id.symm
        _ ≤ |A - B| * (8 * ((m + L : ℕ) : ℝ) * Real.sqrt ((m + L : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hden_le (abs_nonneg _)
    linarith
  · -- Case 2: `a1 + a2 ≠ b1 + b2` — exact rationalized remainder with `L² ≤ m`!
    set t1 : ℝ := ((a1 - m : ℕ) : ℝ)
    set t2 : ℝ := ((a2 - m : ℕ) : ℝ)
    set s1 : ℝ := ((b1 - m : ℕ) : ℝ)
    set s2 : ℝ := ((b2 - m : ℕ) : ℝ)
    have ht1 : 0 ≤ t1 ∧ t1 ≤ (L : ℝ) := ⟨by positivity, by simp only [t1]; exact_mod_cast (by omega : a1 - m ≤ L)⟩
    have ht2 : 0 ≤ t2 ∧ t2 ≤ (L : ℝ) := ⟨by positivity, by simp only [t2]; exact_mod_cast (by omega : a2 - m ≤ L)⟩
    have hs1 : 0 ≤ s1 ∧ s1 ≤ (L : ℝ) := ⟨by positivity, by simp only [s1]; exact_mod_cast (by omega : b1 - m ≤ L)⟩
    have hs2 : 0 ≤ s2 ∧ s2 ≤ (L : ℝ) := ⟨by positivity, by simp only [s2]; exact_mod_cast (by omega : b2 - m ≤ L)⟩
    have hrem_bound : ∀ t : ℝ, 0 ≤ t → t ≤ (L : ℝ) →
        0 ≤ (t ^ 2) / (2 * Real.sqrt m * (Real.sqrt (m + t) + Real.sqrt m) ^ 2) ∧
        (t ^ 2) / (2 * Real.sqrt m * (Real.sqrt (m + t) + Real.sqrt m) ^ 2) ≤
          (L : ℝ) ^ 2 / (8 * (m : ℝ) * Real.sqrt m) := by
      intro t ht0 htL
      have hden_ge : 8 * (m : ℝ) * Real.sqrt m ≤
          2 * Real.sqrt m * (Real.sqrt (m + t) + Real.sqrt m) ^ 2 := by
        have h1 : Real.sqrt m ≤ Real.sqrt (m + t) := Real.sqrt_le_sqrt (by linarith)
        have h2 : 4 * (m : ℝ) ≤ (Real.sqrt (m + t) + Real.sqrt m) ^ 2 := by
          have hsq : Real.sqrt m ^ 2 = (m : ℝ) := Real.sq_sqrt (le_of_lt hm_pos)
          have h3 : (2 * Real.sqrt m) ^ 2 ≤ (Real.sqrt (m + t) + Real.sqrt m) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (by linarith) 2
          linarith [show (2 * Real.sqrt m) ^ 2 = 4 * Real.sqrt m ^ 2 by ring, hsq]
        have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * Real.sqrt m by positivity)
        linarith
      refine ⟨by positivity, ?_⟩
      exact div_le_div₀ (by positivity) (pow_le_pow_left₀ ht0 htL 2) (by positivity) hden_ge
    let e : ℝ → ℝ := fun t => (t ^ 2) / (2 * Real.sqrt m * (Real.sqrt (m + t) + Real.sqrt m) ^ 2)
    have hdelta_eq : Real.sqrt a1 + Real.sqrt a2 - Real.sqrt b1 - Real.sqrt b2 =
        (((a1 + a2 : ℤ) - (b1 + b2 : ℤ) : ℝ)) / (2 * Real.sqrt m) - (e t1 + e t2 - e s1 - e s2) := by
      have ha1_eq : (a1 : ℝ) = (m : ℝ) + t1 := by simp only [t1]; exact_mod_cast (Nat.add_sub_of_le ha1.1).symm
      have ha2_eq : (a2 : ℝ) = (m : ℝ) + t2 := by simp only [t2]; exact_mod_cast (Nat.add_sub_of_le ha2.1).symm
      have hb1_eq : (b1 : ℝ) = (m : ℝ) + s1 := by simp only [s1]; exact_mod_cast (Nat.add_sub_of_le hb1.1).symm
      have hb2_eq : (b2 : ℝ) = (m : ℝ) + s2 := by simp only [s2]; exact_mod_cast (Nat.add_sub_of_le hb2.1).symm
      have hr1 := sqrt_linear_rem_exact m t1 hm_pos ht1.1
      have hr2 := sqrt_linear_rem_exact m t2 hm_pos ht2.1
      have hr3 := sqrt_linear_rem_exact m s1 hm_pos hs1.1
      have hr4 := sqrt_linear_rem_exact m s2 hm_pos hs2.1
      have hts_diff : t1 + t2 - s1 - s2 = ((a1 + a2 : ℤ) - (b1 + b2 : ℤ) : ℝ) := by
        push_cast; linarith
      rw [ha1_eq, ha2_eq, hb1_eq, hb2_eq]
      simp only [e]
      have hcomb : (Real.sqrt (m + t1) - Real.sqrt m - t1 / (2 * Real.sqrt m)) +
          (Real.sqrt (m + t2) - Real.sqrt m - t2 / (2 * Real.sqrt m)) -
          (Real.sqrt (m + s1) - Real.sqrt m - s1 / (2 * Real.sqrt m)) -
          (Real.sqrt (m + s2) - Real.sqrt m - s2 / (2 * Real.sqrt m)) =
          -(e t1 + e t2 - e s1 - e s2) := by
        simp only [e]; rw [hr1, hr2, hr3, hr4]; ring
      rw [← hts_diff]
      have hring : Real.sqrt (m + t1) + Real.sqrt (m + t2) - Real.sqrt (m + s1) - Real.sqrt (m + s2) -
          (t1 + t2 - s1 - s2) / (2 * Real.sqrt m) =
          (Real.sqrt (m + t1) - Real.sqrt m - t1 / (2 * Real.sqrt m)) +
          (Real.sqrt (m + t2) - Real.sqrt m - t2 / (2 * Real.sqrt m)) -
          (Real.sqrt (m + s1) - Real.sqrt m - s1 / (2 * Real.sqrt m)) -
          (Real.sqrt (m + s2) - Real.sqrt m - s2 / (2 * Real.sqrt m)) := by ring
      linarith
    have he1 : 0 ≤ e t1 ∧ e t1 ≤ (L : ℝ) ^ 2 / (8 * (m : ℝ) * Real.sqrt m) := hrem_bound t1 ht1.1 ht1.2
    have he2 : 0 ≤ e t2 ∧ e t2 ≤ (L : ℝ) ^ 2 / (8 * (m : ℝ) * Real.sqrt m) := hrem_bound t2 ht2.1 ht2.2
    have he3 : 0 ≤ e s1 ∧ e s1 ≤ (L : ℝ) ^ 2 / (8 * (m : ℝ) * Real.sqrt m) := hrem_bound s1 hs1.1 hs1.2
    have he4 : 0 ≤ e s2 ∧ e s2 ≤ (L : ℝ) ^ 2 / (8 * (m : ℝ) * Real.sqrt m) := hrem_bound s2 hs2.1 hs2.2
    have hB_half : 2 * ((L : ℝ) ^ 2 / (8 * (m : ℝ) * Real.sqrt m)) = (L : ℝ) ^ 2 / (4 * (m : ℝ) * Real.sqrt m) := by ring
    have herr_abs : |e t1 + e t2 - e s1 - e s2| ≤ (L : ℝ) ^ 2 / (4 * (m : ℝ) * Real.sqrt m) := by
      rw [abs_le, ← hB_half]
      constructor <;> linarith [he1.1, he1.2, he2.1, he2.2, he3.1, he3.2, he4.1, he4.2]
    have herr_le : |e t1 + e t2 - e s1 - e s2| ≤ 1 / (4 * Real.sqrt m) := by
      refine le_trans herr_abs ?_
      have hL2r : (L : ℝ) ^ 2 ≤ (m : ℝ) := by exact_mod_cast hL2
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul := mul_le_mul_of_nonneg_right hL2r (show 0 ≤ 4 * Real.sqrt m by positivity)
      linarith
    have hmain_ge : 1 / (2 * Real.sqrt m) ≤
        |(((a1 + a2 : ℤ) - (b1 + b2 : ℤ) : ℝ)) / (2 * Real.sqrt m)| := by
      have hne_z : (a1 + a2 : ℤ) - (b1 + b2 : ℤ) ≠ 0 := by intro h; apply hsum_eq; omega
      have hge1 : (1 : ℝ) ≤ |((a1 + a2 : ℤ) - (b1 + b2 : ℤ) : ℝ)| := by
        exact_mod_cast Int.one_le_abs hne_z
      rw [abs_div, abs_of_pos (show 0 < 2 * Real.sqrt m by positivity)]
      exact div_le_div_of_nonneg_right hge1 (show 0 ≤ 2 * Real.sqrt m by positivity)
    have htri := abs_sub_abs_le_abs_sub
      ((((a1 + a2 : ℤ) - (b1 + b2 : ℤ) : ℝ)) / (2 * Real.sqrt m)) (e t1 + e t2 - e s1 - e s2)
    rw [hdelta_eq]
    have hstep1 : 1 / (4 * Real.sqrt m) ≤
        |(((a1 + a2 : ℤ) - (b1 + b2 : ℤ) : ℝ)) / (2 * Real.sqrt m) - (e t1 + e t2 - e s1 - e s2)| := by
      have : 1 / (2 * Real.sqrt m) - 1 / (4 * Real.sqrt m) = 1 / (4 * Real.sqrt m) := by ring
      linarith
    refine le_trans ?_ hstep1
    rw [hsn_cast]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    have h1n : (1 : ℝ) ≤ ((m + L : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + L)
    have hsm_le : Real.sqrt m ≤ Real.sqrt ((m + L : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast (by omega : m ≤ m + L))
    have hstep2 : Real.sqrt m ≤ ((m + L : ℕ) : ℝ) * Real.sqrt ((m + L : ℕ) : ℝ) :=
      le_trans hsm_le (le_mul_of_one_le_left (le_of_lt hsn_pos) h1n)
    linarith

/-- **Sharpness Witness for `k = 2` (Exact Constant `1/4`)**:
    For EVERY `m ≥ 1`, the window-width-2 instance `{m, m + 2}` vs `{m + 1, m + 1}` satisfies
      `1 / (4 · (m + 2) · √(m + 2)) ≤ 2√(m + 1) - √m - √(m + 2) ≤ 1 / (4 · m · √m)`. -/
theorem k2_narrow_window_upper_sharp (m : ℕ) (hm : 1 ≤ m) :
    1 / (4 * ((m + 2 : ℕ) : ℝ) * Real.sqrt (m + 2)) ≤
      2 * Real.sqrt (m + 1) - Real.sqrt m - Real.sqrt (m + 2) ∧
    2 * Real.sqrt (m + 1) - Real.sqrt m - Real.sqrt (m + 2) ≤
      1 / (4 * (m : ℝ) * Real.sqrt m) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  have hm2_pos : (0 : ℝ) < (m : ℝ) + 2 := by linarith
  have hsm : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
  have hsm1 : 0 < Real.sqrt (m + 1) := Real.sqrt_pos.mpr hm1_pos
  have hsm2 : 0 < Real.sqrt (m + 2) := Real.sqrt_pos.mpr hm2_pos
  -- Exact rationalized identity:
  -- `2√(m+1) - √m - √(m+2) = 2 / ((√(m+2) + √m)(√(m+1) + √m)(√(m+2) + √(m+1)))`
  have hid : 2 * Real.sqrt (m + 1) - Real.sqrt m - Real.sqrt (m + 2) =
      2 / ((Real.sqrt (m + 2) + Real.sqrt m) * (Real.sqrt (m + 1) + Real.sqrt m) *
        (Real.sqrt (m + 2) + Real.sqrt (m + 1))) := by
    have hsq0 : Real.sqrt m ^ 2 = (m : ℝ) := Real.sq_sqrt (le_of_lt hm_pos)
    have hsq1 : Real.sqrt (m + 1) ^ 2 = (m : ℝ) + 1 := Real.sq_sqrt (le_of_lt hm1_pos)
    have hsq2 : Real.sqrt (m + 2) ^ 2 = (m : ℝ) + 2 := Real.sq_sqrt (le_of_lt hm2_pos)
    have hd1 : Real.sqrt (m + 1) - Real.sqrt m = 1 / (Real.sqrt (m + 1) + Real.sqrt m) := by
      rw [eq_div_iff (by positivity)]; linear_combination hsq1 - hsq0
    have hd2 : Real.sqrt (m + 2) - Real.sqrt (m + 1) = 1 / (Real.sqrt (m + 2) + Real.sqrt (m + 1)) := by
      rw [eq_div_iff (by positivity)]; linear_combination hsq2 - hsq1
    have hd02 : Real.sqrt (m + 2) - Real.sqrt m = 2 / (Real.sqrt (m + 2) + Real.sqrt m) := by
      rw [eq_div_iff (by positivity)]; linear_combination hsq2 - hsq0
    have hsplit : 2 * Real.sqrt (m + 1) - Real.sqrt m - Real.sqrt (m + 2) =
        (Real.sqrt (m + 1) - Real.sqrt m) - (Real.sqrt (m + 2) - Real.sqrt (m + 1)) := by ring
    rw [hsplit, hd1, hd2]
    have hne1 : Real.sqrt (m + 1) + Real.sqrt m ≠ 0 := by positivity
    have hne2 : Real.sqrt (m + 2) + Real.sqrt (m + 1) ≠ 0 := by positivity
    have hne3 : Real.sqrt (m + 2) + Real.sqrt m ≠ 0 := by positivity
    have hsub : 1 / (Real.sqrt (m + 1) + Real.sqrt m) - 1 / (Real.sqrt (m + 2) + Real.sqrt (m + 1)) =
        (Real.sqrt (m + 2) - Real.sqrt m) / ((Real.sqrt (m + 1) + Real.sqrt m) * (Real.sqrt (m + 2) + Real.sqrt (m + 1))) := by
      field_simp [hne1, hne2]; ring
    rw [hsub, hd02]
    field_simp [hne1, hne2, hne3]
  rw [hid]
  have hle01 : Real.sqrt m ≤ Real.sqrt (m + 1) := Real.sqrt_le_sqrt (by linarith)
  have hle12 : Real.sqrt (m + 1) ≤ Real.sqrt (m + 2) := Real.sqrt_le_sqrt (by linarith)
  have hle02 : Real.sqrt m ≤ Real.sqrt (m + 2) := le_trans hle01 hle12
  have hsq0 : Real.sqrt m ^ 2 = (m : ℝ) := Real.sq_sqrt (le_of_lt hm_pos)
  have hsq2 : Real.sqrt (m + 2) ^ 2 = (m : ℝ) + 2 := Real.sq_sqrt (le_of_lt hm2_pos)
  constructor
  · have hden_ub : (Real.sqrt (m + 2) + Real.sqrt m) * (Real.sqrt (m + 1) + Real.sqrt m) *
        (Real.sqrt (m + 2) + Real.sqrt (m + 1)) ≤ 8 * ((m + 2 : ℕ) : ℝ) * Real.sqrt (m + 2) := by
      have h1 : Real.sqrt (m + 2) + Real.sqrt m ≤ 2 * Real.sqrt (m + 2) := by linarith
      have h2 : Real.sqrt (m + 1) + Real.sqrt m ≤ 2 * Real.sqrt (m + 2) := by linarith
      have h3 : Real.sqrt (m + 2) + Real.sqrt (m + 1) ≤ 2 * Real.sqrt (m + 2) := by linarith
      have h12 := mul_le_mul h1 h2 (by positivity) (by positivity)
      have h123 := mul_le_mul h12 h3 (by positivity) (by positivity)
      have hcast : ((m + 2 : ℕ) : ℝ) = (m : ℝ) + 2 := by push_cast; ring
      rw [hcast]
      nlinarith [hsq2]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  · have hden_lb : 8 * (m : ℝ) * Real.sqrt m ≤
        (Real.sqrt (m + 2) + Real.sqrt m) * (Real.sqrt (m + 1) + Real.sqrt m) *
        (Real.sqrt (m + 2) + Real.sqrt (m + 1)) := by
      have h1 : 2 * Real.sqrt m ≤ Real.sqrt (m + 2) + Real.sqrt m := by linarith
      have h2 : 2 * Real.sqrt m ≤ Real.sqrt (m + 1) + Real.sqrt m := by linarith
      have h3 : 2 * Real.sqrt m ≤ Real.sqrt (m + 2) + Real.sqrt (m + 1) := by linarith
      have h12 := mul_le_mul h1 h2 (by positivity) (by positivity)
      have h123 := mul_le_mul h12 h3 (by positivity) (by positivity)
      nlinarith [hsq0]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith

/-! ### Part 5: Two-Sided `k = 3` Sharpness (`Θ(m^(-5/2))`, Theorem 3E) -/

private lemma hasDerivAt_inv_two_sqrt_add (x c : ℝ) (hxc : 0 < x + c) :
    HasDerivAt (fun y => 1 / (2 * Real.sqrt (y + c))) (-1 / (4 * (x + c) * Real.sqrt (x + c))) x := by
  have hlin : HasDerivAt (fun y => y + c) 1 x := by
    simpa using (hasDerivAt_id' x).fun_add (hasDerivAt_const x c)
  have hsq : HasDerivAt (fun y => Real.sqrt (y + c)) (1 / (2 * Real.sqrt (x + c))) x := by
    simpa [Function.comp_def, mul_one] using (hasDerivAt_sqrt_pos (x + c) hxc).comp x hlin
  have hden : HasDerivAt (fun y => 2 * Real.sqrt (y + c)) (1 / Real.sqrt (x + c)) x := by
    refine (hsq.const_mul 2).congr_deriv ?_
    have hrt : Real.sqrt (x + c) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hxc)
    field_simp [hrt]
  have hne : 2 * Real.sqrt (x + c) ≠ 0 := ne_of_gt (mul_pos (by norm_num) (Real.sqrt_pos.mpr hxc))
  have hinv := (hasDerivAt_const x (1 : ℝ)).fun_div hden hne
  refine hinv.congr_deriv ?_
  have hsq_eq : Real.sqrt (x + c) ^ 2 = x + c := Real.sq_sqrt (le_of_lt hxc)
  have hrt : Real.sqrt (x + c) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hxc)
  field_simp [hrt, ne_of_gt hxc]
  rw [hsq_eq]; ring

private lemma hasDerivAt_inv_four_x_sqrt (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y => 1 / (4 * y * Real.sqrt y)) (-3 / (8 * x ^ 2 * Real.sqrt x)) x := by
  have hsq : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x := hasDerivAt_sqrt_pos x hx
  have hmul : HasDerivAt (fun y => 4 * y * Real.sqrt y) (6 * Real.sqrt x) x := by
    have h1 : HasDerivAt (fun y => 4 * y) 4 x := by
      simpa using (hasDerivAt_id' x).const_mul (4 : ℝ)
    refine (h1.fun_mul hsq).congr_deriv ?_
    have hsq_eq : Real.sqrt x ^ 2 = x := Real.sq_sqrt (le_of_lt hx)
    have hrt : Real.sqrt x ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hx)
    field_simp [hrt]
    rw [hsq_eq]; ring
  have hne : 4 * x * Real.sqrt x ≠ 0 := ne_of_gt (by positivity)
  have hinv := (hasDerivAt_const x (1 : ℝ)).fun_div hmul hne
  refine hinv.congr_deriv ?_
  have hrt : Real.sqrt x ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hx)
  field_simp [hrt, ne_of_gt hx]
  ring

private lemma hasDerivAt_sqrt_add (x c : ℝ) (hxc : 0 < x + c) :
    HasDerivAt (fun y => Real.sqrt (y + c)) (1 / (2 * Real.sqrt (x + c))) x := by
  have hl : HasDerivAt (fun y => y + c) 1 x :=
    ((hasDerivAt_id' x).fun_add (hasDerivAt_const x c)).congr_deriv (by ring)
  exact ((hasDerivAt_sqrt_pos (x + c) hxc).comp x hl).congr_deriv (by ring)

/-- **THEOREM 3E (`k = 3` Narrow-Window Two-Sided Sharpness Witness)**:
    For EVERY `m ≥ 1`, the window-width-4 instance `{m + 1, m + 1, m + 4}` vs `{m, m + 3, m + 3}`
    satisfies
      `(3 / 4) / ((m + 4)² · √(m + 4)) < 2√(m + 1) + √(m + 4) - √m - 2√(m + 3) < (3 / 4) / (m² · √m)`.
    Combined with `all_k_narrow_window_newton_taylor` at `k = 3` (lower bound `(3 / 32) / (m² · √m)`
    for all `6 · L⁴ ≤ m`), this proves `r_{[m, m + L]}(3) = Θ(n^(-5/2))` from both sides! -/
theorem k3_narrow_window_upper_sharp (m : ℕ) (hm : 1 ≤ m) :
    3 / (4 * ((m + 4 : ℕ) : ℝ) ^ 2 * Real.sqrt (m + 4)) <
      2 * Real.sqrt (m + 1) + Real.sqrt (m + 4) - Real.sqrt m - 2 * Real.sqrt (m + 3) ∧
    2 * Real.sqrt (m + 1) + Real.sqrt (m + 4) - Real.sqrt m - 2 * Real.sqrt (m + 3) <
      3 / (4 * (m : ℝ) ^ 2 * Real.sqrt m) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let g : ℝ → ℝ := fun x => 2 * Real.sqrt (x + 1) - Real.sqrt x - Real.sqrt (x + 2)
  let h : ℝ → ℝ := fun x => 1 / (2 * Real.sqrt x) - 1 / (2 * Real.sqrt (x + 1))
  let q : ℝ → ℝ := fun x => 1 / (4 * x * Real.sqrt x)
  have hW_eq : 2 * Real.sqrt (m + 1) + Real.sqrt (m + 4) - Real.sqrt m - 2 * Real.sqrt (m + 3) =
      g m - g ((m : ℝ) + 2) := by
    simp only [g]
    have h1 : ((m : ℝ) + 2) + 1 = (m : ℝ) + 3 := by ring
    have h2 : ((m : ℝ) + 2) + 2 = (m : ℝ) + 4 := by ring
    rw [h1, h2]; ring
  have hg_deriv : ∀ x : ℝ, 0 < x → HasDerivAt g (h (x + 1) - h x) x := by
    intro x hx
    have h0 : HasDerivAt (fun y => Real.sqrt y) (1 / (2 * Real.sqrt x)) x :=
      hasDerivAt_sqrt_pos x hx
    have h1 : HasDerivAt (fun y => Real.sqrt (y + 1)) (1 / (2 * Real.sqrt (x + 1))) x :=
      hasDerivAt_sqrt_add x 1 (by linarith)
    have h2 : HasDerivAt (fun y => Real.sqrt (y + 2)) (1 / (2 * Real.sqrt (x + 2))) x :=
      hasDerivAt_sqrt_add x 2 (by linarith)
    have hcomb := ((h1.const_mul 2).fun_sub h0).fun_sub h2
    refine hcomb.congr_deriv ?_
    simp only [h, show (x + 1) + 1 = x + 2 by ring]; ring
  have hh_deriv : ∀ x : ℝ, 0 < x → HasDerivAt h (q (x + 1) - q x) x := by
    intro x hx
    have hd0 : HasDerivAt (fun y => 1 / (2 * Real.sqrt y)) (-1 / (4 * x * Real.sqrt x)) x := by
      have h0eq : (fun y : ℝ => 1 / (2 * Real.sqrt y)) = (fun y => 1 / (2 * Real.sqrt (y + 0))) := by
        ext y; simp
      rw [h0eq]
      have htmp := hasDerivAt_inv_two_sqrt_add x 0 (by linarith)
      simpa [add_zero] using htmp
    have hd1 : HasDerivAt (fun y => 1 / (2 * Real.sqrt (y + 1))) (-1 / (4 * (x + 1) * Real.sqrt (x + 1))) x :=
      hasDerivAt_inv_two_sqrt_add x 1 (by linarith)
    refine (hd0.fun_sub hd1).congr_deriv ?_
    simp only [q]; ring
  have hq_deriv : ∀ x : ℝ, 0 < x → HasDerivAt q (-3 / (8 * x ^ 2 * Real.sqrt x)) x :=
    fun x hx => hasDerivAt_inv_four_x_sqrt x hx
  -- Apply MVT three times to get `ξ ∈ (m, m + 4)` with `W_3(m) = 3 / (4 * ξ² * √ξ)`!
  have hmvt1 : ∃ c1 ∈ Set.Ioo (m : ℝ) ((m : ℝ) + 2),
      h (c1 + 1) - h c1 = (g ((m : ℝ) + 2) - g m) / (((m : ℝ) + 2) - m) :=
    exists_hasDerivAt_eq_slope g (fun x => h (x + 1) - h x) (by linarith)
      (fun x hx => (hg_deriv x (by linarith [hx.1])).continuousAt.continuousWithinAt)
      (fun x hx => hg_deriv x (by linarith [hx.1]))
  rcases hmvt1 with ⟨c1, hc1, hslope1⟩
  have hmvt2 : ∃ c2 ∈ Set.Ioo c1 (c1 + 1),
      q (c2 + 1) - q c2 = (h (c1 + 1) - h c1) / ((c1 + 1) - c1) :=
    exists_hasDerivAt_eq_slope h (fun x => q (x + 1) - q x) (by linarith)
      (fun x hx => (hh_deriv x (by linarith [hx.1, hc1.1])).continuousAt.continuousWithinAt)
      (fun x hx => hh_deriv x (by linarith [hx.1, hc1.1]))
  rcases hmvt2 with ⟨c2, hc2, hslope2⟩
  have hmvt3 : ∃ c3 ∈ Set.Ioo c2 (c2 + 1),
      -3 / (8 * c3 ^ 2 * Real.sqrt c3) = (q (c2 + 1) - q c2) / ((c2 + 1) - c2) :=
    exists_hasDerivAt_eq_slope q (fun x => -3 / (8 * x ^ 2 * Real.sqrt x)) (by linarith)
      (fun x hx => (hq_deriv x (by linarith [hx.1, hc2.1, hc1.1])).continuousAt.continuousWithinAt)
      (fun x hx => hq_deriv x (by linarith [hx.1, hc2.1, hc1.1]))
  rcases hmvt3 with ⟨c3, hc3, hslope3⟩
  have hW_c3 : g m - g ((m : ℝ) + 2) = 3 / (4 * c3 ^ 2 * Real.sqrt c3) := by
    have h1 : g m - g ((m : ℝ) + 2) = -2 * (h (c1 + 1) - h c1) := by
      have : ((m : ℝ) + 2) - (m : ℝ) = 2 := by ring
      rw [this] at hslope1; linarith
    have h2 : h (c1 + 1) - h c1 = q (c2 + 1) - q c2 := by
      have : (c1 + 1) - c1 = 1 := by ring
      rw [this, div_one] at hslope2; linarith
    have h3 : q (c2 + 1) - q c2 = -3 / (8 * c3 ^ 2 * Real.sqrt c3) := by
      have : (c2 + 1) - c2 = 1 := by ring
      rw [this, div_one] at hslope3; linarith
    rw [h1, h2, h3]; ring
  have hc3_gt : (m : ℝ) < c3 := by linarith [hc1.1, hc2.1, hc3.1]
  have hc3_lt : c3 < (m : ℝ) + 4 := by linarith [hc1.2, hc2.2, hc3.2]
  have hc3_pos : 0 < c3 := by linarith
  rw [hW_eq, hW_c3]
  constructor
  · have hcast : ((m + 4 : ℕ) : ℝ) = (m : ℝ) + 4 := by push_cast; ring
    rw [hcast]
    apply div_lt_div_of_pos_left (by norm_num) (by positivity)
    have hsq : c3 ^ 2 < ((m : ℝ) + 4) ^ 2 := by nlinarith
    have hrt : Real.sqrt c3 < Real.sqrt ((m : ℝ) + 4) := Real.sqrt_lt_sqrt (le_of_lt hc3_pos) hc3_lt
    have := mul_lt_mul hsq (le_of_lt hrt) (Real.sqrt_pos.mpr hc3_pos) (by positivity)
    linarith
  · apply div_lt_div_of_pos_left (by norm_num) (by positivity)
    have hsq : (m : ℝ) ^ 2 < c3 ^ 2 := by nlinarith
    have hrt : Real.sqrt m < Real.sqrt c3 := Real.sqrt_lt_sqrt (le_of_lt hm_pos) hc3_gt
    have := mul_lt_mul hsq (le_of_lt hrt) (Real.sqrt_pos.mpr hm_pos) (by positivity)
    linarith

/-- **Corollary (`k = 3` Lower Bound from Theorem 3C)**:
    For `k = 3` and `6 · L⁴ ≤ m`, every nonzero `Δ` in `[m, m + L]` satisfies
      `3 / (32 · m² · √m) ≤ |Δ|`. -/
theorem k3_narrow_window_lower_bound (m L : ℕ) (hm : 1 ≤ m) (hL : 1 ≤ L)
    (hwin : 6 * L ^ 4 ≤ m)
    (a b : Fin 3 → ℕ)
    (ha : ∀ i, m ≤ a i ∧ a i ≤ m + L) (hb : ∀ j, m ≤ b j ∧ b j ≤ m + L)
    (hne : (∑ i : Fin 3, Real.sqrt (a i)) - (∑ j : Fin 3, Real.sqrt (b j)) ≠ 0) :
    3 / (32 * (m : ℝ) ^ 2 * Real.sqrt m) ≤
    |(∑ i : Fin 3, Real.sqrt (a i)) - (∑ j : Fin 3, Real.sqrt (b j))| := by
  have hmain := all_k_narrow_window_newton_taylor 3 m L (by omega) hm hL hwin a b ha hb hne
  have hb3 : |binomHalf 3| = 1 / 16 := by
    have : binomHalf 3 = 1 / 16 := by norm_num [binomHalf]
    rw [this]; norm_num
  rw [hb3] at hmain
  convert hmain using 1
  norm_num; ring

end SSRK3
