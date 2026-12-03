import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.MeanInequalities
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.Tactic
import SSRK3.NormAndDegeneracy

namespace SSRK3

open scoped BigOperators
open Polynomial

/-! ### Part 1: Exact All-m Parseval Identity for Signed Sums -/

/-- Full Parseval identity over all 2^m sign vectors σ : Fin m → Bool:
    ∑_σ (∑_i bsign(σ i) z_i)^2 = 2^m ∑_i z_i^2. -/
theorem parseval_sign_sum : ∀ (m : ℕ) (z : Fin m → ℝ),
    ∑ σ : Fin m → Bool, (∑ i : Fin m, bsign (σ i) * z i)^2 =
    (2 : ℝ)^m * ∑ i : Fin m, (z i)^2
  | 0, _ => by simp
  | m + 1, z => by
    -- Biject (Fin (m+1) → Bool) with Bool × (Fin m → Bool) via (σ 0, σ ∘ Fin.succ)
    let e : (Fin (m + 1) → Bool) ≃ Bool × (Fin m → Bool) :=
      { toFun := fun σ => (σ 0, fun i => σ i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun σ => by ext i; refine Fin.cases ?_ ?_ i <;> simp
        right_inv := fun ⟨b, τ⟩ => by ext <;> simp }
    rw [Fintype.sum_equiv e _ (fun p => (bsign p.1 * z 0 + ∑ i : Fin m, bsign (p.2 i) * z i.succ)^2)
      (fun σ => by simp [e, Fin.sum_univ_succ])]
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [bsign, ↓reduceIte, Bool.false_eq_true, one_mul, neg_mul]
    rw [← Finset.sum_add_distrib]
    have hpar : ∀ τ : Fin m → Bool,
        (z 0 + ∑ i : Fin m, (if τ i = true then 1 else -1) * z i.succ)^2 +
        (-z 0 + ∑ i : Fin m, (if τ i = true then 1 else -1) * z i.succ)^2 =
        2 * (z 0)^2 + 2 * (∑ i : Fin m, bsign (τ i) * z i.succ)^2 := by
      intro τ; simp only [bsign]; ring
    simp_rw [hpar]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    have ih := parseval_sign_sum m (fun i => z i.succ)
    rw [ih, Fin.sum_univ_succ]
    push_cast
    ring

/-- Half Parseval identity fixing σ 0 = true (for m + 1 coordinates):
    ∑_{τ : Fin m → Bool} (z 0 + ∑_i bsign(τ i) z_{i+1})^2 = 2^m ∑_{i : Fin (m+1)} z_i^2. -/
theorem parseval_half_sign_sum (m : ℕ) (z : Fin (m + 1) → ℝ) :
    ∑ τ : Fin m → Bool, (z 0 + ∑ i : Fin m, bsign (τ i) * z i.succ)^2 =
    (2 : ℝ)^m * ∑ i : Fin (m + 1), (z i)^2 := by
  have hfull := parseval_sign_sum (m + 1) z
  let e : (Fin (m + 1) → Bool) ≃ Bool × (Fin m → Bool) :=
    { toFun := fun σ => (σ 0, fun i => σ i.succ)
      invFun := fun p => Fin.cons p.1 p.2
      left_inv := fun σ => by ext i; refine Fin.cases ?_ ?_ i <;> simp
      right_inv := fun ⟨b, τ⟩ => by ext <;> simp }
  rw [Fintype.sum_equiv e _ (fun p => (bsign p.1 * z 0 + ∑ i : Fin m, bsign (p.2 i) * z i.succ)^2)
    (fun σ => by simp [e, Fin.sum_univ_succ])] at hfull
  rw [Fintype.sum_prod_type, Fintype.sum_bool] at hfull
  simp only [bsign, ↓reduceIte, Bool.false_eq_true, one_mul, neg_mul] at hfull
  -- Notice flipping τ → !τ maps (-z 0 + ∑ bsign(τ i) z_{i+1})^2 to (z 0 + ∑ bsign(!τ i) z_{i+1})^2
  let flip : (Fin m → Bool) ≃ (Fin m → Bool) :=
    { toFun := fun τ i => !(τ i)
      invFun := fun τ i => !(τ i)
      left_inv := fun τ => by ext i; simp
      right_inv := fun τ => by ext i; simp }
  have hneg : ∑ τ : Fin m → Bool, (-z 0 + ∑ i : Fin m, (if τ i = true then 1 else -1) * z i.succ)^2 =
      ∑ τ : Fin m → Bool, (z 0 + ∑ i : Fin m, (if τ i = true then 1 else -1) * z i.succ)^2 := by
    refine Fintype.sum_equiv flip _ _ (fun τ => ?_)
    have hsum_neg : ∑ i : Fin m, (if (!(τ i)) = true then (1:ℝ) else -1) * z i.succ =
        -(∑ i : Fin m, (if τ i = true then (1:ℝ) else -1) * z i.succ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      cases τ i <;> simp
    simp only [flip, Equiv.coe_fn_mk, hsum_neg]
    ring
  rw [hneg] at hfull
  have hpow : (2:ℝ)^(m + 1) = 2 * (2:ℝ)^m := by ring
  rw [hpow] at hfull
  simp only [bsign] at hfull ⊢
  linarith

/-! ### Part 2: Pure Polynomial Proof of All-m Half-Norm Integrality -/

/-- Helper: coefficient of `P(-X)` equals `(-1)^j * P.coeff j` over any commutative ring. -/
private lemma coeff_comp_neg_X_ring {R : Type*} [CommRing R] (P : R[X]) (j : ℕ) :
    (P.comp (-X)).coeff j = (-1 : R)^j * P.coeff j := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.add_comp, Polynomial.coeff_add, hp, hq]; ring
  | monomial n a =>
    rw [Polynomial.monomial_comp, show (-X : R[X]) = C (-1) * X by simp, mul_pow,
        ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul, Polynomial.C_mul_X_pow_eq_monomial,
        Polynomial.coeff_monomial, Polynomial.coeff_monomial]
    simp only [Finsupp.single_apply]
    split_ifs with h
    · subst h; ring
    · ring

/-- Helper: split `∑ i ∈ range (2 * N), f i` into even and odd terms. -/
private lemma sum_range_two_mul_add {α : Type*} [AddCommMonoid α] (N : ℕ) (f : ℕ → α) :
    ∑ i ∈ Finset.range (2 * N), f i =
      (∑ k ∈ Finset.range N, f (2 * k)) + (∑ k ∈ Finset.range N, f (2 * k + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = (2 * N + 1) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        ih, Finset.sum_range_succ, Finset.sum_range_succ]
    abel

/-- Even-part extraction for integer polynomials: if P(-X) = P(X) in ℤ[X], then
    ∃ Q ∈ ℤ[X] such that P(x) = Q(x²) for all x ∈ ℝ. -/
private lemma exists_even_comp_poly (P : ℤ[X]) (heven : P.comp (-X) = P) :
    ∃ Q : ℤ[X], ∀ x : ℝ, aeval x P = aeval (x^2) Q := by
  refine ⟨∑ k ∈ Finset.range (P.natDegree / 2 + 1), C (P.coeff (2 * k)) * X^k, ?_⟩
  intro x
  have hodd : ∀ j : ℕ, j % 2 = 1 → P.coeff j = 0 := by
    intro j hj
    have hcoeff : (P.comp (-X)).coeff j = P.coeff j := by rw [heven]
    rw [coeff_comp_neg_X_ring] at hcoeff
    have hm1 : (-1 : ℤ)^j = -1 := by
      rw [← Nat.div_add_mod j 2, hj, pow_add, pow_mul]; norm_num
    rw [hm1] at hcoeff
    omega
  have hle : P.natDegree + 1 ≤ 2 * (P.natDegree / 2 + 1) := by omega
  have hsumP : aeval x P = ∑ i ∈ Finset.range (2 * (P.natDegree / 2 + 1)), (P.coeff i : ℝ) * x ^ i := by
    rw [Polynomial.aeval_eq_sum_range' (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hle)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp [zsmul_eq_mul]
  rw [hsumP, sum_range_two_mul_add, map_sum]
  have hodd_sum : ∑ k ∈ Finset.range (P.natDegree / 2 + 1), (P.coeff (2 * k + 1) : ℝ) * x ^ (2 * k + 1) = 0 := by
    refine Finset.sum_eq_zero (fun k _ => ?_)
    rw [hodd (2 * k + 1) (by omega), Int.cast_zero, zero_mul]
  rw [hodd_sum, add_zero]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [map_mul (aeval (x^2)), aeval_C, map_pow, aeval_X, ← pow_mul]
  rfl

/-- One-step square-root elimination: for any P ∈ ℤ[X] and c ∈ ℕ, there exists R ∈ ℤ[X]
    such that ∀ x : ℝ, P(x + √c) * P(x - √c) = R(x). -/
private lemma poly_mul_conj_sqrt (P : ℤ[X]) (c : ℕ) :
    ∃ R : ℤ[X], ∀ x : ℝ, aeval (x + Real.sqrt c) P * aeval (x - Real.sqrt c) P = aeval x R := by
  let P_plus : (ℤ[X])[X] := P.map (Polynomial.C : ℤ →+* ℤ[X]) |>.comp (Polynomial.C X + X)
  let P_minus : (ℤ[X])[X] := P.map (Polynomial.C : ℤ →+* ℤ[X]) |>.comp (Polynomial.C X - X)
  let F : (ℤ[X])[X] := P_plus * P_minus
  have hFeven : F.comp (-X) = F := by
    simp only [F, P_plus, P_minus, Polynomial.mul_comp, Polynomial.comp_assoc]
    have h1 : (Polynomial.C X + X : (ℤ[X])[X]).comp (-X) = Polynomial.C X - X := by
      simp [Polynomial.add_comp, Polynomial.C_comp, sub_eq_add_neg]
    have h2 : (Polynomial.C X - X : (ℤ[X])[X]).comp (-X) = Polynomial.C X + X := by
      simp [Polynomial.sub_comp, Polynomial.C_comp, sub_neg_eq_add]
    rw [h1, h2, mul_comm]
  have hFodd : ∀ j : ℕ, j % 2 = 1 → F.coeff j = 0 := by
    intro j hj
    have hcoeff : (F.comp (-X)).coeff j = F.coeff j := by rw [hFeven]
    rw [coeff_comp_neg_X_ring] at hcoeff
    have hm1 : (-1 : ℤ[X])^j = -1 := by
      rw [← Nat.div_add_mod j 2, hj, pow_add, pow_mul]; norm_num
    rw [hm1, neg_one_mul] at hcoeff
    ext n
    have hn : (-F.coeff j).coeff n = (F.coeff j).coeff n := congrArg (fun q => q.coeff n) hcoeff
    simp only [Polynomial.coeff_neg, Polynomial.coeff_zero] at hn ⊢
    omega
  refine ⟨∑ k ∈ Finset.range (F.natDegree / 2 + 1), F.coeff (2 * k) * Polynomial.C ((c : ℤ)^k), ?_⟩
  intro x
  let φ : ℤ[X] →+* ℝ := Polynomial.eval₂RingHom (Int.castRingHom ℝ) x
  have hφ_aeval : ∀ q : ℤ[X], φ q = aeval x q := fun _ => rfl
  have heval_F : Polynomial.eval₂ φ (Real.sqrt c) F =
      aeval (x + Real.sqrt c) P * aeval (x - Real.sqrt c) P := by
    simp only [F, P_plus, P_minus, Polynomial.eval₂_mul, Polynomial.eval₂_comp]
    have hmap : ∀ y : ℝ, Polynomial.eval₂ φ y (P.map (Polynomial.C : ℤ →+* ℤ[X])) = aeval y P := by
      intro y
      rw [Polynomial.eval₂_map, Polynomial.aeval_def]
      congr 1
      ext; simp [φ]
    have hplus : Polynomial.eval₂ φ (Real.sqrt c) (Polynomial.C X + X) = x + Real.sqrt c := by
      simp [φ, Polynomial.eval₂_add, Polynomial.eval₂_C, Polynomial.eval₂_X]
    have hminus : Polynomial.eval₂ φ (Real.sqrt c) (Polynomial.C X - X) = x - Real.sqrt c := by
      simp [φ, Polynomial.eval₂_sub, Polynomial.eval₂_C, Polynomial.eval₂_X]
    rw [hplus, hminus, hmap, hmap]
  rw [← heval_F, Polynomial.eval₂_eq_sum_range]
  have hle : F.natDegree + 1 ≤ 2 * (F.natDegree / 2 + 1) := by omega
  have hext : ∑ i ∈ Finset.range (F.natDegree + 1), φ (F.coeff i) * (Real.sqrt c) ^ i =
      ∑ i ∈ Finset.range (2 * (F.natDegree / 2 + 1)), φ (F.coeff i) * (Real.sqrt c) ^ i := by
    refine Finset.sum_subset (Finset.range_mono hle) (fun i _ hi => ?_)
    rw [Finset.mem_range] at hi
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero, zero_mul]
  rw [hext, sum_range_two_mul_add]
  have hodd_zero : ∑ k ∈ Finset.range (F.natDegree / 2 + 1), φ (F.coeff (2 * k + 1)) * (Real.sqrt c) ^ (2 * k + 1) = 0 := by
    refine Finset.sum_eq_zero (fun k _ => ?_)
    rw [hFodd (2 * k + 1) (by omega), map_zero, zero_mul]
  rw [hodd_zero, add_zero, map_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [hφ_aeval, map_mul (aeval x), aeval_C]
  have hsq : (Real.sqrt c) ^ (2 * k) = ((c : ℤ)^k : ℝ) := by
    rw [pow_mul, Real.sq_sqrt (Nat.cast_nonneg c)]; push_cast; rfl
  rw [hsq]
  simp

/-- Inductive polynomial elimination over m square roots:
    for every P ∈ ℤ[X] and c : Fin m → ℕ, there exists Q ∈ ℤ[X] such that
    ∀ x : ℝ, ∏_{σ : Fin m → Bool} P(x + ∑_i bsign(σ i) √c_i) = Q(x). -/
private theorem poly_prod_sign_sqrt : ∀ (m : ℕ) (c : Fin m → ℕ) (P : ℤ[X]),
    ∃ Q : ℤ[X], ∀ x : ℝ,
      ∏ σ : Fin m → Bool, aeval (x + ∑ i : Fin m, bsign (σ i) * Real.sqrt (c i)) P = aeval x Q
  | 0, _, P => ⟨P, fun x => by simp⟩
  | m + 1, c, P => by
    rcases poly_mul_conj_sqrt P (c 0) with ⟨R, hR⟩
    rcases poly_prod_sign_sqrt m (fun i => c i.succ) R with ⟨Q, hQ⟩
    refine ⟨Q, fun x => ?_⟩
    let e : (Fin (m + 1) → Bool) ≃ Bool × (Fin m → Bool) :=
      { toFun := fun σ => (σ 0, fun i => σ i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun σ => by ext i; refine Fin.cases ?_ ?_ i <;> simp
        right_inv := fun ⟨b, τ⟩ => by ext <;> simp }
    rw [Fintype.prod_equiv e _ (fun p => aeval (x + (bsign p.1 * Real.sqrt (c 0) + ∑ i : Fin m, bsign (p.2 i) * Real.sqrt (c i.succ))) P)
      (fun σ => by simp [e, Fin.sum_univ_succ])]
    rw [Fintype.prod_prod_type, Fintype.prod_bool]
    simp only [bsign, ↓reduceIte, Bool.false_eq_true, one_mul, neg_mul]
    rw [← Finset.prod_mul_distrib]
    have hstep : ∀ τ : Fin m → Bool,
        aeval (x + (Real.sqrt (c 0) + ∑ i : Fin m, (if τ i = true then 1 else -1) * Real.sqrt (c i.succ))) P *
        aeval (x + (-Real.sqrt (c 0) + ∑ i : Fin m, (if τ i = true then 1 else -1) * Real.sqrt (c i.succ))) P =
        aeval (x + ∑ i : Fin m, bsign (τ i) * Real.sqrt (c i.succ)) R := by
      intro τ
      have h1 := hR (x + ∑ i : Fin m, bsign (τ i) * Real.sqrt (c i.succ))
      simp only [bsign] at h1 ⊢
      have heq1 : x + (Real.sqrt (c 0) + ∑ i : Fin m, (if τ i = true then (1:ℝ) else -1) * Real.sqrt (c i.succ)) =
          x + ∑ i : Fin m, (if τ i = true then (1:ℝ) else -1) * Real.sqrt (c i.succ) + Real.sqrt (c 0) := by ring
      have heq2 : x + (-Real.sqrt (c 0) + ∑ i : Fin m, (if τ i = true then (1:ℝ) else -1) * Real.sqrt (c i.succ)) =
          x + ∑ i : Fin m, (if τ i = true then (1:ℝ) else -1) * Real.sqrt (c i.succ) - Real.sqrt (c 0) := by ring
      rw [heq1, heq2, h1]
    simp_rw [hstep]
    exact hQ x

/-- Half-norm of m + 1 square roots (m ≥ 1):
    N_half(c) = ∏_{τ : Fin m → Bool} (√c_0 + ∑_i bsign(τ i) √c_{i+1}) is ALWAYS an integer! -/
theorem all_m_half_norm_is_int (m : ℕ) (hm : 1 ≤ m) (c : Fin (m + 1) → ℕ) :
    ∃ z : ℤ, ∏ τ : Fin m → Bool, (Real.sqrt (c 0) + ∑ i : Fin m, bsign (τ i) * Real.sqrt (c i.succ)) = (z : ℝ) := by
  rcases poly_prod_sign_sqrt m (fun i => c i.succ) X with ⟨Q, hQ⟩
  -- Show Q(-x) = Q(x) for all x : ℝ (hence Q.comp (-X) = Q in ℤ[X]!)
  have hQ_even_real : ∀ x : ℝ, aeval (-x) Q = aeval x Q := by
    intro x
    rw [← hQ (-x), ← hQ x]
    simp only [aeval_X]
    let flip : (Fin m → Bool) ≃ (Fin m → Bool) :=
      { toFun := fun τ i => !(τ i)
        invFun := fun τ i => !(τ i)
        left_inv := fun τ => by ext i; simp
        right_inv := fun τ => by ext i; simp }
    rw [Fintype.prod_equiv flip _ (fun τ => -(x + ∑ i : Fin m, bsign (τ i) * Real.sqrt (c i.succ))) (fun τ => ?_)]
    · rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      have heven2 : Even ((2 : ℕ) ^ m) := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
        exact ⟨2^k, by ring⟩
      rw [heven2.neg_one_pow, one_mul]
    · have hsum_neg : ∑ i : Fin m, bsign (!(τ i)) * Real.sqrt (c i.succ) =
          -(∑ i : Fin m, bsign (τ i) * Real.sqrt (c i.succ)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        cases τ i <;> simp [bsign]
      simp only [flip, Equiv.coe_fn_mk, hsum_neg]; ring
  have hQ_even : Q.comp (-X) = Q := by
    -- Two polynomials in ℤ[X] agreeing on all ℝ are equal!
    have hmap : (Q.comp (-X)).map (Int.castRingHom ℝ) = Q.map (Int.castRingHom ℝ) := by
      apply Polynomial.funext
      intro x
      have h1 : (Q.comp (-X)).eval₂ (Int.castRingHom ℝ) x = aeval (-x) Q := by
        rw [Polynomial.eval₂_comp, Polynomial.eval₂_neg, Polynomial.eval₂_X]; rfl
      rw [Polynomial.eval_map, Polynomial.eval_map, h1, hQ_even_real x]; rfl
    exact Polynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective hmap
  rcases exists_even_comp_poly Q hQ_even with ⟨Q2, hQ2⟩
  refine ⟨Q2.eval (c 0 : ℤ), ?_⟩
  have h1 := hQ (Real.sqrt (c 0))
  simp only [aeval_X] at h1
  rw [h1, hQ2 (Real.sqrt (c 0)), Real.sq_sqrt (Nat.cast_nonneg (c 0))]
  have hcast : ∀ (p : ℤ[X]) (z : ℤ), aeval (z : ℝ) p = ((p.eval z : ℤ) : ℝ) := by
    intro p z
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [map_add, hp, hq]
    | monomial n a => simp [Polynomial.aeval_monomial, Polynomial.eval_monomial]
  simpa using hcast Q2 (c 0 : ℤ)

/-! ### Part 3: Universal All-m Parseval–AM–GM Separation Bound (Beating BFMS Super-Exponentially!) -/

/-- General weighted-uniform AM–GM for a Finset product of non-negative reals:
    ∏_{x ∈ S} f(x) ≤ ( (∑_{x ∈ S} f(x)) / |S| )^|S|. -/
private lemma finset_amgm_prod {α : Type*} (S : Finset α) (hS : S.Nonempty) (f : α → ℝ)
    (hf : ∀ x ∈ S, 0 ≤ f x) :
    ∏ x ∈ S, f x ≤ ((∑ x ∈ S, f x) / (S.card : ℝ)) ^ S.card := by
  have hcard_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  have hsum_w : ∑ _x ∈ S, (1 / (S.card : ℝ)) = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul]; field_simp
  have ham := Real.geom_mean_le_arith_mean_weighted S (fun _ => 1 / (S.card : ℝ)) f
    (fun _ _ => by positivity) hsum_w hf
  have hprod_nn : 0 ≤ ∏ x ∈ S, f x ^ (1 / (S.card : ℝ)) :=
    Finset.prod_nonneg (fun x hx => Real.rpow_nonneg (hf x hx) _)
  have hpow := pow_le_pow_left₀ hprod_nn ham S.card
  have hlhs : (∏ x ∈ S, f x ^ (1 / (S.card : ℝ))) ^ S.card = ∏ x ∈ S, f x := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl (fun x hx => ?_)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hf x hx)]
    have : (1 / (S.card : ℝ)) * (S.card : ℝ) = 1 := by field_simp
    rw [this, Real.rpow_one]
  have hrhs : (∑ x ∈ S, (1 / (S.card : ℝ)) * f x) = (∑ x ∈ S, f x) / (S.card : ℝ) := by
    rw [← Finset.mul_sum]; ring
  rwa [hlhs, hrhs] at hpow

/-- Non-degenerate Parseval–AM–GM bound for m + 1 square roots (m ≥ 1) with general norm floor `B > 0`:
    if `B ≤ |N_half(c)|`, then for any sign vector `v : Fin (m+1) → Bool`,
      `|∑ bsign(v_i) √c_i| ≥ B / (√e · ((m + 1) · n)^((2^m - 1)/2))`. -/
private theorem all_m_nondeg_parseval_of_norm_ge (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (c : Fin (m + 1) → ℕ) (hc : ∀ i, 1 ≤ c i ∧ c i ≤ n)
    (v : Fin (m + 1) → Bool) (B : ℝ)
    (hN_ge : B ≤ |∏ τ : Fin m → Bool, (Real.sqrt (c 0) + ∑ i : Fin m, bsign (τ i) * Real.sqrt (c i.succ))|) :
    B / (Real.sqrt (Real.exp 1) * ((m + 1 : ℝ) * (n : ℝ)) ^ (((2 : ℕ)^m - 1 : ℕ) / 2 : ℝ)) ≤
    |∑ i : Fin (m + 1), bsign (v i) * Real.sqrt (c i)| := by
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hm_pos : (0 : ℝ) < m + 1 := by positivity
  -- Identify the sign vector τ0 : Fin m → Bool corresponding to ±v
  let τ0 : Fin m → Bool := fun i => if v 0 then v i.succ else !(v i.succ)
  have hτ0_abs : |Real.sqrt (c 0) + ∑ i : Fin m, bsign (τ0 i) * Real.sqrt (c i.succ)| =
      |∑ i : Fin (m + 1), bsign (v i) * Real.sqrt (c i)| := by
    rw [Fin.sum_univ_succ]
    cases hv0 : v 0
    · simp only [τ0, hv0, Bool.false_eq_true, ↓reduceIte, bsign, neg_mul, one_mul]
      rw [← abs_neg]; congr 1
      have hneg : ∑ i : Fin m, (if (!(v i.succ)) = true then (1:ℝ) else -1) * Real.sqrt (c i.succ) =
          -(∑ i : Fin m, (if v i.succ = true then (1:ℝ) else -1) * Real.sqrt (c i.succ)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        cases v i.succ <;> simp
      rw [hneg]; ring
    · simp only [τ0, hv0, ↓reduceIte, bsign, one_mul]
  -- Split the product over Finset.univ into τ0 and S := univ.erase τ0
  set S : Finset (Fin m → Bool) := Finset.univ.erase τ0
  have hcardS : S.card = 2^m - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ τ0), Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin]
  have h2m_ge2 : 2 ≤ 2^m := by
    have : 2^1 ≤ 2^m := Nat.pow_le_pow_right (by norm_num) hm
    simpa using this
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  let g : (Fin m → Bool) → ℝ := fun τ => Real.sqrt (c 0) + ∑ i : Fin m, bsign (τ i) * Real.sqrt (c i.succ)
  have hprod_split : |∏ τ : Fin m → Bool, g τ| = |g τ0| * ∏ τ ∈ S, |g τ| := by
    rw [← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ τ0), abs_mul, Finset.abs_prod]
  -- Parseval on g(τ)^2: ∑_{τ ∈ univ} g(τ)^2 = 2^m ∑_i c_i ≤ 2^m * (m + 1) * n
  have hparseval : ∑ τ : Fin m → Bool, (g τ)^2 = (2 : ℝ)^m * ∑ i : Fin (m + 1), (c i : ℝ) := by
    have hp := parseval_half_sign_sum m (fun i => Real.sqrt (c i))
    have hsq : ∀ i : Fin (m + 1), (Real.sqrt (c i))^2 = (c i : ℝ) := fun i => Real.sq_sqrt (Nat.cast_nonneg _)
    simp_rw [hsq] at hp
    exact hp
  have hsum_c : ∑ i : Fin (m + 1), (c i : ℝ) ≤ (m + 1 : ℝ) * (n : ℝ) := by
    calc ∑ i : Fin (m + 1), (c i : ℝ)
        ≤ ∑ _i : Fin (m + 1), (n : ℝ) := Finset.sum_le_sum (fun i _ => by exact_mod_cast (hc i).2)
      _ = (m + 1 : ℝ) * (n : ℝ) := by simp
  have hsumS : ∑ τ ∈ S, (g τ)^2 ≤ (2 : ℝ)^m * ((m + 1 : ℝ) * (n : ℝ)) := by
    have hle : ∑ τ ∈ S, (g τ)^2 ≤ ∑ τ : Fin m → Bool, (g τ)^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => sq_nonneg _)
    calc ∑ τ ∈ S, (g τ)^2 ≤ (2 : ℝ)^m * ∑ i : Fin (m + 1), (c i : ℝ) := by linarith
      _ ≤ (2 : ℝ)^m * ((m + 1 : ℝ) * (n : ℝ)) := by gcongr
  -- AM-GM on S: ∏_{τ ∈ S} g(τ)^2 ≤ ( (2^m / (2^m - 1)) * (m+1) * n )^(2^m - 1) ≤ exp(1) * ((m+1)*n)^(2^m - 1)
  have ham := finset_amgm_prod S hS_ne (fun τ => (g τ)^2) (fun _ _ => sq_nonneg _)
  set M : ℕ := 2^m - 1
  have hM_pos : 0 < M := by omega
  have hMr_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
  have h2m_eq : (2 : ℝ)^m = (M : ℝ) + 1 := by
    have : 2^m = M + 1 := by omega
    exact_mod_cast this
  have hratio : ((2 : ℝ)^m / (M : ℝ)) ^ M ≤ Real.exp 1 := by
    have h1 : (2 : ℝ)^m / (M : ℝ) = 1 + 1 / (M : ℝ) := by rw [h2m_eq]; field_simp
    rw [h1]
    have hexp : 1 + 1 / (M : ℝ) ≤ Real.exp (1 / (M : ℝ)) := by
      have := Real.add_one_le_exp (1 / (M : ℝ)); linarith
    calc (1 + 1 / (M : ℝ)) ^ M ≤ (Real.exp (1 / (M : ℝ))) ^ M := pow_le_pow_left₀ (by positivity) hexp M
      _ = Real.exp ((M : ℝ) * (1 / (M : ℝ))) := (Real.exp_nat_mul _ M).symm
      _ = Real.exp 1 := by congr 1; field_simp
  have hprod_sq : (∏ τ ∈ S, |g τ|)^2 ≤ Real.exp 1 * ((m + 1 : ℝ) * (n : ℝ)) ^ M := by
    set X : ℝ := (m + 1 : ℝ) * (n : ℝ)
    have hX_nn : 0 ≤ X := by positivity
    have hlhs : (∏ τ ∈ S, |g τ|)^2 = ∏ τ ∈ S, (g τ)^2 := by
      rw [← Finset.prod_pow]; refine Finset.prod_congr rfl (fun τ _ => sq_abs _)
    rw [hlhs]
    have havg : (∑ τ ∈ S, (g τ)^2) / (S.card : ℝ) ≤ ((2 : ℝ)^m / (M : ℝ)) * X := by
      have h1 : (∑ τ ∈ S, (g τ)^2) / (M : ℝ) ≤ ((2 : ℝ)^m * X) / (M : ℝ) :=
        div_le_div_of_nonneg_right hsumS (le_of_lt hMr_pos)
      have h2 : ((2 : ℝ)^m * X) / (M : ℝ) = ((2 : ℝ)^m / (M : ℝ)) * X := by ring
      rw [hcardS]; linarith
    have hsum_nn : 0 ≤ (∑ τ ∈ S, (g τ)^2) / (S.card : ℝ) :=
      div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg _)
    have hpow_le : ((∑ τ ∈ S, (g τ)^2) / (S.card : ℝ)) ^ M ≤ (((2 : ℝ)^m / (M : ℝ)) * X) ^ M :=
      pow_le_pow_left₀ hsum_nn havg M
    have hpow_eq : ((∑ τ ∈ S, (g τ)^2) / (S.card : ℝ)) ^ S.card = ((∑ τ ∈ S, (g τ)^2) / (S.card : ℝ)) ^ M :=
      congrArg (fun k => ((∑ τ ∈ S, (g τ)^2) / (S.card : ℝ)) ^ k) hcardS
    calc ∏ τ ∈ S, (g τ)^2 ≤ ((∑ τ ∈ S, (g τ)^2) / (S.card : ℝ)) ^ S.card := ham
      _ = ((∑ τ ∈ S, (g τ)^2) / (S.card : ℝ)) ^ M := hpow_eq
      _ ≤ (((2 : ℝ)^m / (M : ℝ)) * X) ^ M := hpow_le
      _ = ((2 : ℝ)^m / (M : ℝ)) ^ M * X ^ M := mul_pow _ _ M
      _ ≤ Real.exp 1 * X ^ M := mul_le_mul_of_nonneg_right hratio (pow_nonneg hX_nn M)
  -- Take square roots
  have hprod_abs : ∏ τ ∈ S, |g τ| ≤ Real.sqrt (Real.exp 1) * ((m + 1 : ℝ) * (n : ℝ)) ^ ((M : ℝ) / 2) := by
    set A : ℝ := ∏ τ ∈ S, |g τ|
    set B' : ℝ := Real.sqrt (Real.exp 1) * ((m + 1 : ℝ) * (n : ℝ)) ^ ((M : ℝ) / 2)
    have hprod_nn : 0 ≤ A := Finset.prod_nonneg (fun _ _ => abs_nonneg _)
    have hrhs_sq : B' ^ 2 = Real.exp 1 * ((m + 1 : ℝ) * (n : ℝ)) ^ M := by
      simp only [B']
      rw [mul_pow, Real.sq_sqrt (le_of_lt (Real.exp_pos 1)),
          ← Real.rpow_natCast (((m + 1 : ℝ) * (n : ℝ)) ^ ((M : ℝ) / 2)) 2,
          ← Real.rpow_mul (by positivity)]
      have : ((M : ℝ) / 2) * ((2 : ℕ) : ℝ) = (M : ℝ) := by norm_num
      rw [this, Real.rpow_natCast]
    have hnn_rhs : 0 ≤ B' := by positivity
    have hle_sq : A ^ 2 ≤ B' ^ 2 := by rw [hrhs_sq]; exact hprod_sq
    have hsq_le : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a^2 ≤ b^2 → a ≤ b := fun a b ha hb h => by nlinarith
    exact hsq_le A B' hprod_nn hnn_rhs hle_sq
  -- Conclude B ≤ |g τ0| * (√e * ((m+1)*n)^(M/2))
  rw [hprod_split, hτ0_abs] at hN_ge
  rw [div_le_iff₀ (by positivity)]
  calc B ≤ |∑ i : Fin (m + 1), bsign (v i) * Real.sqrt (c i)| * ∏ τ ∈ S, |g τ| := hN_ge
    _ ≤ |∑ i : Fin (m + 1), bsign (v i) * Real.sqrt (c i)| *
        (Real.sqrt (Real.exp 1) * ((m + 1 : ℝ) * (n : ℝ)) ^ ((M : ℝ) / 2)) := by
        exact mul_le_mul_of_nonneg_left hprod_abs (abs_nonneg _)

/-- Non-degenerate Parseval–AM–GM bound for m + 1 square roots (m ≥ 1):
    if N_half(c) ≠ 0, then for any sign vector v : Fin (m+1) → Bool with Δ = ∑ bsign(v_i) √c_i ≠ 0,
      |Δ| ≥ 1 / (√(exp 1) · ((m + 1) · n)^((2^m - 1)/2)).
    (For m + 1 = 2k, (2^m - 1)/2 = 2^(2k-2) - 1/2, cutting the classical half-norm constant
    exponent 2^(2k-1) - 1 of (2k) in half!) -/
private theorem all_m_nondeg_parseval (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (c : Fin (m + 1) → ℕ) (hc : ∀ i, 1 ≤ c i ∧ c i ≤ n)
    (v : Fin (m + 1) → Bool)
    (hN_ne : ∏ τ : Fin m → Bool, (Real.sqrt (c 0) + ∑ i : Fin m, bsign (τ i) * Real.sqrt (c i.succ)) ≠ 0) :
    1 / (Real.sqrt (Real.exp 1) * ((m + 1 : ℝ) * (n : ℝ)) ^ (((2 : ℕ)^m - 1 : ℕ) / 2 : ℝ)) ≤
    |∑ i : Fin (m + 1), bsign (v i) * Real.sqrt (c i)| := by
  rcases all_m_half_norm_is_int m hm c with ⟨zInt, hzInt⟩
  have hz_ne : zInt ≠ 0 := by intro h; apply hN_ne; rw [hzInt, h]; simp
  have hN_ge1 : (1 : ℝ) ≤ |∏ τ : Fin m → Bool, (Real.sqrt (c 0) + ∑ i : Fin m, bsign (τ i) * Real.sqrt (c i.succ))| := by
    rw [hzInt]; exact_mod_cast Int.one_le_abs hz_ne
  exact all_m_nondeg_parseval_of_norm_ge m n hm hn c hc v 1 hN_ge1

/-- Strong-induction All-m Parseval–AM–GM Lower Bound (handles ALL degenerate cases N_half = 0 via
    universal Hamming-distance halving!).
    For EVERY m ≥ 1, n ≥ 1, c : Fin m → ℕ (1 ≤ c_i ≤ n), and v : Fin m → Bool with ∑ bsign(v_i) √c_i ≠ 0:
      |∑ bsign(v_i) √c_i| ≥ 1 / (√e · m^((2^(m-1) - 1)/2) · n^((2^(m-1) - 1)/2)). -/
theorem all_m_parseval_lower_bound : ∀ (m : ℕ), 1 ≤ m →
    ∀ (n : ℕ), 1 ≤ n →
    ∀ (c : Fin m → ℕ), (∀ i, 1 ≤ c i ∧ c i ≤ n) →
    ∀ (v : Fin m → Bool),
      (∑ i : Fin m, bsign (v i) * Real.sqrt (c i)) ≠ 0 →
      1 / (Real.sqrt (Real.exp 1) * ((m : ℝ) * (n : ℝ)) ^ (((2 : ℕ)^(m - 1) - 1 : ℕ) / 2 : ℝ)) ≤
      |∑ i : Fin m, bsign (v i) * Real.sqrt (c i)| := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm n hn c hc v hne
    by_cases hm1 : m = 1
    · subst hm1
      have h0 : 1 ≤ c 0 := (hc 0).1
      have hge1 : (1 : ℝ) ≤ Real.sqrt (c 0) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast h0)
      have hsum : |∑ i : Fin 1, bsign (v i) * Real.sqrt (c i)| = Real.sqrt (c 0) := by
        simp only [Fin.sum_univ_one, bsign]; cases v 0 <;> simp [abs_of_nonneg (Real.sqrt_nonneg _)]
      rw [hsum]
      simp only [Nat.sub_self, pow_zero, Nat.cast_zero, zero_div, Real.rpow_zero, mul_one]
      have he1 : (1 : ℝ) ≤ Real.sqrt (Real.exp 1) :=
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (Real.exp 1) := Real.sqrt_le_sqrt (by linarith [Real.add_one_le_exp (1 : ℝ)])
      have hdiv1 : 1 / Real.sqrt (Real.exp 1) ≤ 1 := (div_le_one (by positivity)).mpr he1
      exact le_trans hdiv1 hge1
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      have hk1 : 1 ≤ k := by omega
      simp only [Nat.add_sub_cancel]
      by_cases hN0 : ∏ τ : Fin k → Bool, (Real.sqrt (c 0) + ∑ i : Fin k, bsign (τ i) * Real.sqrt (c i.succ)) = 0
      · -- Degenerate: some conjugate σ · z = 0! Apply universal Hamming halving:
        -- pick the smaller of {i | v i ≠ σ i} and {i | v i = σ i}, size r ≤ (k+1)/2 < k + 1!
        rw [Finset.prod_eq_zero_iff] at hN0
        rcases hN0 with ⟨τ, _, hτ0⟩
        let σ : Fin (k + 1) → Bool := Fin.cons true τ
        have hσ0 : ∑ i : Fin (k + 1), bsign (σ i) * Real.sqrt (c i) = 0 := by
          rw [Fin.sum_univ_succ]
          simp only [σ, Fin.cons_zero, Fin.cons_succ]
          rw [show bsign true = 1 from rfl, one_mul]
          exact hτ0
        set S1 : Finset (Fin (k + 1)) := Finset.univ.filter (fun i => v i ≠ σ i)
        set S2 : Finset (Fin (k + 1)) := Finset.univ.filter (fun i => v i = σ i)
        have hsum1 : ∑ i : Fin (k + 1), bsign (v i) * Real.sqrt (c i) =
            2 * ∑ i ∈ S1, bsign (v i) * Real.sqrt (c i) := by
          have hsub : ∑ i : Fin (k + 1), bsign (v i) * Real.sqrt (c i) -
              ∑ i : Fin (k + 1), bsign (σ i) * Real.sqrt (c i) =
              2 * ∑ i ∈ S1, bsign (v i) * Real.sqrt (c i) := by
            rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_filter]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            cases hv : v i <;> cases hσ : σ i <;> simp [bsign] <;> ring
          linarith
        have hsum2 : ∑ i : Fin (k + 1), bsign (v i) * Real.sqrt (c i) =
            2 * ∑ i ∈ S2, bsign (v i) * Real.sqrt (c i) := by
          have hadd : ∑ i : Fin (k + 1), bsign (v i) * Real.sqrt (c i) +
              ∑ i : Fin (k + 1), bsign (σ i) * Real.sqrt (c i) =
              2 * ∑ i ∈ S2, bsign (v i) * Real.sqrt (c i) := by
            rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_filter]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            cases hv : v i <;> cases hσ : σ i <;> simp [bsign] <;> ring
          linarith
        have hcard_sum : S1.card + S2.card = k + 1 := by
          have hdisj : Disjoint S1 S2 := by
            rw [Finset.disjoint_left]; intro i h1 h2
            simp only [S1, S2, Finset.mem_filter] at h1 h2; exact h1.2 h2.2
          have hunion : S1 ∪ S2 = Finset.univ := by
            ext i; simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
            exact iff_true_intro (ne_or_eq (v i) (σ i))
          rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
        -- Choose S ∈ {S1, S2} with S.card < k + 1
        have hchoose : ∃ S : Finset (Fin (k + 1)), S.card < k + 1 ∧
            ∑ i : Fin (k + 1), bsign (v i) * Real.sqrt (c i) = 2 * ∑ i ∈ S, bsign (v i) * Real.sqrt (c i) := by
          by_cases h1 : S1.card < k + 1
          · exact ⟨S1, h1, hsum1⟩
          · exact ⟨S2, by omega, hsum2⟩
        rcases hchoose with ⟨S, hS_lt, hS_eq⟩
        have hS_ne : S.Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          apply hne; rw [hS_eq, hempty]; simp
        have hS_pos : 1 ≤ S.card := hS_ne.card_pos
        -- Reindex S via Fin S.card ≃ S
        let eS : Fin S.card ≃ {i : Fin (k + 1) // i ∈ S} := (Fintype.equivFinOfCardEq (by simp)).symm
        let c' : Fin S.card → ℕ := fun j => c (eS j).1
        let v' : Fin S.card → Bool := fun j => v (eS j).1
        have hsum_reidx : ∑ j : Fin S.card, bsign (v' j) * Real.sqrt (c' j) =
            ∑ i ∈ S, bsign (v i) * Real.sqrt (c i) := by
          rw [← Finset.sum_attach S]
          exact Fintype.sum_equiv eS _ _ (fun _ => rfl)
        have hne' : ∑ j : Fin S.card, bsign (v' j) * Real.sqrt (c' j) ≠ 0 := by
          intro h; apply hne; rw [hS_eq, ← hsum_reidx, h, mul_zero]
        have hih := ih S.card hS_lt hS_pos n hn c' (fun j => hc (eS j).1) v' hne'
        rw [hS_eq, ← hsum_reidx, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
        have hmono_den : Real.sqrt (Real.exp 1) * ((S.card : ℝ) * (n : ℝ)) ^ (((2 : ℕ)^(S.card - 1) - 1 : ℕ) / 2 : ℝ) ≤
            Real.sqrt (Real.exp 1) * (((k + 1 : ℕ) : ℝ) * (n : ℝ)) ^ (((2 : ℕ)^k - 1 : ℕ) / 2 : ℝ) := by
          have h1le : (1 : ℝ) ≤ (S.card : ℝ) * (n : ℝ) := by
            have h1s : (1 : ℝ) ≤ S.card := by exact_mod_cast hS_pos
            have h1n : (1 : ℝ) ≤ n := by exact_mod_cast hn
            nlinarith
          have hbase_le : (S.card : ℝ) * (n : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * (n : ℝ) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast le_of_lt hS_lt) (Nat.cast_nonneg n)
          have hexp_le : (((2 : ℕ)^(S.card - 1) - 1 : ℕ) / 2 : ℝ) ≤ (((2 : ℕ)^k - 1 : ℕ) / 2 : ℝ) := by
            have hpow : 2^(S.card - 1) ≤ 2^k := Nat.pow_le_pow_right (by norm_num) (by omega)
            have hsub : 2^(S.card - 1) - 1 ≤ 2^k - 1 := Nat.sub_le_sub_right hpow 1
            have hr : ((2^(S.card - 1) - 1 : ℕ) : ℝ) ≤ ((2^k - 1 : ℕ) : ℝ) := by exact_mod_cast hsub
            linarith
          have h1 : ((S.card : ℝ) * (n : ℝ)) ^ (((2 : ℕ)^(S.card - 1) - 1 : ℕ) / 2 : ℝ) ≤
              (((k + 1 : ℕ) : ℝ) * (n : ℝ)) ^ (((2 : ℕ)^(S.card - 1) - 1 : ℕ) / 2 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hbase_le (by positivity)
          have h2 : (((k + 1 : ℕ) : ℝ) * (n : ℝ)) ^ (((2 : ℕ)^(S.card - 1) - 1 : ℕ) / 2 : ℝ) ≤
              (((k + 1 : ℕ) : ℝ) * (n : ℝ)) ^ (((2 : ℕ)^k - 1 : ℕ) / 2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (le_trans h1le hbase_le) hexp_le
          exact mul_le_mul_of_nonneg_left (le_trans h1 h2) (Real.sqrt_nonneg _)
        have hinv : 1 / (Real.sqrt (Real.exp 1) * (((k + 1 : ℕ) : ℝ) * (n : ℝ)) ^ (((2 : ℕ)^k - 1 : ℕ) / 2 : ℝ)) ≤
            1 / (Real.sqrt (Real.exp 1) * ((S.card : ℝ) * (n : ℝ)) ^ (((2 : ℕ)^(S.card - 1) - 1 : ℕ) / 2 : ℝ)) :=
          one_div_le_one_div_of_le (by positivity) hmono_den
        have hpos_ih : 0 ≤ 1 / (Real.sqrt (Real.exp 1) * ((S.card : ℝ) * (n : ℝ)) ^ (((2 : ℕ)^(S.card - 1) - 1 : ℕ) / 2 : ℝ)) := by
          positivity
        linarith
      · -- Non-degenerate: apply Parseval–AM–GM directly!
        have hres := all_m_nondeg_parseval k n hk1 hn c hc v hN0
        simpa [Nat.cast_add, Nat.cast_one] using hres

/-- GRAND THEOREM 2A (Universal All-k Parseval–AM–GM Separation Bound for Sum-of-Square-Roots):
    For EVERY k ≥ 2, EVERY n ≥ 1, and all a, b : Fin k → ℕ with 1 ≤ a_i, b_j ≤ n and
    ∑ √a_i ≠ ∑ √b_j,
      |∑ √a_i - ∑ √b_j| ≥ (1 / √e) · (2k)^(-(2^(2k-2) - 1/2)) · n^(-(2^(2k-2) - 1/2))
                        = (1 / √e) · (2k · n)^(-(2^(2k-1) - 1)/2),
    cutting the constant exponent of (2k) in the classical half-norm / BFMS bound
    (2k)^(-(2^(2k-1) - 1)) · n^(-(2^(2k-2) - 1/2)) in half and yielding a doubly-exponential
    improvement factor (2k)^(2^(2k-2) - 1/2) / √e for EVERY k ≥ 2. -/
theorem all_k_parseval_lower_bound (k n : ℕ) (hk : 2 ≤ k) (hn : 1 ≤ n)
    (a b : Fin k → ℕ)
    (ha : ∀ i, 1 ≤ a i ∧ a i ≤ n) (hb : ∀ j, 1 ≤ b j ∧ b j ≤ n)
    (hne : (∑ i : Fin k, Real.sqrt (a i)) - (∑ j : Fin k, Real.sqrt (b j)) ≠ 0) :
    1 / (Real.sqrt (Real.exp 1) * ((2 * k : ℝ) * (n : ℝ)) ^ (((2 : ℕ)^(2 * k - 1) - 1 : ℕ) / 2 : ℝ)) ≤
    |(∑ i : Fin k, Real.sqrt (a i)) - (∑ j : Fin k, Real.sqrt (b j))| := by
  let e : Fin (2 * k) ≃ Fin k ⊕ Fin k :=
    (finCongr (by omega : 2 * k = k + k)).trans finSumFinEquiv.symm
  let c : Fin (2 * k) → ℕ := fun i => Sum.elim a b (e i)
  let v : Fin (2 * k) → Bool := fun i => Sum.elim (fun _ => true) (fun _ => false) (e i)
  have hsum : ∑ i : Fin (2 * k), bsign (v i) * Real.sqrt (c i) =
      (∑ i : Fin k, Real.sqrt (a i)) - (∑ j : Fin k, Real.sqrt (b j)) := by
    rw [Fintype.sum_equiv e _ (fun s => bsign (Sum.elim (fun _ => true) (fun _ => false) s) * Real.sqrt ((Sum.elim a b s : ℕ) : ℝ))
      (fun i => rfl)]
    rw [Fintype.sum_sum_type]
    simp [bsign, sub_eq_add_neg]
  have hc : ∀ i : Fin (2 * k), 1 ≤ c i ∧ c i ≤ n := by
    intro i; simp only [c]
    cases h : e i with
    | inl j => exact ha j
    | inr j => exact hb j
  have hres := all_m_parseval_lower_bound (2 * k) (by omega) n hn c hc v (by rw [hsum]; exact hne)
  rw [hsum] at hres
  simpa [Nat.cast_mul, Nat.cast_ofNat] using hres

/-! ### Part 4: Universal All-k Even-Parity 2^(2^(2k-2))-Divisibility & Boost -/

private lemma two_dvd_of_two_dvd_pow : ∀ (d : ℕ) (z : ℤ), (2 : ℤ) ∣ z ^ d → 1 ≤ d → (2 : ℤ) ∣ z
  | 0, _, _, hd => by omega
  | d + 1, z, hdvd, _ => by
    have hmod : (z ^ (d + 1)) % 2 = 0 := Int.emod_eq_zero_of_dvd hdvd
    by_cases hz : z % 2 = 0
    · exact Int.dvd_of_emod_eq_zero hz
    · exfalso
      have hz1 : z % 2 = 1 := by omega
      have hpow1 : ∀ r : ℕ, (z ^ r) % 2 = 1 := by
        intro r; induction r with
        | zero => simp
        | succ r ih => rw [pow_succ, Int.mul_emod, ih, hz1]; norm_num
      have := hpow1 (d + 1)
      omega

/-- If `W ∈ ℝ` is integral over `ℤ` and `2^k * W = z` for `z ∈ ℤ`, then `2^k ∣ z`. -/
private lemma dvd_of_isIntegral_mul_two_pow : ∀ (k : ℕ) (z : ℤ) (W : ℝ),
    IsIntegral ℤ W → (2 : ℝ) ^ k * W = (z : ℝ) → (2 : ℤ) ^ k ∣ z
  | 0, z, _, _, _ => by simp
  | k + 1, z, W, hW, heq => by
    rcases hW with ⟨p, hp_monic, hp_eval⟩
    set d := p.natDegree
    have hd_pos : 1 ≤ d := by
      by_contra h0
      have hd0 : p.natDegree = 0 := by omega
      have hp1 : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hp_monic hd0
      rw [hp1, Polynomial.eval₂_one] at hp_eval
      norm_num at hp_eval
    -- Multiply `eval₂ (Int.castRingHom ℝ) W p = 0` by `2^((k+1)*d)` to show `2 ∣ z^d`, hence `2 ∣ z`
    have hsum_zero : ∑ i ∈ Finset.range (d + 1), (p.coeff i : ℝ) * W ^ i = 0 := by
      have := Polynomial.eval₂_eq_sum_range (f := algebraMap ℤ ℝ) (x := W) (p := p)
      simpa [d] using this.symm.trans hp_eval
    have hmul_zero : ∑ i ∈ Finset.range (d + 1),
        (p.coeff i : ℝ) * ((2 : ℝ) ^ (k + 1) * W) ^ i * (2 : ℝ) ^ ((k + 1) * (d - i)) = 0 := by
      have h0 : (2 : ℝ) ^ ((k + 1) * d) * ∑ i ∈ Finset.range (d + 1), (p.coeff i : ℝ) * W ^ i = 0 := by
        rw [hsum_zero, mul_zero]
      rw [Finset.mul_sum] at h0
      rw [← h0]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [mul_pow, ← pow_mul]
      have hpow_add : (k + 1) * i + (k + 1) * (d - i) = (k + 1) * d := by
        rw [← Nat.mul_add, Nat.add_sub_of_le hid]
      calc (p.coeff i : ℝ) * ((2 : ℝ) ^ ((k + 1) * i) * W ^ i) * (2 : ℝ) ^ ((k + 1) * (d - i))
          = ((2 : ℝ) ^ ((k + 1) * i) * (2 : ℝ) ^ ((k + 1) * (d - i))) * ((p.coeff i : ℝ) * W ^ i) := by ring
        _ = (2 : ℝ) ^ ((k + 1) * d) * ((p.coeff i : ℝ) * W ^ i) := by rw [← pow_add, hpow_add]
    simp_rw [heq] at hmul_zero
    have hint_zero : ∑ i ∈ Finset.range (d + 1),
        p.coeff i * z ^ i * (2 : ℤ) ^ ((k + 1) * (d - i)) = 0 := by
      apply Int.cast_injective (α := ℝ)
      push_cast
      exact hmul_zero
    rw [Finset.sum_range_succ, hp_monic.coeff_natDegree, one_mul, Nat.sub_self, mul_zero, pow_zero, mul_one] at hint_zero
    have hdvd_sum : (2 : ℤ) ∣ ∑ i ∈ Finset.range d, p.coeff i * z ^ i * (2 : ℤ) ^ ((k + 1) * (d - i)) := by
      refine Finset.dvd_sum (fun i hi => ?_)
      have hid : i < d := Finset.mem_range.mp hi
      have hexp : 1 ≤ (k + 1) * (d - i) := by
        have h1 : 1 ≤ d - i := by omega
        have h2 : 1 ≤ k + 1 := by omega
        exact Nat.mul_le_mul h2 h1
      exact dvd_mul_of_dvd_right (dvd_pow_self (2 : ℤ) (by omega)) _
    have h2_zd : (2 : ℤ) ∣ z ^ d := by
      rcases hdvd_sum with ⟨q, hq⟩
      exact ⟨-q, by linarith⟩
    have h2_z : (2 : ℤ) ∣ z := two_dvd_of_two_dvd_pow d z h2_zd hd_pos
    rcases h2_z with ⟨z', rfl⟩
    have heq' : (2 : ℝ) ^ k * W = (z' : ℝ) := by
      have hpow : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by ring
      rw [hpow] at heq
      push_cast at heq
      linarith
    have hih := dvd_of_isIntegral_mul_two_pow k z' W ⟨p, hp_monic, hp_eval⟩ heq'
    rcases hih with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    rw [hq]; ring

private lemma dvd_of_sq_dvd_two_pow : ∀ (D : ℕ) (z : ℤ), (2 : ℤ) ^ (2 * D) ∣ z ^ 2 → (2 : ℤ) ^ D ∣ z
  | 0, z, _ => by simp
  | D + 1, z, h => by
    have h2_z2 : (2 : ℤ) ∣ z ^ 2 := dvd_trans (dvd_pow_self (2 : ℤ) (by omega)) h
    have h2_z : (2 : ℤ) ∣ z := two_dvd_of_two_dvd_pow 2 z h2_z2 (by norm_num)
    rcases h2_z with ⟨z', rfl⟩
    have h' : (2 : ℤ) ^ (2 * D) ∣ z' ^ 2 := by
      rcases h with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      have hpow : (2 : ℤ) ^ (2 * (D + 1)) = 4 * (2 : ℤ) ^ (2 * D) := by ring
      rw [hpow] at hq
      linarith [show (2 * z') ^ 2 = 4 * z' ^ 2 by ring]
    rcases dvd_of_sq_dvd_two_pow D z' h' with ⟨q, hq⟩
    exact ⟨q, by rw [hq]; ring⟩

private lemma isIntegral_sqrt_nat (c : ℕ) : IsIntegral ℤ (Real.sqrt c) := by
  refine ⟨X ^ 2 - C (c : ℤ), Polynomial.monic_X_pow_sub_C (c : ℤ) (by norm_num), ?_⟩
  simp [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
        Real.sq_sqrt (Nat.cast_nonneg c)]

private lemma isIntegral_bsign (b : Bool) : IsIntegral ℤ (bsign b) := by
  cases b
  · exact IsIntegral.neg isIntegral_one
  · exact isIntegral_one

private lemma exists_sq_eq_sum_sq_add_two_mul_integral :
    ∀ (N : ℕ) (f : Fin N → ℝ), (∀ i, IsIntegral ℤ (f i)) →
    ∃ α : ℝ, IsIntegral ℤ α ∧ (∑ i : Fin N, f i)^2 = (∑ i : Fin N, (f i)^2) + 2 * α
  | 0, _, _ => ⟨0, isIntegral_zero, by simp⟩
  | N + 1, f, hf => by
    rcases exists_sq_eq_sum_sq_add_two_mul_integral N (fun i => f i.succ) (fun i => hf i.succ) with ⟨α, hα, hsq⟩
    refine ⟨α + f 0 * ∑ i : Fin N, f i.succ, ?_, ?_⟩
    · exact hα.add ((hf 0).mul (IsIntegral.sum _ fun i _ => hf i.succ))
    · rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      linarith [show (f 0 + ∑ i : Fin N, f i.succ)^2 =
          (f 0)^2 + (∑ i : Fin N, f i.succ)^2 + 2 * (f 0 * ∑ i : Fin N, f i.succ) by ring]

private lemma isIntegral_finset_prod {ι : Type*} [DecidableEq ι] (S : Finset ι) (w : ι → ℝ)
    (hw : ∀ x ∈ S, IsIntegral ℤ (w x)) : IsIntegral ℤ (∏ x ∈ S, w x) := by
  induction S using Finset.induction_on with
  | empty => simpa using (isIntegral_one : IsIntegral ℤ (1 : ℝ))
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hw a (Finset.mem_insert_self a s)).mul
      (ih (fun x hx => hw x (Finset.mem_insert_of_mem hx)))

/-- **Universal Even-Parity 2-Adic Norm Divisibility**:
    For ANY finite family `S` of `2 * D` sign vectors on `N` square roots `√c_i` whose radicands
    have even sum `∑ c_i ≡ 0 (mod 2)`, if the product `∏_{x ∈ S} (∑_i bsign(σ x i) √c_i)` equals
    an integer `z ∈ ℤ`, then `2^D ∣ z`!
    - Applied to the half-norm (`|S| = 2^(2k-1)`): gives `2^(2^(2k-2)) ∣ N_half` (`16` for `k=2`, `65536` for `k=3`, `2^64` for `k=4`).
    - Applied to the quarter-norm (`|S| = 2^(2k-2)`): gives `2^(2^(2k-3)) ∣ Q_π` (`256` for `k=3`, `2^32` for `k=4`). -/
theorem prod_signed_sqrt_even_sum_div {ι : Type*} [DecidableEq ι] (S : Finset ι) (N D : ℕ)
    (hcard : S.card = 2 * D)
    (c : Fin N → ℕ) (heven : Even (∑ i : Fin N, c i))
    (σ : ι → Fin N → Bool)
    (z : ℤ)
    (hz : ∏ x ∈ S, (∑ i : Fin N, bsign (σ x i) * Real.sqrt (c i)) = (z : ℝ)) :
    (2 : ℤ) ^ D ∣ z := by
  rcases heven with ⟨s, hs⟩
  have hfactor : ∀ x : ι, ∃ w : ℝ, IsIntegral ℤ w ∧
      (∑ i : Fin N, bsign (σ x i) * Real.sqrt (c i))^2 = 2 * w := by
    intro x
    rcases exists_sq_eq_sum_sq_add_two_mul_integral N (fun i => bsign (σ x i) * Real.sqrt (c i))
        (fun i => (isIntegral_bsign (σ x i)).mul (isIntegral_sqrt_nat (c i))) with ⟨α, hα, hsq⟩
    refine ⟨(s : ℝ) + α, (isIntegral_natCast s).add hα, ?_⟩
    have hsum_sq : ∑ i : Fin N, (bsign (σ x i) * Real.sqrt (c i))^2 = 2 * (s : ℝ) := by
      have hterm : ∀ i : Fin N, (bsign (σ x i) * Real.sqrt (c i))^2 = (c i : ℝ) := by
        intro i
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        cases σ x i <;> simp [bsign]
      simp_rw [hterm]
      have hcast : (∑ i : Fin N, (c i : ℝ)) = ((∑ i : Fin N, c i : ℕ) : ℝ) := by push_cast; rfl
      rw [hcast, hs]; push_cast; ring
    linarith
  choose w hw_int hw_eq using hfactor
  have hW_int : IsIntegral ℤ (∏ x ∈ S, w x) := isIntegral_finset_prod S w (fun x _ => hw_int x)
  have hsq_eq : (2 : ℝ) ^ (2 * D) * (∏ x ∈ S, w x) = ((z ^ 2 : ℤ) : ℝ) := by
    have hz2 : ((z ^ 2 : ℤ) : ℝ) = (∏ x ∈ S, (∑ i : Fin N, bsign (σ x i) * Real.sqrt (c i))) ^ 2 := by
      push_cast; rw [hz]
    rw [hz2, ← Finset.prod_pow]
    simp_rw [hw_eq]
    rw [Finset.prod_mul_distrib, Finset.prod_const, hcard]
  have hdvd2 : (2 : ℤ) ^ (2 * D) ∣ z ^ 2 :=
    dvd_of_isIntegral_mul_two_pow (2 * D) (z ^ 2) (∏ x ∈ S, w x) hW_int hsq_eq
  exact dvd_of_sq_dvd_two_pow D z hdvd2

/-- **Universal All-m Even-Parity Half-Norm Divisibility**:
    For every `m ≥ 1` and `c : Fin (m + 1) → ℕ` with even sum `∑ c_i ≡ 0 (mod 2)`,
    `2^(2^(m - 1))` divides the integer half-norm `N_half(c)`. -/
theorem all_m_even_parity_half_norm_div (m : ℕ) (hm : 1 ≤ m) (c : Fin (m + 1) → ℕ)
    (heven : Even (∑ i : Fin (m + 1), c i)) :
    ∃ z : ℤ,
      ∏ τ : Fin m → Bool, (Real.sqrt (c 0) + ∑ i : Fin m, bsign (τ i) * Real.sqrt (c i.succ)) =
      (2 : ℝ) ^ (2 ^ (m - 1)) * (z : ℝ) := by
  rcases all_m_half_norm_is_int m hm c with ⟨z0, hz0⟩
  let σ : (Fin m → Bool) → Fin (m + 1) → Bool := fun τ => Fin.cons true τ
  have hprod_eq : ∏ τ : Fin m → Bool, (∑ i : Fin (m + 1), bsign (σ τ i) * Real.sqrt (c i)) = (z0 : ℝ) := by
    rw [← hz0]
    refine Finset.prod_congr rfl (fun τ _ => ?_)
    rw [Fin.sum_univ_succ]
    simp [σ, bsign]
  have hcard : (Finset.univ : Finset (Fin m → Bool)).card = 2 * 2 ^ (m - 1) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
    simp [pow_succ, mul_comm]
  have hdvd : (2 : ℤ) ^ (2 ^ (m - 1)) ∣ z0 :=
    prod_signed_sqrt_even_sum_div Finset.univ (m + 1) (2 ^ (m - 1)) hcard c heven σ z0 hprod_eq
  rcases hdvd with ⟨z, rfl⟩
  refine ⟨z, ?_⟩
  rw [hz0]; push_cast; ring

/-- Helper: `2^(2^(M - 1)) / ((2 * K * n)^((2^M - 1)/2)) = √2 / ((K * n)^((2^M - 1)/2))`
    for `M ≥ 1` and `K, n > 0`. -/
lemma two_pow_even_cancel (M : ℕ) (hM : 1 ≤ M) (X : ℝ) (hX : 0 < X) :
    (2 : ℝ) ^ (2 ^ (M - 1)) / (Real.sqrt (Real.exp 1) * (2 * X) ^ (((2 : ℕ)^M - 1 : ℕ) / 2 : ℝ)) =
    Real.sqrt 2 / (Real.sqrt (Real.exp 1) * X ^ (((2 : ℕ)^M - 1 : ℕ) / 2 : ℝ)) := by
  have he : 0 < Real.sqrt (Real.exp 1) := Real.sqrt_pos.mpr (Real.exp_pos 1)
  have hXpow : 0 < X ^ (((2 : ℕ)^M - 1 : ℕ) / 2 : ℝ) := Real.rpow_pos_of_pos hX _
  have hsplit : (2 * X) ^ (((2 : ℕ)^M - 1 : ℕ) / 2 : ℝ) =
      (2 : ℝ) ^ (((2 : ℕ)^M - 1 : ℕ) / 2 : ℝ) * X ^ (((2 : ℕ)^M - 1 : ℕ) / 2 : ℝ) :=
    Real.mul_rpow (by norm_num) (le_of_lt hX)
  have h2pow : (2 : ℝ) ^ (2 ^ (M - 1)) =
      Real.sqrt 2 * (2 : ℝ) ^ (((2 : ℕ)^M - 1 : ℕ) / 2 : ℝ) := by
    have h2M : 2 ^ M = 2 * 2 ^ (M - 1) := by
      obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hM
      simp [pow_succ, mul_comm]
    have h1le : 1 ≤ 2 ^ M := Nat.one_le_pow M 2 (by norm_num)
    have hexp_eq : (1 / 2 : ℝ) + (((2 : ℕ)^M - 1 : ℕ) / 2 : ℝ) = ((2 ^ (M - 1) : ℕ) : ℝ) := by
      have hcast : (((2 : ℕ)^M - 1 : ℕ) : ℝ) = (2 : ℝ) * ((2 ^ (M - 1) : ℕ) : ℝ) - 1 := by
        have : (2 : ℕ)^M - 1 + 1 = 2 * 2 ^ (M - 1) := by omega
        have hr : (((2 : ℕ)^M - 1 : ℕ) : ℝ) + 1 = 2 * ((2 ^ (M - 1) : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      rw [hcast]; ring
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), hexp_eq, Real.rpow_natCast]
  rw [hsplit, h2pow]
  have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ (((2 : ℕ)^M - 1 : ℕ) / 2 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  field_simp [ne_of_gt he, ne_of_gt hXpow, ne_of_gt h2r_pos]

/-- **GRAND THEOREM 2B (Universal All-k Even-Parity Parseval–AM–GM Boost)**:
    For EVERY `k ≥ 2`, EVERY `n ≥ 1`, and `a, b : Fin k → ℕ` (`1 ≤ a_i, b_j ≤ n`) with
    `∑ a_i ≡ ∑ b_j (mod 2)` and `Δ = ∑ √a_i - ∑ √b_j ≠ 0`:
      `|Δ| ≥ 2^(2^(2k-2)) / (√e · (2k · n)^(2^(2k-2) - 1/2)) = √(2/e) · (k · n)^(-(2^(2k-2) - 1/2))`,
    beating the classical half-norm / BFMS bound by `√(2/e) · (4k)^(2^(2k-2) - 1/2)`! -/
theorem all_k_parseval_even_parity_lower_bound (k n : ℕ) (hk : 2 ≤ k) (hn : 1 ≤ n)
    (a b : Fin k → ℕ)
    (ha : ∀ i, 1 ≤ a i ∧ a i ≤ n) (hb : ∀ j, 1 ≤ b j ∧ b j ≤ n)
    (hpar : (∑ i : Fin k, a i) % 2 = (∑ j : Fin k, b j) % 2)
    (hne : (∑ i : Fin k, Real.sqrt (a i)) - (∑ j : Fin k, Real.sqrt (b j)) ≠ 0) :
    Real.sqrt 2 / (Real.sqrt (Real.exp 1) * ((k : ℝ) * (n : ℝ)) ^ (((2 : ℕ)^(2 * k - 1) - 1 : ℕ) / 2 : ℝ)) ≤
    |(∑ i : Fin k, Real.sqrt (a i)) - (∑ j : Fin k, Real.sqrt (b j))| := by
  let e : Fin (2 * k) ≃ Fin k ⊕ Fin k :=
    (finCongr (by omega : 2 * k = k + k)).trans finSumFinEquiv.symm
  let c : Fin (2 * k) → ℕ := fun i => Sum.elim a b (e i)
  let v : Fin (2 * k) → Bool := fun i => Sum.elim (fun _ => true) (fun _ => false) (e i)
  have hsum : ∑ i : Fin (2 * k), bsign (v i) * Real.sqrt (c i) =
      (∑ i : Fin k, Real.sqrt (a i)) - (∑ j : Fin k, Real.sqrt (b j)) := by
    rw [Fintype.sum_equiv e _ (fun s => bsign (Sum.elim (fun _ => true) (fun _ => false) s) * Real.sqrt ((Sum.elim a b s : ℕ) : ℝ))
      (fun i => rfl)]
    rw [Fintype.sum_sum_type]
    simp [bsign, sub_eq_add_neg]
  have hc : ∀ i : Fin (2 * k), 1 ≤ c i ∧ c i ≤ n := by
    intro i; simp only [c]; cases h : e i with | inl j => exact ha j | inr j => exact hb j
  have heven : Even (∑ i : Fin (2 * k), c i) := by
    have hsum_c : ∑ i : Fin (2 * k), c i = (∑ i : Fin k, a i) + (∑ j : Fin k, b j) := by
      rw [Fintype.sum_equiv e _ (fun s => Sum.elim a b s) (fun i => rfl), Fintype.sum_sum_type]
      simp
    rw [hsum_c, Nat.even_iff]
    omega
  -- Reindex `Fin (2 * k)` as `Fin ((2 * k - 1) + 1)`
  set m : ℕ := 2 * k - 1
  have hm1 : 1 ≤ m := by omega
  have h2k_eq : m + 1 = 2 * k := by omega
  let e' : Fin (m + 1) ≃ Fin (2 * k) := finCongr h2k_eq
  let c' : Fin (m + 1) → ℕ := fun i => c (e' i)
  let v' : Fin (m + 1) → Bool := fun i => v (e' i)
  have hsum' : ∑ i : Fin (m + 1), bsign (v' i) * Real.sqrt (c' i) =
      (∑ i : Fin k, Real.sqrt (a i)) - (∑ j : Fin k, Real.sqrt (b j)) := by
    rw [← hsum]
    exact Fintype.sum_equiv e' _ _ (fun _ => rfl)
  have hc' : ∀ i : Fin (m + 1), 1 ≤ c' i ∧ c' i ≤ n := fun i => hc (e' i)
  have heven' : Even (∑ i : Fin (m + 1), c' i) := by
    have : ∑ i : Fin (m + 1), c' i = ∑ i : Fin (2 * k), c i := Fintype.sum_equiv e' _ _ (fun _ => rfl)
    rwa [this]
  rw [← hsum']
  by_cases hN0 : ∏ τ : Fin m → Bool, (Real.sqrt (c' 0) + ∑ i : Fin m, bsign (τ i) * Real.sqrt (c' i.succ)) = 0
  · -- Degenerate: Hamming halving reduces Δ to `2 * ∑_{i ∈ S}` with `1 ≤ S.card ≤ k`!
    rw [Finset.prod_eq_zero_iff] at hN0
    rcases hN0 with ⟨τ, _, hτ0⟩
    let σ : Fin (m + 1) → Bool := Fin.cons true τ
    have hσ0 : ∑ i : Fin (m + 1), bsign (σ i) * Real.sqrt (c' i) = 0 := by
      rw [Fin.sum_univ_succ]; simp only [σ, Fin.cons_zero, Fin.cons_succ]
      rw [show bsign true = 1 from rfl, one_mul]; exact hτ0
    set S1 := Finset.univ.filter (fun i : Fin (m + 1) => v' i ≠ σ i)
    set S2 := Finset.univ.filter (fun i : Fin (m + 1) => v' i = σ i)
    have hsum1 : ∑ i : Fin (m + 1), bsign (v' i) * Real.sqrt (c' i) =
        2 * ∑ i ∈ S1, bsign (v' i) * Real.sqrt (c' i) := by
      have : ∑ i : Fin (m + 1), bsign (v' i) * Real.sqrt (c' i) -
          ∑ i : Fin (m + 1), bsign (σ i) * Real.sqrt (c' i) =
          2 * ∑ i ∈ S1, bsign (v' i) * Real.sqrt (c' i) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        cases hv : v' i <;> cases hσ : σ i <;> simp [bsign] <;> ring
      linarith
    have hsum2 : ∑ i : Fin (m + 1), bsign (v' i) * Real.sqrt (c' i) =
        2 * ∑ i ∈ S2, bsign (v' i) * Real.sqrt (c' i) := by
      have : ∑ i : Fin (m + 1), bsign (v' i) * Real.sqrt (c' i) +
          ∑ i : Fin (m + 1), bsign (σ i) * Real.sqrt (c' i) =
          2 * ∑ i ∈ S2, bsign (v' i) * Real.sqrt (c' i) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        cases hv : v' i <;> cases hσ : σ i <;> simp [bsign] <;> ring
      linarith
    have hcard_sum : S1.card + S2.card = 2 * k := by
      have hdisj : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]; intro i h1 h2
        simp only [S1, S2, Finset.mem_filter] at h1 h2; exact h1.2 h2.2
      have hunion : S1 ∪ S2 = Finset.univ := by
        ext i; simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact iff_true_intro (ne_or_eq (v' i) (σ i))
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin, h2k_eq]
    have hchoose : ∃ S : Finset (Fin (m + 1)), S.card ≤ k ∧
        ∑ i : Fin (m + 1), bsign (v' i) * Real.sqrt (c' i) = 2 * ∑ i ∈ S, bsign (v' i) * Real.sqrt (c' i) := by
      by_cases h1 : S1.card ≤ k
      · exact ⟨S1, h1, hsum1⟩
      · exact ⟨S2, by omega, hsum2⟩
    rcases hchoose with ⟨S, hS_le, hS_eq⟩
    have hS_pos : 1 ≤ S.card := by
      by_contra h0
      have hemp : S = ∅ := Finset.card_eq_zero.mp (by omega)
      apply hne; rw [← hsum', hS_eq, hemp]; simp
    let eS : Fin S.card ≃ {i : Fin (m + 1) // i ∈ S} := (Fintype.equivFinOfCardEq (by simp)).symm
    let cS : Fin S.card → ℕ := fun j => c' (eS j).1
    let vS : Fin S.card → Bool := fun j => v' (eS j).1
    have hreidx : ∑ j : Fin S.card, bsign (vS j) * Real.sqrt (cS j) =
        ∑ i ∈ S, bsign (v' i) * Real.sqrt (c' i) := by
      rw [← Finset.sum_attach S]; exact Fintype.sum_equiv eS _ _ (fun _ => rfl)
    have hneS : ∑ j : Fin S.card, bsign (vS j) * Real.sqrt (cS j) ≠ 0 := by
      intro h; apply hne; rw [← hsum', hS_eq, ← hreidx, h, mul_zero]
    have hparS := all_m_parseval_lower_bound S.card hS_pos n hn cS (fun j => hc' (eS j).1) vS hneS
    rw [hS_eq, ← hreidx, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1le : (1 : ℝ) ≤ (S.card : ℝ) * (n : ℝ) := by
      have h1s : (1 : ℝ) ≤ S.card := by exact_mod_cast hS_pos
      have h1n : (1 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    have hbase : (S.card : ℝ) * (n : ℝ) ≤ (k : ℝ) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hS_le) (Nat.cast_nonneg n)
    have hexp : (((2 : ℕ)^(S.card - 1) - 1 : ℕ) / 2 : ℝ) ≤ (((2 : ℕ)^(2 * k - 1) - 1 : ℕ) / 2 : ℝ) := by
      have hpow : 2^(S.card - 1) ≤ 2^(2 * k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hsub : 2^(S.card - 1) - 1 ≤ 2^(2 * k - 1) - 1 := Nat.sub_le_sub_right hpow 1
      have hr : ((2^(S.card - 1) - 1 : ℕ) : ℝ) ≤ ((2^(2 * k - 1) - 1 : ℕ) : ℝ) := by exact_mod_cast hsub
      linarith
    have hSn_pos : (0 : ℝ) < (S.card : ℝ) * (n : ℝ) := by linarith
    have hdenS_pos : (0 : ℝ) < Real.sqrt (Real.exp 1) * ((S.card : ℝ) * (n : ℝ)) ^ (((2 : ℕ)^(S.card - 1) - 1 : ℕ) / 2 : ℝ) :=
      mul_pos (Real.sqrt_pos.mpr (Real.exp_pos 1)) (Real.rpow_pos_of_pos hSn_pos _)
    have hden : Real.sqrt (Real.exp 1) * ((S.card : ℝ) * (n : ℝ)) ^ (((2 : ℕ)^(S.card - 1) - 1 : ℕ) / 2 : ℝ) ≤
        Real.sqrt (Real.exp 1) * ((k : ℝ) * (n : ℝ)) ^ (((2 : ℕ)^(2 * k - 1) - 1 : ℕ) / 2 : ℝ) := by
      have hexp_nn : (0 : ℝ) ≤ (((2 : ℕ)^(S.card - 1) - 1 : ℕ) / 2 : ℝ) :=
        div_nonneg (Nat.cast_nonneg _) (by norm_num)
      have h1 := Real.rpow_le_rpow (le_of_lt hSn_pos) hbase hexp_nn
      have h2 := Real.rpow_le_rpow_of_exponent_le (le_trans h1le hbase) hexp
      exact mul_le_mul_of_nonneg_left (le_trans h1 h2) (Real.sqrt_nonneg _)
    have hinv : 1 / (Real.sqrt (Real.exp 1) * ((k : ℝ) * (n : ℝ)) ^ (((2 : ℕ)^(2 * k - 1) - 1 : ℕ) / 2 : ℝ)) ≤
        1 / (Real.sqrt (Real.exp 1) * ((S.card : ℝ) * (n : ℝ)) ^ (((2 : ℕ)^(S.card - 1) - 1 : ℕ) / 2 : ℝ)) :=
      one_div_le_one_div_of_le hdenS_pos hden
    have hs2_le2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hden_pos : (0 : ℝ) < Real.sqrt (Real.exp 1) * ((k : ℝ) * (n : ℝ)) ^ (((2 : ℕ)^(2 * k - 1) - 1 : ℕ) / 2 : ℝ) :=
      lt_of_lt_of_le hdenS_pos hden
    calc Real.sqrt 2 / (Real.sqrt (Real.exp 1) * ((k : ℝ) * (n : ℝ)) ^ (((2 : ℕ)^(2 * k - 1) - 1 : ℕ) / 2 : ℝ))
        ≤ 2 / (Real.sqrt (Real.exp 1) * ((k : ℝ) * (n : ℝ)) ^ (((2 : ℕ)^(2 * k - 1) - 1 : ℕ) / 2 : ℝ)) :=
          div_le_div_of_nonneg_right hs2_le2 (le_of_lt hden_pos)
      _ = 2 * (1 / (Real.sqrt (Real.exp 1) * ((k : ℝ) * (n : ℝ)) ^ (((2 : ℕ)^(2 * k - 1) - 1 : ℕ) / 2 : ℝ))) := by ring
      _ ≤ 2 * (1 / (Real.sqrt (Real.exp 1) * ((S.card : ℝ) * (n : ℝ)) ^ (((2 : ℕ)^(S.card - 1) - 1 : ℕ) / 2 : ℝ))) := by linarith
      _ ≤ 2 * |∑ j : Fin S.card, bsign (vS j) * Real.sqrt (cS j)| := by linarith
  · -- Non-degenerate: |N_half| ≥ 2^(2^(2k - 2)), cancelling the 2 in (2k * n)^((2^(2k-1)-1)/2)!
    rcases all_m_even_parity_half_norm_div m hm1 c' heven' with ⟨z, hz⟩
    have hz_ne : z ≠ 0 := by intro h; apply hN0; rw [hz, h]; simp
    have hN_ge : (2 : ℝ) ^ (2 ^ (m - 1)) ≤
        |∏ τ : Fin m → Bool, (Real.sqrt (c' 0) + ∑ i : Fin m, bsign (τ i) * Real.sqrt (c' i.succ))| := by
      rw [hz, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 ^ (m - 1)))]
      have h1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz_ne
      nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (2 ^ (m - 1)) by positivity]
    have hbd := all_m_nondeg_parseval_of_norm_ge m n hm1 hn c' hc' v' ((2 : ℝ) ^ (2 ^ (m - 1))) hN_ge
    have hm_cast : ((m + 1 : ℝ) * (n : ℝ)) = 2 * ((k : ℝ) * (n : ℝ)) := by
      have h : (m : ℝ) + 1 = 2 * (k : ℝ) := by exact_mod_cast h2k_eq
      rw [h]; ring
    have hkn_pos : (0 : ℝ) < (k : ℝ) * (n : ℝ) := by
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      positivity
    rw [hm_cast, two_pow_even_cancel m hm1 ((k : ℝ) * (n : ℝ)) hkn_pos] at hbd
    exact hbd

end SSRK3
