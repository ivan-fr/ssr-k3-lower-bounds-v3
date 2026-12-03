import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic
import SSRK3.AllKParseval

/-!
# Arbitrary F₂-Rank Galois-Tower Collapse & P-Smooth Theorem (Theorems 4A–4C)

This module proves the general arbitrary-`𝔽₂`-rank Galois-tower exponent collapse for the
Sum-of-Square-Roots problem using pure finite-rank `ℤ`-algebra (`SqrtTower d`), with zero
abstract field-extension or Galois-theory machinery:

1. **Pure `SqrtTower d` Algebra & Invariance-Integrality (`tower_invariant_is_int`)**:
   Every element `a : (Fin d → Bool) → ℤ` represents `∑_S a_S ∏_{j ∈ S} √q_j`.
   Multiplication is explicit XOR-convolution with square factors `q_j` (`evalTower_mul`),
   sign-flips act by `actTower ε a` (`actTower_mul`), and any sign-flip-invariant element
   has `a S = 0` for all `S ≠ ∅`, hence evaluates to the exact integer `a ∅ ∈ ℤ`!

2. **Theorem 4A (`galois_tower_lower_bound` & `galois_tower_even_parity_lower_bound`)**:
   Whenever `c_0, ..., c_{N-1} ∈ {1, ..., n}` lie in a rank-`d` multiplicative `𝔽₂`-span
   `c_i = m_i² ∏_{j ∈ S_i} q_j` (`d ≥ 1`, `N ≥ 1`, `n ≥ 1`), for ANY sign vector `v` with
   `Δ = ∑ bsign(v_i) √c_i ≠ 0`:
     `|Δ| ≥ 1 / ((N √n)^(2^d - 1)) = N^(-(2^d - 1)) · n^(-(2^(d - 1) - 1/2))`,
   handling ALL degenerate cases (even when `q_0, ..., q_{d-1}` are NOT independent!) by
   inductive `𝔽₂`-basis descent `r → r - 1`!
   Under even parity `∑ c_i ≡ 0 (mod 2)` (`N ≥ 2`), this improves unconditionally by `2^(2^(d - 1))`.

3. **Theorem 4B (`galois_tower_odd_hyperplane_lower_bound` & even-parity boost)**:
   Whenever `d ≥ 2` and there exists a parity character `χ : Fin d → Bool` with
   `χ(S_i) = -1` for all `i` (which holds automatically for `r` independent even-size
   multiplicative square relations on `2k` square roots, giving `d = 2k - r`):
     `|Δ| ≥ 1 / ((N √n)^(2^(d - 1) - 1)) = N^(-(2^(d - 1) - 1)) · n^(-(2^(d - 2) - 1/2))`
   (for `k = 3`: `-31/2 → -15/2 → -7/2 → -3/2 → -1/2`!), with an unconditional `2^(2^(d - 2))`
   boost under even parity!

4. **Theorem 4C (`p_smooth_ssr_lower_bound` & `five_smooth_ssr_lower_bound`)**:
   Whenever every prime divisor of every `a_i, b_j ∈ {1, ..., n}` lies in a fixed `d`-element
   set of primes `primes : Fin d → ℕ` (i.e., `P`-smooth integers with `d = π(P)`), the
   separation exponent `-(2^(d - 1) - 1/2)` is **completely independent of `k`** for EVERY `k ≥ 2`!
   In particular, for `3`-smooth integers (`d = 2`), `|Δ| ≥ (2k)^(-3) n^(-3/2)`; for `5`-smooth
   integers (`d = 3`), `|Δ| ≥ (2k)^(-7) n^(-7/2)` for ALL `k ≥ 2`!
-/

namespace SSRK3

open scoped BigOperators

set_option maxHeartbeats 400000

/-! ### Part 1: Bitvector Characters & Pure `SqrtTower d` Algebra -/

/-- Integer sign `±1` of a boolean. -/
def bval (b : Bool) : ℤ := if b then 1 else -1

lemma bval_cast (b : Bool) : ((bval b : ℤ) : ℝ) = bsign b := by
  cases b <;> simp [bval, bsign]

/-- Group operation on `Fin d → Bool` (XNOR, with identity `fun _ => true`). -/
def bxor {d : ℕ} (a b : Fin d → Bool) : Fin d → Bool := fun j => (a j == b j)

lemma bxor_true_left {d : ℕ} (a : Fin d → Bool) : bxor (fun _ => true) a = a := by
  ext j; simp only [bxor]; cases a j <;> rfl

lemma bxor_true_right {d : ℕ} (a : Fin d → Bool) : bxor a (fun _ => true) = a := by
  ext j; simp only [bxor]; cases a j <;> rfl

lemma bxor_self {d : ℕ} (a : Fin d → Bool) : bxor a a = fun _ => true := by
  ext j; simp only [bxor]; cases a j <;> rfl

lemma bxor_comm {d : ℕ} (a b : Fin d → Bool) : bxor a b = bxor b a := by
  ext j; simp only [bxor]; cases a j <;> cases b j <;> rfl

lemma bxor_assoc {d : ℕ} (a b c : Fin d → Bool) : bxor (bxor a b) c = bxor a (bxor b c) := by
  ext j; simp only [bxor]; cases a j <;> cases b j <;> cases c j <;> rfl

/-- Symmetric difference (XOR) of two subsets `S, T : Fin d → Bool`. -/
def maskXor {d : ℕ} (S T : Fin d → Bool) : Fin d → Bool := fun j => xor (S j) (T j)

lemma maskXor_comm {d : ℕ} (S T : Fin d → Bool) : maskXor S T = maskXor T S := by
  ext j; simp only [maskXor]; cases S j <;> cases T j <;> rfl

lemma maskXor_assoc {d : ℕ} (S T U : Fin d → Bool) :
    maskXor (maskXor S T) U = maskXor S (maskXor T U) := by
  ext j; simp only [maskXor]; cases S j <;> cases T j <;> cases U j <;> rfl

lemma maskXor_self {d : ℕ} (S : Fin d → Bool) : maskXor S S = fun _ => false := by
  ext j; simp only [maskXor]; cases S j <;> rfl

lemma maskXor_false_left {d : ℕ} (S : Fin d → Bool) : maskXor (fun _ => false) S = S := by
  ext j; simp only [maskXor]; cases S j <;> rfl

lemma maskXor_false_right {d : ℕ} (S : Fin d → Bool) : maskXor S (fun _ => false) = S := by
  ext j; simp only [maskXor]; cases S j <;> rfl

/-- Integer character `χ_ε(S) = ∏_{j ∈ S} bval(ε j) ∈ {±1}`. -/
def chiInt {d : ℕ} (ε S : Fin d → Bool) : ℤ :=
  ∏ j : Fin d, if S j then bval (ε j) else 1

/-- Real character `χ_ε(S) = ∏_{j ∈ S} bsign(ε j) ∈ {±1}`. -/
def chiR {d : ℕ} (ε S : Fin d → Bool) : ℝ :=
  ∏ j : Fin d, if S j then bsign (ε j) else 1

lemma chiInt_cast {d : ℕ} (ε S : Fin d → Bool) : ((chiInt ε S : ℤ) : ℝ) = chiR ε S := by
  simp only [chiInt, chiR, Int.cast_prod]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  cases S j <;> simp [bval_cast]

lemma chiInt_true {d : ℕ} (S : Fin d → Bool) : chiInt (fun _ => true) S = 1 := by
  simp [chiInt, bval]

lemma chiR_true {d : ℕ} (S : Fin d → Bool) : chiR (fun _ => true) S = 1 := by
  simp [chiR, bsign]

lemma chiInt_false {d : ℕ} (ε : Fin d → Bool) : chiInt ε (fun _ => false) = 1 := by
  simp [chiInt]

lemma chiInt_bxor {d : ℕ} (ε₁ ε₂ S : Fin d → Bool) :
    chiInt (bxor ε₁ ε₂) S = chiInt ε₁ S * chiInt ε₂ S := by
  simp only [chiInt, bxor, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  cases S j <;> cases ε₁ j <;> cases ε₂ j <;> simp [bval]

lemma chiR_bxor {d : ℕ} (ε₁ ε₂ S : Fin d → Bool) :
    chiR (bxor ε₁ ε₂) S = chiR ε₁ S * chiR ε₂ S := by
  have := congrArg (Int.cast : ℤ → ℝ) (chiInt_bxor ε₁ ε₂ S)
  simpa only [Int.cast_mul, chiInt_cast] using this

lemma chiInt_maskXor {d : ℕ} (ε S T : Fin d → Bool) :
    chiInt ε (maskXor S T) = chiInt ε S * chiInt ε T := by
  simp only [chiInt, maskXor, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  rcases Bool.eq_false_or_eq_true (S j) with h1 | h1 <;>
  rcases Bool.eq_false_or_eq_true (T j) with h2 | h2 <;>
  rcases Bool.eq_false_or_eq_true (ε j) with h3 | h3 <;>
  simp [h1, h2, h3, bval]

lemma chiInt_sq {d : ℕ} (ε S : Fin d → Bool) : chiInt ε S * chiInt ε S = 1 := by
  rw [← chiInt_bxor, bxor_self, chiInt_true]

lemma chiInt_eq_one_or_neg_one {d : ℕ} (ε S : Fin d → Bool) :
    chiInt ε S = 1 ∨ chiInt ε S = -1 := by
  have h := chiInt_sq ε S
  have h1 : (chiInt ε S - 1) * (chiInt ε S + 1) = 0 := by linarith
  rcases mul_eq_zero.mp h1 with h2 | h2
  · left; omega
  · right; omega

/-- Product of selected generators `∏_{j ∈ S} q_j`. -/
def maskProd {d : ℕ} (q : Fin d → ℕ) (S : Fin d → Bool) : ℕ :=
  ∏ j : Fin d, if S j then q j else 1

/-- Real product of selected square roots `∏_{j ∈ S} √q_j`. -/
noncomputable def sqrtMask {d : ℕ} (q : Fin d → ℕ) (S : Fin d → Bool) : ℝ :=
  ∏ j : Fin d, if S j then Real.sqrt (q j) else 1

lemma sqrt_maskProd {d : ℕ} (q : Fin d → ℕ) (S : Fin d → Bool) :
    Real.sqrt (maskProd q S) = sqrtMask q S := by
  have haux : ∀ (T : Finset (Fin d)),
      Real.sqrt ((∏ j ∈ T, if S j then q j else 1 : ℕ) : ℝ) =
      ∏ j ∈ T, if S j then Real.sqrt (q j) else 1 := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Nat.cast_mul,
          Real.sqrt_mul (Nat.cast_nonneg _), ih]
      congr 1
      cases S a <;> simp
  exact haux Finset.univ

lemma sqrtMask_mul {d : ℕ} (q : Fin d → ℕ) (S T : Fin d → Bool) :
    sqrtMask q S * sqrtMask q T =
    ((∏ j : Fin d, if S j && T j then (q j : ℤ) else 1 : ℤ) : ℝ) * sqrtMask q (maskXor S T) := by
  simp only [sqrtMask, maskXor, Int.cast_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  rcases Bool.eq_false_or_eq_true (S j) with h1 | h1 <;>
  rcases Bool.eq_false_or_eq_true (T j) with h2 | h2 <;>
  simp [h1, h2, Real.mul_self_sqrt (Nat.cast_nonneg (q j))]

/-- Pure finite-rank `ℤ`-algebra `SqrtTower d := (Fin d → Bool) → ℤ`, modeling
    `ℤ[X_1, ..., X_d] / (X_1² - q_1, ..., X_d² - q_d)` with zero quotient overhead. -/
abbrev SqrtTower (d : ℕ) := (Fin d → Bool) → ℤ

/-- Real evaluation of a tower element at `(√q_0, ..., √q_{d-1})`. -/
noncomputable def evalTower {d : ℕ} (q : Fin d → ℕ) (a : SqrtTower d) : ℝ :=
  ∑ S : Fin d → Bool, (a S : ℝ) * sqrtMask q S

/-- Sign-flip automorphism `actTower ε` on `SqrtTower d`. -/
def actTower {d : ℕ} (ε : Fin d → Bool) (a : SqrtTower d) : SqrtTower d :=
  fun S => chiInt ε S * a S

/-- Multiplicative identity `1` in `SqrtTower d`. -/
def oneTower (d : ℕ) : SqrtTower d :=
  fun S => if S = fun _ => false then 1 else 0

/-- Negation `-a` in `SqrtTower d`. -/
def negTower {d : ℕ} (a : SqrtTower d) : SqrtTower d :=
  fun S => -(a S)

/-- Exact XOR-convolution multiplication in `SqrtTower d`. -/
def mulTower {d : ℕ} (q : Fin d → ℕ) (a b : SqrtTower d) : SqrtTower d :=
  fun M => ∑ S : Fin d → Bool,
    a S * b (maskXor S M) * ∏ j : Fin d, if S j && maskXor S M j then (q j : ℤ) else 1

lemma evalTower_one {d : ℕ} (q : Fin d → ℕ) : evalTower q (oneTower d) = 1 := by
  simp only [evalTower, oneTower]
  rw [Finset.sum_eq_single (fun _ => false)]
  · simp [sqrtMask]
  · intro S _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma evalTower_neg {d : ℕ} (q : Fin d → ℕ) (a : SqrtTower d) :
    evalTower q (negTower a) = -(evalTower q a) := by
  simp only [evalTower, negTower, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]

lemma evalTower_mul {d : ℕ} (q : Fin d → ℕ) (a b : SqrtTower d) :
    evalTower q (mulTower q a b) = evalTower q a * evalTower q b := by
  simp only [evalTower, mulTower, Int.cast_sum, Int.cast_mul]
  rw [Finset.sum_mul_sum]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun S _ => ?_)
  let invS : (Fin d → Bool) ≃ (Fin d → Bool) :=
    { toFun := maskXor S
      invFun := maskXor S
      left_inv := fun T => by rw [← maskXor_assoc, maskXor_self, maskXor_false_left]
      right_inv := fun T => by rw [← maskXor_assoc, maskXor_self, maskXor_false_left] }
  rw [Fintype.sum_equiv invS _
    (fun T => ((a S : ℝ) * (b T : ℝ) * ((∏ j : Fin d, if S j && T j then (q j : ℤ) else 1 : ℤ) : ℝ)) *
      sqrtMask q (maskXor S T))
    (fun M => by simp only [invS, Equiv.coe_fn_mk, ← maskXor_assoc, maskXor_self, maskXor_false_left])]
  refine Finset.sum_congr rfl (fun T _ => ?_)
  have hm := sqrtMask_mul q S T
  calc (a S : ℝ) * (b T : ℝ) * ((∏ j : Fin d, if S j && T j then (q j : ℤ) else 1 : ℤ) : ℝ) *
        sqrtMask q (maskXor S T)
      = (a S : ℝ) * (b T : ℝ) *
        (((∏ j : Fin d, if S j && T j then (q j : ℤ) else 1 : ℤ) : ℝ) * sqrtMask q (maskXor S T)) := by ring
    _ = (a S : ℝ) * (b T : ℝ) * (sqrtMask q S * sqrtMask q T) := by rw [← hm]
    _ = (a S : ℝ) * sqrtMask q S * ((b T : ℝ) * sqrtMask q T) := by ring

lemma mulTower_comm {d : ℕ} (q : Fin d → ℕ) (a b : SqrtTower d) :
    mulTower q a b = mulTower q b a := by
  ext M
  simp only [mulTower]
  let invM : (Fin d → Bool) ≃ (Fin d → Bool) :=
    { toFun := fun S => maskXor S M
      invFun := fun T => maskXor T M
      left_inv := fun S => by dsimp only; rw [maskXor_assoc, maskXor_self, maskXor_false_right]
      right_inv := fun T => by dsimp only; rw [maskXor_assoc, maskXor_self, maskXor_false_right] }
  refine Fintype.sum_equiv invM _ _ (fun S => ?_)
  simp only [invM, Equiv.coe_fn_mk]
  have h1 : maskXor (maskXor S M) M = S := by rw [maskXor_assoc, maskXor_self, maskXor_false_right]
  simp only [h1]
  have h2 : (∏ j : Fin d, if S j && maskXor S M j then (q j : ℤ) else 1) =
      (∏ j : Fin d, if maskXor S M j && S j then (q j : ℤ) else 1) :=
    Finset.prod_congr rfl (fun j _ => by simp only [Bool.and_comm])
  rw [h2]; ring

lemma mulTower_assoc {d : ℕ} (q : Fin d → ℕ) (a b c : SqrtTower d) :
    mulTower q (mulTower q a b) c = mulTower q a (mulTower q b c) := by
  ext M
  simp only [mulTower, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun S _ => ?_)
  let invS : (Fin d → Bool) ≃ (Fin d → Bool) :=
    { toFun := maskXor S
      invFun := maskXor S
      left_inv := fun T => by rw [← maskXor_assoc, maskXor_self, maskXor_false_left]
      right_inv := fun T => by rw [← maskXor_assoc, maskXor_self, maskXor_false_left] }
  refine Fintype.sum_equiv invS _ _ (fun R => ?_)
  simp only [invS, Equiv.coe_fn_mk]
  have h1 : maskXor (maskXor S R) (maskXor S M) = maskXor R M := by
    rw [maskXor_assoc, ← maskXor_assoc R S M, maskXor_comm R S, maskXor_assoc S R M,
        ← maskXor_assoc S S _, maskXor_self, maskXor_false_left]
  simp only [h1]
  have hq : (∏ j : Fin d, if S j && maskXor S R j then (q j : ℤ) else 1) *
      (∏ j : Fin d, if R j && maskXor R M j then (q j : ℤ) else 1) =
      (∏ j : Fin d, if maskXor S R j && maskXor R M j then (q j : ℤ) else 1) *
      (∏ j : Fin d, if S j && maskXor S M j then (q j : ℤ) else 1) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    simp only [maskXor]
    rcases Bool.eq_false_or_eq_true (S j) with hS | hS <;>
    rcases Bool.eq_false_or_eq_true (R j) with hR | hR <;>
    rcases Bool.eq_false_or_eq_true (M j) with hM | hM <;>
    simp [hS, hR, hM]
  calc a S * b (maskXor S R) * (∏ j : Fin d, if S j && maskXor S R j then (q j : ℤ) else 1) *
        c (maskXor R M) * (∏ j : Fin d, if R j && maskXor R M j then (q j : ℤ) else 1)
      = a S * b (maskXor S R) * c (maskXor R M) *
        ((∏ j : Fin d, if S j && maskXor S R j then (q j : ℤ) else 1) *
         (∏ j : Fin d, if R j && maskXor R M j then (q j : ℤ) else 1)) := by ring
    _ = a S * b (maskXor S R) * c (maskXor R M) *
        ((∏ j : Fin d, if maskXor S R j && maskXor R M j then (q j : ℤ) else 1) *
         (∏ j : Fin d, if S j && maskXor S M j then (q j : ℤ) else 1)) := by rw [hq]
    _ = a S * (b (maskXor S R) * c (maskXor R M) *
          ∏ j : Fin d, if maskXor S R j && maskXor R M j then (q j : ℤ) else 1) *
        (∏ j : Fin d, if S j && maskXor S M j then (q j : ℤ) else 1) := by ring

lemma oneTower_mul {d : ℕ} (q : Fin d → ℕ) (a : SqrtTower d) :
    mulTower q (oneTower d) a = a := by
  ext M
  simp only [mulTower, oneTower]
  rw [Finset.sum_eq_single (fun _ => false)]
  · simp [maskXor_false_left]
  · intro S _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma mulTower_neg_left {d : ℕ} (q : Fin d → ℕ) (a b : SqrtTower d) :
    mulTower q (negTower a) b = negTower (mulTower q a b) := by
  ext M; simp only [mulTower, negTower, neg_mul, Finset.sum_neg_distrib]

lemma actTower_one {d : ℕ} (ε : Fin d → Bool) : actTower ε (oneTower d) = oneTower d := by
  ext S; simp only [actTower, oneTower]; split_ifs with h
  · rw [h, chiInt_false, mul_one]
  · simp

lemma actTower_neg {d : ℕ} (ε : Fin d → Bool) (a : SqrtTower d) :
    actTower ε (negTower a) = negTower (actTower ε a) := by
  ext S; simp [actTower, negTower]

lemma actTower_bxor {d : ℕ} (ε₁ ε₂ : Fin d → Bool) (a : SqrtTower d) :
    actTower ε₁ (actTower ε₂ a) = actTower (bxor ε₁ ε₂) a := by
  ext S; simp only [actTower, chiInt_bxor]; ring

lemma actTower_mul {d : ℕ} (q : Fin d → ℕ) (ε : Fin d → Bool) (a b : SqrtTower d) :
    actTower ε (mulTower q a b) = mulTower q (actTower ε a) (actTower ε b) := by
  ext M
  simp only [actTower, mulTower, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun S _ => ?_)
  have hchi : chiInt ε M = chiInt ε S * chiInt ε (maskXor S M) := by
    rw [← chiInt_maskXor, ← maskXor_assoc, maskXor_self, maskXor_false_left]
  rw [hchi]; ring

local instance mulTower_commInst {d : ℕ} (q : Fin d → ℕ) : Std.Commutative (mulTower q) :=
  ⟨mulTower_comm q⟩

local instance mulTower_assocInst {d : ℕ} (q : Fin d → ℕ) : Std.Associative (mulTower q) :=
  ⟨mulTower_assoc q⟩

/-- Product of a `Finset` of tower elements using `mulTower`. -/
def finsetProdTower {ι : Type*} [DecidableEq ι] {d : ℕ} (q : Fin d → ℕ)
    (T : Finset ι) (f : ι → SqrtTower d) : SqrtTower d :=
  T.fold (mulTower q) (oneTower d) f

private lemma finsetProdTower_empty {ι : Type*} [DecidableEq ι] {d : ℕ} (q : Fin d → ℕ)
    (f : ι → SqrtTower d) :
    finsetProdTower q ∅ f = oneTower d := by
  simp [finsetProdTower]

private lemma finsetProdTower_insert {ι : Type*} [DecidableEq ι] {d : ℕ} (q : Fin d → ℕ)
    {s : Finset ι} {x : ι} (hx : x ∉ s) (f : ι → SqrtTower d) :
    finsetProdTower q (insert x s) f = mulTower q (f x) (finsetProdTower q s f) := by
  simp [finsetProdTower, Finset.fold_insert hx]

lemma evalTower_finsetProd {ι : Type*} [DecidableEq ι] {d : ℕ} (q : Fin d → ℕ)
    (T : Finset ι) (f : ι → SqrtTower d) :
    evalTower q (finsetProdTower q T f) = ∏ x ∈ T, evalTower q (f x) := by
  induction T using Finset.induction_on with
  | empty => rw [finsetProdTower_empty, evalTower_one, Finset.prod_empty]
  | insert a s ha ih =>
    rw [finsetProdTower_insert q ha, evalTower_mul, ih, Finset.prod_insert ha]

lemma actTower_finsetProd {ι : Type*} [DecidableEq ι] {d : ℕ} (q : Fin d → ℕ)
    (ε : Fin d → Bool) (T : Finset ι) (f : ι → SqrtTower d) :
    actTower ε (finsetProdTower q T f) = finsetProdTower q T (fun x => actTower ε (f x)) := by
  induction T using Finset.induction_on with
  | empty => rw [finsetProdTower_empty, finsetProdTower_empty, actTower_one]
  | insert a s ha ih =>
    rw [finsetProdTower_insert q ha, finsetProdTower_insert q ha, actTower_mul, ih]

lemma finsetProdTower_congr {ι : Type*} [DecidableEq ι] {d : ℕ} (q : Fin d → ℕ)
    (T : Finset ι) (f g : ι → SqrtTower d) (h : ∀ x ∈ T, f x = g x) :
    finsetProdTower q T f = finsetProdTower q T g := by
  exact Finset.fold_congr h

lemma finsetProdTower_equiv {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂] [Fintype ι₁] [Fintype ι₂]
    {d : ℕ} (q : Fin d → ℕ) (e : ι₁ ≃ ι₂) (f : ι₁ → SqrtTower d) (g : ι₂ → SqrtTower d)
    (h : ∀ x, f x = g (e x)) :
    finsetProdTower q Finset.univ f = finsetProdTower q Finset.univ g := by
  have h1 : finsetProdTower q Finset.univ f = finsetProdTower q (Finset.univ.map e.toEmbedding) g := by
    simp only [finsetProdTower, Finset.fold_map]
    exact Finset.fold_congr (fun x _ => h x)
  rw [h1]
  have hmap : Finset.univ.map e.toEmbedding = Finset.univ := by
    ext y; simp only [Finset.mem_map, Finset.mem_univ, true_and, Equiv.toEmbedding_apply, iff_true]
    exact ⟨e.symm y, e.apply_symm_apply y⟩
  rw [hmap]

lemma finsetProdTower_neg_even {ι : Type*} [DecidableEq ι] {d : ℕ} (q : Fin d → ℕ)
    (T : Finset ι) (hEven : Even T.card) (f : ι → SqrtTower d) :
    finsetProdTower q T (fun x => negTower (f x)) = finsetProdTower q T f := by
  have haux : ∀ (S : Finset ι),
      finsetProdTower q S (fun x => negTower (f x)) =
      if Even S.card then finsetProdTower q S f else negTower (finsetProdTower q S f) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [finsetProdTower_empty]
    | insert a s ha ih =>
      rw [finsetProdTower_insert q ha, finsetProdTower_insert q ha, ih, Finset.card_insert_of_notMem ha]
      by_cases hs : Even s.card
      · have hodd : ¬ Even (s.card + 1) := by rcases hs with ⟨t, ht⟩; rintro ⟨u, hu⟩; omega
        rw [if_pos hs, if_neg hodd, mulTower_neg_left]
      · have hev : Even (s.card + 1) := by
          rcases Nat.even_or_odd s.card with h | ⟨t, ht⟩
          · exact absurd h hs
          · exact ⟨t + 1, by omega⟩
        rw [if_neg hs, if_pos hev, mulTower_neg_left, mulTower_comm, mulTower_neg_left, mulTower_comm]
        ext M; simp [negTower]
  rw [haux T, if_pos hEven]

/-- **Core Invariance → Integrality Theorem (Zero Galois Theory!)**:
    If `a : SqrtTower d` is invariant under ALL sign flips `ε : Fin d → Bool`,
    then `evalTower q a = (a (fun _ => false) : ℝ)` is an EXACT INTEGER! -/
theorem tower_invariant_is_int {d : ℕ} (q : Fin d → ℕ) (a : SqrtTower d)
    (hinv : ∀ ε : Fin d → Bool, actTower ε a = a) :
    ∃ z : ℤ, evalTower q a = (z : ℝ) := by
  refine ⟨a (fun _ => false), ?_⟩
  simp only [evalTower]
  rw [Finset.sum_eq_single (fun _ => false)]
  · simp [sqrtMask]
  · intro S _ hne
    have hex : ∃ j : Fin d, S j = true := by
      by_contra hall; push_neg at hall
      apply hne; ext j; exact Bool.eq_false_iff.mpr (hall j)
    rcases hex with ⟨j0, hj0⟩
    let ε : Fin d → Bool := Function.update (fun _ => true) j0 false
    have hchi : chiInt ε S = -1 := by
      simp only [chiInt]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j0)]
      have h1 : (if S j0 = true then bval (ε j0) else 1) = -1 := by
        simp [hj0, ε, bval]
      have h2 : ∏ j ∈ Finset.univ.erase j0, (if S j = true then bval (ε j) else 1) = 1 := by
        refine Finset.prod_eq_one (fun j hj => ?_)
        have hne' : j ≠ j0 := (Finset.mem_erase.mp hj).1
        simp [ε, Function.update_of_ne hne', bval]
      rw [h1, h2, mul_one]
    have hact := congrFun (hinv ε) S
    simp only [actTower, hchi, neg_one_mul] at hact
    have ha0 : a S = 0 := by omega
    rw [ha0]; simp
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Part 2: F₂-Basis Subspace Descent & Arbitrary-Rank Norm Integrality -/

/-- Linear combination of `r` basis vectors in `Fin d → Bool` weighted by `w : Fin r → Bool`
    (`w t = false` means INCLUDE `basis t` in the product; `w t = true` means omit). -/
def combBasis {d r : ℕ} (basis : Fin r → (Fin d → Bool)) (w : Fin r → Bool) : Fin d → Bool :=
  fun j => (Finset.univ.filter (fun t : Fin r => w t = false ∧ basis t j = false)).card % 2 == 0

lemma bsign_combBasis_coord {d r : ℕ} (basis : Fin r → (Fin d → Bool)) (w : Fin r → Bool) (j : Fin d) :
    bval (combBasis basis w j) = ∏ t : Fin r, if w t = false then bval (basis t j) else 1 := by
  have haux : ∀ (U : Finset (Fin r)),
      bval ((U.filter (fun t => w t = false ∧ basis t j = false)).card % 2 == 0) =
      ∏ t ∈ U, if w t = false then bval (basis t j) else 1 := by
    intro U
    induction U using Finset.induction_on with
    | empty => simp [bval]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.filter_insert]
      by_cases hcond : w a = false ∧ basis a j = false
      · rw [if_pos hcond, Finset.card_insert_of_notMem (by simp [ha]), if_pos hcond.1, hcond.2, ← ih]
        have hb0 : bval false = -1 := rfl
        rw [hb0, neg_one_mul]
        set c := (s.filter (fun t => w t = false ∧ basis t j = false)).card
        by_cases hc : c % 2 = 0
        · have hc1 : (c + 1) % 2 ≠ 0 := by omega
          simp [bval, hc, hc1]
        · have hc1 : (c + 1) % 2 = 0 := by omega
          simp [bval, hc, hc1]
      · rw [if_neg hcond]
        have h1 : (if w a = false then bval (basis a j) else 1) = 1 := by
          by_cases hw : w a = false
          · have hb : basis a j = true := by
              cases h : basis a j
              · exact absurd ⟨hw, h⟩ hcond
              · rfl
            simp [hw, hb, bval]
          · simp [hw]
        rw [h1, one_mul, ih]
  exact haux Finset.univ

lemma chiInt_combBasis {d r : ℕ} (basis : Fin r → (Fin d → Bool)) (w : Fin r → Bool) (S : Fin d → Bool) :
    chiInt (combBasis basis w) S = ∏ t : Fin r, if w t = false then chiInt (basis t) S else 1 := by
  simp only [chiInt]
  have h1 : ∀ j : Fin d, (if S j = true then bval (combBasis basis w j) else 1) =
      ∏ t : Fin r, if w t = false then (if S j = true then bval (basis t j) else 1) else 1 := by
    intro j
    cases hS : S j
    · simp
    · simp only [↓reduceIte, bsign_combBasis_coord]
  simp_rw [h1]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl (fun t _ => ?_)
  cases w t <;> simp

lemma combBasis_true {d r : ℕ} (basis : Fin r → (Fin d → Bool)) :
    combBasis basis (fun _ => true) = fun _ => true := by
  ext j; simp [combBasis]

lemma combBasis_bxor {d r : ℕ} (basis : Fin r → (Fin d → Bool)) (w₁ w₂ : Fin r → Bool) :
    combBasis basis (bxor w₁ w₂) = bxor (combBasis basis w₁) (combBasis basis w₂) := by
  ext j
  have hval : bval (combBasis basis (bxor w₁ w₂) j) = bval (bxor (combBasis basis w₁) (combBasis basis w₂) j) := by
    have hbx : bval (bxor (combBasis basis w₁) (combBasis basis w₂) j) =
        bval (combBasis basis w₁ j) * bval (combBasis basis w₂ j) := by
      simp only [bxor]; cases combBasis basis w₁ j <;> cases combBasis basis w₂ j <;> simp [bval]
    rw [hbx, bsign_combBasis_coord, bsign_combBasis_coord, bsign_combBasis_coord, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun t _ => ?_)
    simp only [bxor]
    rcases Bool.eq_false_or_eq_true (w₁ t) with h1 | h1 <;>
    rcases Bool.eq_false_or_eq_true (w₂ t) with h2 | h2 <;>
    rcases Bool.eq_false_or_eq_true (basis t j) with h3 | h3 <;>
    simp [h1, h2, h3, bval]
  cases h1 : combBasis basis (bxor w₁ w₂) j <;> cases h2 : bxor (combBasis basis w₁) (combBasis basis w₂) j <;>
    simp [h1, h2, bval] at hval ⊢

/-- Build a `SqrtTower d` element from a subset `I : Finset (Fin N)` of signed terms
    `bsign(v i) * m_i * sqrtMask q (S i)`. -/
def subsetTower {d N : ℕ} (I : Finset (Fin N)) (v : Fin N → Bool) (m : Fin N → ℕ)
    (S : Fin N → Fin d → Bool) : SqrtTower d :=
  fun M => ∑ i ∈ I, if S i = M then bval (v i) * (m i : ℤ) else 0

lemma evalTower_act_subsetTower {d N : ℕ} (q : Fin d → ℕ) (I : Finset (Fin N))
    (v : Fin N → Bool) (m : Fin N → ℕ) (S : Fin N → Fin d → Bool)
    (c : Fin N → ℕ) (hrep : ∀ i, c i = (m i) ^ 2 * maskProd q (S i))
    (ε : Fin d → Bool) :
    evalTower q (actTower ε (subsetTower I v m S)) =
    ∑ i ∈ I, bsign (v i) * chiR ε (S i) * Real.sqrt (c i) := by
  simp only [evalTower, actTower, subsetTower, Finset.mul_sum, Int.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_eq_single (S i)]
  · simp only [↓reduceIte, Int.cast_mul, chiInt_cast, bval_cast, Int.cast_natCast]
    have hsqrt : Real.sqrt (c i) = (m i : ℝ) * sqrtMask q (S i) := by
      rw [hrep i, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), Nat.cast_pow,
          Real.sqrt_sq (Nat.cast_nonneg _), sqrt_maskProd]
    rw [hsqrt]; ring
  · intro M _ hne; simp [Ne.symm hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Main Inductive Descent Theorem (General Rank-`r` Subspace)**:
    Given `I ⊆ Fin N` and an `r`-element spanning basis `basis : Fin r → (Fin d → Bool)` such that
    every `g : Fin d → Bool` acts on `I` identically to some `combBasis basis w_g`:
    if `∑_{i ∈ I} bsign(v i) √c_i ≠ 0`, then
      `|∑_{i ∈ I} bsign(v i) √c_i| ≥ 1 / ((N √n)^(2^r - 1))`. -/
private theorem galois_tower_descent :
    ∀ (r : ℕ) {d N : ℕ} (n : ℕ) (hN : 1 ≤ N) (hn : 1 ≤ n)
      (q : Fin d → ℕ) (c : Fin N → ℕ) (m : Fin N → ℕ) (S : Fin N → Fin d → Bool)
      (hc : ∀ i, c i ≤ n) (hrep : ∀ i, c i = (m i) ^ 2 * maskProd q (S i))
      (v : Fin N → Bool) (I : Finset (Fin N))
      (basis : Fin r → (Fin d → Bool))
      (hspan : ∀ g : Fin d → Bool, ∃ w : Fin r → Bool, ∀ i ∈ I, chiInt g (S i) = chiInt (combBasis basis w) (S i)),
      (∑ i ∈ I, bsign (v i) * Real.sqrt (c i)) ≠ 0 →
      1 / (((N : ℝ) * Real.sqrt n) ^ (2 ^ r - 1)) ≤ |∑ i ∈ I, bsign (v i) * Real.sqrt (c i)|
  | 0, d, N, n, hN, hn, q, c, m, S, hc, hrep, v, I, basis, hspan, hne => by
    -- Base case `r = 0`: `subsetTower I v m S` is invariant under ALL `g`, hence an integer!
    let a := subsetTower I v m S
    have hinv : ∀ g : Fin d → Bool, actTower g a = a := by
      intro g
      rcases hspan g with ⟨w, hw⟩
      have hw1 : combBasis basis w = fun _ => true := by ext j; simp [combBasis]
      ext M
      simp only [actTower, a, subsetTower, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      split_ifs with hSM
      · rw [← hSM, hw i hi, hw1, chiInt_true, one_mul]
      · simp
    rcases tower_invariant_is_int q a hinv with ⟨z, hz⟩
    have hev : evalTower q a = ∑ i ∈ I, bsign (v i) * Real.sqrt (c i) := by
      have h1 := evalTower_act_subsetTower q I v m S c hrep (fun _ => true)
      have hact1 : actTower (fun _ => true) a = a := by ext M; simp [actTower, chiInt_true]
      simp only [a] at hact1
      rw [hact1] at h1
      simpa [chiR_true] using h1
    have hz_ne : z ≠ 0 := by intro h0; apply hne; rw [← hev, hz, h0]; simp
    have hge1 : (1 : ℝ) ≤ |∑ i ∈ I, bsign (v i) * Real.sqrt (c i)| := by
      rw [← hev, hz]; exact_mod_cast Int.one_le_abs hz_ne
    simpa using hge1
  | r + 1, d, N, n, hN, hn, q, c, m, S, hc, hrep, v, I, basis, hspan, hne => by
    let a := subsetTower I v m S
    let G : (Fin (r + 1) → Bool) → ℝ := fun w =>
      ∑ i ∈ I, bsign (v i) * chiR (combBasis basis w) (S i) * Real.sqrt (c i)
    have hG_eval : ∀ w, evalTower q (actTower (combBasis basis w) a) = G w :=
      fun w => evalTower_act_subsetTower q I v m S c hrep (combBasis basis w)
    have hG_true : G (fun _ => true) = ∑ i ∈ I, bsign (v i) * Real.sqrt (c i) := by
      simp [G, combBasis_true, chiR_true]
    -- Product over all `2^(r+1)` conjugates in `K`
    let P : SqrtTower d := finsetProdTower q Finset.univ (fun w : Fin (r + 1) → Bool => actTower (combBasis basis w) a)
    have hP_eval : evalTower q P = ∏ w : Fin (r + 1) → Bool, G w := by
      rw [evalTower_finsetProd]; exact Finset.prod_congr rfl (fun w _ => hG_eval w)
    -- Show `P` is invariant under ALL `g : Fin d → Bool`!
    have hP_inv : ∀ g : Fin d → Bool, actTower g P = P := by
      intro g
      rcases hspan g with ⟨wg, hwg⟩
      have hact_a : actTower g a = actTower (combBasis basis wg) a := by
        ext M
        simp only [actTower, a, subsetTower, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        split_ifs with hSM
        · rw [← hSM, hwg i hi]
        · simp
      rw [actTower_finsetProd]
      let shift : (Fin (r + 1) → Bool) ≃ (Fin (r + 1) → Bool) :=
        { toFun := fun w => bxor wg w
          invFun := fun w => bxor wg w
          left_inv := fun w => by dsimp only; rw [← bxor_assoc, bxor_self, bxor_true_left]
          right_inv := fun w => by dsimp only; rw [← bxor_assoc, bxor_self, bxor_true_left] }
      refine finsetProdTower_equiv q shift _ _ (fun w => ?_)
      rw [actTower_bxor, bxor_comm g, ← actTower_bxor, hact_a, actTower_bxor,
          bxor_comm (combBasis basis w), ← combBasis_bxor]
      rfl
    by_cases hP0 : ∏ w : Fin (r + 1) → Bool, G w = 0
    · -- Degenerate: some conjugate `G w0 = 0` (`w0 ≠ true`), drop one basis vector `r + 1 → r`!
      rw [Finset.prod_eq_zero_iff] at hP0
      rcases hP0 with ⟨w0, _, hw0⟩
      have hw0_ne : w0 ≠ fun _ => true := by intro h; apply hne; rw [← hG_true, ← h]; exact hw0
      have hex_t : ∃ t0 : Fin (r + 1), w0 t0 = false := by
        by_contra hall; push_neg at hall
        apply hw0_ne; ext t; exact Bool.eq_true_of_not_eq_false (hall t)
      rcases hex_t with ⟨t0, ht0⟩
      set I_pos : Finset (Fin N) := I.filter (fun i => chiInt (combBasis basis w0) (S i) = 1)
      have hhalf : ∑ i ∈ I, bsign (v i) * Real.sqrt (c i) =
          2 * ∑ i ∈ I_pos, bsign (v i) * Real.sqrt (c i) := by
        have hadd : (∑ i ∈ I, bsign (v i) * Real.sqrt (c i)) + G w0 =
            2 * ∑ i ∈ I_pos, bsign (v i) * Real.sqrt (c i) := by
          simp only [G, I_pos, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [← chiInt_cast]
          rcases chiInt_eq_one_or_neg_one (combBasis basis w0) (S i) with h1 | h1 <;>
            simp [h1] <;> ring
        linarith
      have hne_pos : ∑ i ∈ I_pos, bsign (v i) * Real.sqrt (c i) ≠ 0 := by
        intro h0; apply hne; rw [hhalf, h0, mul_zero]
      -- Drop coordinate `t0` from `basis`
      let basis' : Fin r → (Fin d → Bool) := fun t => basis (t0.succAbove t)
      have hspan' : ∀ g : Fin d → Bool, ∃ w' : Fin r → Bool,
          ∀ i ∈ I_pos, chiInt g (S i) = chiInt (combBasis basis' w') (S i) := by
        intro g
        rcases hspan g with ⟨wg, hwg⟩
        let w1 : Fin (r + 1) → Bool := if wg t0 = true then wg else bxor wg w0
        have hw1_t0 : w1 t0 = true := by
          simp only [w1]; split_ifs with h
          · exact h
          · have hf : wg t0 = false := Bool.eq_false_iff.mpr h
            simp [bxor, hf, ht0]
        have hw1_act : ∀ i ∈ I_pos, chiInt g (S i) = chiInt (combBasis basis w1) (S i) := by
          intro i hi
          have hiI : i ∈ I := (Finset.mem_filter.mp hi).1
          have hi1 : chiInt (combBasis basis w0) (S i) = 1 := (Finset.mem_filter.mp hi).2
          simp only [w1]; split_ifs with h
          · exact hwg i hiI
          · rw [combBasis_bxor, chiInt_bxor, hi1, mul_one]; exact hwg i hiI
        refine ⟨fun t => w1 (t0.succAbove t), fun i hi => ?_⟩
        rw [hw1_act i hi, chiInt_combBasis, chiInt_combBasis]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t0), if_neg (by simp [hw1_t0]), one_mul]
        -- Biject `Finset.univ.erase t0` with `Fin r` via `t0.succAbove`
        symm
        refine Finset.prod_bij (fun t _ => t0.succAbove t) ?_ ?_ ?_ ?_
        · intro t _; exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne t0 t, Finset.mem_univ _⟩
        · intro t1 _ t2 _ h; exact Fin.succAbove_right_injective h
        · intro u hu
          have hne_u : u ≠ t0 := (Finset.mem_erase.mp hu).1
          rcases Fin.exists_succAbove_eq hne_u with ⟨t, rfl⟩
          exact ⟨t, Finset.mem_univ t, rfl⟩
        · intro _ _; rfl
      have hih := galois_tower_descent r n hN hn q c m S hc hrep v I_pos basis' hspan' hne_pos
      rw [hhalf, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h1base : (1 : ℝ) ≤ (N : ℝ) * Real.sqrt n := by
        have h1N : (1 : ℝ) ≤ N := by exact_mod_cast hN
        have h1sn : (1 : ℝ) ≤ Real.sqrt n := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
        nlinarith
      have hpow_le : ((N : ℝ) * Real.sqrt n) ^ (2 ^ r - 1) ≤ ((N : ℝ) * Real.sqrt n) ^ (2 ^ (r + 1) - 1) :=
        pow_le_pow_right₀ h1base (by
          have : 2 ^ r ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega)
      have hinv : 1 / ((N : ℝ) * Real.sqrt n) ^ (2 ^ (r + 1) - 1) ≤
          1 / ((N : ℝ) * Real.sqrt n) ^ (2 ^ r - 1) :=
        one_div_le_one_div_of_le (by positivity) hpow_le
      have hpos : 0 ≤ 1 / ((N : ℝ) * Real.sqrt n) ^ (2 ^ r - 1) := by positivity
      linarith
    · -- Non-degenerate: `|∏ G w| ≥ 1`, and every `|G w| ≤ N √n`!
      rcases tower_invariant_is_int q P hP_inv with ⟨z, hz⟩
      have hz_ne : z ≠ 0 := by intro h0; apply hP0; rw [← hP_eval, hz, h0]; simp
      have hge1 : (1 : ℝ) ≤ |∏ w : Fin (r + 1) → Bool, G w| := by
        rw [← hP_eval, hz]; exact_mod_cast Int.one_le_abs hz_ne
      rw [← Finset.mul_prod_erase Finset.univ G (Finset.mem_univ (fun _ => true)),
          abs_mul, Finset.abs_prod, hG_true] at hge1
      have hG_le : ∀ w : Fin (r + 1) → Bool, |G w| ≤ (N : ℝ) * Real.sqrt n := by
        intro w
        calc |G w|
            ≤ ∑ i ∈ I, |bsign (v i) * chiR (combBasis basis w) (S i) * Real.sqrt (c i)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ i ∈ I, Real.sqrt (c i) := by
              refine Finset.sum_congr rfl (fun i _ => ?_)
              rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), ← chiInt_cast]
              have hbv : |bsign (v i)| = 1 := by cases v i <;> simp [bsign]
              have hch : |((chiInt (combBasis basis w) (S i) : ℤ) : ℝ)| = 1 := by
                rcases chiInt_eq_one_or_neg_one (combBasis basis w) (S i) with h | h <;> simp [h]
              rw [hbv, hch, one_mul, one_mul]
          _ ≤ ∑ _i ∈ I, Real.sqrt n := Finset.sum_le_sum (fun i _ => Real.sqrt_le_sqrt (by exact_mod_cast hc i))
          _ = (I.card : ℝ) * Real.sqrt n := by simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (N : ℝ) * Real.sqrt n := by
              have hcard : I.card ≤ N := by
                simpa using Finset.card_le_univ I
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Real.sqrt_nonneg _)
      have hrest : ∏ w ∈ Finset.univ.erase (fun _ : Fin (r + 1) => true), |G w| ≤
          ((N : ℝ) * Real.sqrt n) ^ (2 ^ (r + 1) - 1) := by
        calc ∏ w ∈ Finset.univ.erase (fun _ : Fin (r + 1) => true), |G w|
            ≤ ∏ _w ∈ Finset.univ.erase (fun _ : Fin (r + 1) => true), ((N : ℝ) * Real.sqrt n) := by
              gcongr with w _; exact hG_le w
          _ = ((N : ℝ) * Real.sqrt n) ^ (2 ^ (r + 1) - 1) := by
              rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
                  Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      have hden_pos : (0 : ℝ) < ((N : ℝ) * Real.sqrt n) ^ (2 ^ (r + 1) - 1) := by
        have : (0 : ℝ) < N := Nat.cast_pos.mpr hN
        have : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
        positivity
      rw [div_le_iff₀ hden_pos]
      calc (1 : ℝ)
          ≤ |∑ i ∈ I, bsign (v i) * Real.sqrt (c i)| *
            ∏ w ∈ Finset.univ.erase (fun _ : Fin (r + 1) => true), |G w| := hge1
        _ ≤ |∑ i ∈ I, bsign (v i) * Real.sqrt (c i)| * ((N : ℝ) * Real.sqrt n) ^ (2 ^ (r + 1) - 1) :=
            mul_le_mul_of_nonneg_left hrest (abs_nonneg _)

/-- Standard basis of `Fin d → Bool`: `stdBasis j` flips only coordinate `j`. -/
def stdBasis (d : ℕ) : Fin d → (Fin d → Bool) :=
  fun j => Function.update (fun _ => true) j false

lemma combBasis_stdBasis (d : ℕ) (g : Fin d → Bool) :
    combBasis (stdBasis d) g = g := by
  ext j
  have hval : bval (combBasis (stdBasis d) g j) = bval (g j) := by
    rw [bsign_combBasis_coord]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    have hrest : ∏ t ∈ Finset.univ.erase j, (if g t = false then bval (stdBasis d t j) else 1) = 1 := by
      refine Finset.prod_eq_one (fun t ht => ?_)
      have hne : j ≠ t := (Finset.mem_erase.mp ht).1.symm
      simp [stdBasis, Function.update_of_ne hne, bval]
    rw [hrest, mul_one]
    simp only [stdBasis, Function.update_self]
    cases g j <;> simp [bval]
  cases h1 : combBasis (stdBasis d) g j <;> cases h2 : g j <;> simp [h1, h2, bval] at hval ⊢

/-! ### Part 3: Theorems 4A & 4B — Arbitrary F₂-Rank Collapse & Odd-Hyperplane Half-Norm -/

/-- **GRAND THEOREM 4A (Universal Arbitrary `𝔽₂`-Rank Galois-Tower Collapse)**:
    For EVERY `d ≥ 1`, `N ≥ 1`, `n ≥ 1`, ANY generators `q : Fin d → ℕ`, and ANY radicands
    `c_0, ..., c_{N-1} ≤ n` in the rank-`d` `𝔽₂`-span `c_i = m_i² ∏_{j ∈ S_i} q_j`,
    every nonzero signed sum `Δ = ∑ bsign(v_i) √c_i ≠ 0` satisfies:
      `|Δ| ≥ 1 / ((N √n)^(2^d - 1)) = N^(-(2^d - 1)) · n^(-(2^(d - 1) - 1/2))`. -/
theorem galois_tower_lower_bound (d N n : ℕ) (hN : 1 ≤ N) (hn : 1 ≤ n)
    (q : Fin d → ℕ) (c : Fin N → ℕ) (m : Fin N → ℕ) (S : Fin N → Fin d → Bool)
    (hc : ∀ i, c i ≤ n) (hrep : ∀ i, c i = (m i) ^ 2 * maskProd q (S i))
    (v : Fin N → Bool)
    (hne : (∑ i : Fin N, bsign (v i) * Real.sqrt (c i)) ≠ 0) :
    1 / (((N : ℝ) * Real.sqrt n) ^ (2 ^ d - 1)) ≤
    |∑ i : Fin N, bsign (v i) * Real.sqrt (c i)| := by
  exact galois_tower_descent d n hN hn q c m S hc hrep v Finset.univ (stdBasis d)
    (fun g => ⟨g, fun _ _ => by rw [combBasis_stdBasis]⟩) hne

/-- **Theorem 4A' (Even-Parity `2^(2^(d - 1))`-Boost for Rank-`d` Galois Tower)**:
    When `d ≥ 1`, `N ≥ 2`, and `∑ c_i` is even, the rank-`d` separation bound is boosted
    unconditionally by `2^(2^(d - 1))`! -/
theorem galois_tower_even_parity_lower_bound (d N n : ℕ) (hd : 1 ≤ d) (hN : 2 ≤ N) (hn : 1 ≤ n)
    (q : Fin d → ℕ) (c : Fin N → ℕ) (m : Fin N → ℕ) (S : Fin N → Fin d → Bool)
    (hc : ∀ i, c i ≤ n) (hrep : ∀ i, c i = (m i) ^ 2 * maskProd q (S i))
    (heven : Even (∑ i : Fin N, c i))
    (v : Fin N → Bool)
    (hne : (∑ i : Fin N, bsign (v i) * Real.sqrt (c i)) ≠ 0) :
    (2 : ℝ) ^ (2 ^ (d - 1)) / (((N : ℝ) * Real.sqrt n) ^ (2 ^ d - 1)) ≤
    |∑ i : Fin N, bsign (v i) * Real.sqrt (c i)| := by
  let a := subsetTower Finset.univ v m S
  let G : (Fin d → Bool) → ℝ := fun ε => ∑ i : Fin N, bsign (v i) * chiR ε (S i) * Real.sqrt (c i)
  have hG_eval : ∀ ε, evalTower q (actTower ε a) = G ε :=
    fun ε => evalTower_act_subsetTower q Finset.univ v m S c hrep ε
  have hG_true : G (fun _ => true) = ∑ i : Fin N, bsign (v i) * Real.sqrt (c i) := by
    simp [G, chiR_true]
  let P : SqrtTower d := finsetProdTower q Finset.univ (fun ε : Fin d → Bool => actTower ε a)
  have hP_eval : evalTower q P = ∏ ε : Fin d → Bool, G ε := by
    rw [evalTower_finsetProd]; exact Finset.prod_congr rfl (fun ε _ => hG_eval ε)
  have hP_inv : ∀ g : Fin d → Bool, actTower g P = P := by
    intro g
    rw [actTower_finsetProd]
    let shift : (Fin d → Bool) ≃ (Fin d → Bool) :=
      { toFun := fun ε => bxor g ε
        invFun := fun ε => bxor g ε
        left_inv := fun ε => by dsimp only; rw [← bxor_assoc, bxor_self, bxor_true_left]
        right_inv := fun ε => by dsimp only; rw [← bxor_assoc, bxor_self, bxor_true_left] }
    exact finsetProdTower_equiv q shift _ _ (fun ε => actTower_bxor g ε a)
  by_cases hP0 : ∏ ε : Fin d → Bool, G ε = 0
  · -- Degenerate: `d` drops to `d - 1` via one step of descent, giving `2 / (N √n)^(2^(d-1) - 1)`!
    rw [Finset.prod_eq_zero_iff] at hP0
    rcases hP0 with ⟨ε0, _, hε0⟩
    have hε0_ne : ε0 ≠ fun _ => true := by intro h; apply hne; rw [← hG_true, ← h]; exact hε0
    have hex_j : ∃ j0 : Fin d, ε0 j0 = false := by
      by_contra hall; push_neg at hall
      apply hε0_ne; ext j; exact Bool.eq_true_of_not_eq_false (hall j)
    rcases hex_j with ⟨j0, hj0⟩
    set I_pos : Finset (Fin N) := Finset.univ.filter (fun i => chiInt ε0 (S i) = 1)
    have hhalf : ∑ i : Fin N, bsign (v i) * Real.sqrt (c i) =
        2 * ∑ i ∈ I_pos, bsign (v i) * Real.sqrt (c i) := by
      have hadd : (∑ i : Fin N, bsign (v i) * Real.sqrt (c i)) + G ε0 =
          2 * ∑ i ∈ I_pos, bsign (v i) * Real.sqrt (c i) := by
        simp only [G, I_pos, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [← chiInt_cast]
        rcases chiInt_eq_one_or_neg_one ε0 (S i) with h1 | h1 <;> simp [h1] <;> ring
      linarith
    have hne_pos : ∑ i ∈ I_pos, bsign (v i) * Real.sqrt (c i) ≠ 0 := by
      intro h0; apply hne; rw [hhalf, h0, mul_zero]
    obtain ⟨d', hd_eq⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    subst hd_eq
    let basis' : Fin d' → (Fin (d' + 1) → Bool) := fun t => stdBasis (d' + 1) (j0.succAbove t)
    have hspan' : ∀ g : Fin (d' + 1) → Bool, ∃ w' : Fin d' → Bool,
        ∀ i ∈ I_pos, chiInt g (S i) = chiInt (combBasis basis' w') (S i) := by
      intro g
      let w1 : Fin (d' + 1) → Bool := if g j0 = true then g else bxor g ε0
      have hw1_j0 : w1 j0 = true := by
        simp only [w1]; split_ifs with h
        · exact h
        · have hf : g j0 = false := Bool.eq_false_iff.mpr h
          simp [bxor, hf, hj0]
      have hw1_act : ∀ i ∈ I_pos, chiInt g (S i) = chiInt w1 (S i) := by
        intro i hi
        have hi1 : chiInt ε0 (S i) = 1 := (Finset.mem_filter.mp hi).2
        simp only [w1]; split_ifs with h
        · rfl
        · rw [chiInt_bxor, hi1, mul_one]
      refine ⟨fun t => w1 (j0.succAbove t), fun i hi => ?_⟩
      rw [hw1_act i hi]
      conv_lhs => rw [← combBasis_stdBasis (d' + 1) w1]
      rw [chiInt_combBasis, chiInt_combBasis]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j0), if_neg (by simp [hw1_j0]), one_mul]
      symm
      refine Finset.prod_bij (fun t _ => j0.succAbove t) ?_ ?_ ?_ ?_
      · intro t _; exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne j0 t, Finset.mem_univ _⟩
      · intro t1 _ t2 _ h; exact Fin.succAbove_right_injective h
      · intro u hu
        rcases Fin.exists_succAbove_eq (Finset.mem_erase.mp hu).1 with ⟨t, rfl⟩
        exact ⟨t, Finset.mem_univ t, rfl⟩
      · intro _ _; rfl
    have hdesc := galois_tower_descent d' n (by omega) hn q c m S hc hrep v I_pos basis' hspan' hne_pos
    rw [hhalf, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    simp only [Nat.add_sub_cancel]
    have h2le : (2 : ℝ) ≤ (N : ℝ) * Real.sqrt n := by
      have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
      have hsn1 : (1 : ℝ) ≤ Real.sqrt n := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
      nlinarith
    have hpow_cmp : (2 : ℝ) ^ (2 ^ d') * ((N : ℝ) * Real.sqrt n) ^ (2 ^ d' - 1) ≤
        ((N : ℝ) * Real.sqrt n) ^ (2 ^ (d' + 1) - 1) := by
      have h1 : (2 : ℝ) ^ (2 ^ d') ≤ ((N : ℝ) * Real.sqrt n) ^ (2 ^ d') := pow_le_pow_left₀ (by norm_num) h2le _
      have hadd : 2 ^ d' + (2 ^ d' - 1) = 2 ^ (d' + 1) - 1 := by
        have : 1 ≤ 2 ^ d' := Nat.one_le_pow _ 2 (by norm_num)
        rw [pow_succ]; omega
      calc (2 : ℝ) ^ (2 ^ d') * ((N : ℝ) * Real.sqrt n) ^ (2 ^ d' - 1)
          ≤ ((N : ℝ) * Real.sqrt n) ^ (2 ^ d') * ((N : ℝ) * Real.sqrt n) ^ (2 ^ d' - 1) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = ((N : ℝ) * Real.sqrt n) ^ (2 ^ d' + (2 ^ d' - 1)) := (pow_add _ _ _).symm
        _ = ((N : ℝ) * Real.sqrt n) ^ (2 ^ (d' + 1) - 1) := by rw [hadd]
    have hden_pos1 : (0 : ℝ) < ((N : ℝ) * Real.sqrt n) ^ (2 ^ (d' + 1) - 1) := by positivity
    have hden_pos2 : (0 : ℝ) < ((N : ℝ) * Real.sqrt n) ^ (2 ^ d' - 1) := by positivity
    have hdiv : (2 : ℝ) ^ (2 ^ d') / ((N : ℝ) * Real.sqrt n) ^ (2 ^ (d' + 1) - 1) ≤
        2 * (1 / ((N : ℝ) * Real.sqrt n) ^ (2 ^ d' - 1)) := by
      rw [show 2 * (1 / ((N : ℝ) * Real.sqrt n) ^ (2 ^ d' - 1)) =
          2 / ((N : ℝ) * Real.sqrt n) ^ (2 ^ d' - 1) by ring]
      rw [div_le_div_iff₀ hden_pos1 hden_pos2]
      linarith
    linarith
  · -- Non-degenerate: `2^(2^(d - 1)) | z` by `prod_signed_sqrt_even_sum_div`!
    rcases tower_invariant_is_int q P hP_inv with ⟨z, hz⟩
    have hz_ne : z ≠ 0 := by intro h0; apply hP0; rw [← hP_eval, hz, h0]; simp
    -- Express each `G ε` as `∑ i, bsign(σ ε i) * √c_i` so `prod_signed_sqrt_even_sum_div` applies directly!
    let σ : (Fin d → Bool) → Fin N → Bool := fun ε i =>
      if chiInt ε (S i) = 1 then v i else !(v i)
    have hσ_eq : ∀ ε : Fin d → Bool,
        ∑ i : Fin N, bsign (σ ε i) * Real.sqrt (c i) = G ε := by
      intro ε
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [σ, ← chiInt_cast]
      rcases chiInt_eq_one_or_neg_one ε (S i) with h | h <;> cases v i <;> simp [h, bsign]
    have hprod_eq : ∏ ε : Fin d → Bool, (∑ i : Fin N, bsign (σ ε i) * Real.sqrt (c i)) = (z : ℝ) := by
      simp_rw [hσ_eq]; rw [← hP_eval, hz]
    have hcard : (Finset.univ : Finset (Fin d → Bool)).card = 2 * 2 ^ (d - 1) := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le' hd
      simp [pow_succ, mul_comm]
    have hdvd : (2 : ℤ) ^ (2 ^ (d - 1)) ∣ z :=
      prod_signed_sqrt_even_sum_div Finset.univ N (2 ^ (d - 1)) hcard c heven σ z hprod_eq
    rcases hdvd with ⟨z', rfl⟩
    have hz'_ne : z' ≠ 0 := by intro h0; apply hz_ne; rw [h0, mul_zero]
    have hge : (2 : ℝ) ^ (2 ^ (d - 1)) ≤ |∏ ε : Fin d → Bool, G ε| := by
      rw [← hP_eval, hz]; push_cast
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 ^ (d - 1)))]
      have h1 : (1 : ℝ) ≤ |(z' : ℝ)| := by exact_mod_cast Int.one_le_abs hz'_ne
      nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (2 ^ (d - 1)) by positivity]
    rw [← Finset.mul_prod_erase Finset.univ G (Finset.mem_univ (fun _ => true)),
        abs_mul, Finset.abs_prod, hG_true] at hge
    have hG_le : ∀ ε : Fin d → Bool, |G ε| ≤ (N : ℝ) * Real.sqrt n := by
      intro ε
      calc |G ε|
          ≤ ∑ i : Fin N, |bsign (v i) * chiR ε (S i) * Real.sqrt (c i)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin N, Real.sqrt (c i) := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), ← chiInt_cast]
            have hbv : |bsign (v i)| = 1 := by cases v i <;> simp [bsign]
            have hch : |((chiInt ε (S i) : ℤ) : ℝ)| = 1 := by
              rcases chiInt_eq_one_or_neg_one ε (S i) with h | h <;> simp [h]
            rw [hbv, hch, one_mul, one_mul]
        _ ≤ ∑ _i : Fin N, Real.sqrt n := Finset.sum_le_sum (fun i _ => Real.sqrt_le_sqrt (by exact_mod_cast hc i))
        _ = (N : ℝ) * Real.sqrt n := by simp [Finset.sum_const, nsmul_eq_mul]
    have hrest : ∏ ε ∈ Finset.univ.erase (fun _ : Fin d => true), |G ε| ≤
        ((N : ℝ) * Real.sqrt n) ^ (2 ^ d - 1) := by
      calc ∏ ε ∈ Finset.univ.erase (fun _ : Fin d => true), |G ε|
          ≤ ∏ _ε ∈ Finset.univ.erase (fun _ : Fin d => true), ((N : ℝ) * Real.sqrt n) := by
            gcongr with ε _; exact hG_le ε
        _ = ((N : ℝ) * Real.sqrt n) ^ (2 ^ d - 1) := by
            rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
                Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hden_pos : (0 : ℝ) < ((N : ℝ) * Real.sqrt n) ^ (2 ^ d - 1) := by
      have : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
      have : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
      positivity
    rw [div_le_iff₀ hden_pos]
    calc (2 : ℝ) ^ (2 ^ (d - 1))
        ≤ |∑ i : Fin N, bsign (v i) * Real.sqrt (c i)| *
          ∏ ε ∈ Finset.univ.erase (fun _ : Fin d => true), |G ε| := hge
      _ ≤ |∑ i : Fin N, bsign (v i) * Real.sqrt (c i)| * ((N : ℝ) * Real.sqrt n) ^ (2 ^ d - 1) :=
          mul_le_mul_of_nonneg_left hrest (abs_nonneg _)

/-- **GRAND THEOREM 4B (Odd-Hyperplane Rank-`d` Half-Norm Collapse + Unconditional Even-Parity Boost)**:
    Whenever `d ≥ 2`, `N ≥ 2`, `n ≥ 1`, and there exists a parity character `χ : Fin d → Bool`
    with `chiInt χ (S i) = -1` for every `i : Fin N` (the odd-hyperplane condition satisfied
    automatically by `r` independent even-size multiplicative square relations on `2k` square roots,
    giving `d = 2k - r`):
    1. The degree halves from `2^d` to `2^(d - 1)`, yielding
         `|Δ| ≥ 1 / ((N √n)^(2^(d - 1) - 1)) = N^(-(2^(d - 1) - 1)) · n^(-(2^(d - 2) - 1/2))`
       (at `k = 3`: `-31/2 → -15/2 → -7/2 → -3/2 → -1/2` as `r = 0, 1, 2, 3, 4`!).
    2. Under even parity `∑ c_i ≡ 0 (mod 2)`, this improves unconditionally by `2^(2^(d - 2))`! -/
theorem galois_tower_odd_hyperplane_lower_bound (d N n : ℕ) (hd : 2 ≤ d) (hN : 1 ≤ N) (hn : 1 ≤ n)
    (q : Fin d → ℕ) (c : Fin N → ℕ) (m : Fin N → ℕ) (S : Fin N → Fin d → Bool)
    (hc : ∀ i, c i ≤ n) (hrep : ∀ i, c i = (m i) ^ 2 * maskProd q (S i))
    (χ : Fin d → Bool) (hodd : ∀ i : Fin N, chiInt χ (S i) = -1)
    (v : Fin N → Bool)
    (hne : (∑ i : Fin N, bsign (v i) * Real.sqrt (c i)) ≠ 0) :
    1 / (((N : ℝ) * Real.sqrt n) ^ (2 ^ (d - 1) - 1)) ≤
    |∑ i : Fin N, bsign (v i) * Real.sqrt (c i)| := by
  -- Find an index `j0` with `χ j0 = false` (must exist since `chiInt χ (S 0) = -1 ≠ 1`)
  have hex_j : ∃ j0 : Fin d, χ j0 = false := by
    by_contra hall; push_neg at hall
    have htrue : χ = fun _ => true := by ext j; exact Bool.eq_true_of_not_eq_false (hall j)
    have h0 := hodd ⟨0, by omega⟩
    rw [htrue, chiInt_true] at h0; omega
  rcases hex_j with ⟨j0, hj0⟩
  obtain ⟨d', hd_eq⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  subst hd_eq
  simp only [Nat.add_sub_cancel]
  have hd'1 : 1 ≤ d' := by omega
  let a := subsetTower Finset.univ v m S
  -- Lift `w : Fin d' → Bool` to `lift w : Fin (d' + 1) → Bool` with `(lift w) j0 = true`
  let lift : (Fin d' → Bool) → (Fin (d' + 1) → Bool) := fun w =>
    combBasis (fun t => stdBasis (d' + 1) (j0.succAbove t)) w
  have hlift_j0 : ∀ w : Fin d' → Bool, lift w j0 = true := by
    intro w
    have hval : bval (lift w j0) = 1 := by
      simp only [lift, bsign_combBasis_coord]
      refine Finset.prod_eq_one (fun t _ => ?_)
      have hne' : j0 ≠ j0.succAbove t := (Fin.succAbove_ne j0 t).symm
      simp [stdBasis, Function.update_of_ne hne', bval]
    cases h : lift w j0 <;> simp [h, bval] at hval ⊢
  have hlift_bxor : ∀ w₁ w₂, lift (bxor w₁ w₂) = bxor (lift w₁) (lift w₂) :=
    fun w₁ w₂ => combBasis_bxor _ w₁ w₂
  have hlift_true : lift (fun _ => true) = fun _ => true := combBasis_true _
  have hlift_surj : ∀ ε : Fin (d' + 1) → Bool, ε j0 = true → ∃ w : Fin d' → Bool, lift w = ε := by
    intro ε hε
    refine ⟨fun t => ε (j0.succAbove t), ?_⟩
    ext j
    have hval : bval (lift (fun t => ε (j0.succAbove t)) j) = bval (ε j) := by
      conv_rhs => rw [← combBasis_stdBasis (d' + 1) ε]
      rw [bsign_combBasis_coord]
      simp only [lift, bsign_combBasis_coord]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j0), if_neg (by simp [hε]), one_mul]
      refine Finset.prod_bij (fun t _ => j0.succAbove t) ?_ ?_ ?_ ?_
      · intro t _; exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne j0 t, Finset.mem_univ _⟩
      · intro t1 _ t2 _ h; exact Fin.succAbove_right_injective h
      · intro u hu
        rcases Fin.exists_succAbove_eq (Finset.mem_erase.mp hu).1 with ⟨t, rfl⟩
        exact ⟨t, Finset.mem_univ t, rfl⟩
      · intro _ _; rfl
    cases h1 : lift (fun t => ε (j0.succAbove t)) j <;> cases h2 : ε j <;> simp [h1, h2, bval] at hval ⊢
  -- Half-norm `P_half` over the `2^d'` vectors `lift w` (with `j0` fixed to `true`)
  let G : (Fin d' → Bool) → ℝ := fun w =>
    ∑ i : Fin N, bsign (v i) * chiR (lift w) (S i) * Real.sqrt (c i)
  have hG_eval : ∀ w, evalTower q (actTower (lift w) a) = G w :=
    fun w => evalTower_act_subsetTower q Finset.univ v m S c hrep (lift w)
  have hG_true : G (fun _ => true) = ∑ i : Fin N, bsign (v i) * Real.sqrt (c i) := by
    simp [G, hlift_true, chiR_true]
  let P_half : SqrtTower (d' + 1) := finsetProdTower q Finset.univ (fun w : Fin d' → Bool => actTower (lift w) a)
  have hP_eval : evalTower q P_half = ∏ w : Fin d' → Bool, G w := by
    rw [evalTower_finsetProd]; exact Finset.prod_congr rfl (fun w _ => hG_eval w)
  -- Key: `actTower χ a = negTower a`, so every `g` either permutes `lift` OR permutes and negates all `2^d'` factors!
  have hact_chi : actTower χ a = negTower a := by
    ext M
    simp only [actTower, negTower, a, subsetTower, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    split_ifs with hSM
    · rw [← hSM, hodd i]; ring
    · simp
  have hP_inv : ∀ g : Fin (d' + 1) → Bool, actTower g P_half = P_half := by
    intro g
    rw [actTower_finsetProd]
    by_cases hg : g j0 = true
    · rcases hlift_surj g hg with ⟨wg, hwg⟩
      let shift : (Fin d' → Bool) ≃ (Fin d' → Bool) :=
        { toFun := fun w => bxor wg w
          invFun := fun w => bxor wg w
          left_inv := fun w => by dsimp only; rw [← bxor_assoc, bxor_self, bxor_true_left]
          right_inv := fun w => by dsimp only; rw [← bxor_assoc, bxor_self, bxor_true_left] }
      refine finsetProdTower_equiv q shift _ _ (fun w => ?_)
      rw [actTower_bxor, ← hwg, ← hlift_bxor]; rfl
    · have hgf : g j0 = false := Bool.eq_false_iff.mpr hg
      have hgx : bxor g χ j0 = true := by simp [bxor, hgf, hj0]
      rcases hlift_surj (bxor g χ) hgx with ⟨wg, hwg⟩
      have hg_eq : g = bxor (lift wg) χ := by rw [hwg, bxor_assoc, bxor_self, bxor_true_right]
      have hcard_even : Even (Finset.univ : Finset (Fin d' → Bool)).card := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd'1
        exact ⟨2 ^ k, by ring⟩
      have hneg_each : finsetProdTower q Finset.univ (fun w => actTower g (actTower (lift w) a)) =
          finsetProdTower q Finset.univ (fun w => negTower (actTower (lift (bxor wg w)) a)) := by
        refine finsetProdTower_congr q _ _ _ (fun w _ => ?_)
        rw [hg_eq, actTower_bxor, bxor_assoc, bxor_comm χ, ← bxor_assoc, ← hlift_bxor,
            ← actTower_bxor, hact_chi, actTower_neg]
      rw [hneg_each, finsetProdTower_neg_even q _ hcard_even]
      let shift : (Fin d' → Bool) ≃ (Fin d' → Bool) :=
        { toFun := fun w => bxor wg w
          invFun := fun w => bxor wg w
          left_inv := fun w => by dsimp only; rw [← bxor_assoc, bxor_self, bxor_true_left]
          right_inv := fun w => by dsimp only; rw [← bxor_assoc, bxor_self, bxor_true_left] }
      exact finsetProdTower_equiv q shift _ _ (fun _ => rfl)
  by_cases hP0 : ∏ w : Fin d' → Bool, G w = 0
  · -- Degenerate: some `G w0 = 0`, so `2` terms split `Finset.univ` into `I_pos` and rank drops to `d' - 1` (even better: `d'`!)
    rw [Finset.prod_eq_zero_iff] at hP0
    rcases hP0 with ⟨w0, _, hw0⟩
    have hw0_ne : w0 ≠ fun _ => true := by intro h; apply hne; rw [← hG_true, ← h]; exact hw0
    have hex_t : ∃ t0 : Fin d', w0 t0 = false := by
      by_contra hall; push_neg at hall
      apply hw0_ne; ext t; exact Bool.eq_true_of_not_eq_false (hall t)
    rcases hex_t with ⟨t0, ht0⟩
    set I_pos : Finset (Fin N) := Finset.univ.filter (fun i => chiInt (lift w0) (S i) = 1)
    have hhalf : ∑ i : Fin N, bsign (v i) * Real.sqrt (c i) =
        2 * ∑ i ∈ I_pos, bsign (v i) * Real.sqrt (c i) := by
      have hadd : (∑ i : Fin N, bsign (v i) * Real.sqrt (c i)) + G w0 =
          2 * ∑ i ∈ I_pos, bsign (v i) * Real.sqrt (c i) := by
        simp only [G, I_pos, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [← chiInt_cast]
        rcases chiInt_eq_one_or_neg_one (lift w0) (S i) with h1 | h1 <;> simp [h1] <;> ring
      linarith
    have hne_pos : ∑ i ∈ I_pos, bsign (v i) * Real.sqrt (c i) ≠ 0 := by
      intro h0; apply hne; rw [hhalf, h0, mul_zero]
    -- `d' + 1` coordinates minus `t0` leaves a `d'`-vector basis spanning ALL of `I_pos`!
    let j_drop : Fin (d' + 1) := j0.succAbove t0
    let basis' : Fin d' → (Fin (d' + 1) → Bool) := fun t => stdBasis (d' + 1) (j_drop.succAbove t)
    have hlift_w0_jdrop : lift w0 j_drop = false := by
      have hval : bval (lift w0 j_drop) = -1 := by
        simp only [lift, bsign_combBasis_coord]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t0)]
        have h1 : (if w0 t0 = false then bval (stdBasis (d' + 1) (j0.succAbove t0) j_drop) else 1) = -1 := by
          simp [ht0, j_drop, stdBasis, bval]
        have h2 : ∏ t ∈ Finset.univ.erase t0,
            (if w0 t = false then bval (stdBasis (d' + 1) (j0.succAbove t) j_drop) else 1) = 1 := by
          refine Finset.prod_eq_one (fun t ht => ?_)
          have hne' : j_drop ≠ j0.succAbove t := by
            intro heq; exact (Finset.mem_erase.mp ht).1 (Fin.succAbove_right_injective heq).symm
          simp [stdBasis, Function.update_of_ne hne', bval]
        rw [h1, h2, mul_one]
      cases h : lift w0 j_drop <;> simp [h, bval] at hval ⊢
    have hspan' : ∀ g : Fin (d' + 1) → Bool, ∃ w' : Fin d' → Bool,
        ∀ i ∈ I_pos, chiInt g (S i) = chiInt (combBasis basis' w') (S i) := by
      intro g
      let w1 : Fin (d' + 1) → Bool := if g j_drop = true then g else bxor g (lift w0)
      have hw1_jd : w1 j_drop = true := by
        simp only [w1]; split_ifs with h
        · exact h
        · have hf : g j_drop = false := Bool.eq_false_iff.mpr h
          simp [bxor, hf, hlift_w0_jdrop]
      have hw1_act : ∀ i ∈ I_pos, chiInt g (S i) = chiInt w1 (S i) := by
        intro i hi
        have hi1 : chiInt (lift w0) (S i) = 1 := (Finset.mem_filter.mp hi).2
        simp only [w1]; split_ifs with h
        · rfl
        · rw [chiInt_bxor, hi1, mul_one]
      refine ⟨fun t => w1 (j_drop.succAbove t), fun i hi => ?_⟩
      rw [hw1_act i hi]
      conv_lhs => rw [← combBasis_stdBasis (d' + 1) w1]
      rw [chiInt_combBasis, chiInt_combBasis]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j_drop), if_neg (by simp [hw1_jd]), one_mul]
      symm
      refine Finset.prod_bij (fun t _ => j_drop.succAbove t) ?_ ?_ ?_ ?_
      · intro t _; exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne j_drop t, Finset.mem_univ _⟩
      · intro t1 _ t2 _ h; exact Fin.succAbove_right_injective h
      · intro u hu
        rcases Fin.exists_succAbove_eq (Finset.mem_erase.mp hu).1 with ⟨t, rfl⟩
        exact ⟨t, Finset.mem_univ t, rfl⟩
      · intro _ _; rfl
    have hdesc := galois_tower_descent d' n hN hn q c m S hc hrep v I_pos basis' hspan' hne_pos
    rw [hhalf, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hpos : (0 : ℝ) ≤ 1 / ((N : ℝ) * Real.sqrt n) ^ (2 ^ d' - 1) := by positivity
    linarith
  · -- Non-degenerate: `|∏_{w : Fin d' → Bool} G w| ≥ 1`, each `|G w| ≤ N √n`!
    rcases tower_invariant_is_int q P_half hP_inv with ⟨z, hz⟩
    have hz_ne : z ≠ 0 := by intro h0; apply hP0; rw [← hP_eval, hz, h0]; simp
    have hge1 : (1 : ℝ) ≤ |∏ w : Fin d' → Bool, G w| := by
      rw [← hP_eval, hz]; exact_mod_cast Int.one_le_abs hz_ne
    rw [← Finset.mul_prod_erase Finset.univ G (Finset.mem_univ (fun _ => true)),
        abs_mul, Finset.abs_prod, hG_true] at hge1
    have hG_le : ∀ w : Fin d' → Bool, |G w| ≤ (N : ℝ) * Real.sqrt n := by
      intro w
      calc |G w|
          ≤ ∑ i : Fin N, |bsign (v i) * chiR (lift w) (S i) * Real.sqrt (c i)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin N, Real.sqrt (c i) := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), ← chiInt_cast]
            have hbv : |bsign (v i)| = 1 := by cases v i <;> simp [bsign]
            have hch : |((chiInt (lift w) (S i) : ℤ) : ℝ)| = 1 := by
              rcases chiInt_eq_one_or_neg_one (lift w) (S i) with h | h <;> simp [h]
            rw [hbv, hch, one_mul, one_mul]
        _ ≤ ∑ _i : Fin N, Real.sqrt n := Finset.sum_le_sum (fun i _ => Real.sqrt_le_sqrt (by exact_mod_cast hc i))
        _ = (N : ℝ) * Real.sqrt n := by simp [Finset.sum_const, nsmul_eq_mul]
    have hrest : ∏ w ∈ Finset.univ.erase (fun _ : Fin d' => true), |G w| ≤
        ((N : ℝ) * Real.sqrt n) ^ (2 ^ d' - 1) := by
      calc ∏ w ∈ Finset.univ.erase (fun _ : Fin d' => true), |G w|
          ≤ ∏ _w ∈ Finset.univ.erase (fun _ : Fin d' => true), ((N : ℝ) * Real.sqrt n) := by
            gcongr with w _; exact hG_le w
        _ = ((N : ℝ) * Real.sqrt n) ^ (2 ^ d' - 1) := by
            rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
                Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hden_pos : (0 : ℝ) < ((N : ℝ) * Real.sqrt n) ^ (2 ^ d' - 1) := by
      have : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
      positivity
    rw [div_le_iff₀ hden_pos]
    calc (1 : ℝ)
        ≤ |∑ i : Fin N, bsign (v i) * Real.sqrt (c i)| *
          ∏ w ∈ Finset.univ.erase (fun _ : Fin d' => true), |G w| := hge1
      _ ≤ |∑ i : Fin N, bsign (v i) * Real.sqrt (c i)| * ((N : ℝ) * Real.sqrt n) ^ (2 ^ d' - 1) :=
          mul_le_mul_of_nonneg_left hrest (abs_nonneg _)

/-! ### Part 4: Theorem 4C — Prime-Smooth Factorization & k-Independent P-Smooth Corollary -/

/-- **Prime-Smooth Square-Free Decomposition**:
    For any finite list of generators `primes : Fin d → ℕ` and any positive integer `c ≥ 1`
    whose prime divisors all lie in `Set.range primes`, there exist `m : ℕ` and `S : Fin d → Bool`
    such that `c = m² · ∏_{j ∈ S} primes j`. -/
theorem smooth_factor_decomp {d : ℕ} (primes : Fin d → ℕ) :
    ∀ (c : ℕ), 1 ≤ c → (∀ p : ℕ, Nat.Prime p → p ∣ c → ∃ j : Fin d, primes j = p) →
      ∃ (m : ℕ) (S : Fin d → Bool), c = m ^ 2 * maskProd primes S := by
  intro c
  induction c using Nat.strong_induction_on with
  | ind c ih =>
    intro hc1 hsmooth
    by_cases h1 : c = 1
    · subst h1
      exact ⟨1, fun _ => false, by simp [maskProd]⟩
    · set p := c.minFac
      have hp_prime : Nat.Prime p := Nat.minFac_prime h1
      have hp_dvd : p ∣ c := Nat.minFac_dvd c
      rcases hp_dvd with ⟨c', hc'⟩
      have hc'_pos : 1 ≤ c' := by
        by_contra h0; have : c' = 0 := by omega
        rw [this, mul_zero] at hc'; omega
      have hc'_lt : c' < c := by
        have hp2 : 2 ≤ p := hp_prime.two_le
        nlinarith
      have hc'_smooth : ∀ q : ℕ, Nat.Prime q → q ∣ c' → ∃ j : Fin d, primes j = q :=
        fun q hq hqd => hsmooth q hq (dvd_trans hqd ⟨p, by linarith⟩)
      rcases ih c' hc'_lt hc'_pos hc'_smooth with ⟨m', S', hm'⟩
      rcases hsmooth p hp_prime ⟨c', hc'⟩ with ⟨j0, hj0⟩
      by_cases hSj : S' j0 = true
      · -- `j0` is already in `S'`: absorb `p * p = p²` into `(m' * p)²` and clear bit `j0`!
        let S : Fin d → Bool := Function.update S' j0 false
        refine ⟨m' * p, S, ?_⟩
        have hmp : maskProd primes S' = p * maskProd primes S := by
          simp only [maskProd]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j0),
              ← Finset.mul_prod_erase Finset.univ (fun j => if S j = true then primes j else 1) (Finset.mem_univ j0)]
          have h1' : (if S' j0 = true then primes j0 else 1) = p := by simp [hSj, hj0]
          have h2' : (if S j0 = true then primes j0 else 1) = 1 := by simp [S]
          have hrest : ∏ j ∈ Finset.univ.erase j0, (if S' j = true then primes j else 1) =
              ∏ j ∈ Finset.univ.erase j0, (if S j = true then primes j else 1) := by
            refine Finset.prod_congr rfl (fun j hj => ?_)
            have hne : j ≠ j0 := (Finset.mem_erase.mp hj).1
            simp [S, Function.update_of_ne hne]
          rw [h1', h2', one_mul, hrest]
        rw [hc', hm', hmp]; ring
      · -- `j0` is not in `S'`: set bit `j0` to `true`!
        have hSf : S' j0 = false := Bool.eq_false_iff.mpr hSj
        let S : Fin d → Bool := Function.update S' j0 true
        refine ⟨m', S, ?_⟩
        have hmp : maskProd primes S = p * maskProd primes S' := by
          simp only [maskProd]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j0),
              ← Finset.mul_prod_erase Finset.univ (fun j => if S' j = true then primes j else 1) (Finset.mem_univ j0)]
          have h1' : (if S j0 = true then primes j0 else 1) = p := by simp [S, hj0]
          have h2' : (if S' j0 = true then primes j0 else 1) = 1 := by simp [hSf]
          have hrest : ∏ j ∈ Finset.univ.erase j0, (if S j = true then primes j else 1) =
              ∏ j ∈ Finset.univ.erase j0, (if S' j = true then primes j else 1) := by
            refine Finset.prod_congr rfl (fun j hj => ?_)
            have hne : j ≠ j0 := (Finset.mem_erase.mp hj).1
            simp [S, Function.update_of_ne hne]
          rw [h1', h2', one_mul, hrest]
        rw [hc', hm', hmp]; ring

/-- **GRAND THEOREM 4C (`P`-Smooth SSR Separation Bound — Exponent Independent of `k`!)**:
    For ANY finite set of `d ≥ 1` primes `primes : Fin d → ℕ`, ANY `k ≥ 1`, ANY `n ≥ 1`, and ANY
    `a, b : Fin k → ℕ` in `{1, ..., n}` whose prime factors all lie in `primes`:
      `|∑ √a_i - ∑ √b_j| ≥ 1 / ((2 k · √n)^(2^d - 1)) = (2 k)^(-(2^d - 1)) · n^(-(2^(d - 1) - 1/2))`!
    The `n`-exponent `-(2^(d - 1) - 1/2)` is **completely independent of `k`**! -/
theorem p_smooth_ssr_lower_bound (d k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n)
    (primes : Fin d → ℕ)
    (a b : Fin k → ℕ)
    (ha : ∀ i, 1 ≤ a i ∧ a i ≤ n) (hb : ∀ j, 1 ≤ b j ∧ b j ≤ n)
    (ha_sm : ∀ i p, Nat.Prime p → p ∣ a i → ∃ t : Fin d, primes t = p)
    (hb_sm : ∀ j p, Nat.Prime p → p ∣ b j → ∃ t : Fin d, primes t = p)
    (hne : (∑ i : Fin k, Real.sqrt (a i)) - (∑ j : Fin k, Real.sqrt (b j)) ≠ 0) :
    1 / (((2 * k : ℝ) * Real.sqrt n) ^ (2 ^ d - 1)) ≤
    |(∑ i : Fin k, Real.sqrt (a i)) - (∑ j : Fin k, Real.sqrt (b j))| := by
  let e : Fin (2 * k) ≃ Fin k ⊕ Fin k :=
    (finCongr (by omega : 2 * k = k + k)).trans finSumFinEquiv.symm
  let c : Fin (2 * k) → ℕ := fun i => Sum.elim a b (e i)
  let v : Fin (2 * k) → Bool := fun i => Sum.elim (fun _ => true) (fun _ => false) (e i)
  have hc1 : ∀ i, 1 ≤ c i ∧ c i ≤ n := fun i => by
    simp only [c]; cases e i with | inl j => exact ha j | inr j => exact hb j
  have hc_sm : ∀ i p, Nat.Prime p → p ∣ c i → ∃ t : Fin d, primes t = p := fun i p hp hpd => by
    simp only [c] at hpd; cases h : e i with
    | inl j => rw [h] at hpd; exact ha_sm j p hp hpd
    | inr j => rw [h] at hpd; exact hb_sm j p hp hpd
  have hdecomp : ∀ i : Fin (2 * k), ∃ (m : ℕ) (S : Fin d → Bool), c i = m ^ 2 * maskProd primes S :=
    fun i => smooth_factor_decomp primes (c i) (hc1 i).1 (hc_sm i)
  choose m S hrep using hdecomp
  have hsum : ∑ i : Fin (2 * k), bsign (v i) * Real.sqrt (c i) =
      (∑ i : Fin k, Real.sqrt (a i)) - (∑ j : Fin k, Real.sqrt (b j)) := by
    rw [Fintype.sum_equiv e _ (fun s => bsign (Sum.elim (fun _ => true) (fun _ => false) s) *
        Real.sqrt ((Sum.elim a b s : ℕ) : ℝ)) (fun _ => rfl)]
    rw [Fintype.sum_sum_type]; simp [bsign, sub_eq_add_neg]
  have hres := galois_tower_lower_bound d (2 * k) n (by omega) hn primes c m S
    (fun i => (hc1 i).2) hrep v (by rw [hsum]; exact hne)
  rw [hsum] at hres
  simpa [Nat.cast_mul, Nat.cast_ofNat] using hres

/-- **Corollary 4D (Universal `5`-Smooth SSR Bound — `n^(-7/2)` for ALL `k ≥ 1`!)**:
    For EVERY `k ≥ 1`, `n ≥ 1`, and ALL `5`-smooth integers `a_i, b_j ∈ {1, ..., n}`
    (i.e. all prime divisors `≤ 5`, which includes EVERY integer in `{1, 2, 3, 4, 5, 6}`!):
      `|∑ √a_i - ∑ √b_j| ≥ 1 / ((2 k · √n)⁷) = (2 k)⁻⁷ · n^(-7/2)`. -/
theorem five_smooth_ssr_lower_bound (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n)
    (a b : Fin k → ℕ)
    (ha : ∀ i, 1 ≤ a i ∧ a i ≤ n) (hb : ∀ j, 1 ≤ b j ∧ b j ≤ n)
    (ha_sm : ∀ i p, Nat.Prime p → p ∣ a i → p ≤ 5)
    (hb_sm : ∀ j p, Nat.Prime p → p ∣ b j → p ≤ 5)
    (hne : (∑ i : Fin k, Real.sqrt (a i)) - (∑ j : Fin k, Real.sqrt (b j)) ≠ 0) :
    1 / (((2 * k : ℝ) * Real.sqrt n) ^ 7) ≤
    |(∑ i : Fin k, Real.sqrt (a i)) - (∑ j : Fin k, Real.sqrt (b j))| := by
  let primes : Fin 3 → ℕ := ![2, 3, 5]
  have hp_mem : ∀ p : ℕ, Nat.Prime p → p ≤ 5 → ∃ t : Fin 3, primes t = p := by
    intro p hp h5
    have hp2 : 2 ≤ p := hp.two_le
    interval_cases p
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exfalso; exact absurd hp (by decide)
    · exact ⟨2, rfl⟩
  have hres := p_smooth_ssr_lower_bound 3 k n hk hn primes a b ha hb
    (fun i p hp hd => hp_mem p hp (ha_sm i p hp hd))
    (fun j p hp hd => hp_mem p hp (hb_sm j p hp hd)) hne
  simpa using hres

end SSRK3
