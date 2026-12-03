import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic
import SSRK3.AllKParseval

/-!
# Universal All-k Spread-L Bounds & Exact Balanced Parseval Identity (Theorems 3A & 3B)

This module proves the universal all-`k` clustered / spread-`L` separation theorem using
the exact Balanced Parseval Identity:

1. **Exact Balanced Parseval Identity (`balanced_parseval_identity`)**:
   Over the `C(2k - 1, k - 1) = (1/2) C(2k, k)` balanced half-norm sign vectors
   `B_k = {τ : Fin (2k - 1) → Bool | #true(τ) = k - 1}` (fixing `σ_0 = +1`, so `k` signs `+`
   and `k` signs `-`):
     `∑_{τ ∈ B_k} (x_0 + ∑_i bsign(τ_i) x_{i+1})² = (C(2k-1, k-1) / (2k - 1)) · (1/2) ∑_{p,q} (x_p - x_q)²`.

2. **Popoviciu Pairwise-Difference Bound (`pairwise_sq_diff_le`)**:
   For `x : Fin (2k) → ℝ` with `lo ≤ x_p ≤ hi`:
     `(1/2) ∑_{p,q} (x_p - x_q)² ≤ k² (hi - lo)²`.

3. **Theorem 3A (`all_k_spread_lower_bound` & `all_k_spread_lower_bound_nl`)**:
   For EVERY `k ≥ 2`, `m ≥ 1`, `L ≥ 1`, and `a, b : Fin k → ℕ` in `[m, m + L]` (`n = m + L`)
   with `Δ ≠ 0`, setting `C = C(2k - 1, k - 1)`, `N_bal = C - 1 = (1/2) C(2k, k) - 1`, and
   `U = 2^(2k - 1) - C`:
     `|Δ| ≥ (√(m + L) + √m)^N_bal / (K_bal(k) · K_unbal(k) · (m + L)^(U / 2) · L^N_bal)`
         `≥ 1 / (K_bal(k) · K_unbal(k) · (m + L)^((2^(2k-1) - C(2k, k) + 1) / 2) · L^N_bal)`.
   This saves `N_bal(k) = (1/2) C(2k, k) - 1` full integer powers of `n` unconditionally for
   ALL `k ≥ 2` (`k = 2`: `n^(-3/2) L^(-2)`, `+1` power over v2; `k = 3`: `n^(-13/2) L^(-9)`
   with constant improved by `> 3.2 × 10⁴×` over v2 at `m ≥ L`; `k = 4`: `n^(-59/2) L^(-34)`,
   `+9` full powers of `n` over v2!).

4. **Theorem 3B (`all_k_spread_even_parity_lower_bound`)**:
   Under even parity `∑ a_i ≡ ∑ b_j (mod 2)`, the bound improves by an additional universal
   factor of `2^(2^(2k - 2))` (`16×` at `k = 2`, `65 536×` at `k = 3`, `2⁶⁴×` at `k = 4`).
-/

namespace SSRK3

open scoped BigOperators

set_option maxHeartbeats 400000

/-! ### Part 1: Combinatorial Counts & Balanced Sign Vectors -/

/-- Number of `true` entries in a boolean vector `σ : Fin M → Bool`. -/
def trueCount {M : ℕ} (σ : Fin M → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin M => σ i = true)).card

/-- Full set of balanced sign vectors in `Fin (2k) → Bool` (`k` plus signs, `k` minus signs). -/
def balFull (k : ℕ) : Finset (Fin (2 * k) → Bool) :=
  Finset.univ.filter (fun σ => trueCount σ = k)

/-- Half-norm balanced sign vectors in `Fin (2k - 1) → Bool` (with leading sign `+1`,
    so `k - 1` remaining `true` entries). -/
def balHalf (k : ℕ) : Finset (Fin (2 * k - 1) → Bool) :=
  Finset.univ.filter (fun τ => trueCount τ = k - 1)

/-- Cardinality of `{σ : Fin M → Bool | trueCount σ = r}` equals `M.choose r`. -/
lemma card_trueCount_eq (M r : ℕ) :
    ((Finset.univ : Finset (Fin M → Bool)).filter (fun σ => trueCount σ = r)).card =
    Nat.choose M r := by
  let f : (Fin M → Bool) ≃ Finset (Fin M) :=
    { toFun := fun σ => Finset.univ.filter (fun i => σ i = true)
      invFun := fun s i => decide (i ∈ s)
      left_inv := fun σ => by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
        cases σ i <;> simp
      right_inv := fun s => by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] }
  have hcard : ((Finset.univ : Finset (Fin M → Bool)).filter (fun σ => trueCount σ = r)).card =
      ((Finset.univ : Finset (Finset (Fin M))).filter (fun s => s.card = r)).card := by
    refine Finset.card_bij (fun σ _ => f σ) ?_ ?_ ?_
    · intro σ hσ; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢; exact hσ
    · intro σ1 _ σ2 _ h; exact f.injective h
    · intro s hs; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      refine ⟨f.symm s, ?_, f.apply_symm_apply s⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      change (f (f.symm s)).card = r
      rw [f.apply_symm_apply]; exact hs
  rw [hcard]
  have hpow : (Finset.univ : Finset (Finset (Fin M))).filter (fun s => s.card = r) =
      Finset.powersetCard r (Finset.univ : Finset (Fin M)) := by
    ext s; simp [Finset.mem_powersetCard]
  rw [hpow, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

lemma card_balFull (k : ℕ) : (balFull k).card = Nat.choose (2 * k) k :=
  card_trueCount_eq (2 * k) k

lemma card_balHalf (k : ℕ) : (balHalf k).card = Nat.choose (2 * k - 1) (k - 1) :=
  card_trueCount_eq (2 * k - 1) (k - 1)

/-- Exact identity `2 * choose (2k - 1) (k - 1) = choose (2k) k` for `k ≥ 1`. -/
lemma two_mul_choose_half (k : ℕ) (hk : 1 ≤ k) :
    2 * Nat.choose (2 * k - 1) (k - 1) = Nat.choose (2 * k) k := by
  have h1 : (2 * k - 1) + 1 = 2 * k := by omega
  have h2 : (k - 1) + 1 = k := by omega
  have hpas := Nat.choose_succ_succ (2 * k - 1) (k - 1)
  rw [show (2 * k - 1).succ = 2 * k by omega, show (k - 1).succ = k by omega] at hpas
  have hsym : Nat.choose (2 * k - 1) k = Nat.choose (2 * k - 1) (k - 1) := by
    rw [← Nat.choose_symm (show k ≤ 2 * k - 1 by omega), show 2 * k - 1 - k = k - 1 by omega]
  omega

/-- For `k ≥ 2`, `3 * choose (2k - 1) (k - 1) ≤ 2^(2k - 1) - 2^(k - 1) + 2` when `k ≥ 3`,
    and `choose (2k - 1) (k - 1) ≤ 2^(2k - 2)` for all `k ≥ 2`. -/
lemma choose_half_step (k : ℕ) (hk : 1 ≤ k) :
    (k + 1) * Nat.choose (2 * (k + 1) - 1) ((k + 1) - 1) =
    2 * (2 * k + 1) * Nat.choose (2 * k - 1) (k - 1) := by
  have h1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  have h2 : (k + 1) - 1 = k := by omega
  rw [h1, h2]
  have hf1 := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k + 1 by omega)
  have hf2 := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
  have hsub1 : 2 * k + 1 - k = k + 1 := by omega
  have hsub2 : 2 * k - k = k := by omega
  rw [hsub1, Nat.factorial_succ (k)] at hf1
  rw [hsub2] at hf2
  have hfac_eq : (2 * k + 1).factorial = (2 * k + 1) * (2 * k).factorial := Nat.factorial_succ (2 * k)
  have hpos : 0 < k.factorial * k.factorial := Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos k)
  have hmul : (Nat.choose (2 * k + 1) k * (k + 1)) * (k.factorial * k.factorial) =
      (Nat.choose (2 * k) k * (2 * k + 1)) * (k.factorial * k.factorial) := by
    calc (Nat.choose (2 * k + 1) k * (k + 1)) * (k.factorial * k.factorial)
        = Nat.choose (2 * k + 1) k * k.factorial * ((k + 1) * k.factorial) := by ring
      _ = (2 * k + 1).factorial := hf1
      _ = (2 * k + 1) * (2 * k).factorial := hfac_eq
      _ = (2 * k + 1) * (Nat.choose (2 * k) k * k.factorial * k.factorial) := by rw [← hf2]
      _ = (Nat.choose (2 * k) k * (2 * k + 1)) * (k.factorial * k.factorial) := by ring
  have habs : Nat.choose (2 * k + 1) k * (k + 1) = Nat.choose (2 * k) k * (2 * k + 1) :=
    Nat.eq_of_mul_eq_mul_right hpos hmul
  have h2c := two_mul_choose_half k hk
  nlinarith

lemma choose_half_le_quarter_pow (k : ℕ) (hk : 2 ≤ k) :
    Nat.choose (2 * k - 1) (k - 1) ≤ 2 ^ (2 * k - 2) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hstep := choose_half_step k (by omega)
    have h4 : 2 * (2 * k + 1) ≤ 4 * (k + 1) := by omega
    have hmul : (k + 1) * Nat.choose (2 * (k + 1) - 1) ((k + 1) - 1) ≤
        (k + 1) * (4 * Nat.choose (2 * k - 1) (k - 1)) := by nlinarith
    have hle4 : Nat.choose (2 * (k + 1) - 1) ((k + 1) - 1) ≤ 4 * Nat.choose (2 * k - 1) (k - 1) :=
      Nat.le_of_mul_le_mul_left hmul (by omega)
    have hpow : 2 ^ (2 * (k + 1) - 2) = 4 * 2 ^ (2 * k - 2) := by
      have : 2 * (k + 1) - 2 = (2 * k - 2) + 2 := by omega
      rw [this, pow_add]; ring
    omega

lemma three_mul_choose_half_bound (k : ℕ) (hk : 3 ≤ k) :
    3 * Nat.choose (2 * k - 1) (k - 1) + 2 ^ (k - 1) ≤ 2 ^ (2 * k - 1) + 2 := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hstep := choose_half_step k (by omega)
    have h4 : 2 * (2 * k + 1) ≤ 4 * (k + 1) := by omega
    have hle4 : Nat.choose (2 * (k + 1) - 1) ((k + 1) - 1) ≤ 4 * Nat.choose (2 * k - 1) (k - 1) := by
      have hmul : (k + 1) * Nat.choose (2 * (k + 1) - 1) ((k + 1) - 1) ≤
          (k + 1) * (4 * Nat.choose (2 * k - 1) (k - 1)) := by nlinarith
      exact Nat.le_of_mul_le_mul_left hmul (by omega)
    have hp1 : 2 ^ (2 * (k + 1) - 1) = 4 * 2 ^ (2 * k - 1) := by
      have : 2 * (k + 1) - 1 = (2 * k - 1) + 2 := by omega
      rw [this, pow_add]; ring
    have hp2 : 2 ^ ((k + 1) - 1) = 2 * 2 ^ (k - 1) := by
      have : (k + 1) - 1 = (k - 1) + 1 := by omega
      rw [this, pow_succ]; ring
    have h2k_ge : 4 ≤ 2 ^ (k - 1) := by
      have : 2 ^ 2 ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      simpa using this
    omega

lemma choose_half_ge_three (k : ℕ) (hk : 2 ≤ k) :
    3 ≤ Nat.choose (2 * k - 1) (k - 1) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hstep := choose_half_step k (by omega)
    have hge : 2 * (k + 1) ≤ 2 * (2 * k + 1) := by omega
    have : (k + 1) * Nat.choose (2 * (k + 1) - 1) ((k + 1) - 1) ≥ (k + 1) * (2 * Nat.choose (2 * k - 1) (k - 1)) := by
      nlinarith
    have h2 : 2 * Nat.choose (2 * k - 1) (k - 1) ≤ Nat.choose (2 * (k + 1) - 1) ((k + 1) - 1) :=
      Nat.le_of_mul_le_mul_left this (by omega)
    omega

/-! ### Part 2: Exact Balanced Parseval Identity & Popoviciu Bound -/

/-- For every balanced sign vector `σ ∈ balFull k`, `∑ p, bsign (σ p) = 0`. -/
lemma sum_bsign_eq_zero_of_mem_balFull (k : ℕ) (σ : Fin (2 * k) → Bool) (hσ : σ ∈ balFull k) :
    ∑ p : Fin (2 * k), bsign (σ p) = 0 := by
  simp only [balFull, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
  unfold trueCount at hσ
  let T := Finset.univ.filter (fun p : Fin (2 * k) => σ p = true)
  let F := Finset.univ.filter (fun p : Fin (2 * k) => σ p = false)
  have hdisj : Disjoint T F := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [T, F, Finset.mem_filter] at h1 h2; rw [h1.2] at h2; cases h2.2
  have hunion : T ∪ F = Finset.univ := by
    ext p; simp only [T, F, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases σ p <;> simp
  have hcardF : F.card = k := by
    have := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin] at this
    change T.card = k at hσ
    omega
  rw [← hunion, Finset.sum_union hdisj]
  have hT : ∑ p ∈ T, bsign (σ p) = (k : ℝ) := by
    have : ∀ p ∈ T, bsign (σ p) = 1 := fun p hp => by
      simp only [T, Finset.mem_filter] at hp; rw [hp.2]; rfl
    change T.card = k at hσ
    rw [Finset.sum_congr rfl this, Finset.sum_const, hσ, nsmul_eq_mul, mul_one]
  have hF : ∑ p ∈ F, bsign (σ p) = -(k : ℝ) := by
    have : ∀ p ∈ F, bsign (σ p) = -1 := fun p hp => by
      simp only [F, Finset.mem_filter] at hp; rw [hp.2]; rfl
    rw [Finset.sum_congr rfl this, Finset.sum_const, hcardF, nsmul_eq_mul]; ring
  linarith

/-- Pairwise sign-product sum over `balFull k`: for any `p ≠ q`,
    `∑_{σ ∈ balFull k} bsign (σ p) * bsign (σ q) = -(C(2k, k) : ℝ) / (2k - 1)`. -/
lemma sum_balFull_bsign_mul (k : ℕ) (hk : 1 ≤ k) (p q : Fin (2 * k)) (hpq : p ≠ q) :
    ∑ σ ∈ balFull k, bsign (σ p) * bsign (σ q) =
    -(Nat.choose (2 * k) k : ℝ) / ((2 * k - 1 : ℕ) : ℝ) := by
  -- Step 1: Permutation invariance shows `∑_{σ ∈ balFull k} bsign (σ p) * bsign (σ q)` depends only on `p ≠ q`
  have hperm : ∀ (e : Equiv.Perm (Fin (2 * k))) (u v : Fin (2 * k)),
      ∑ σ ∈ balFull k, bsign (σ (e u)) * bsign (σ (e v)) =
      ∑ σ ∈ balFull k, bsign (σ u) * bsign (σ v) := by
    intro e u v
    refine Finset.sum_bij (fun σ _ => fun i => σ (e i)) ?_ ?_ ?_ ?_
    · intro σ hσ
      simp only [balFull, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      unfold trueCount at hσ ⊢
      have hbij : (Finset.univ.filter (fun i : Fin (2 * k) => σ (e i) = true)).card =
          (Finset.univ.filter (fun i : Fin (2 * k) => σ i = true)).card := by
        refine Finset.card_bij (fun i _ => e i) ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi
        · intro i1 _ i2 _ h; exact e.injective h
        · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact ⟨e.symm j, by simp [hj], e.apply_symm_apply j⟩
      rw [hbij, hσ]
    · intro σ1 _ σ2 _ h
      ext i
      have := congrFun h (e.symm i)
      simpa using this
    · intro τ hτ
      refine ⟨fun i => τ (e.symm i), ?_, by ext i; simp⟩
      simp only [balFull, Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
      unfold trueCount at hτ ⊢
      have hbij : (Finset.univ.filter (fun i : Fin (2 * k) => τ (e.symm i) = true)).card =
          (Finset.univ.filter (fun i : Fin (2 * k) => τ i = true)).card := by
        refine Finset.card_bij (fun i _ => e.symm i) ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi
        · intro i1 _ i2 _ h; exact e.symm.injective h
        · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact ⟨e j, by simp [hj], e.symm_apply_apply j⟩
      rw [hbij, hτ]
    · intro _ _; rfl
  have hconst : ∀ q' : Fin (2 * k), q' ≠ p →
      ∑ σ ∈ balFull k, bsign (σ p) * bsign (σ q') =
      ∑ σ ∈ balFull k, bsign (σ p) * bsign (σ q) := by
    intro q' hq'p
    have h := hperm (Equiv.swap q q') p q
    have hp_fix : Equiv.swap q q' p = p := Equiv.swap_apply_of_ne_of_ne hpq hq'p.symm
    have hq_swap : Equiv.swap q q' q = q' := Equiv.swap_apply_left q q'
    rw [hp_fix, hq_swap] at h
    exact h
  -- Step 2: Sum over all `q' : Fin (2k)`: `0 = |balFull k| + (2k - 1) * S(p, q)`!
  have hzero : ∑ q' : Fin (2 * k), ∑ σ ∈ balFull k, bsign (σ p) * bsign (σ q') = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun σ hσ => ?_)
    rw [← Finset.mul_sum, sum_bsign_eq_zero_of_mem_balFull k σ hσ, mul_zero]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)] at hzero
  have hdiag : ∑ σ ∈ balFull k, bsign (σ p) * bsign (σ p) = (Nat.choose (2 * k) k : ℝ) := by
    have h1 : ∀ σ ∈ balFull k, bsign (σ p) * bsign (σ p) = 1 := fun σ _ => by
      cases σ p <;> simp [bsign]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, card_balFull, nsmul_eq_mul, mul_one]
  have hoff : ∑ q' ∈ Finset.univ.erase p, ∑ σ ∈ balFull k, bsign (σ p) * bsign (σ q') =
      ((2 * k - 1 : ℕ) : ℝ) * ∑ σ ∈ balFull k, bsign (σ p) * bsign (σ q) := by
    have h1 : ∀ q' ∈ Finset.univ.erase p,
        ∑ σ ∈ balFull k, bsign (σ p) * bsign (σ q') =
        ∑ σ ∈ balFull k, bsign (σ p) * bsign (σ q) :=
      fun q' hq' => hconst q' (Finset.mem_erase.mp hq').1
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ p),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hdiag, hoff] at hzero
  have h2k1 : ((2 * k - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : 2 * k - 1 ≠ 0)
  field_simp [h2k1]
  linarith

/-- Half-norm pairwise sign-product sum over `balHalf k` (fixing leading sign `+1`):
    for any `p ≠ q` in `Fin ((2k - 1) + 1)`:
      `∑_{τ ∈ balHalf k} bsign ((Fin.cons true τ) p) * bsign ((Fin.cons true τ) q) = -(C(2k-1, k-1) : ℝ) / (2k - 1)`. -/
lemma sum_balHalf_bsign_mul (k : ℕ) (hk : 1 ≤ k) (p q : Fin ((2 * k - 1) + 1)) (hpq : p ≠ q) :
    ∑ τ ∈ balHalf k, bsign ((Fin.cons (α := fun _ => Bool) true τ) p) *
      bsign ((Fin.cons (α := fun _ => Bool) true τ) q) =
    -(Nat.choose (2 * k - 1) (k - 1) : ℝ) / ((2 * k - 1 : ℕ) : ℝ) := by
  let e : Fin ((2 * k - 1) + 1) ≃ Fin (2 * k) := finCongr (by omega)
  have hfull := sum_balFull_bsign_mul k hk (e p) (e q) (fun h => hpq (e.injective h))
  -- Split `balFull k` into `σ (e 0) = true` and `σ (e 0) = false`
  let B_pos := (balFull k).filter (fun σ => σ (e 0) = true)
  let B_neg := (balFull k).filter (fun σ => σ (e 0) = false)
  have hdisj : Disjoint B_pos B_neg := by
    rw [Finset.disjoint_left]; intro σ h1 h2
    simp only [B_pos, B_neg, Finset.mem_filter] at h1 h2; rw [h1.2] at h2; cases h2.2
  have hunion : B_pos ∪ B_neg = balFull k := by
    ext σ; simp only [B_pos, B_neg, Finset.mem_union, Finset.mem_filter]
    cases σ (e 0) <;> simp
  have hflip : ∑ σ ∈ B_neg, bsign (σ (e p)) * bsign (σ (e q)) =
      ∑ σ ∈ B_pos, bsign (σ (e p)) * bsign (σ (e q)) := by
    refine Finset.sum_bij (fun σ _ => fun i => !(σ i)) ?_ ?_ ?_ ?_
    · intro σ hσ
      simp only [B_neg, B_pos, balFull, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      unfold trueCount at hσ ⊢
      refine ⟨?_, by simp [hσ.2]⟩
      let T := Finset.univ.filter (fun i : Fin (2 * k) => σ i = true)
      let F := Finset.univ.filter (fun i : Fin (2 * k) => !(σ i) = true)
      have hd : Disjoint T F := by
        rw [Finset.disjoint_left]; intro i h1 h2
        simp only [T, F, Finset.mem_filter] at h1 h2; rw [h1.2] at h2; cases h2.2
      have hu : T ∪ F = Finset.univ := by
        ext i; simp only [T, F, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        cases σ i <;> simp
      have hc := Finset.card_union_of_disjoint hd
      rw [hu, Finset.card_univ, Fintype.card_fin] at hc
      have hT : T.card = k := hσ.1
      change F.card = k; omega
    · intro σ1 _ σ2 _ h; ext i
      have hi := congrFun h i
      cases h1 : σ1 i <;> cases h2 : σ2 i <;> simp_all
    · intro σ hσ
      refine ⟨fun i => !(σ i), ?_, by ext i; simp⟩
      simp only [B_neg, B_pos, balFull, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      unfold trueCount at hσ ⊢
      refine ⟨?_, by simp [hσ.2]⟩
      let T := Finset.univ.filter (fun i : Fin (2 * k) => σ i = true)
      let F := Finset.univ.filter (fun i : Fin (2 * k) => !(σ i) = true)
      have hd : Disjoint T F := by
        rw [Finset.disjoint_left]; intro i h1 h2
        simp only [T, F, Finset.mem_filter] at h1 h2; rw [h1.2] at h2; cases h2.2
      have hu : T ∪ F = Finset.univ := by
        ext i; simp only [T, F, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        cases σ i <;> simp
      have hc := Finset.card_union_of_disjoint hd
      rw [hu, Finset.card_univ, Fintype.card_fin] at hc
      have hT : T.card = k := hσ.1
      change F.card = k; omega
    · intro σ _
      cases h1 : σ (e p) <;> cases h2 : σ (e q) <;> simp [h1, h2, bsign]
  have hpos_eq : ∑ σ ∈ B_pos, bsign (σ (e p)) * bsign (σ (e q)) =
      ∑ τ ∈ balHalf k, bsign ((Fin.cons (α := fun _ => Bool) true τ) p) *
        bsign ((Fin.cons (α := fun _ => Bool) true τ) q) := by
    refine Finset.sum_bij (fun σ _ => fun i : Fin (2 * k - 1) => σ (e i.succ)) ?_ ?_ ?_ ?_
    · intro σ hσ
      simp only [B_pos, balFull, balHalf, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      unfold trueCount at hσ ⊢
      have hcard_eq : (Finset.univ.filter (fun i : Fin (2 * k) => σ i = true)).card =
          1 + (Finset.univ.filter (fun i : Fin (2 * k - 1) => σ (e i.succ) = true)).card := by
        have h1 : (Finset.univ.filter (fun i : Fin (2 * k) => σ i = true)).card =
            (Finset.univ.filter (fun i : Fin ((2 * k - 1) + 1) => σ (e i) = true)).card := by
          refine Finset.card_bij (fun i _ => e.symm i) ?_ ?_ ?_
          · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; simpa using hi
          · intro i1 _ i2 _ h; exact e.symm.injective h
          · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact ⟨e j, by simp [hj], e.symm_apply_apply j⟩
        rw [h1]
        have h0mem : (0 : Fin ((2 * k - 1) + 1)) ∈ Finset.univ.filter (fun i => σ (e i) = true) := by
          simp [hσ.2]
        rw [← Finset.card_erase_add_one h0mem]
        have hbij2 : ((Finset.univ.filter (fun i : Fin ((2 * k - 1) + 1) => σ (e i) = true)).erase 0).card =
            (Finset.univ.filter (fun i : Fin (2 * k - 1) => σ (e i.succ) = true)).card := by
          refine Finset.card_bij (fun i hi => i.pred (Finset.mem_erase.mp hi).1) ?_ ?_ ?_
          · intro i hi
            simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            simpa [Fin.succ_pred] using hi.2
          · intro i1 h1 i2 h2 heq
            have := congrArg Fin.succ heq
            simpa [Fin.succ_pred] using this
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact ⟨j.succ, by simp [Fin.succ_ne_zero, hj], by simp⟩
        rw [hbij2]; omega
      dsimp only; omega
    · intro σ1 h1 σ2 h2 heq
      simp only [B_pos, Finset.mem_filter] at h1 h2
      ext i
      obtain ⟨j, rfl⟩ := e.surjective i
      refine Fin.cases ?_ ?_ j
      · rw [h1.2, h2.2]
      · intro r; exact congrFun heq r
    · intro τ hτ
      refine ⟨fun i => (Fin.cons (α := fun _ => Bool) true τ) (e.symm i), ?_, by ext r; simp⟩
      simp only [B_pos, balFull, balHalf, Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
      unfold trueCount at hτ ⊢
      refine ⟨?_, by simp⟩
      have h1 : (Finset.univ.filter (fun i : Fin (2 * k) => (Fin.cons (α := fun _ => Bool) true τ) (e.symm i) = true)).card =
          (Finset.univ.filter (fun j : Fin ((2 * k - 1) + 1) => (Fin.cons (α := fun _ => Bool) true τ) j = true)).card := by
        refine Finset.card_bij (fun i _ => e.symm i) ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi
        · intro i1 _ i2 _ h; exact e.symm.injective h
        · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact ⟨e j, by simp [hj], e.symm_apply_apply j⟩
      rw [h1]
      have h0mem : (0 : Fin ((2 * k - 1) + 1)) ∈ Finset.univ.filter (fun j => (Fin.cons (α := fun _ => Bool) true τ) j = true) := by simp
      rw [← Finset.card_erase_add_one h0mem]
      have hbij2 : ((Finset.univ.filter (fun j : Fin ((2 * k - 1) + 1) => (Fin.cons (α := fun _ => Bool) true τ) j = true)).erase 0).card =
          (Finset.univ.filter (fun r : Fin (2 * k - 1) => τ r = true)).card := by
        refine Finset.card_bij (fun j hj => j.pred (Finset.mem_erase.mp hj).1) ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          have := hj.2
          rw [← Fin.succ_pred j hj.1, Fin.cons_succ] at this
          exact this
        · intro j1 h1 j2 h2 heq
          have := congrArg Fin.succ heq; simpa [Fin.succ_pred] using this
        · intro r hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
          exact ⟨r.succ, by simp [Fin.succ_ne_zero, hr], by simp⟩
      rw [hbij2, hτ]; omega
    · intro σ hσ
      simp only [B_pos, Finset.mem_filter] at hσ
      have hcons : ∀ j : Fin ((2 * k - 1) + 1),
          Fin.cons (α := fun _ => Bool) true (fun r : Fin (2 * k - 1) => σ (e r.succ)) j = σ (e j) := by
        intro j; refine Fin.cases ?_ ?_ j
        · simp [hσ.2]
        · intro r; simp
      rw [hcons p, hcons q]
  rw [← hunion, Finset.sum_union hdisj, hflip, hpos_eq] at hfull
  have h2c : (Nat.choose (2 * k) k : ℝ) = 2 * (Nat.choose (2 * k - 1) (k - 1) : ℝ) := by
    exact_mod_cast (two_mul_choose_half k hk).symm
  rw [h2c] at hfull
  have hdiv2 : -(2 * (Nat.choose (2 * k - 1) (k - 1) : ℝ)) / ((2 * k - 1 : ℕ) : ℝ) =
      2 * (-(Nat.choose (2 * k - 1) (k - 1) : ℝ) / ((2 * k - 1 : ℕ) : ℝ)) := by ring
  linarith

/-- **Exact Balanced Parseval Identity**:
    For every `k ≥ 1` and `x : Fin ((2k - 1) + 1) → ℝ`:
      `∑_{τ ∈ balHalf k} (x 0 + ∑_i bsign (τ i) * x i.succ)² =
        ((C(2k-1, k-1) : ℝ) / (2k - 1)) * ((1/2) * ∑_p ∑_q (x p - x q)²)`. -/
theorem balanced_parseval_identity (k : ℕ) (hk : 1 ≤ k) (x : Fin ((2 * k - 1) + 1) → ℝ) :
    ∑ τ ∈ balHalf k, (x 0 + ∑ i : Fin (2 * k - 1), bsign (τ i) * x i.succ) ^ 2 =
    ((Nat.choose (2 * k - 1) (k - 1) : ℝ) / ((2 * k - 1 : ℕ) : ℝ)) *
      ((1 / 2 : ℝ) * ∑ p : Fin ((2 * k - 1) + 1), ∑ q : Fin ((2 * k - 1) + 1), (x p - x q) ^ 2) := by
  have hterm : ∀ τ : Fin (2 * k - 1) → Bool,
      x 0 + ∑ i : Fin (2 * k - 1), bsign (τ i) * x i.succ =
      ∑ p : Fin ((2 * k - 1) + 1), bsign ((Fin.cons (α := fun _ => Bool) true τ) p) * x p := by
    intro τ; rw [Fin.sum_univ_succ]; simp [bsign]
  simp_rw [hterm, sq, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  have hswap : ∀ p : Fin ((2 * k - 1) + 1),
      ∑ τ ∈ balHalf k, ∑ q : Fin ((2 * k - 1) + 1),
        bsign ((Fin.cons (α := fun _ => Bool) true τ) p) * x p *
        (bsign ((Fin.cons (α := fun _ => Bool) true τ) q) * x q) =
      ∑ q : Fin ((2 * k - 1) + 1),
        (x p * x q) * ∑ τ ∈ balHalf k,
          bsign ((Fin.cons (α := fun _ => Bool) true τ) p) *
          bsign ((Fin.cons (α := fun _ => Bool) true τ) q) := by
    intro p
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun τ _ => by ring)
  simp_rw [hswap]
  set C : ℝ := (Nat.choose (2 * k - 1) (k - 1) : ℝ)
  set D : ℝ := ((2 * k - 1 : ℕ) : ℝ)
  have hDne : D ≠ 0 := by simp only [D]; exact_mod_cast (by omega : 2 * k - 1 ≠ 0)
  have hinner : ∀ p q : Fin ((2 * k - 1) + 1),
      (x p * x q) * ∑ τ ∈ balHalf k,
        bsign ((Fin.cons (α := fun _ => Bool) true τ) p) *
        bsign ((Fin.cons (α := fun _ => Bool) true τ) q) =
      (C / D) * ((if p = q then (2 * k : ℝ) * (x p) ^ 2 else 0) - x p * x q) := by
    intro p q
    by_cases hpq : p = q
    · subst hpq
      have hdiag : ∑ τ ∈ balHalf k,
          bsign ((Fin.cons (α := fun _ => Bool) true τ) p) *
          bsign ((Fin.cons (α := fun _ => Bool) true τ) p) = C := by
        have h1 : ∀ τ ∈ balHalf k,
            bsign ((Fin.cons (α := fun _ => Bool) true τ) p) *
            bsign ((Fin.cons (α := fun _ => Bool) true τ) p) = 1 := by
          intro τ _; cases (Fin.cons (α := fun _ => Bool) true τ) p <;> simp [bsign]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, card_balHalf, nsmul_eq_mul, mul_one]
      rw [hdiag, if_pos rfl]
      have hD_eq : D = (2 * k : ℝ) - 1 := by
        simp only [D]; rw [Nat.cast_sub (by omega : 1 ≤ 2 * k)]; push_cast; ring
      field_simp [hDne]; rw [hD_eq]
    · rw [sum_balHalf_bsign_mul k hk p q hpq, if_neg hpq]
      ring
  simp_rw [hinner, ← Finset.mul_sum]
  congr 1
  simp_rw [Finset.sum_sub_distrib]
  have hdiag_sum : ∑ p : Fin ((2 * k - 1) + 1), ∑ q : Fin ((2 * k - 1) + 1),
      (if p = q then (2 * k : ℝ) * (x p) ^ 2 else 0) =
      (2 * k : ℝ) * ∑ p : Fin ((2 * k - 1) + 1), (x p) ^ 2 := by
    simp_rw [Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.mul_sum]
  have hrhs_exp : (1 / 2 : ℝ) * ∑ p : Fin ((2 * k - 1) + 1), ∑ q : Fin ((2 * k - 1) + 1), (x p - x q) ^ 2 =
      (2 * k : ℝ) * ∑ p : Fin ((2 * k - 1) + 1), (x p) ^ 2 -
      ∑ p : Fin ((2 * k - 1) + 1), ∑ q : Fin ((2 * k - 1) + 1), x p * x q := by
    have hpt : ∀ p q : Fin ((2 * k - 1) + 1), (x p - x q) ^ 2 = (x p) ^ 2 + (x q) ^ 2 - 2 * (x p * x q) := by
      intro p q; ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hcard : (((2 * k - 1) + 1 : ℕ) : ℝ) = 2 * k := by
      rw [show (2 * k - 1) + 1 = 2 * k by omega]; push_cast; ring
    have hs1 : ∑ p : Fin ((2 * k - 1) + 1), ∑ _q : Fin ((2 * k - 1) + 1), (x p) ^ 2 =
        (2 * k : ℝ) * ∑ p : Fin ((2 * k - 1) + 1), (x p) ^ 2 := by
      simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcard, ← Finset.mul_sum]
    have hs2 : ∑ _p : Fin ((2 * k - 1) + 1), ∑ q : Fin ((2 * k - 1) + 1), (x q) ^ 2 =
        (2 * k : ℝ) * ∑ q : Fin ((2 * k - 1) + 1), (x q) ^ 2 := by
      simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcard]
    rw [hs1, hs2]; ring
  have hsq_back : ∀ p q : Fin ((2 * k - 1) + 1), (x p - x q) * (x p - x q) = (x p - x q) ^ 2 :=
    fun p q => (sq _).symm
  simp_rw [hsq_back]
  rw [hdiag_sum, hrhs_exp]

/-- **Popoviciu Pairwise-Difference Bound**:
    For `x : Fin ((2k - 1) + 1) → ℝ` with `lo ≤ x p ≤ hi`:
      `(1 / 2) * ∑_p ∑_q (x p - x q)² ≤ k² * (hi - lo)²`. -/
lemma pairwise_sq_diff_le (k : ℕ) (hk : 1 ≤ k) (lo hi : ℝ)
    (x : Fin ((2 * k - 1) + 1) → ℝ) (hx : ∀ p, lo ≤ x p ∧ x p ≤ hi) :
    (1 / 2 : ℝ) * ∑ p : Fin ((2 * k - 1) + 1), ∑ q : Fin ((2 * k - 1) + 1), (x p - x q) ^ 2 ≤
    (k : ℝ) ^ 2 * (hi - lo) ^ 2 := by
  set mid : ℝ := (lo + hi) / 2
  let y : Fin ((2 * k - 1) + 1) → ℝ := fun p => x p - mid
  have hshift : ∀ p q, (x p - x q) ^ 2 = (y p - y q) ^ 2 := fun p q => by simp only [y]; ring
  simp_rw [hshift]
  have hcard : (((2 * k - 1) + 1 : ℕ) : ℝ) = 2 * k := by
    rw [show (2 * k - 1) + 1 = 2 * k by omega]; push_cast; ring
  have hid : (1 / 2 : ℝ) * ∑ p : Fin ((2 * k - 1) + 1), ∑ q : Fin ((2 * k - 1) + 1), (y p - y q) ^ 2 =
      (2 * k : ℝ) * (∑ p : Fin ((2 * k - 1) + 1), (y p) ^ 2) -
      (∑ p : Fin ((2 * k - 1) + 1), y p) ^ 2 := by
    have hpt : ∀ p q : Fin ((2 * k - 1) + 1), (y p - y q) ^ 2 = (y p) ^ 2 + (y q) ^ 2 - 2 * (y p * y q) := by
      intro p q; ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hs1 : ∑ p : Fin ((2 * k - 1) + 1), ∑ _q : Fin ((2 * k - 1) + 1), (y p) ^ 2 =
        (2 * k : ℝ) * ∑ p : Fin ((2 * k - 1) + 1), (y p) ^ 2 := by
      simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcard, ← Finset.mul_sum]
    have hs2 : ∑ _p : Fin ((2 * k - 1) + 1), ∑ q : Fin ((2 * k - 1) + 1), (y q) ^ 2 =
        (2 * k : ℝ) * ∑ q : Fin ((2 * k - 1) + 1), (y q) ^ 2 := by
      simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcard]
    have hprod_y : ∑ p : Fin ((2 * k - 1) + 1), y p * ∑ q : Fin ((2 * k - 1) + 1), y q =
        (∑ p : Fin ((2 * k - 1) + 1), y p) ^ 2 := by
      rw [← Finset.sum_mul, sq]
    rw [hs1, hs2, hprod_y]; ring
  have hy_sq : ∀ p : Fin ((2 * k - 1) + 1), (y p) ^ 2 ≤ ((hi - lo) / 2) ^ 2 := by
    intro p
    have h1 := (hx p).1; have h2 := (hx p).2
    have hlo : -((hi - lo) / 2) ≤ y p := by simp only [y, mid]; linarith
    have hhi : y p ≤ (hi - lo) / 2 := by simp only [y, mid]; linarith
    nlinarith
  have hsum_y : ∑ p : Fin ((2 * k - 1) + 1), (y p) ^ 2 ≤ (2 * k : ℝ) * ((hi - lo) / 2) ^ 2 := by
    calc ∑ p : Fin ((2 * k - 1) + 1), (y p) ^ 2
        ≤ ∑ _p : Fin ((2 * k - 1) + 1), ((hi - lo) / 2) ^ 2 := Finset.sum_le_sum (fun p _ => hy_sq p)
      _ = (2 * k : ℝ) * ((hi - lo) / 2) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul, hcard]
  have h2k_nn : (0 : ℝ) ≤ 2 * k := by positivity
  rw [hid]
  nlinarith [sq_nonneg (∑ p : Fin ((2 * k - 1) + 1), y p)]

/-! ### Part 3: Universal All-k Spread-L Constants & Theorems 3A & 3B -/

/-- Exact balanced-conjugate constant `K_bal(k)` for `k ≥ 2`:
    `K_bal(k) = ((C / (C - 1)) · (k² / (2k - 1)))^((C - 1) / 2)`, where `C = choose (2k - 1) (k - 1)`. -/
noncomputable def K_bal (k : ℕ) : ℝ :=
  let C := Nat.choose (2 * k - 1) (k - 1)
  (((C : ℝ) / ((C - 1 : ℕ) : ℝ)) * ((k : ℝ) ^ 2 / ((2 * k - 1 : ℕ) : ℝ))) ^ (((C - 1 : ℕ) : ℝ) / 2)

/-- Exact unbalanced-conjugate constant `K_unbal(k)` for `k ≥ 2`:
    `K_unbal(k) = ((2^(2k - 1) / U) · (2k))^(U / 2)`, where `U = 2^(2k - 1) - choose (2k - 1) (k - 1)`. -/
noncomputable def K_unbal (k : ℕ) : ℝ :=
  let C := Nat.choose (2 * k - 1) (k - 1)
  let U := 2 ^ (2 * k - 1) - C
  (((2 : ℝ) ^ (2 * k - 1) / (U : ℝ)) * (2 * (k : ℝ))) ^ ((U : ℝ) / 2)

/-- General uniform AM–GM helper for a finite product of non-negative reals. -/
private lemma spread_finset_amgm {α : Type*} (S : Finset α) (hS : S.Nonempty) (f : α → ℝ)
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

/-- Non-degenerate all-`k` Spread-`L` bound with general norm floor `M_floor > 0`. -/
private lemma all_k_spread_nondeg (k m L : ℕ) (hk : 2 ≤ k) (hm : 1 ≤ m) (hL : 1 ≤ L)
    (a b : Fin k → ℕ)
    (ha : ∀ i, m ≤ a i ∧ a i ≤ m + L) (hb : ∀ j, m ≤ b j ∧ b j ≤ m + L)
    (M_floor : ℝ)
    (hN_ge : let e : Fin (2 * k) ≃ Fin k ⊕ Fin k :=
              (finCongr (by omega : 2 * k = k + k)).trans finSumFinEquiv.symm
            let e' : Fin ((2 * k - 1) + 1) ≃ Fin (2 * k) := finCongr (by omega)
            let c : Fin ((2 * k - 1) + 1) → ℕ := fun i => Sum.elim a b (e (e' i))
            M_floor ≤ |∏ τ : Fin (2 * k - 1) → Bool,
              (Real.sqrt (c 0) + ∑ i : Fin (2 * k - 1), bsign (τ i) * Real.sqrt (c i.succ))|) :
    let C := Nat.choose (2 * k - 1) (k - 1)
    let N_bal := C - 1
    let U := 2 ^ (2 * k - 1) - C
    M_floor * (Real.sqrt (m + L) + Real.sqrt m) ^ N_bal /
      (K_bal k * K_unbal k * ((m + L : ℕ) : ℝ) ^ ((U : ℝ) / 2) * (L : ℝ) ^ N_bal) ≤
    |(∑ i : Fin k, Real.sqrt (a i)) - (∑ j : Fin k, Real.sqrt (b j))| := by
  intro C N_bal U
  dsimp only at hN_ge
  let e : Fin (2 * k) ≃ Fin k ⊕ Fin k :=
    (finCongr (by omega : 2 * k = k + k)).trans finSumFinEquiv.symm
  let e' : Fin ((2 * k - 1) + 1) ≃ Fin (2 * k) := finCongr (by omega)
  let c : Fin ((2 * k - 1) + 1) → ℕ := fun i => Sum.elim a b (e (e' i))
  let v : Fin ((2 * k - 1) + 1) → Bool := fun i => Sum.elim (fun _ => true) (fun _ => false) (e (e' i))
  have hc : ∀ i, m ≤ c i ∧ c i ≤ m + L := by
    intro i; simp only [c]; cases e (e' i) with | inl j => exact ha j | inr j => exact hb j
  have hsum : ∑ i : Fin ((2 * k - 1) + 1), bsign (v i) * Real.sqrt (c i) =
      (∑ i : Fin k, Real.sqrt (a i)) - (∑ j : Fin k, Real.sqrt (b j)) := by
    rw [Fintype.sum_equiv e' _ (fun j => bsign (Sum.elim (fun _ => true) (fun _ => false) (e j)) *
        Real.sqrt ((Sum.elim a b (e j) : ℕ) : ℝ)) (fun _ => rfl)]
    rw [Fintype.sum_equiv e _ (fun s => bsign (Sum.elim (fun _ => true) (fun _ => false) s) *
        Real.sqrt ((Sum.elim a b s : ℕ) : ℝ)) (fun _ => rfl)]
    rw [Fintype.sum_sum_type]; simp [bsign, sub_eq_add_neg]
  -- Identify the target balanced vector `τ0 : Fin (2k - 1) → Bool` with `g τ0 = Δ`
  have hv0 : v 0 = true := by
    simp only [v, e, e', Equiv.trans_apply, finCongr_apply]
    have h0 : Fin.cast (by omega : 2 * k = k + k) (Fin.cast (by omega : 2 * k - 1 + 1 = 2 * k) 0) =
        ⟨0, by omega⟩ := Fin.ext rfl
    rw [h0]
    have : finSumFinEquiv.symm (⟨0, by omega⟩ : Fin (k + k)) = Sum.inl ⟨0, by omega⟩ := by
      apply finSumFinEquiv.injective; simp [finSumFinEquiv_apply_left]
    rw [this]; rfl
  let τ0 : Fin (2 * k - 1) → Bool := fun i => v i.succ
  have hτ0_mem : τ0 ∈ balHalf k := by
    simp only [balHalf, Finset.mem_filter, Finset.mem_univ, true_and]
    unfold trueCount
    have hcard_v : (Finset.univ.filter (fun i : Fin ((2 * k - 1) + 1) => v i = true)).card = k := by
      have h1 : (Finset.univ.filter (fun i : Fin ((2 * k - 1) + 1) => v i = true)).card =
          (Finset.univ.filter (fun s : Fin k ⊕ Fin k => Sum.elim (fun _ => true) (fun _ => false) s = true)).card := by
        refine Finset.card_bij (fun i _ => e (e' i)) ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi
        · intro i1 _ i2 _ h; exact e'.injective (e.injective h)
        · intro s hs; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
          exact ⟨e'.symm (e.symm s), by simp [v, hs], by simp⟩
      rw [h1]
      have h2 : (Finset.univ.filter (fun s : Fin k ⊕ Fin k => Sum.elim (fun _ => true) (fun _ => false) s = true)) =
          Finset.univ.image Sum.inl := by
        ext s; cases s <;> simp
      rw [h2, Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
    have h0mem : (0 : Fin ((2 * k - 1) + 1)) ∈ Finset.univ.filter (fun i => v i = true) := by simp [hv0]
    rw [← Finset.card_erase_add_one h0mem] at hcard_v
    have hbij : ((Finset.univ.filter (fun i : Fin ((2 * k - 1) + 1) => v i = true)).erase 0).card =
        (Finset.univ.filter (fun i : Fin (2 * k - 1) => τ0 i = true)).card := by
      refine Finset.card_bij (fun i hi => i.pred (Finset.mem_erase.mp hi).1) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        simpa [τ0, Fin.succ_pred] using hi.2
      · intro i1 h1 i2 h2 heq
        have := congrArg Fin.succ heq; simpa [Fin.succ_pred] using this
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact ⟨j.succ, by simp [Fin.succ_ne_zero, τ0, hj], by simp⟩
    omega
  set g : (Fin (2 * k - 1) → Bool) → ℝ := fun τ =>
    Real.sqrt (c 0) + ∑ i : Fin (2 * k - 1), bsign (τ i) * Real.sqrt (c i.succ)
  have hg_τ0 : g τ0 = (∑ i : Fin k, Real.sqrt (a i)) - (∑ j : Fin k, Real.sqrt (b j)) := by
    rw [← hsum, Fin.sum_univ_succ]; simp [g, τ0, hv0, bsign]
  -- Partition `Finset.univ \ {τ0}` into `S_bal = (balHalf k).erase τ0` and `S_unbal = Finset.univ \ balHalf k`
  set S_bal : Finset (Fin (2 * k - 1) → Bool) := (balHalf k).erase τ0
  set S_unbal : Finset (Fin (2 * k - 1) → Bool) := Finset.univ \ balHalf k
  have hC_ge3 : 3 ≤ C := choose_half_ge_three k hk
  have hC_le : C ≤ 2 ^ (2 * k - 2) := choose_half_le_quarter_pow k hk
  have h2pow : 2 ^ (2 * k - 1) = 2 * 2 ^ (2 * k - 2) := by
    have : 2 * k - 1 = (2 * k - 2) + 1 := by omega
    rw [this, pow_succ, mul_comm]
  have hU_ge : 2 ^ (2 * k - 2) ≤ U := by omega
  have hU_pos : 0 < U := by
    have : 0 < 2 ^ (2 * k - 2) := Nat.pos_of_ne_zero (by positivity)
    omega
  have hNbal_pos : 0 < N_bal := by omega
  have hcard_bal : S_bal.card = N_bal := by
    rw [Finset.card_erase_of_mem hτ0_mem, card_balHalf]
  have hcard_unbal : S_unbal.card = U := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, card_balHalf]
  have hdisj : Disjoint S_bal S_unbal := by
    rw [Finset.disjoint_left]; intro τ h1 h2
    exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_erase.mp h1).2
  have hunion : S_bal ∪ S_unbal = Finset.univ.erase τ0 := by
    ext τ; simp only [S_bal, S_unbal, Finset.mem_union, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, true_and]
    by_cases h : τ ∈ balHalf k
    · simp [h]
    · have hne : τ ≠ τ0 := fun heq => h (heq ▸ hτ0_mem)
      simp [h, hne]
  have hprod_split : |∏ τ : Fin (2 * k - 1) → Bool, g τ| =
      |g τ0| * (∏ τ ∈ S_bal, |g τ|) * (∏ τ ∈ S_unbal, |g τ|) := by
    rw [← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ τ0), abs_mul, Finset.abs_prod,
        ← hunion, Finset.prod_union hdisj, mul_assoc]
  -- Bound 1: Balanced product via `balanced_parseval_identity` + `pairwise_sq_diff_le` + AM–GM!
  have hbal_sq : (∏ τ ∈ S_bal, |g τ|) ^ 2 ≤
      (((C : ℝ) / (N_bal : ℝ)) * ((k : ℝ) ^ 2 / ((2 * k - 1 : ℕ) : ℝ)) *
        (Real.sqrt (m + L) - Real.sqrt m) ^ 2) ^ N_bal := by
    have hlhs : (∏ τ ∈ S_bal, |g τ|) ^ 2 = ∏ τ ∈ S_bal, (g τ) ^ 2 := by
      rw [← Finset.prod_pow]; exact Finset.prod_congr rfl (fun _ _ => sq_abs _)
    rw [hlhs]
    have ham := spread_finset_amgm S_bal (Finset.card_pos.mp (by omega)) (fun τ => (g τ) ^ 2)
      (fun _ _ => sq_nonneg _)
    have hsum_le : ∑ τ ∈ S_bal, (g τ) ^ 2 ≤
        ((C : ℝ) / ((2 * k - 1 : ℕ) : ℝ)) * ((k : ℝ) ^ 2 * (Real.sqrt (m + L) - Real.sqrt m) ^ 2) := by
      have hsub : ∑ τ ∈ S_bal, (g τ) ^ 2 ≤ ∑ τ ∈ balHalf k, (g τ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => sq_nonneg _)
      have hbp := balanced_parseval_identity k (by omega) (fun i => Real.sqrt (c i))
      have hpop := pairwise_sq_diff_le k (by omega) (Real.sqrt m) (Real.sqrt (m + L))
        (fun i => Real.sqrt (c i))
        (fun i => ⟨Real.sqrt_le_sqrt (by exact_mod_cast (hc i).1),
                   Real.sqrt_le_sqrt (by exact_mod_cast (hc i).2)⟩)
      have hC_nn : (0 : ℝ) ≤ (C : ℝ) / ((2 * k - 1 : ℕ) : ℝ) := by positivity
      calc ∑ τ ∈ S_bal, (g τ) ^ 2 ≤ ∑ τ ∈ balHalf k, (g τ) ^ 2 := hsub
        _ = ((C : ℝ) / ((2 * k - 1 : ℕ) : ℝ)) *
            ((1 / 2 : ℝ) * ∑ p : Fin ((2 * k - 1) + 1), ∑ q : Fin ((2 * k - 1) + 1),
              (Real.sqrt (c p) - Real.sqrt (c q)) ^ 2) := hbp
        _ ≤ ((C : ℝ) / ((2 * k - 1 : ℕ) : ℝ)) * ((k : ℝ) ^ 2 * (Real.sqrt (m + L) - Real.sqrt m) ^ 2) :=
            mul_le_mul_of_nonneg_left hpop hC_nn
    have havg_le : (∑ τ ∈ S_bal, (g τ) ^ 2) / (S_bal.card : ℝ) ≤
        ((C : ℝ) / (N_bal : ℝ)) * ((k : ℝ) ^ 2 / ((2 * k - 1 : ℕ) : ℝ)) *
          (Real.sqrt (m + L) - Real.sqrt m) ^ 2 := by
      rw [hcard_bal]
      have h1 := div_le_div_of_nonneg_right hsum_le (Nat.cast_nonneg N_bal)
      have hr : (((C : ℝ) / ((2 * k - 1 : ℕ) : ℝ)) * ((k : ℝ) ^ 2 * (Real.sqrt (m + L) - Real.sqrt m) ^ 2)) / (N_bal : ℝ) =
          ((C : ℝ) / (N_bal : ℝ)) * ((k : ℝ) ^ 2 / ((2 * k - 1 : ℕ) : ℝ)) * (Real.sqrt (m + L) - Real.sqrt m) ^ 2 := by
        ring
      linarith
    have hpow := pow_le_pow_left₀ (div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg _)) havg_le N_bal
    have hpeq : ((∑ τ ∈ S_bal, (g τ) ^ 2) / (S_bal.card : ℝ)) ^ S_bal.card =
        ((∑ τ ∈ S_bal, (g τ) ^ 2) / (S_bal.card : ℝ)) ^ N_bal := by rw [hcard_bal]
    linarith
  have hdiff_sqrt : Real.sqrt (m + L) - Real.sqrt m = (L : ℝ) / (Real.sqrt (m + L) + Real.sqrt m) := by
    have hpos : 0 < Real.sqrt (m + L) + Real.sqrt m := by
      have : 0 < Real.sqrt m := Real.sqrt_pos.mpr (by exact_mod_cast hm)
      linarith [Real.sqrt_nonneg ((m : ℝ) + (L : ℝ))]
    field_simp [ne_of_gt hpos]
    have hsq1 : (Real.sqrt ((m : ℝ) + (L : ℝ))) ^ 2 = (m : ℝ) + (L : ℝ) := Real.sq_sqrt (by positivity)
    have hsq2 : (Real.sqrt (m : ℝ)) ^ 2 = (m : ℝ) := Real.sq_sqrt (by positivity)
    nlinarith
  have hbal_abs : ∏ τ ∈ S_bal, |g τ| ≤
      K_bal k * ((L : ℝ) / (Real.sqrt (m + L) + Real.sqrt m)) ^ N_bal := by
    set A1 := ∏ τ ∈ S_bal, |g τ|
    set B1 := K_bal k * ((L : ℝ) / (Real.sqrt (m + L) + Real.sqrt m)) ^ N_bal
    have hA1_nn : 0 ≤ A1 := Finset.prod_nonneg (fun _ _ => abs_nonneg _)
    have hB1_nn : 0 ≤ B1 := by
      simp only [B1, K_bal]
      have : 0 < Real.sqrt (m + L) + Real.sqrt m := by
        have : 0 < Real.sqrt m := Real.sqrt_pos.mpr (by exact_mod_cast hm)
        linarith [Real.sqrt_nonneg ((m : ℝ) + (L : ℝ))]
      positivity
    have hB1_sq : B1 ^ 2 =
        (((C : ℝ) / (N_bal : ℝ)) * ((k : ℝ) ^ 2 / ((2 * k - 1 : ℕ) : ℝ)) *
          (Real.sqrt (m + L) - Real.sqrt m) ^ 2) ^ N_bal := by
      simp only [B1, K_bal]
      rw [mul_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
      have hexp : (((C - 1 : ℕ) : ℝ) / 2) * ((2 : ℕ) : ℝ) = (N_bal : ℝ) := by norm_num [N_bal]
      rw [hexp, Real.rpow_natCast, ← pow_mul, mul_comm N_bal 2, pow_mul, ← hdiff_sqrt, ← mul_pow]
    have hsq : A1 ^ 2 ≤ B1 ^ 2 := by rw [hB1_sq]; exact hbal_sq
    nlinarith
  -- Bound 2: Unbalanced product via full Parseval + AM–GM!
  have hunbal_sq : (∏ τ ∈ S_unbal, |g τ|) ^ 2 ≤
      (((2 : ℝ) ^ (2 * k - 1) / (U : ℝ)) * (2 * (k : ℝ)) * ((m + L : ℕ) : ℝ)) ^ U := by
    have hlhs : (∏ τ ∈ S_unbal, |g τ|) ^ 2 = ∏ τ ∈ S_unbal, (g τ) ^ 2 := by
      rw [← Finset.prod_pow]; exact Finset.prod_congr rfl (fun _ _ => sq_abs _)
    rw [hlhs]
    have ham := spread_finset_amgm S_unbal (Finset.card_pos.mp (by omega)) (fun τ => (g τ) ^ 2)
      (fun _ _ => sq_nonneg _)
    have hsum_le : ∑ τ ∈ S_unbal, (g τ) ^ 2 ≤ (2 : ℝ) ^ (2 * k - 1) * (2 * (k : ℝ) * ((m + L : ℕ) : ℝ)) := by
      have hsub : ∑ τ ∈ S_unbal, (g τ) ^ 2 ≤ ∑ τ : Fin (2 * k - 1) → Bool, (g τ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
      have hp := parseval_half_sign_sum (2 * k - 1) (fun i => Real.sqrt (c i))
      have hsum_c : ∑ i : Fin ((2 * k - 1) + 1), (Real.sqrt (c i)) ^ 2 ≤ 2 * (k : ℝ) * ((m + L : ℕ) : ℝ) := by
        have hsq : ∀ i : Fin ((2 * k - 1) + 1), (Real.sqrt (c i)) ^ 2 = (c i : ℝ) :=
          fun i => Real.sq_sqrt (Nat.cast_nonneg _)
        simp_rw [hsq]
        have hcard : (((2 * k - 1) + 1 : ℕ) : ℝ) = 2 * k := by
          rw [show (2 * k - 1) + 1 = 2 * k by omega]; push_cast; ring
        calc ∑ i : Fin ((2 * k - 1) + 1), (c i : ℝ)
            ≤ ∑ _i : Fin ((2 * k - 1) + 1), ((m + L : ℕ) : ℝ) :=
              Finset.sum_le_sum (fun i _ => by exact_mod_cast (hc i).2)
          _ = 2 * (k : ℝ) * ((m + L : ℕ) : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcard]
      calc ∑ τ ∈ S_unbal, (g τ) ^ 2 ≤ ∑ τ : Fin (2 * k - 1) → Bool, (g τ) ^ 2 := hsub
        _ = (2 : ℝ) ^ (2 * k - 1) * ∑ i : Fin ((2 * k - 1) + 1), (Real.sqrt (c i)) ^ 2 := hp
        _ ≤ (2 : ℝ) ^ (2 * k - 1) * (2 * (k : ℝ) * ((m + L : ℕ) : ℝ)) := by gcongr
    have havg_le : (∑ τ ∈ S_unbal, (g τ) ^ 2) / (S_unbal.card : ℝ) ≤
        ((2 : ℝ) ^ (2 * k - 1) / (U : ℝ)) * (2 * (k : ℝ)) * ((m + L : ℕ) : ℝ) := by
      rw [hcard_unbal]
      have h1 := div_le_div_of_nonneg_right hsum_le (Nat.cast_nonneg U)
      have hr : (2 : ℝ) ^ (2 * k - 1) * (2 * (k : ℝ) * ((m + L : ℕ) : ℝ)) / (U : ℝ) =
          ((2 : ℝ) ^ (2 * k - 1) / (U : ℝ)) * (2 * (k : ℝ)) * ((m + L : ℕ) : ℝ) := by ring
      linarith
    have hpow := pow_le_pow_left₀ (div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg _)) havg_le U
    have hpeq : ((∑ τ ∈ S_unbal, (g τ) ^ 2) / (S_unbal.card : ℝ)) ^ S_unbal.card =
        ((∑ τ ∈ S_unbal, (g τ) ^ 2) / (S_unbal.card : ℝ)) ^ U := by rw [hcard_unbal]
    linarith
  have hunbal_abs : ∏ τ ∈ S_unbal, |g τ| ≤ K_unbal k * ((m + L : ℕ) : ℝ) ^ ((U : ℝ) / 2) := by
    set A2 := ∏ τ ∈ S_unbal, |g τ|
    set B2 := K_unbal k * ((m + L : ℕ) : ℝ) ^ ((U : ℝ) / 2)
    have hA2_nn : 0 ≤ A2 := Finset.prod_nonneg (fun _ _ => abs_nonneg _)
    have hB2_nn : 0 ≤ B2 := by simp only [B2, K_unbal]; positivity
    have hB2_sq : B2 ^ 2 =
        (((2 : ℝ) ^ (2 * k - 1) / (U : ℝ)) * (2 * (k : ℝ)) * ((m + L : ℕ) : ℝ)) ^ U := by
      simp only [B2, K_unbal]
      rw [mul_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_natCast _ 2,
          ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
      have hexp : ((U : ℝ) / 2) * ((2 : ℕ) : ℝ) = (U : ℝ) := by norm_num
      rw [hexp, Real.rpow_natCast, Real.rpow_natCast, ← mul_pow]
    have hsq : A2 ^ 2 ≤ B2 ^ 2 := by rw [hB2_sq]; exact hunbal_sq
    nlinarith
  -- Combine Bound 1 and Bound 2!
  have hsum_pos : 0 < Real.sqrt (m + L) + Real.sqrt m := by
    have : 0 < Real.sqrt m := Real.sqrt_pos.mpr (by exact_mod_cast hm)
    linarith [Real.sqrt_nonneg ((m : ℝ) + (L : ℝ))]
  have hKbal_pos : 0 < K_bal k := by
    simp only [K_bal]
    have h1 : (0 : ℝ) < C := Nat.cast_pos.mpr (by omega)
    have h2 : (0 : ℝ) < (C - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
    have h3 : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have h4 : (0 : ℝ) < (2 * k - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
    positivity
  have hKunbal_pos : 0 < K_unbal k := by
    simp only [K_unbal]
    have h1 : (0 : ℝ) < U := Nat.cast_pos.mpr hU_pos
    have h2 : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    positivity
  have hden_pos : 0 < K_bal k * K_unbal k * ((m + L : ℕ) : ℝ) ^ ((U : ℝ) / 2) * (L : ℝ) ^ N_bal := by
    have h1 : (0 : ℝ) < (m + L : ℕ) := Nat.cast_pos.mpr (by omega)
    have h2 : (0 : ℝ) < L := Nat.cast_pos.mpr hL
    positivity
  rw [hprod_split, hg_τ0] at hN_ge
  rw [div_le_iff₀ hden_pos]
  have hcof_prod : (∏ τ ∈ S_bal, |g τ|) * (∏ τ ∈ S_unbal, |g τ|) ≤
      (K_bal k * K_unbal k * ((m + L : ℕ) : ℝ) ^ ((U : ℝ) / 2) * (L : ℝ) ^ N_bal) /
        (Real.sqrt (m + L) + Real.sqrt m) ^ N_bal := by
    have hmul := mul_le_mul hbal_abs hunbal_abs (Finset.prod_nonneg (fun _ _ => abs_nonneg _)) (by positivity)
    rw [div_pow] at hmul
    have hrw : K_bal k * ((L : ℝ) ^ N_bal / (Real.sqrt (m + L) + Real.sqrt m) ^ N_bal) *
        (K_unbal k * ((m + L : ℕ) : ℝ) ^ ((U : ℝ) / 2)) =
        (K_bal k * K_unbal k * ((m + L : ℕ) : ℝ) ^ ((U : ℝ) / 2) * (L : ℝ) ^ N_bal) /
          (Real.sqrt (m + L) + Real.sqrt m) ^ N_bal := by ring
    linarith
  have hstep : M_floor ≤
      |(∑ i : Fin k, Real.sqrt (a i)) - (∑ j : Fin k, Real.sqrt (b j))| *
        ((K_bal k * K_unbal k * ((m + L : ℕ) : ℝ) ^ ((U : ℝ) / 2) * (L : ℝ) ^ N_bal) /
          (Real.sqrt (m + L) + Real.sqrt m) ^ N_bal) := by
    calc M_floor
        ≤ |(∑ i : Fin k, Real.sqrt (a i)) - (∑ j : Fin k, Real.sqrt (b j))| *
            (∏ τ ∈ S_bal, |g τ|) * (∏ τ ∈ S_unbal, |g τ|) := hN_ge
      _ = |(∑ i : Fin k, Real.sqrt (a i)) - (∑ j : Fin k, Real.sqrt (b j))| *
            ((∏ τ ∈ S_bal, |g τ|) * (∏ τ ∈ S_unbal, |g τ|)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hcof_prod (abs_nonneg _)
  have hmul_pos := mul_le_mul_of_nonneg_right hstep (pow_nonneg (le_of_lt hsum_pos) N_bal)
  have hrhs_cancel : |(∑ i : Fin k, Real.sqrt (a i)) - (∑ j : Fin k, Real.sqrt (b j))| *
      ((K_bal k * K_unbal k * ((m + L : ℕ) : ℝ) ^ ((U : ℝ) / 2) * (L : ℝ) ^ N_bal) /
        (Real.sqrt (m + L) + Real.sqrt m) ^ N_bal) *
      (Real.sqrt (m + L) + Real.sqrt m) ^ N_bal =
      |(∑ i : Fin k, Real.sqrt (a i)) - (∑ j : Fin k, Real.sqrt (b j))| *
        (K_bal k * K_unbal k * ((m + L : ℕ) : ℝ) ^ ((U : ℝ) / 2) * (L : ℝ) ^ N_bal) := by
    have hne : (Real.sqrt (m + L) + Real.sqrt m) ^ N_bal ≠ 0 := ne_of_gt (pow_pos hsum_pos N_bal)
    field_simp [hne]
  linarith

/-- Helper: degenerate Hamming-halving bound beats even the even-parity sharpened Spread-`L` bound
    for EVERY `k ≥ 2`, `m ≥ 1`, `L ≥ 1`, `1 ≤ s ≤ k`! -/
private lemma deg_beats_spread_even (k m L s : ℕ) (hk : 2 ≤ k) (hm : 1 ≤ m) (hL : 1 ≤ L)
    (hs1 : 1 ≤ s) (hsk : s ≤ k) :
    let C := Nat.choose (2 * k - 1) (k - 1)
    let N_bal := C - 1
    let U := 2 ^ (2 * k - 1) - C
    (2 : ℝ) ^ (2 ^ (2 * k - 2)) * (Real.sqrt (m + L) + Real.sqrt m) ^ N_bal /
      (K_bal k * K_unbal k * ((m + L : ℕ) : ℝ) ^ ((U : ℝ) / 2) * (L : ℝ) ^ N_bal) ≤
    2 * (1 / (Real.sqrt (Real.exp 1) * ((s : ℝ) * ((m + L : ℕ) : ℝ)) ^ (((2 : ℕ) ^ (s - 1) - 1 : ℕ) / 2 : ℝ))) := by
  intro C N_bal U
  set n : ℕ := m + L
  have hn1 : 1 ≤ n := by omega
  have h1n : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have h1L : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hC_ge3 : 3 ≤ C := choose_half_ge_three k hk
  have hC_le : C ≤ 2 ^ (2 * k - 2) := choose_half_le_quarter_pow k hk
  have h2pow : 2 ^ (2 * k - 1) = 2 * 2 ^ (2 * k - 2) := by
    have : 2 * k - 1 = (2 * k - 2) + 1 := by omega
    rw [this, pow_succ, mul_comm]
  have hU_ge : 2 ^ (2 * k - 2) ≤ U := by omega
  have hU_pos : 0 < U := by
    have : 0 < 2 ^ (2 * k - 2) := Nat.pos_of_ne_zero (by positivity)
    omega
  have hKbal_pos : 0 < K_bal k := by
    simp only [K_bal]
    have : (0 : ℝ) < C := Nat.cast_pos.mpr (by omega)
    have : (0 : ℝ) < (C - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
    have : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have : (0 : ℝ) < (2 * k - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
    positivity
  have hKunbal_pos : 0 < K_unbal k := by
    simp only [K_unbal]
    have : (0 : ℝ) < U := Nat.cast_pos.mpr hU_pos
    have : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    positivity
  -- Bound `(√(m + L) + √m)^N_bal ≤ (2 √n)^N_bal = 2^N_bal * n^(N_bal / 2)`
  have hsum_le : Real.sqrt (m + L) + Real.sqrt m ≤ 2 * Real.sqrt n := by
    have h1 : Real.sqrt m ≤ Real.sqrt n := Real.sqrt_le_sqrt (by exact_mod_cast (by omega : m ≤ n))
    have h2 : Real.sqrt ((m : ℝ) + (L : ℝ)) = Real.sqrt n := by simp [n]
    linarith
  have hpow_sum : (Real.sqrt (m + L) + Real.sqrt m) ^ N_bal ≤
      (2 : ℝ) ^ N_bal * (n : ℝ) ^ ((N_bal : ℝ) / 2) := by
    have h1 := pow_le_pow_left₀ (by positivity) hsum_le N_bal
    rw [mul_pow] at h1
    have hrt : (Real.sqrt (n : ℝ)) ^ N_bal = (n : ℝ) ^ ((N_bal : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ N_bal, ← Real.rpow_mul (by positivity)]
      congr 1; ring
    rwa [hrt] at h1
  -- Exponent comparison on `n`: `(2^(s - 1) - 1) / 2 + N_bal / 2 ≤ U / 2`!
  -- Equivalent to `2^(s - 1) - 1 + C - 1 ≤ 2^(2k - 1) - C ⇔ 2^(s - 1) + 2 C ≤ 2^(2k - 1) + 2`!
  have hn_exp : (((2 : ℕ) ^ (s - 1) - 1 : ℕ) / 2 : ℝ) + (N_bal : ℝ) / 2 ≤ (U : ℝ) / 2 := by
    have h2s : 2 ^ (s - 1) ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hnat : (2 ^ (s - 1) - 1) + N_bal ≤ U := by
      by_cases hk2 : k = 2
      · subst hk2
        have : C = 3 := by decide
        have : 2 ^ (s - 1) ≤ 2 := by simpa using h2s
        omega
      · have hk3 : 3 ≤ k := by omega
        have h3 := three_mul_choose_half_bound k hk3
        omega
    have hr : (((2 ^ (s - 1) - 1 : ℕ) : ℝ) + (N_bal : ℝ)) ≤ (U : ℝ) := by exact_mod_cast hnat
    linarith
  have hn_pow : (n : ℝ) ^ (((2 : ℕ) ^ (s - 1) - 1 : ℕ) / 2 : ℝ) * (n : ℝ) ^ ((N_bal : ℝ) / 2) ≤
      (n : ℝ) ^ ((U : ℝ) / 2) := by
    rw [← Real.rpow_add (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le h1n hn_exp
  -- Constant comparison:
  --   `2^(2^(2k-2)) * 2^N_bal * √e * s^((2^(s-1)-1)/2) ≤ 2 * K_bal k * K_unbal k`
  have hconst : (2 : ℝ) ^ (2 ^ (2 * k - 2)) * (2 : ℝ) ^ N_bal *
      Real.sqrt (Real.exp 1) * (s : ℝ) ^ (((2 : ℕ) ^ (s - 1) - 1 : ℕ) / 2 : ℝ) ≤
      2 * (K_bal k * K_unbal k) := by
    have hsk_pow : (s : ℝ) ^ (((2 : ℕ) ^ (s - 1) - 1 : ℕ) / 2 : ℝ) ≤
        (k : ℝ) ^ (((2 : ℕ) ^ (k - 1) - 1 : ℕ) / 2 : ℝ) := by
      have h1k : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
      have h1 : (s : ℝ) ^ (((2 : ℕ) ^ (s - 1) - 1 : ℕ) / 2 : ℝ) ≤
          (k : ℝ) ^ (((2 : ℕ) ^ (s - 1) - 1 : ℕ) / 2 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast hsk) (by positivity)
      have h2 : (((2 : ℕ) ^ (s - 1) - 1 : ℕ) / 2 : ℝ) ≤ (((2 : ℕ) ^ (k - 1) - 1 : ℕ) / 2 : ℝ) := by
        have hp : 2 ^ (s - 1) ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have hsub : 2 ^ (s - 1) - 1 ≤ 2 ^ (k - 1) - 1 := Nat.sub_le_sub_right hp 1
        have hr : ((2 ^ (s - 1) - 1 : ℕ) : ℝ) ≤ ((2 ^ (k - 1) - 1 : ℕ) : ℝ) := by exact_mod_cast hsub
        linarith
      exact le_trans h1 (Real.rpow_le_rpow_of_exponent_le h1k h2)
    have hsqe_le : Real.sqrt (Real.exp 1) ≤ 2 := by
      have hexp_half : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
        have := Real.add_one_le_exp (-1 / 2 : ℝ); linarith
      have hexp1 : Real.exp (1 / 2) ≤ 2 := by
        have hmul : Real.exp (1 / 2) * Real.exp (-1 / 2) = 1 := by
          rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have hsq : Real.exp 1 ≤ 4 := by
        have : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
          rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      rw [Real.sqrt_le_left (by norm_num)]; linarith
    by_cases hk2 : k = 2
    · subst hk2
      have hC2 : C = 3 := by decide
      have hN2 : N_bal = 2 := by omega
      have hU2 : U = 5 := by omega
      have hKb2 : K_bal 2 = 2 := by
        simp only [K_bal, show Nat.choose (2 * 2 - 1) (2 - 1) = 3 by decide]
        norm_num
      have hKu2 : (100 : ℝ) ≤ K_unbal 2 := by
        simp only [K_unbal, show Nat.choose (2 * 2 - 1) (2 - 1) = 3 by decide, Nat.cast_ofNat]
        have hbase : ((2 : ℝ) ^ (2 * 2 - 1) / ((2 ^ (2 * 2 - 1) - 3 : ℕ) : ℝ)) * (2 * 2) = 32 / 5 := by norm_num
        have hexp : (((2 ^ (2 * 2 - 1) - 3 : ℕ) : ℝ) / 2) = 5 / 2 := by norm_num
        rw [hbase, hexp]
        have hsq : (100 : ℝ) ^ 2 ≤ ((32 / 5 : ℝ) ^ (5 / 2 : ℝ)) ^ 2 := by
          rw [← Real.rpow_natCast ((32 / 5 : ℝ) ^ (5 / 2 : ℝ)) 2, ← Real.rpow_mul (by norm_num)]
          norm_num
        nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 32 / 5) (5 / 2 : ℝ)]
      have hs2 : (2 : ℝ) ^ (((2 : ℕ) ^ (2 - 1) - 1 : ℕ) / 2 : ℝ) ≤ 2 := by
        have : (((2 : ℕ) ^ (2 - 1) - 1 : ℕ) / 2 : ℝ) = 1 / 2 := by norm_num
        rw [this, ← Real.sqrt_eq_rpow, Real.sqrt_le_left (by norm_num)]; norm_num
      have hL1 : (2 : ℝ) ^ (2 ^ (2 * 2 - 2)) * (2 : ℝ) ^ N_bal *
          Real.sqrt (Real.exp 1) * (s : ℝ) ^ (((2 : ℕ) ^ (s - 1) - 1 : ℕ) / 2 : ℝ) ≤
          16 * 4 * 2 * 2 := by
        rw [hN2]
        have h1 : (2 : ℝ) ^ (2 ^ (2 * 2 - 2)) * (2 : ℝ) ^ 2 = 16 * 4 := by norm_num
        rw [h1]
        have h2 : Real.sqrt (Real.exp 1) * (s : ℝ) ^ (((2 : ℕ) ^ (s - 1) - 1 : ℕ) / 2 : ℝ) ≤ 2 * 2 :=
          mul_le_mul hsqe_le (le_trans hsk_pow hs2) (by positivity) (by norm_num)
        nlinarith
      rw [hKb2]; nlinarith
    · -- General case `k ≥ 3`:
      have hk3 : 3 ≤ k := by omega
      have hkr3 : (3 : ℝ) ≤ k := by exact_mod_cast hk3
      have hKbal_ge1 : (1 : ℝ) ≤ K_bal k := by
        simp only [K_bal]
        apply Real.one_le_rpow
        · have h1 : (1 : ℝ) ≤ (C : ℝ) / ((C - 1 : ℕ) : ℝ) := by
            rw [one_le_div (Nat.cast_pos.mpr (by omega))]; exact_mod_cast (by omega : C - 1 ≤ C)
          have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 / ((2 * k - 1 : ℕ) : ℝ) := by
            rw [one_le_div (Nat.cast_pos.mpr (by omega))]
            have hk2_ge : 2 * k ≤ k ^ 2 + 1 := by nlinarith
            exact_mod_cast (by omega : 2 * k - 1 ≤ k ^ 2)
          nlinarith
        · positivity
      have hKunbal_ge : (2 : ℝ) ^ ((U : ℝ) / 2) * (k : ℝ) ^ ((U : ℝ) / 2) ≤ K_unbal k := by
        simp only [K_unbal]
        rw [← Real.mul_rpow (by norm_num) (by positivity)]
        apply Real.rpow_le_rpow (by positivity) _ (by positivity)
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * k - 1) / (U : ℝ) := by
          rw [one_le_div (Nat.cast_pos.mpr hU_pos)]
          have : U ≤ 2 ^ (2 * k - 1) := Nat.sub_le _ _
          exact_mod_cast this
        nlinarith
      have h3_gt : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ (k : ℝ) := by
        have hsq : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 ≤ (k : ℝ) ^ 2 := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]
          norm_num; nlinarith
        nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (3 / 2 : ℝ)]
      set D_exp : ℝ := ((U : ℝ) - ((2 ^ (k - 1) - 1 : ℕ) : ℝ)) / 2
      have h3bound := three_mul_choose_half_bound k hk3
      have h2k1_ge : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow _ 2 (by norm_num)
      have hD_nn : 0 ≤ D_exp := by
        have h1 : 2 ^ (k - 1) - 1 ≤ U := by omega
        have hr : ((2 ^ (k - 1) - 1 : ℕ) : ℝ) ≤ (U : ℝ) := by exact_mod_cast h1
        simp only [D_exp]; linarith
      have h2exp_ge : ((2 ^ (2 * k - 2) : ℕ) : ℝ) + (N_bal : ℝ) ≤ (U : ℝ) / 2 + (3 / 2 : ℝ) * D_exp := by
        have hnat : 4 * (2 ^ (2 * k - 2) + N_bal) + 3 * (2 ^ (k - 1) - 1) ≤ 5 * U := by omega
        have hr : (4 : ℝ) * (((2 ^ (2 * k - 2) : ℕ) : ℝ) + (N_bal : ℝ)) +
            3 * ((2 ^ (k - 1) - 1 : ℕ) : ℝ) ≤ 5 * (U : ℝ) := by exact_mod_cast hnat
        simp only [D_exp]; linarith
      have hk_split : (k : ℝ) ^ ((U : ℝ) / 2) =
          (k : ℝ) ^ (((2 : ℕ) ^ (k - 1) - 1 : ℕ) / 2 : ℝ) * (k : ℝ) ^ D_exp := by
        rw [← Real.rpow_add (by linarith)]
        congr 1; simp only [D_exp]; ring
      have h2pow_comb : (2 : ℝ) ^ (2 ^ (2 * k - 2)) * (2 : ℝ) ^ N_bal ≤
          (2 : ℝ) ^ ((U : ℝ) / 2) * (k : ℝ) ^ D_exp := by
        have h1 : (2 : ℝ) ^ (2 ^ (2 * k - 2)) * (2 : ℝ) ^ N_bal =
            (2 : ℝ) ^ (((2 ^ (2 * k - 2) : ℕ) : ℝ) + (N_bal : ℝ)) := by
          rw [Real.rpow_add (by norm_num), Real.rpow_natCast, Real.rpow_natCast]
        have h2 : (2 : ℝ) ^ ((U : ℝ) / 2 + (3 / 2 : ℝ) * D_exp) =
            (2 : ℝ) ^ ((U : ℝ) / 2) * ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ D_exp := by
          rw [Real.rpow_add (by norm_num), Real.rpow_mul (by norm_num)]
        have h3 : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ D_exp ≤ (k : ℝ) ^ D_exp :=
          Real.rpow_le_rpow (by positivity) h3_gt hD_nn
        calc (2 : ℝ) ^ (2 ^ (2 * k - 2)) * (2 : ℝ) ^ N_bal
            = (2 : ℝ) ^ (((2 ^ (2 * k - 2) : ℕ) : ℝ) + (N_bal : ℝ)) := h1
          _ ≤ (2 : ℝ) ^ ((U : ℝ) / 2 + (3 / 2 : ℝ) * D_exp) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) h2exp_ge
          _ = (2 : ℝ) ^ ((U : ℝ) / 2) * ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ D_exp := h2
          _ ≤ (2 : ℝ) ^ ((U : ℝ) / 2) * (k : ℝ) ^ D_exp :=
              mul_le_mul_of_nonneg_left h3 (by positivity)
      have hKu_bound : (2 : ℝ) ^ (2 ^ (2 * k - 2)) * (2 : ℝ) ^ N_bal *
          (k : ℝ) ^ (((2 : ℕ) ^ (k - 1) - 1 : ℕ) / 2 : ℝ) ≤ K_unbal k := by
        calc (2 : ℝ) ^ (2 ^ (2 * k - 2)) * (2 : ℝ) ^ N_bal *
              (k : ℝ) ^ (((2 : ℕ) ^ (k - 1) - 1 : ℕ) / 2 : ℝ)
            ≤ ((2 : ℝ) ^ ((U : ℝ) / 2) * (k : ℝ) ^ D_exp) *
              (k : ℝ) ^ (((2 : ℕ) ^ (k - 1) - 1 : ℕ) / 2 : ℝ) :=
              mul_le_mul_of_nonneg_right h2pow_comb (by positivity)
          _ = (2 : ℝ) ^ ((U : ℝ) / 2) * ((k : ℝ) ^ (((2 : ℕ) ^ (k - 1) - 1 : ℕ) / 2 : ℝ) * (k : ℝ) ^ D_exp) := by ring
          _ = (2 : ℝ) ^ ((U : ℝ) / 2) * (k : ℝ) ^ ((U : ℝ) / 2) := by rw [← hk_split]
          _ ≤ K_unbal k := hKunbal_ge
      have hmul1 : (2 : ℝ) ^ (2 ^ (2 * k - 2)) * (2 : ℝ) ^ N_bal *
          (s : ℝ) ^ (((2 : ℕ) ^ (s - 1) - 1 : ℕ) / 2 : ℝ) ≤ K_bal k * K_unbal k := by
        have h1 : (2 : ℝ) ^ (2 ^ (2 * k - 2)) * (2 : ℝ) ^ N_bal *
            (s : ℝ) ^ (((2 : ℕ) ^ (s - 1) - 1 : ℕ) / 2 : ℝ) ≤
            (2 : ℝ) ^ (2 ^ (2 * k - 2)) * (2 : ℝ) ^ N_bal *
            (k : ℝ) ^ (((2 : ℕ) ^ (k - 1) - 1 : ℕ) / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left hsk_pow (by positivity)
        have h2 : K_unbal k ≤ K_bal k * K_unbal k := le_mul_of_one_le_left (le_of_lt hKunbal_pos) hKbal_ge1
        exact le_trans h1 (le_trans hKu_bound h2)
      have hprod_fin := mul_le_mul hsqe_le hmul1 (by positivity) (by norm_num)
      linarith [show Real.sqrt (Real.exp 1) * ((2 : ℝ) ^ (2 ^ (2 * k - 2)) * (2 : ℝ) ^ N_bal *
          (s : ℝ) ^ (((2 : ℕ) ^ (s - 1) - 1 : ℕ) / 2 : ℝ)) =
          (2 : ℝ) ^ (2 ^ (2 * k - 2)) * (2 : ℝ) ^ N_bal * Real.sqrt (Real.exp 1) *
          (s : ℝ) ^ (((2 : ℕ) ^ (s - 1) - 1 : ℕ) / 2 : ℝ) by ring]
  -- Finish the division inequality!
  have hL_pow : (1 : ℝ) ≤ (L : ℝ) ^ N_bal := one_le_pow₀ h1L
  have hden1_pos : 0 < K_bal k * K_unbal k * (n : ℝ) ^ ((U : ℝ) / 2) * (L : ℝ) ^ N_bal := by positivity
  have hden2_pos : 0 < Real.sqrt (Real.exp 1) * ((s : ℝ) * (n : ℝ)) ^ (((2 : ℕ) ^ (s - 1) - 1 : ℕ) / 2 : ℝ) := by
    have : (0 : ℝ) < s := Nat.cast_pos.mpr hs1
    positivity
  rw [show 2 * (1 / (Real.sqrt (Real.exp 1) * ((s : ℝ) * (n : ℝ)) ^ (((2 : ℕ) ^ (s - 1) - 1 : ℕ) / 2 : ℝ))) =
      2 / (Real.sqrt (Real.exp 1) * ((s : ℝ) * (n : ℝ)) ^ (((2 : ℕ) ^ (s - 1) - 1 : ℕ) / 2 : ℝ)) by ring]
  rw [div_le_div_iff₀ hden1_pos hden2_pos]
  rw [Real.mul_rpow (by positivity) (by positivity)]
  calc (2 : ℝ) ^ (2 ^ (2 * k - 2)) * (Real.sqrt (m + L) + Real.sqrt m) ^ N_bal *
        (Real.sqrt (Real.exp 1) * ((s : ℝ) ^ (((2 : ℕ) ^ (s - 1) - 1 : ℕ) / 2 : ℝ) *
          (n : ℝ) ^ (((2 : ℕ) ^ (s - 1) - 1 : ℕ) / 2 : ℝ)))
      ≤ (2 : ℝ) ^ (2 ^ (2 * k - 2)) * ((2 : ℝ) ^ N_bal * (n : ℝ) ^ ((N_bal : ℝ) / 2)) *
        (Real.sqrt (Real.exp 1) * ((s : ℝ) ^ (((2 : ℕ) ^ (s - 1) - 1 : ℕ) / 2 : ℝ) *
          (n : ℝ) ^ (((2 : ℕ) ^ (s - 1) - 1 : ℕ) / 2 : ℝ))) := by gcongr
    _ = ((2 : ℝ) ^ (2 ^ (2 * k - 2)) * (2 : ℝ) ^ N_bal * Real.sqrt (Real.exp 1) *
          (s : ℝ) ^ (((2 : ℕ) ^ (s - 1) - 1 : ℕ) / 2 : ℝ)) *
        ((n : ℝ) ^ (((2 : ℕ) ^ (s - 1) - 1 : ℕ) / 2 : ℝ) * (n : ℝ) ^ ((N_bal : ℝ) / 2)) := by ring
    _ ≤ (2 * (K_bal k * K_unbal k)) * (n : ℝ) ^ ((U : ℝ) / 2) :=
        mul_le_mul hconst hn_pow (by positivity) (by positivity)
    _ ≤ (2 * (K_bal k * K_unbal k) * (n : ℝ) ^ ((U : ℝ) / 2)) * (L : ℝ) ^ N_bal :=
        le_mul_of_one_le_right (by positivity) hL_pow
    _ = 2 * (K_bal k * K_unbal k * (n : ℝ) ^ ((U : ℝ) / 2) * (L : ℝ) ^ N_bal) := by ring

/-- **GRAND THEOREM 3A (Universal All-k Spread-L Separation Theorem)**:
    For EVERY `k ≥ 2`, `m ≥ 1`, `L ≥ 1`, and `a, b : Fin k → ℕ` in `[m, m + L]` with `Δ ≠ 0`:
      `|Δ| ≥ (√(m + L) + √m)^N_bal / (K_bal(k) · K_unbal(k) · (m + L)^(U / 2) · L^N_bal)`,
    where `C = choose (2k - 1) (k - 1) = choose (2k) k / 2`, `N_bal = C - 1`, and `U = 2^(2k - 1) - C`. -/
theorem all_k_spread_lower_bound (k m L : ℕ) (hk : 2 ≤ k) (hm : 1 ≤ m) (hL : 1 ≤ L)
    (a b : Fin k → ℕ)
    (ha : ∀ i, m ≤ a i ∧ a i ≤ m + L) (hb : ∀ j, m ≤ b j ∧ b j ≤ m + L)
    (hne : (∑ i : Fin k, Real.sqrt (a i)) - (∑ j : Fin k, Real.sqrt (b j)) ≠ 0) :
    let C := Nat.choose (2 * k - 1) (k - 1)
    let N_bal := C - 1
    let U := 2 ^ (2 * k - 1) - C
    (Real.sqrt (m + L) + Real.sqrt m) ^ N_bal /
      (K_bal k * K_unbal k * ((m + L : ℕ) : ℝ) ^ ((U : ℝ) / 2) * (L : ℝ) ^ N_bal) ≤
    |(∑ i : Fin k, Real.sqrt (a i)) - (∑ j : Fin k, Real.sqrt (b j))| := by
  intro C N_bal U
  let e : Fin (2 * k) ≃ Fin k ⊕ Fin k :=
    (finCongr (by omega : 2 * k = k + k)).trans finSumFinEquiv.symm
  let e' : Fin ((2 * k - 1) + 1) ≃ Fin (2 * k) := finCongr (by omega)
  let c : Fin ((2 * k - 1) + 1) → ℕ := fun i => Sum.elim a b (e (e' i))
  let v : Fin ((2 * k - 1) + 1) → Bool := fun i => Sum.elim (fun _ => true) (fun _ => false) (e (e' i))
  have hc : ∀ i, 1 ≤ c i ∧ c i ≤ m + L := by
    intro i; simp only [c]; cases e (e' i) with
    | inl j => exact ⟨le_trans hm (ha j).1, (ha j).2⟩
    | inr j => exact ⟨le_trans hm (hb j).1, (hb j).2⟩
  have hsum : ∑ i : Fin ((2 * k - 1) + 1), bsign (v i) * Real.sqrt (c i) =
      (∑ i : Fin k, Real.sqrt (a i)) - (∑ j : Fin k, Real.sqrt (b j)) := by
    rw [Fintype.sum_equiv e' _ (fun j => bsign (Sum.elim (fun _ => true) (fun _ => false) (e j)) *
        Real.sqrt ((Sum.elim a b (e j) : ℕ) : ℝ)) (fun _ => rfl)]
    rw [Fintype.sum_equiv e _ (fun s => bsign (Sum.elim (fun _ => true) (fun _ => false) s) *
        Real.sqrt ((Sum.elim a b s : ℕ) : ℝ)) (fun _ => rfl)]
    rw [Fintype.sum_sum_type]; simp [bsign, sub_eq_add_neg]
  by_cases hN0 : ∏ τ : Fin (2 * k - 1) → Bool,
      (Real.sqrt (c 0) + ∑ i : Fin (2 * k - 1), bsign (τ i) * Real.sqrt (c i.succ)) = 0
  · rw [Finset.prod_eq_zero_iff] at hN0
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
    have hparS := all_m_parseval_lower_bound S.card hS_pos (m + L) (by omega) cS (fun j => hc (eS j).1) vS hneS
    rw [← hsum, hS_eq, ← hreidx, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 := deg_beats_spread_even k m L S.card hk hm hL hS_pos hS_le
    have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 ^ (2 * k - 2)) := one_le_pow₀ (by norm_num)
    have hle_even : (Real.sqrt (m + L) + Real.sqrt m) ^ N_bal /
        (K_bal k * K_unbal k * ((m + L : ℕ) : ℝ) ^ ((U : ℝ) / 2) * (L : ℝ) ^ N_bal) ≤
        (2 : ℝ) ^ (2 ^ (2 * k - 2)) * (Real.sqrt (m + L) + Real.sqrt m) ^ N_bal /
          (K_bal k * K_unbal k * ((m + L : ℕ) : ℝ) ^ ((U : ℝ) / 2) * (L : ℝ) ^ N_bal) := by
      apply div_le_div_of_nonneg_right
      · exact le_mul_of_one_le_left (by positivity) hge1
      · have : 0 ≤ K_bal k := by simp only [K_bal]; positivity
        have : 0 ≤ K_unbal k := by simp only [K_unbal]; positivity
        positivity
    linarith [h1, hle_even, hparS]
  · rcases all_m_half_norm_is_int (2 * k - 1) (by omega) c with ⟨zInt, hzInt⟩
    have hz_ne : zInt ≠ 0 := by intro h; apply hN0; rw [hzInt, h]; simp
    have hN_ge1 : (1 : ℝ) ≤ |∏ τ : Fin (2 * k - 1) → Bool,
        (Real.sqrt (c 0) + ∑ i : Fin (2 * k - 1), bsign (τ i) * Real.sqrt (c i.succ))| := by
      rw [hzInt]; exact_mod_cast Int.one_le_abs hz_ne
    have hres := all_k_spread_nondeg k m L hk hm hL a b ha hb 1 hN_ge1
    simpa only [one_mul] using hres

/-- **Corollary 3A-NL (Clean Pure-`(n, L)` All-k Spread-L Exponent Saving)**:
    Setting `n = m + L`, for EVERY `k ≥ 2`, `m ≥ 1`, `L ≥ 1`, and `a_i, b_j ∈ [m, m + L]`:
      `|Δ| ≥ 1 / (K_bal(k) · K_unbal(k) · n^((2^(2k - 1) - C(2k, k) + 1) / 2) · L^(C(2k, k)/2 - 1))`. -/
theorem all_k_spread_lower_bound_nl (k m L : ℕ) (hk : 2 ≤ k) (hm : 1 ≤ m) (hL : 1 ≤ L)
    (a b : Fin k → ℕ)
    (ha : ∀ i, m ≤ a i ∧ a i ≤ m + L) (hb : ∀ j, m ≤ b j ∧ b j ≤ m + L)
    (hne : (∑ i : Fin k, Real.sqrt (a i)) - (∑ j : Fin k, Real.sqrt (b j)) ≠ 0) :
    let N_bal := Nat.choose (2 * k) k / 2 - 1
    let E_n := 2 ^ (2 * k - 1) - Nat.choose (2 * k) k + 1
    1 / (K_bal k * K_unbal k * ((m + L : ℕ) : ℝ) ^ ((E_n : ℝ) / 2) * (L : ℝ) ^ N_bal) ≤
    |(∑ i : Fin k, Real.sqrt (a i)) - (∑ j : Fin k, Real.sqrt (b j))| := by
  intro N_bal E_n
  have hmain := all_k_spread_lower_bound k m L hk hm hL a b ha hb hne
  set C := Nat.choose (2 * k - 1) (k - 1)
  set U := 2 ^ (2 * k - 1) - C
  have h2c := two_mul_choose_half k (by omega)
  have hNbal_eq : C - 1 = N_bal := by omega
  have hC_ge3 : 3 ≤ C := choose_half_ge_three k hk
  have hC_le : C ≤ 2 ^ (2 * k - 2) := choose_half_le_quarter_pow k hk
  have h2pow : 2 ^ (2 * k - 1) = 2 * 2 ^ (2 * k - 2) := by
    have : 2 * k - 1 = (2 * k - 2) + 1 := by omega
    rw [this, pow_succ, mul_comm]
  have hEn_eq : E_n + N_bal = U := by omega
  have hn_pos : (0 : ℝ) < (m + L : ℕ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_le : ((m + L : ℕ) : ℝ) ^ ((N_bal : ℝ) / 2) ≤ (Real.sqrt (m + L) + Real.sqrt m) ^ N_bal := by
    have h1 : Real.sqrt ((m + L : ℕ) : ℝ) ≤ Real.sqrt (m + L) + Real.sqrt m := by
      rw [Nat.cast_add]; linarith [Real.sqrt_nonneg (m : ℝ)]
    have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 N_bal
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ N_bal, ← Real.rpow_mul (by positivity)] at h2
    have hr : (1 / 2 : ℝ) * (N_bal : ℝ) = (N_bal : ℝ) / 2 := by ring
    rwa [hr] at h2
  have hsplit : ((m + L : ℕ) : ℝ) ^ ((U : ℝ) / 2) =
      ((m + L : ℕ) : ℝ) ^ ((E_n : ℝ) / 2) * ((m + L : ℕ) : ℝ) ^ ((N_bal : ℝ) / 2) := by
    rw [← Real.rpow_add hn_pos]
    congr 1
    have hr : (E_n : ℝ) + (N_bal : ℝ) = (U : ℝ) := by exact_mod_cast hEn_eq
    linarith
  have hKbal_pos : 0 < K_bal k := by
    simp only [K_bal]
    have : (0 : ℝ) < C := Nat.cast_pos.mpr (by omega)
    have : (0 : ℝ) < (C - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
    have : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have : (0 : ℝ) < (2 * k - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
    positivity
  have hKunbal_pos : 0 < K_unbal k := by
    simp only [K_unbal]
    have : (0 : ℝ) < U := Nat.cast_pos.mpr (by omega)
    have : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    positivity
  refine le_trans ?_ hmain
  rw [hNbal_eq, hsplit]
  have hpos_L : (0 : ℝ) < (L : ℝ) ^ N_bal := pow_pos (Nat.cast_pos.mpr hL) N_bal
  have hpos_nE : (0 : ℝ) < ((m + L : ℕ) : ℝ) ^ ((E_n : ℝ) / 2) := Real.rpow_pos_of_pos hn_pos _
  have hpos_nN : (0 : ℝ) < ((m + L : ℕ) : ℝ) ^ ((N_bal : ℝ) / 2) := Real.rpow_pos_of_pos hn_pos _
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc 1 * (K_bal k * K_unbal k * (((m + L : ℕ) : ℝ) ^ ((E_n : ℝ) / 2) * ((m + L : ℕ) : ℝ) ^ ((N_bal : ℝ) / 2)) * (L : ℝ) ^ N_bal)
      = ((m + L : ℕ) : ℝ) ^ ((N_bal : ℝ) / 2) *
          (K_bal k * K_unbal k * ((m + L : ℕ) : ℝ) ^ ((E_n : ℝ) / 2) * (L : ℝ) ^ N_bal) := by ring
    _ ≤ (Real.sqrt (m + L) + Real.sqrt m) ^ N_bal *
          (K_bal k * K_unbal k * ((m + L : ℕ) : ℝ) ^ ((E_n : ℝ) / 2) * (L : ℝ) ^ N_bal) :=
        mul_le_mul_of_nonneg_right hsqrt_le (by positivity)

/-- **GRAND THEOREM 3B (Universal All-k Even-Parity Spread-L `2^(2^(2k - 2))`-Boost)**:
    Under even parity `∑ a_i ≡ ∑ b_j (mod 2)`, the universal all-`k` Spread-`L` bound is boosted
    by `2^(2^(2k - 2))` (`16×` at `k = 2`, `65 536×` at `k = 3`, `2⁶⁴×` at `k = 4`)! -/
theorem all_k_spread_even_parity_lower_bound (k m L : ℕ) (hk : 2 ≤ k) (hm : 1 ≤ m) (hL : 1 ≤ L)
    (a b : Fin k → ℕ)
    (ha : ∀ i, m ≤ a i ∧ a i ≤ m + L) (hb : ∀ j, m ≤ b j ∧ b j ≤ m + L)
    (hpar : (∑ i : Fin k, a i) % 2 = (∑ j : Fin k, b j) % 2)
    (hne : (∑ i : Fin k, Real.sqrt (a i)) - (∑ j : Fin k, Real.sqrt (b j)) ≠ 0) :
    let C := Nat.choose (2 * k - 1) (k - 1)
    let N_bal := C - 1
    let U := 2 ^ (2 * k - 1) - C
    (2 : ℝ) ^ (2 ^ (2 * k - 2)) * (Real.sqrt (m + L) + Real.sqrt m) ^ N_bal /
      (K_bal k * K_unbal k * ((m + L : ℕ) : ℝ) ^ ((U : ℝ) / 2) * (L : ℝ) ^ N_bal) ≤
    |(∑ i : Fin k, Real.sqrt (a i)) - (∑ j : Fin k, Real.sqrt (b j))| := by
  intro C N_bal U
  let e : Fin (2 * k) ≃ Fin k ⊕ Fin k :=
    (finCongr (by omega : 2 * k = k + k)).trans finSumFinEquiv.symm
  let e' : Fin ((2 * k - 1) + 1) ≃ Fin (2 * k) := finCongr (by omega)
  let c : Fin ((2 * k - 1) + 1) → ℕ := fun i => Sum.elim a b (e (e' i))
  let v : Fin ((2 * k - 1) + 1) → Bool := fun i => Sum.elim (fun _ => true) (fun _ => false) (e (e' i))
  have hc : ∀ i, 1 ≤ c i ∧ c i ≤ m + L := by
    intro i; simp only [c]; cases e (e' i) with
    | inl j => exact ⟨le_trans hm (ha j).1, (ha j).2⟩
    | inr j => exact ⟨le_trans hm (hb j).1, (hb j).2⟩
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
  · rw [Finset.prod_eq_zero_iff] at hN0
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
    have hparS := all_m_parseval_lower_bound S.card hS_pos (m + L) (by omega) cS (fun j => hc (eS j).1) vS hneS
    rw [← hsum, hS_eq, ← hreidx, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 := deg_beats_spread_even k m L S.card hk hm hL hS_pos hS_le
    linarith [h1, hparS]
  · rcases all_m_even_parity_half_norm_div (2 * k - 1) (by omega) c heven with ⟨z, hz⟩
    have hz_ne : z ≠ 0 := by intro h; apply hN0; rw [hz, h]; simp
    have hexp_sub : 2 * k - 1 - 1 = 2 * k - 2 := by omega
    rw [hexp_sub] at hz
    have hN_ge : (2 : ℝ) ^ (2 ^ (2 * k - 2)) ≤
        |∏ τ : Fin (2 * k - 1) → Bool,
          (Real.sqrt (c 0) + ∑ i : Fin (2 * k - 1), bsign (τ i) * Real.sqrt (c i.succ))| := by
      rw [hz, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 ^ (2 * k - 2)))]
      have h1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz_ne
      nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (2 ^ (2 * k - 2)) by positivity]
    exact all_k_spread_nondeg k m L hk hm hL a b ha hb ((2 : ℝ) ^ (2 ^ (2 * k - 2))) hN_ge

/-! ### Part 4: Specialized Corollaries for k = 2 (`n^(-3/2) L^(-2)`) and k = 4 (`n^(-59/2) L^(-34)`) -/

/-- **Corollary 3C (`k = 2` Spread-L)**:
    Saves **2 full powers of `n`** (`+1` power over v2's pair-grouped count!):
    `|√a₁ + √a₂ - √b₁ - √b₂| ≥ 1 / (K_bal 2 · K_unbal 2 · (m + L)^(3/2) · L²)`. -/
theorem k2_spread_allk_corollary (m L : ℕ) (hm : 1 ≤ m) (hL : 1 ≤ L)
    (a b : Fin 2 → ℕ)
    (ha : ∀ i, m ≤ a i ∧ a i ≤ m + L) (hb : ∀ j, m ≤ b j ∧ b j ≤ m + L)
    (hne : (∑ i : Fin 2, Real.sqrt (a i)) - (∑ j : Fin 2, Real.sqrt (b j)) ≠ 0) :
    1 / (K_bal 2 * K_unbal 2 * ((m + L : ℕ) : ℝ) ^ (3 / 2 : ℝ) * (L : ℝ) ^ 2) ≤
    |(∑ i : Fin 2, Real.sqrt (a i)) - (∑ j : Fin 2, Real.sqrt (b j))| := by
  have h := all_k_spread_lower_bound_nl 2 m L (by norm_num) hm hL a b ha hb hne
  simpa only [show Nat.choose (2 * 2) 2 = 6 by decide, show 6 / 2 - 1 = 2 by norm_num,
    show 2 ^ (2 * 2 - 1) - 6 + 1 = 3 by norm_num, Nat.cast_ofNat] using h

/-- **Corollary 3D (`k = 4` Spread-L)**:
    Saves **34 full powers of `n`** (`+9` full integer powers over v2's `25`!):
    `|∑_{i<4} √a_i - ∑_{j<4} √b_j| ≥ 1 / (K_bal 4 · K_unbal 4 · (m + L)^(59/2) · L³⁴)`. -/
theorem k4_spread_allk_corollary (m L : ℕ) (hm : 1 ≤ m) (hL : 1 ≤ L)
    (a b : Fin 4 → ℕ)
    (ha : ∀ i, m ≤ a i ∧ a i ≤ m + L) (hb : ∀ j, m ≤ b j ∧ b j ≤ m + L)
    (hne : (∑ i : Fin 4, Real.sqrt (a i)) - (∑ j : Fin 4, Real.sqrt (b j)) ≠ 0) :
    1 / (K_bal 4 * K_unbal 4 * ((m + L : ℕ) : ℝ) ^ (59 / 2 : ℝ) * (L : ℝ) ^ 34) ≤
    |(∑ i : Fin 4, Real.sqrt (a i)) - (∑ j : Fin 4, Real.sqrt (b j))| := by
  have h := all_k_spread_lower_bound_nl 4 m L (by norm_num) hm hL a b ha hb hne
  simpa only [show Nat.choose (2 * 4) 4 = 70 by decide, show 70 / 2 - 1 = 34 by norm_num,
    show 2 ^ (2 * 4 - 1) - 70 + 1 = 59 by norm_num, Nat.cast_ofNat] using h

end SSRK3
