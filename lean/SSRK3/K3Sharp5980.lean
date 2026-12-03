import SSRK3.K3LowerBound
import SSRK3.GaloisTower

/-!
# Sharpened Unconditional k = 3 Separation Floors (1/5980 and 65536/5980)

Combining `Phi3_global_max_exact` (`Phi3_1D s* < 5979.9`) with our new arbitrary-rank
`P`-smooth Galois-Tower bounds (`p_smooth_ssr_lower_bound` for `3`-smooth `n ∈ {2, 3}`
and `five_smooth_ssr_lower_bound` for `5`-smooth `n ∈ {4, 5, 6}`), we tighten both
unconditional all-`n` theorems of v2 from denominator `5981` to the exact integer ceiling **`5980`**:

1. **Theorem 1B' (`k3_lower_bound_all_n_5980`)**:
   `∀ n ≥ 1, r(n, 3) ≥ 1 / (5980 · n¹⁵ · √n)`.
2. **Theorem 1C' (`k3_lower_bound_even_parity_5980`)**:
   Under even parity `a₁ + a₂ + a₃ ≡ b₁ + b₂ + b₃ (mod 2)`:
   `∀ n ≥ 1, |Δ| ≥ 65536 / (5980 · n¹⁵ · √n) = 16384 / (1495 · n¹⁵ · √n) > 10.959 · n^(-31/2)`.
-/

namespace SSRK3

/-- Tight upper bound `Phi3_1D s* < 5979.9` directly from `s* ∈ (0.7809236, 0.7809237)`. -/
lemma Phi3_1D_lt_5979_9 (s : ℝ) (hlo : (7809236 / 10000000 : ℝ) < s)
    (hhi : s < (7809237 / 10000000 : ℝ)) :
    Phi3_1D s < 59799 / 10 := by
  unfold Phi3_1D
  have hs0 : 0 ≤ s := by linarith
  have h1 : s ^ 7 ≤ (7809237 / 10000000 : ℝ) ^ 7 := pow_le_pow_left₀ hs0 (le_of_lt hhi) 7
  have h2 : 3 * s - 2 ≤ 3 * (7809237 / 10000000 : ℝ) - 2 := by linarith
  have h3 : (3 * s - 1) ^ 2 ≤ (3 * (7809237 / 10000000 : ℝ) - 1) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h4 : (2 * s - 1) ^ 6 ≤ (2 * (7809237 / 10000000 : ℝ) - 1) ^ 6 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 6
  have h5 : (2 - s) ^ 3 ≤ (2 - 7809236 / 10000000 : ℝ) ^ 3 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 3
  have h6 : (1 - s) ^ 9 ≤ (1 - 7809236 / 10000000 : ℝ) ^ 9 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 9
  have hnn2 : 0 ≤ 3 * s - 2 := by linarith
  have hnn3 : 0 ≤ (3 * s - 1) ^ 2 := sq_nonneg _
  have hnn4 : 0 ≤ (2 * s - 1) ^ 6 := by positivity
  have hnn5 : 0 ≤ (2 - s) ^ 3 := pow_nonneg (by linarith) 3
  have hnn6 : 0 ≤ (1 - s) ^ 9 := pow_nonneg (by linarith) 9
  calc 3 * (2 : ℝ) ^ 38 * s ^ 7 * (3 * s - 2) * (3 * s - 1) ^ 2 *
        (2 * s - 1) ^ 6 * (2 - s) ^ 3 * (1 - s) ^ 9
      ≤ 3 * (2 : ℝ) ^ 38 * (7809237 / 10000000 : ℝ) ^ 7 *
        (3 * (7809237 / 10000000 : ℝ) - 2) * (3 * (7809237 / 10000000 : ℝ) - 1) ^ 2 *
        (2 * (7809237 / 10000000 : ℝ) - 1) ^ 6 * (2 - 7809236 / 10000000 : ℝ) ^ 3 *
        (1 - 7809236 / 10000000 : ℝ) ^ 9 := by gcongr
    _ < 59799 / 10 := by norm_num

/-- Unified small-`n` bound (`2 ≤ n ≤ 6`): `65536 / (5980 · n¹⁵ · √n) ≤ |diff3|` via `3`-smooth
    (`n = 2, 3`) and `5`-smooth (`n = 4, 5, 6`) Theorem 4C! -/
private lemma k3_small_n_le6_bound (n a1 a2 a3 b1 b2 b3 : ℕ) (hn2 : 2 ≤ n) (hn6 : n ≤ 6)
    (ha1 : 1 ≤ a1) (ha1' : a1 ≤ n) (ha2 : 1 ≤ a2) (ha2' : a2 ≤ n) (ha3 : 1 ≤ a3) (ha3' : a3 ≤ n)
    (hb1 : 1 ≤ b1) (hb1' : b1 ≤ n) (hb2 : 1 ≤ b2) (hb2' : b2 ≤ n) (hb3 : 1 ≤ b3) (hb3' : b3 ≤ n)
    (hne : diff3 a1 a2 a3 b1 b2 b3 ≠ 0) :
    65536 / (5980 * (n : ℝ) ^ 15 * Real.sqrt n) ≤ |diff3 a1 a2 a3 b1 b2 b3| := by
  let a : Fin 3 → ℕ := ![a1, a2, a3]
  let b : Fin 3 → ℕ := ![b1, b2, b3]
  have ha : ∀ i : Fin 3, 1 ≤ a i ∧ a i ≤ n := fun i => by fin_cases i <;> exact ⟨‹_›, ‹_›⟩
  have hb : ∀ j : Fin 3, 1 ≤ b j ∧ b j ≤ n := fun j => by fin_cases j <;> exact ⟨‹_›, ‹_›⟩
  have hsum : (∑ i : Fin 3, Real.sqrt (a i)) - (∑ j : Fin 3, Real.sqrt (b j)) =
      diff3 a1 a2 a3 b1 b2 b3 := by
    simp [Fin.sum_univ_three, a, b, diff3]
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
  have hsqn : (Real.sqrt n) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  by_cases hn3 : n ≤ 3
  · -- `n ∈ {2, 3}`: `3`-smooth (`d = 2`, primes `![2, 3]`) gives `1 / (6 √n)³`
    let primes : Fin 2 → ℕ := ![2, 3]
    have hsm : ∀ x : ℕ, 1 ≤ x → x ≤ n → ∀ p : ℕ, Nat.Prime p → p ∣ x → ∃ t : Fin 2, primes t = p := by
      intro x hx1 hxn p hp hdvd
      have hp_le : p ≤ 3 := le_trans (Nat.le_of_dvd (by omega) hdvd) (by omega)
      have hp2 : 2 ≤ p := hp.two_le
      interval_cases p
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    have hbd := p_smooth_ssr_lower_bound 2 3 n (by norm_num) (by omega) primes a b ha hb
      (fun i p hp hd => hsm (a i) (ha i).1 (ha i).2 p hp hd)
      (fun j p hp hd => hsm (b j) (hb j).1 (hb j).2 p hp hd) (by rw [hsum]; exact hne)
    rw [hsum] at hbd
    refine le_trans ?_ hbd
    have hpow3 : (((2 * (3 : ℕ) : ℝ) * Real.sqrt n) ^ (2 ^ 2 - 1)) = 216 * (n : ℝ) * Real.sqrt n := by
      have : (2 ^ 2 - 1 : ℕ) = 3 := by norm_num
      rw [this]; push_cast
      calc (2 * 3 * Real.sqrt n) ^ 3 = 216 * (Real.sqrt n) ^ 2 * Real.sqrt n := by ring
        _ = 216 * (n : ℝ) * Real.sqrt n := by rw [hsqn]
    rw [hpow3, div_le_div_iff₀ (by positivity) (by positivity)]
    have hn_r : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have hn14 : (2 : ℝ) ^ 14 ≤ (n : ℝ) ^ 14 := pow_le_pow_left₀ (by norm_num) hn_r 14
    have hnum : (65536 : ℝ) * 216 ≤ 5980 * (n : ℝ) ^ 14 := by nlinarith
    have hmul : (65536 : ℝ) * 216 * ((n : ℝ) * Real.sqrt n) ≤ 5980 * (n : ℝ) ^ 14 * ((n : ℝ) * Real.sqrt n) :=
      mul_le_mul_of_nonneg_right hnum (by positivity)
    linarith [show (65536 : ℝ) * (216 * (n : ℝ) * Real.sqrt n) = 65536 * 216 * ((n : ℝ) * Real.sqrt n) by ring,
      show 1 * (5980 * (n : ℝ) ^ 15 * Real.sqrt n) = 5980 * (n : ℝ) ^ 14 * ((n : ℝ) * Real.sqrt n) by ring]
  · -- `n ∈ {4, 5, 6}`: `5`-smooth (`d = 3`, primes `![2, 3, 5]`) gives `1 / (6 √n)⁷`
    have hn4 : 4 ≤ n := by omega
    have hsm5 : ∀ x : ℕ, 1 ≤ x → x ≤ n → ∀ p : ℕ, Nat.Prime p → p ∣ x → p ≤ 5 := by
      intro x hx1 hxn p hp hdvd
      have hp_le : p ≤ 6 := le_trans (Nat.le_of_dvd (by omega) hdvd) (by omega)
      by_contra hgt
      have hp6 : p = 6 := by omega
      subst hp6; exact absurd hp (by decide)
    have hbd := five_smooth_ssr_lower_bound 3 n (by norm_num) (by omega) a b ha hb
      (fun i p hp hd => hsm5 (a i) (ha i).1 (ha i).2 p hp hd)
      (fun j p hp hd => hsm5 (b j) (hb j).1 (hb j).2 p hp hd) (by rw [hsum]; exact hne)
    rw [hsum] at hbd
    refine le_trans ?_ hbd
    have hpow7 : (((2 * (3 : ℕ) : ℝ) * Real.sqrt n) ^ 7) = 279936 * (n : ℝ) ^ 3 * Real.sqrt n := by
      push_cast
      calc (2 * 3 * Real.sqrt n) ^ 7 = 279936 * ((Real.sqrt n) ^ 2) ^ 3 * Real.sqrt n := by ring
        _ = 279936 * (n : ℝ) ^ 3 * Real.sqrt n := by rw [hsqn]
    rw [hpow7, div_le_div_iff₀ (by positivity) (by positivity)]
    have hn_r : (4 : ℝ) ≤ n := by exact_mod_cast hn4
    have hn12 : (4 : ℝ) ^ 12 ≤ (n : ℝ) ^ 12 := pow_le_pow_left₀ (by norm_num) hn_r 12
    have hnum : (65536 : ℝ) * 279936 ≤ 5980 * (n : ℝ) ^ 12 := by nlinarith
    have hmul : (65536 : ℝ) * 279936 * ((n : ℝ) ^ 3 * Real.sqrt n) ≤
        5980 * (n : ℝ) ^ 12 * ((n : ℝ) ^ 3 * Real.sqrt n) :=
      mul_le_mul_of_nonneg_right hnum (by positivity)
    linarith [show (65536 : ℝ) * (279936 * (n : ℝ) ^ 3 * Real.sqrt n) =
        65536 * 279936 * ((n : ℝ) ^ 3 * Real.sqrt n) by ring,
      show 1 * (5980 * (n : ℝ) ^ 15 * Real.sqrt n) =
        5980 * (n : ℝ) ^ 12 * ((n : ℝ) ^ 3 * Real.sqrt n) by ring]

/-- **GRAND THEOREM 1B' (Tightened All-n `1/5980` Floor for `k = 3`)**:
    For EVERY `n ≥ 1` and all `a₁, a₂, a₃, b₁, b₂, b₃ ∈ {1, ..., n}` with `diff3 ≠ 0`:
      `|√a₁ + √a₂ + √a₃ - √b₁ - √b₂ - √b₃| ≥ 1 / (5980 · n¹⁵ · √n)`. -/
theorem k3_lower_bound_all_n_5980 (n a1 a2 a3 b1 b2 b3 : ℕ) (hn : 1 ≤ n)
    (ha1 : 1 ≤ a1) (ha1' : a1 ≤ n) (ha2 : 1 ≤ a2) (ha2' : a2 ≤ n) (ha3 : 1 ≤ a3) (ha3' : a3 ≤ n)
    (hb1 : 1 ≤ b1) (hb1' : b1 ≤ n) (hb2 : 1 ≤ b2) (hb2' : b2 ≤ n) (hb3 : 1 ≤ b3) (hb3' : b3 ≤ n)
    (hne : diff3 a1 a2 a3 b1 b2 b3 ≠ 0) :
    1 / (5980 * (n : ℝ) ^ 15 * Real.sqrt n) ≤ |diff3 a1 a2 a3 b1 b2 b3| := by
  by_cases hn1 : n = 1
  · subst hn1
    have : a1 = 1 := by omega
    have : a2 = 1 := by omega
    have : a3 = 1 := by omega
    have : b1 = 1 := by omega
    have : b2 = 1 := by omega
    have : b3 = 1 := by omega
    subst_vars; exfalso; apply hne; unfold diff3; ring
  · by_cases hn6 : n ≤ 6
    · have h6 := k3_small_n_le6_bound n a1 a2 a3 b1 b2 b3 (by omega) hn6
        ha1 ha1' ha2 ha2' ha3 ha3' hb1 hb1' hb2 hb2' hb3 hb3' hne
      have hcmp : 1 / (5980 * (n : ℝ) ^ 15 * Real.sqrt n) ≤ 65536 / (5980 * (n : ℝ) ^ 15 * Real.sqrt n) := by
        apply div_le_div_of_nonneg_right (by norm_num) (by positivity)
      exact le_trans hcmp h6
    · have hn7 : 7 ≤ n := by omega
      have h1n : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hn7r : (7 : ℝ) ≤ n := by exact_mod_cast hn7
      have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by linarith)
      by_cases hM0 : M3 a1 a2 a3 b1 b2 b3 = 0
      · have hd := k3_degenerate_lower_bound n a1 a2 a3 b1 b2 b3 hn ha1 ha1' ha2 ha2' ha3 ha3'
          hb1 hb1' hb2 hb2' hb3 hb3' hne hM0
        refine le_trans ?_ hd
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hpow : (n : ℝ) ≤ (n : ℝ) ^ 15 := le_self_pow₀ h1n (by norm_num)
        nlinarith
      · rcases M3_is_int a1 a2 a3 b1 b2 b3 with ⟨m, hm⟩
        have hm_ne : m ≠ 0 := by intro h; apply hM0; rw [hm, h]; simp
        have hM_ge : (1 : ℝ) ≤ |M3 a1 a2 a3 b1 b2 b3| := by rw [hm]; exact_mod_cast Int.one_le_abs hm_ne
        by_contra hlt
        push_neg at hlt
        set u1 := Real.sqrt a1 / Real.sqrt n; set u2 := Real.sqrt a2 / Real.sqrt n; set u3 := Real.sqrt a3 / Real.sqrt n
        set v1 := Real.sqrt b1 / Real.sqrt n; set v2 := Real.sqrt b2 / Real.sqrt n; set v3 := Real.sqrt b3 / Real.sqrt n
        have hu : ∀ c : ℕ, c ≤ n → 0 ≤ Real.sqrt c / Real.sqrt n ∧ Real.sqrt c / Real.sqrt n ≤ 1 := fun c hc =>
          ⟨div_nonneg (Real.sqrt_nonneg _) (le_of_lt hsn), (div_le_one hsn).mpr (Real.sqrt_le_sqrt (by exact_mod_cast hc))⟩
        have hM_eq : |M3 a1 a2 a3 b1 b2 b3| = |diff3 a1 a2 a3 b1 b2 b3| * ((n : ℝ) ^ 15 * Real.sqrt n) * Phi3 u1 u2 u3 v1 v2 v3 := by
          unfold M3
          rw [abs_M3_real_eq _ _ _ _ _ _ (by unfold A0; positivity)]
          have hsc := Phi3_scale (Real.sqrt n) u1 u2 u3 v1 v2 v3 (le_of_lt hsn)
          have hmul : ∀ c : ℕ, Real.sqrt n * (Real.sqrt c / Real.sqrt n) = Real.sqrt c := fun c => by field_simp
          simp only [u1, u2, u3, v1, v2, v3, hmul] at hsc
          have hA : A0 (Real.sqrt a1) (Real.sqrt a2) (Real.sqrt a3) - A0 (Real.sqrt b1) (Real.sqrt b2) (Real.sqrt b3) =
              diff3 a1 a2 a3 b1 b2 b3 := by unfold A0 diff3; ring
          have hpow31 : (Real.sqrt n) ^ 31 = (n : ℝ) ^ 15 * Real.sqrt n := by
            have hsq : (Real.sqrt n) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
            calc (Real.sqrt n) ^ 31 = ((Real.sqrt n) ^ 2) ^ 15 * Real.sqrt n := by ring
              _ = (n : ℝ) ^ 15 * Real.sqrt n := by rw [hsq]
          rw [hA, hsc, hpow31]; ring
        have hsum_diff : |u1 + u2 + u3 - (v1 + v2 + v3)| = |diff3 a1 a2 a3 b1 b2 b3| / Real.sqrt n := by
          have : u1 + u2 + u3 - (v1 + v2 + v3) = diff3 a1 a2 a3 b1 b2 b3 / Real.sqrt n := by
            simp only [u1, u2, u3, v1, v2, v3, diff3]; field_simp
          rw [this, abs_div, abs_of_pos hsn]
        have hε_lt : |u1 + u2 + u3 - (v1 + v2 + v3)| < 1 / (5980 * (n : ℝ) ^ 16) := by
          rw [hsum_diff, div_lt_iff₀ hsn]
          have hsq : (Real.sqrt n) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
          have heq : 1 / (5980 * (n : ℝ) ^ 16) * Real.sqrt n = 1 / (5980 * (n : ℝ) ^ 15 * Real.sqrt n) := by
            field_simp; nlinarith [hsq]
          rw [heq]; exact hlt
        have hn16 : (7 : ℝ) ^ 16 ≤ (n : ℝ) ^ 16 := pow_le_pow_left₀ (by norm_num) hn7r 16
        have hε_tiny : |u1 + u2 + u3 - (v1 + v2 + v3)| ≤ 1 / (5980 * (7 : ℝ) ^ 16) := by
          refine le_trans (le_of_lt hε_lt) ?_
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
        rcases Phi3_global_max_exact with ⟨s_star, hs_lo, hs_hi, _, _, _, _, hglobal⟩
        have hphi_ub := Phi3_perturbed_bound s_star hglobal u1 u2 u3 v1 v2 v3
          (hu a1 ha1').1 (hu a1 ha1').2 (hu a2 ha2').1 (hu a2 ha2').2 (hu a3 ha3').1 (hu a3 ha3').2
          (hu b1 hb1').1 (hu b1 hb1').2 (hu b2 hb2').1 (hu b2 hb2').2 (hu b3 hb3').1 (hu b3 hb3').2
          (le_trans hε_tiny (by norm_num))
        have hphi_lt : Phi3 u1 u2 u3 v1 v2 v3 < 5980 := by
          have hstar : Phi3_1D s_star < 59799 / 10 := Phi3_1D_lt_5979_9 s_star hs_lo hs_hi
          have h1 : (130000000000 : ℝ) * |u1 + u2 + u3 - (v1 + v2 + v3)| ≤
              (130000000000 : ℝ) * (1 / (5980 * (7 : ℝ) ^ 16)) := by gcongr
          have h2 : (130000000000 : ℝ) * (1 / (5980 * (7 : ℝ) ^ 16)) < 1 / 10 := by norm_num
          linarith
        rw [hM_eq] at hM_ge
        have hstep1 : |diff3 a1 a2 a3 b1 b2 b3| * ((n : ℝ) ^ 15 * Real.sqrt n) < 1 / 5980 := by
          rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 5980)]
          have hlt' := (lt_div_iff₀ (by positivity : 0 < 5980 * (n : ℝ) ^ 15 * Real.sqrt n)).mp hlt
          linarith
        have hnn1 : 0 ≤ |diff3 a1 a2 a3 b1 b2 b3| * ((n : ℝ) ^ 15 * Real.sqrt n) := by positivity
        have hlt_M : |diff3 a1 a2 a3 b1 b2 b3| * ((n : ℝ) ^ 15 * Real.sqrt n) * Phi3 u1 u2 u3 v1 v2 v3 < 1 := by
          calc _ ≤ |diff3 a1 a2 a3 b1 b2 b3| * ((n : ℝ) ^ 15 * Real.sqrt n) * 5980 :=
                mul_le_mul_of_nonneg_left (le_of_lt hphi_lt) hnn1
            _ < (1 / 5980) * 5980 := mul_lt_mul_of_pos_right hstep1 (by norm_num)
            _ = 1 := by norm_num
        linarith [hM_ge, hlt_M]

/-- **GRAND THEOREM 1C' (Tightened All-n Even-Parity `65536/5980` Floor for `k = 3`)**:
    For EVERY `n ≥ 1` and all `a₁, a₂, a₃, b₁, b₂, b₃ ∈ {1, ..., n}` with
    `a₁ + a₂ + a₃ ≡ b₁ + b₂ + b₃ (mod 2)` and `diff3 ≠ 0`:
      `|diff3| ≥ 65536 / (5980 · n¹⁵ · √n) = 16384 / (1495 · n¹⁵ · √n) > 10.959 · n^(-31/2)`. -/
theorem k3_lower_bound_even_parity_5980 (n a1 a2 a3 b1 b2 b3 : ℕ) (hn : 1 ≤ n)
    (ha1 : 1 ≤ a1) (ha1' : a1 ≤ n) (ha2 : 1 ≤ a2) (ha2' : a2 ≤ n) (ha3 : 1 ≤ a3) (ha3' : a3 ≤ n)
    (hb1 : 1 ≤ b1) (hb1' : b1 ≤ n) (hb2 : 1 ≤ b2) (hb2' : b2 ≤ n) (hb3 : 1 ≤ b3) (hb3' : b3 ≤ n)
    (hpar : (a1 + a2 + a3) % 2 = (b1 + b2 + b3) % 2)
    (hne : diff3 a1 a2 a3 b1 b2 b3 ≠ 0) :
    65536 / (5980 * (n : ℝ) ^ 15 * Real.sqrt n) ≤ |diff3 a1 a2 a3 b1 b2 b3| := by
  by_cases hn1 : n = 1
  · subst hn1
    have : a1 = 1 := by omega
    have : a2 = 1 := by omega
    have : a3 = 1 := by omega
    have : b1 = 1 := by omega
    have : b2 = 1 := by omega
    have : b3 = 1 := by omega
    subst_vars; exfalso; apply hne; unfold diff3; ring
  · by_cases hn6 : n ≤ 6
    · exact k3_small_n_le6_bound n a1 a2 a3 b1 b2 b3 (by omega) hn6
        ha1 ha1' ha2 ha2' ha3 ha3' hb1 hb1' hb2 hb2' hb3 hb3' hne
    · have hn7 : 7 ≤ n := by omega
      have hn7r : (7 : ℝ) ≤ n := by exact_mod_cast hn7
      have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by linarith)
      by_cases hM0 : M3 a1 a2 a3 b1 b2 b3 = 0
      · have hd := k3_degenerate_lower_bound n a1 a2 a3 b1 b2 b3 hn ha1 ha1' ha2 ha2' ha3 ha3'
          hb1 hb1' hb2 hb2' hb3 hb3' hne hM0
        refine le_trans ?_ hd
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hpow : (7 : ℝ) ^ 14 ≤ (n : ℝ) ^ 14 := pow_le_pow_left₀ (by norm_num) hn7r 14
        have h1 : (65536 : ℝ) * 2 ≤ 5980 * (n : ℝ) ^ 14 := by nlinarith
        have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ (n : ℝ) * Real.sqrt n by positivity)
        linarith [show (65536 : ℝ) * (2 * (n : ℝ) * Real.sqrt n) = 65536 * 2 * ((n : ℝ) * Real.sqrt n) by ring,
          show 1 * (5980 * (n : ℝ) ^ 15 * Real.sqrt n) = 5980 * (n : ℝ) ^ 14 * ((n : ℝ) * Real.sqrt n) by ring]
      · rcases M3_even_parity_div_65536 a1 a2 a3 b1 b2 b3 hpar with ⟨m, hm⟩
        have hm_ne : m ≠ 0 := by intro h; apply hM0; rw [hm, h]; simp
        have hM_ge : (65536 : ℝ) ≤ |M3 a1 a2 a3 b1 b2 b3| := by
          rw [hm, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 65536)]
          have : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm_ne
          linarith
        by_contra hlt
        push_neg at hlt
        set u1 := Real.sqrt a1 / Real.sqrt n; set u2 := Real.sqrt a2 / Real.sqrt n; set u3 := Real.sqrt a3 / Real.sqrt n
        set v1 := Real.sqrt b1 / Real.sqrt n; set v2 := Real.sqrt b2 / Real.sqrt n; set v3 := Real.sqrt b3 / Real.sqrt n
        have hu : ∀ c : ℕ, c ≤ n → 0 ≤ Real.sqrt c / Real.sqrt n ∧ Real.sqrt c / Real.sqrt n ≤ 1 := fun c hc =>
          ⟨div_nonneg (Real.sqrt_nonneg _) (le_of_lt hsn), (div_le_one hsn).mpr (Real.sqrt_le_sqrt (by exact_mod_cast hc))⟩
        have hM_eq : |M3 a1 a2 a3 b1 b2 b3| = |diff3 a1 a2 a3 b1 b2 b3| * ((n : ℝ) ^ 15 * Real.sqrt n) * Phi3 u1 u2 u3 v1 v2 v3 := by
          unfold M3
          rw [abs_M3_real_eq _ _ _ _ _ _ (by unfold A0; positivity)]
          have hsc := Phi3_scale (Real.sqrt n) u1 u2 u3 v1 v2 v3 (le_of_lt hsn)
          have hmul : ∀ c : ℕ, Real.sqrt n * (Real.sqrt c / Real.sqrt n) = Real.sqrt c := fun c => by field_simp
          simp only [u1, u2, u3, v1, v2, v3, hmul] at hsc
          have hA : A0 (Real.sqrt a1) (Real.sqrt a2) (Real.sqrt a3) - A0 (Real.sqrt b1) (Real.sqrt b2) (Real.sqrt b3) =
              diff3 a1 a2 a3 b1 b2 b3 := by unfold A0 diff3; ring
          have hpow31 : (Real.sqrt n) ^ 31 = (n : ℝ) ^ 15 * Real.sqrt n := by
            have hsq : (Real.sqrt n) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
            calc (Real.sqrt n) ^ 31 = ((Real.sqrt n) ^ 2) ^ 15 * Real.sqrt n := by ring
              _ = (n : ℝ) ^ 15 * Real.sqrt n := by rw [hsq]
          rw [hA, hsc, hpow31]; ring
        have hsum_diff : |u1 + u2 + u3 - (v1 + v2 + v3)| = |diff3 a1 a2 a3 b1 b2 b3| / Real.sqrt n := by
          have : u1 + u2 + u3 - (v1 + v2 + v3) = diff3 a1 a2 a3 b1 b2 b3 / Real.sqrt n := by
            simp only [u1, u2, u3, v1, v2, v3, diff3]; field_simp
          rw [this, abs_div, abs_of_pos hsn]
        have hε_lt : |u1 + u2 + u3 - (v1 + v2 + v3)| < 65536 / (5980 * (n : ℝ) ^ 16) := by
          rw [hsum_diff, div_lt_iff₀ hsn]
          have hsq : (Real.sqrt n) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
          have heq : 65536 / (5980 * (n : ℝ) ^ 16) * Real.sqrt n = 65536 / (5980 * (n : ℝ) ^ 15 * Real.sqrt n) := by
            field_simp; nlinarith [hsq]
          rw [heq]; exact hlt
        have hn16 : (7 : ℝ) ^ 16 ≤ (n : ℝ) ^ 16 := pow_le_pow_left₀ (by norm_num) hn7r 16
        have hε_tiny : |u1 + u2 + u3 - (v1 + v2 + v3)| ≤ 65536 / (5980 * (7 : ℝ) ^ 16) := by
          refine le_trans (le_of_lt hε_lt) ?_
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have : (65536 : ℝ) * (5980 * (7 : ℝ) ^ 16) ≤ 65536 * (5980 * (n : ℝ) ^ 16) := by gcongr
          exact this
        rcases Phi3_global_max_exact with ⟨s_star, hs_lo, hs_hi, _, _, _, _, hglobal⟩
        have hphi_ub := Phi3_perturbed_bound s_star hglobal u1 u2 u3 v1 v2 v3
          (hu a1 ha1').1 (hu a1 ha1').2 (hu a2 ha2').1 (hu a2 ha2').2 (hu a3 ha3').1 (hu a3 ha3').2
          (hu b1 hb1').1 (hu b1 hb1').2 (hu b2 hb2').1 (hu b2 hb2').2 (hu b3 hb3').1 (hu b3 hb3').2
          (le_trans hε_tiny (by norm_num))
        have hphi_lt : Phi3 u1 u2 u3 v1 v2 v3 < 5980 := by
          have hstar : Phi3_1D s_star < 59799 / 10 := Phi3_1D_lt_5979_9 s_star hs_lo hs_hi
          have h1 : (130000000000 : ℝ) * |u1 + u2 + u3 - (v1 + v2 + v3)| ≤
              (130000000000 : ℝ) * (65536 / (5980 * (7 : ℝ) ^ 16)) := by gcongr
          have h2 : (130000000000 : ℝ) * (65536 / (5980 * (7 : ℝ) ^ 16)) < 1 / 10 := by norm_num
          linarith
        rw [hM_eq] at hM_ge
        have hstep1 : |diff3 a1 a2 a3 b1 b2 b3| * ((n : ℝ) ^ 15 * Real.sqrt n) < 65536 / 5980 := by
          rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 5980)]
          have hlt' := (lt_div_iff₀ (by positivity : 0 < 5980 * (n : ℝ) ^ 15 * Real.sqrt n)).mp hlt
          linarith
        have hnn1 : 0 ≤ |diff3 a1 a2 a3 b1 b2 b3| * ((n : ℝ) ^ 15 * Real.sqrt n) := by positivity
        have hlt_M : |diff3 a1 a2 a3 b1 b2 b3| * ((n : ℝ) ^ 15 * Real.sqrt n) * Phi3 u1 u2 u3 v1 v2 v3 < 65536 := by
          calc _ ≤ |diff3 a1 a2 a3 b1 b2 b3| * ((n : ℝ) ^ 15 * Real.sqrt n) * 5980 :=
                mul_le_mul_of_nonneg_left (le_of_lt hphi_lt) hnn1
            _ < (65536 / 5980) * 5980 := mul_lt_mul_of_pos_right hstep1 (by norm_num)
            _ = 65536 := by norm_num
        linarith [hM_ge, hlt_M]

end SSRK3
