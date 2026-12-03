import SSRK3.NarrowWindow

/-!
# Exact Optimal Constant `3/4` for `k = 3` Narrow-Window Separation (Up to `L ≤ m^(1/3)`)

This module sharpens the `k = 3` narrow-window lower bound by a full factor of **8** — from
`3/32 · m^(-5/2)` (for `6 L⁴ ≤ m`) to the **exact asymptotic constant `3/4`** for ALL `m ≥ 1`
and ALL `L ≥ 1` with `L³ ≤ m`:

  `3 / (4 · (m + L)² · √(m + L)) ≤ |√a₁ + √a₂ + √a₃ - √b₁ - √b₂ - √b₃|`.

Combined with `k3_narrow_window_upper_sharp` (attained by `{m + 1, m + 1, m + 4}` vs
`{m, m + 3, m + 3}` whenever `L ≥ 4`), this establishes the exact two-sided asymptotic law

  `3 / (4 · (m + L)^(5/2)) ≤ r_{[m, m + L]}(3) ≤ 3 / (4 · m^(5/2))`  (`∀ m ≥ 1, 4 ≤ L ≤ m^(1/3)`),

i.e. `r_{[m, m + L]}(3) = (3/4 + o(1)) · n^(-5/2)`, matching the exact `1/4` law at `k = 2`.

## Proof Architecture (100% Pure Elementary Algebra & Rolle's Theorem, Zero Integration)
1. **`pte3_e3_diff_ge_four`**: If `p₁(u) = p₁(v)`, `p₂(u) = p₂(v)`, and `e₃(u) ≠ e₃(v)` in `ℤ³`,
   then `4 ≤ |e₃(u) - e₃(v)|` (so `12 ≤ |p₃(u) - p₃(v)|`). Translating by `u₁` reduces
   `c = e₃(v) - e₃(u) ∈ {1, 2, 3}` to `y₁ y₂ y₃ = c`, where `2(y₁² + y₂² + y₃²) - (y₁ + y₂ + y₃)²`
   only takes the 7 non-square values `{-4, -3, 5, 8, 12, 13, 21}`.
2. **`cubic_interlacing_of_shift`**: For sorted `a₁ ≤ a₂ ≤ a₃`, `b₁ ≤ b₂ ≤ b₃` with equal
   `p₁, p₂` and `e₃(b) > e₃(a)`, the roots of `P(X)` and `Q(X) = P(X) - c` strictly interlace:
   `a₁ < b₁ ≤ b₂ < a₂ ≤ a₃ < b₃`.
3. **`three_convex_sum_le`**: For any function `φ` with `φ''' ≥ 0` on `[a₁, b₃]`, subtracting
   the unique quadratic Lagrange (`b₁ < b₂`) or Hermite (`b₁ = b₂`) interpolant `q` at
   `(b₁, b₂, b₃)` leaves `ψ = φ - q` with `ψ(a₁), ψ(a₂), ψ(a₃) ≤ 0` by Rolle's theorem,
   forcing `∑ φ(a_i) ≤ ∑ φ(b_j)`.
4. Applying `three_convex_sum_le` to `φ(x) = √x - (1/16) · (m + L)^(-5/2) · x³` (whose third
   derivative is `(3/8)(x^(-5/2) - (m + L)^(-5/2)) ≥ 0` on `[m, m + L]`) yields the exact bound
   `3 / (4 · (m + L)^(5/2))` for the `p₁ = p₁, p₂ = p₂` case with **zero** restriction on `L`!
   The remaining cases (`p₁ ≠ p₁` or `p₂ ≠ p₂`) hold for all `m ≥ 1, L³ ≤ m` via `L = 1`, `L = 2`,
   and alternating Taylor bounds for `m ≥ 12`.
-/

namespace SSRK3

/-! ### Part 1: Elementary Proof of `|e₃(u) - e₃(v)| ≥ 4` for `k = 3` PTE Triples -/

private lemma not_sq_of_mem_seven (d : ℤ) (h : d ^ 2 = -4 ∨ d ^ 2 = -3 ∨ d ^ 2 = 5 ∨
    d ^ 2 = 8 ∨ d ^ 2 = 12 ∨ d ^ 2 = 13 ∨ d ^ 2 = 21) : False := by
  have habs : d ^ 2 ≤ 21 := by rcases h with h | h | h | h | h | h | h <;> omega
  have hlo : -5 ≤ d := by nlinarith
  have hhi : d ≤ 5 := by nlinarith
  interval_cases d <;> rcases h with h | h | h | h | h | h | h <;> norm_num at h

private lemma y_triple_disc_not_sq (y1 y2 y3 d : ℤ) (hc1 : 1 ≤ y1 * y2 * y3)
    (hc3 : y1 * y2 * y3 ≤ 3)
    (hd : d ^ 2 = 2 * (y1 ^ 2 + y2 ^ 2 + y3 ^ 2) - (y1 + y2 + y3) ^ 2) : False := by
  have hy_bound : ∀ a b : ℤ, 1 ≤ a * b → a * b ≤ 3 → -3 ≤ a ∧ a ≤ 3 := by
    intro a b h1 h3
    have hb0 : b ≠ 0 := by intro hb; rw [hb, mul_zero] at h1; omega
    have hb1 : 1 ≤ |b| := Int.one_le_abs hb0
    have hab : |a| * |b| ≤ 3 := by rw [← abs_mul, abs_of_nonneg (by omega)]; exact h3
    have ha3 : |a| ≤ 3 := by nlinarith
    exact abs_le.mp ha3
  have hy1 : -3 ≤ y1 ∧ y1 ≤ 3 := hy_bound y1 (y2 * y3) (by linarith) (by linarith)
  have hy2 : -3 ≤ y2 ∧ y2 ≤ 3 := hy_bound y2 (y1 * y3) (by linarith) (by linarith)
  have hy3 : -3 ≤ y3 ∧ y3 ≤ 3 := hy_bound y3 (y1 * y2) (by linarith) (by linarith)
  have h7 : d ^ 2 = -4 ∨ d ^ 2 = -3 ∨ d ^ 2 = 5 ∨ d ^ 2 = 8 ∨ d ^ 2 = 12 ∨ d ^ 2 = 13 ∨ d ^ 2 = 21 := by
    rcases hy1 with ⟨h1l, h1u⟩
    rcases hy2 with ⟨h2l, h2u⟩
    rcases hy3 with ⟨h3l, h3u⟩
    interval_cases y1 <;> interval_cases y2 <;> interval_cases y3 <;> omega
  exact not_sq_of_mem_seven d h7

/-- **THEOREM (Exact `k = 3` PTE Gap `|e₃(u) - e₃(v)| ≥ 4`)**:
    For ALL integers `u₁, u₂, u₃, v₁, v₂, v₃ ∈ ℤ` with equal first and second power sums and
    unequal products `u₁ u₂ u₃ ≠ v₁ v₂ v₃`, we have `4 ≤ |v₁ v₂ v₃ - u₁ u₂ u₃|`
    (and consequently `12 ≤ |(v₁³ + v₂³ + v₃³) - (u₁³ + u₂³ + u₃³)|`). -/
theorem pte3_e3_diff_ge_four (u1 u2 u3 v1 v2 v3 : ℤ)
    (hp1 : u1 + u2 + u3 = v1 + v2 + v3)
    (hp2 : u1 ^ 2 + u2 ^ 2 + u3 ^ 2 = v1 ^ 2 + v2 ^ 2 + v3 ^ 2)
    (hne : u1 * u2 * u3 ≠ v1 * v2 * v3) :
    4 ≤ |v1 * v2 * v3 - u1 * u2 * u3| := by
  have hpos_case : ∀ a1 a2 a3 b1 b2 b3 : ℤ,
      a1 + a2 + a3 = b1 + b2 + b3 →
      a1 ^ 2 + a2 ^ 2 + a3 ^ 2 = b1 ^ 2 + b2 ^ 2 + b3 ^ 2 →
      0 < b1 * b2 * b3 - a1 * a2 * a3 →
      4 ≤ b1 * b2 * b3 - a1 * a2 * a3 := by
    intro a1 a2 a3 b1 b2 b3 h1 h2 hpos
    by_contra hlt
    have hc3 : b1 * b2 * b3 - a1 * a2 * a3 ≤ 3 := by omega
    -- Translate by `a1`: `x2 = a2 - a1, x3 = a3 - a1, y_j = b_j - a1`
    set x2 : ℤ := a2 - a1
    set x3 : ℤ := a3 - a1
    set y1 : ℤ := b1 - a1
    set y2 : ℤ := b2 - a1
    set y3 : ℤ := b3 - a1
    have hs1 : x2 + x3 = y1 + y2 + y3 := by simp only [x2, x3, y1, y2, y3]; linarith
    have hs2 : x2 ^ 2 + x3 ^ 2 = y1 ^ 2 + y2 ^ 2 + y3 ^ 2 := by
      simp only [x2, x3, y1, y2, y3]
      linear_combination h2 - 2 * a1 * h1
    have he2 : a1 * a2 + a2 * a3 + a3 * a1 = b1 * b2 + b2 * b3 + b3 * b1 := by
      have : 2 * (a1 * a2 + a2 * a3 + a3 * a1) = 2 * (b1 * b2 + b2 * b3 + b3 * b1) := by
        linear_combination (a1 + a2 + a3 + b1 + b2 + b3) * h1 - h2
      omega
    have hyprod : y1 * y2 * y3 = b1 * b2 * b3 - a1 * a2 * a3 := by
      simp only [y1, y2, y3]
      linear_combination -(a1 ^ 2) * h1 + a1 * he2
    have hdisc : (x2 - x3) ^ 2 = 2 * (y1 ^ 2 + y2 ^ 2 + y3 ^ 2) - (y1 + y2 + y3) ^ 2 := by
      linear_combination 2 * hs2 - (x2 + x3 + y1 + y2 + y3) * hs1
    exact y_triple_disc_not_sq y1 y2 y3 (x2 - x3) (by omega) (by omega) hdisc
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [abs_of_pos (by omega)]
    exact hpos_case u1 u2 u3 v1 v2 v3 hp1 hp2 (by omega)
  · rw [abs_of_neg (by omega)]
    have h := hpos_case v1 v2 v3 u1 u2 u3 hp1.symm hp2.symm (by omega)
    omega

/-! ### Part 2: Strict Root Interlacing for Shifted Monic Cubics -/

/-- **Cubic Interlacing Theorem**:
    If `a₁ ≤ a₂ ≤ a₃`, `b₁ ≤ b₂ ≤ b₃` in `ℝ` have equal `p₁, p₂` and `b₁ b₂ b₃ > a₁ a₂ a₃`,
    then their roots strictly interlace: `a₁ < b₁ ≤ b₂ < a₂ ≤ a₃ < b₃`. -/
theorem cubic_interlacing_of_shift (a1 a2 a3 b1 b2 b3 : ℝ)
    (ha12 : a1 ≤ a2) (ha23 : a2 ≤ a3) (hb12 : b1 ≤ b2) (hb23 : b2 ≤ b3)
    (hp1 : a1 + a2 + a3 = b1 + b2 + b3)
    (hp2 : a1 ^ 2 + a2 ^ 2 + a3 ^ 2 = b1 ^ 2 + b2 ^ 2 + b3 ^ 2)
    (hc : a1 * a2 * a3 < b1 * b2 * b3) :
    a1 < b1 ∧ b1 ≤ b2 ∧ b2 < a2 ∧ a2 ≤ a3 ∧ a3 < b3 := by
  have he2 : a1 * a2 + a2 * a3 + a3 * a1 = b1 * b2 + b2 * b3 + b3 * b1 := by
    have : 2 * (a1 * a2 + a2 * a3 + a3 * a1) = 2 * (b1 * b2 + b2 * b3 + b3 * b1) := by
      linear_combination (a1 + a2 + a3 + b1 + b2 + b3) * hp1 - hp2
    linarith
  -- Key identity: `P(x) - Q(x) = b1*b2*b3 - a1*a2*a3 > 0` for all `x : ℝ`!
  have hPQ : ∀ x : ℝ, (x - a1) * (x - a2) * (x - a3) - (x - b1) * (x - b2) * (x - b3) =
      b1 * b2 * b3 - a1 * a2 * a3 := by
    intro x
    linear_combination -(x ^ 2) * hp1 + x * he2
  -- Therefore `P(b_j) > 0` for all `j` and `Q(a_i) < 0` for all `i`!
  have hPb : ∀ x : ℝ, (x - b1) * (x - b2) * (x - b3) = 0 → 0 < (x - a1) * (x - a2) * (x - a3) := by
    intro x hx; linarith [hPQ x]
  have hQa : ∀ x : ℝ, (x - a1) * (x - a2) * (x - a3) = 0 → (x - b1) * (x - b2) * (x - b3) < 0 := by
    intro x hx; linarith [hPQ x]
  -- Helper: `(x - a1)(x - a2)(x - a3) > 0` implies `x ∈ (a1, a2) ∪ (a3, ∞)`
  have hloc_b : ∀ x : ℝ, (x - b1) * (x - b2) * (x - b3) = 0 → (a1 < x ∧ x < a2) ∨ a3 < x := by
    intro x hx
    have hpos := hPb x hx
    by_contra hnot
    push Not at hnot
    by_cases h1 : x ≤ a1
    · have : (x - a1) * (x - a2) * (x - a3) ≤ 0 := by
        have f1 : x - a1 ≤ 0 := by linarith
        have f2 : x - a2 ≤ 0 := by linarith
        have f3 : x - a3 ≤ 0 := by linarith
        have f12 : 0 ≤ (x - a1) * (x - a2) := mul_nonneg_of_nonpos_of_nonpos f1 f2
        exact mul_nonpos_of_nonneg_of_nonpos f12 f3
      linarith
    · have h2 : a2 ≤ x := hnot.1 (by linarith)
      have h3 : x ≤ a3 := hnot.2
      have : (x - a1) * (x - a2) * (x - a3) ≤ 0 := by
        have f1 : 0 ≤ x - a1 := by linarith
        have f2 : 0 ≤ x - a2 := by linarith
        have f3 : x - a3 ≤ 0 := by linarith
        exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg f1 f2) f3
      linarith
  -- Helper: `(x - b1)(x - b2)(x - b3) < 0` implies `x < b1 ∨ (b2 < x ∧ x < b3)`
  have hloc_a : ∀ x : ℝ, (x - a1) * (x - a2) * (x - a3) = 0 → x < b1 ∨ (b2 < x ∧ x < b3) := by
    intro x hx
    have hneg := hQa x hx
    by_contra hnot
    push Not at hnot
    by_cases h3 : b3 ≤ x
    · have : 0 ≤ (x - b1) * (x - b2) * (x - b3) := by
        have f1 : 0 ≤ x - b1 := by linarith
        have f2 : 0 ≤ x - b2 := by linarith
        have f3 : 0 ≤ x - b3 := by linarith
        exact mul_nonneg (mul_nonneg f1 f2) f3
      linarith
    · have h1 : b1 ≤ x := hnot.1
      have h2 : x ≤ b2 := by
        by_contra hgt; push Not at hgt; linarith [hnot.2 hgt]
      have : 0 ≤ (x - b1) * (x - b2) * (x - b3) := by
        have f1 : 0 ≤ x - b1 := by linarith
        have f2 : x - b2 ≤ 0 := by linarith
        have f3 : x - b3 ≤ 0 := by linarith
        have f23 : 0 ≤ (x - b2) * (x - b3) := mul_nonneg_of_nonpos_of_nonpos f2 f3
        have : (x - b1) * (x - b2) * (x - b3) = (x - b1) * ((x - b2) * (x - b3)) := by ring
        rw [this]; exact mul_nonneg f1 f23
      linarith
  have hb1_loc := hloc_b b1 (by ring)
  have hb2_loc := hloc_b b2 (by ring)
  have hb3_loc := hloc_b b3 (by ring)
  have ha1_loc := hloc_a a1 (by ring)
  have ha2_loc := hloc_a a2 (by ring)
  have ha3_loc := hloc_a a3 (by ring)
  -- `b1 > a1` directly from `hb1_loc`, and `a3 < b3` directly from `ha3_loc` & `hb3_loc`
  have ha1_lt_b1 : a1 < b1 := by rcases hb1_loc with ⟨h, _⟩ | h <;> linarith
  have ha3_lt_b3 : a3 < b3 := by
    rcases ha3_loc with h | ⟨_, h⟩
    · linarith
    · exact h
  -- Can `b2 > a3`? If `a3 < b2`, then `a3 < b2 ≤ b3`, contradicting `ha3_loc` (`a3 < b1 ∨ b2 < a3`)!
  have hb2_lt_a2 : b2 < a2 := by
    rcases hb2_loc with ⟨_, h⟩ | h
    · exact h
    · exfalso; rcases ha3_loc with h1 | ⟨h2, _⟩ <;> linarith
  exact ⟨ha1_lt_b1, hb12, hb2_lt_a2, ha23, ha3_lt_b3⟩

/-! ### Part 3: Pure Rolle-Theorem Proof of `3`-Convexity (`φ''' ≥ 0 ⟹ ∑ φ(a_i) ≤ ∑ φ(b_j)`) -/

/-- If `ψ : ℝ → ℝ` has `ψ''' ≥ 0` on `[a1, b3]`, `ψ(b1) = ψ(b2) = ψ(b3) = 0` (with `ψ'(b1) = 0`
    when `b1 = b2`), and `a1 < b1 ≤ b2 < a2 ≤ a3 < b3`, then `ψ(a1) ≤ 0`, `ψ(a2) ≤ 0`, `ψ(a3) ≤ 0`. -/
private lemma three_convex_rolle_signs (ψ ψ' ψ'' ψ''' : ℝ → ℝ)
    (a1 a2 a3 b1 b2 b3 : ℝ)
    (ha1 : a1 < b1) (hb12 : b1 ≤ b2) (ha2 : b2 < a2) (ha23 : a2 ≤ a3) (ha3 : a3 < b3)
    (hd1 : ∀ x ∈ Set.Icc a1 b3, HasDerivAt ψ (ψ' x) x)
    (hd2 : ∀ x ∈ Set.Icc a1 b3, HasDerivAt ψ' (ψ'' x) x)
    (hd3 : ∀ x ∈ Set.Icc a1 b3, HasDerivAt ψ'' (ψ''' x) x)
    (h3nn : ∀ x ∈ Set.Icc a1 b3, 0 ≤ ψ''' x)
    (hz1 : ψ b1 = 0) (hz2 : ψ b2 = 0) (hz3 : ψ b3 = 0)
    (hz_dup : b1 = b2 → ψ' b1 = 0) :
    ψ a1 ≤ 0 ∧ ψ a2 ≤ 0 ∧ ψ a3 ≤ 0 := by
  -- Step 1: `ψ''` is monotone on `[a1, b3]`
  have h2_mono : MonotoneOn ψ'' (Set.Icc a1 b3) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a1 b3)
    · intro x hx; exact (hd3 x hx).continuousAt.continuousWithinAt
    · intro x hx; rw [interior_Icc] at hx
      exact (hd3 x ⟨le_of_lt hx.1, le_of_lt hx.2⟩).differentiableAt.differentiableWithinAt
    · intro x hx; rw [interior_Icc] at hx
      rw [(hd3 x ⟨le_of_lt hx.1, le_of_lt hx.2⟩).deriv]
      exact h3nn x ⟨le_of_lt hx.1, le_of_lt hx.2⟩
  -- Step 2: Find `ξ1 ∈ [b1, b2]` with `ψ' ξ1 = 0` and `ξ2 ∈ (b2, b3)` with `ψ' ξ2 = 0`
  have hex_xi1 : ∃ ξ1, b1 ≤ ξ1 ∧ ξ1 ≤ b2 ∧ ψ' ξ1 = 0 := by
    rcases eq_or_lt_of_le hb12 with heq | hlt
    · exact ⟨b1, le_rfl, hb12, hz_dup heq⟩
    · have hmvt := exists_hasDerivAt_eq_slope ψ ψ' hlt
        (fun x hx => (hd1 x ⟨by linarith [hx.1], by linarith [hx.2]⟩).continuousAt.continuousWithinAt)
        (fun x hx => hd1 x ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      rcases hmvt with ⟨ξ1, hξ1, hslope⟩
      rw [hz1, hz2, sub_self, zero_div] at hslope
      exact ⟨ξ1, le_of_lt hξ1.1, le_of_lt hξ1.2, hslope⟩
  rcases hex_xi1 with ⟨ξ1, hξ1_lo, hξ1_hi, hξ1_zero⟩
  have hex_xi2 : ∃ ξ2, b2 < ξ2 ∧ ξ2 < b3 ∧ ψ' ξ2 = 0 := by
    have hmvt := exists_hasDerivAt_eq_slope ψ ψ' (by linarith : b2 < b3)
      (fun x hx => (hd1 x ⟨by linarith [hx.1], by linarith [hx.2]⟩).continuousAt.continuousWithinAt)
      (fun x hx => hd1 x ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    rcases hmvt with ⟨ξ2, hξ2, hslope⟩
    rw [hz2, hz3, sub_self, zero_div] at hslope
    exact ⟨ξ2, hξ2.1, hξ2.2, hslope⟩
  rcases hex_xi2 with ⟨ξ2, hξ2_lo, hξ2_hi, hξ2_zero⟩
  -- Step 3: Find `η ∈ (ξ1, ξ2)` with `ψ'' η = 0`
  have hex_eta : ∃ η, ξ1 < η ∧ η < ξ2 ∧ ψ'' η = 0 := by
    have hmvt := exists_hasDerivAt_eq_slope ψ' ψ'' (by linarith : ξ1 < ξ2)
      (fun x hx => (hd2 x ⟨by linarith [hx.1], by linarith [hx.2]⟩).continuousAt.continuousWithinAt)
      (fun x hx => hd2 x ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    rcases hmvt with ⟨η, hη, hslope⟩
    rw [hξ1_zero, hξ2_zero, sub_self, zero_div] at hslope
    exact ⟨η, hη.1, hη.2, hslope⟩
  rcases hex_eta with ⟨η, hη_lo, hη_hi, hη_zero⟩
  -- Step 4: `ψ'` is antitone on `[a1, η]` and monotone on `[η, b3]`
  have h1_anti : AntitoneOn ψ' (Set.Icc a1 η) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a1 η)
    · intro x hx; exact (hd2 x ⟨hx.1, by linarith [hx.2]⟩).continuousAt.continuousWithinAt
    · intro x hx; rw [interior_Icc] at hx
      exact (hd2 x ⟨le_of_lt hx.1, by linarith [hx.2]⟩).differentiableAt.differentiableWithinAt
    · intro x hx; rw [interior_Icc] at hx
      rw [(hd2 x ⟨le_of_lt hx.1, by linarith [hx.2]⟩).deriv, ← hη_zero]
      exact h2_mono ⟨le_of_lt hx.1, by linarith [hx.2]⟩ ⟨by linarith, by linarith⟩ (le_of_lt hx.2)
  have h1_mono : MonotoneOn ψ' (Set.Icc η b3) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc η b3)
    · intro x hx; exact (hd2 x ⟨by linarith [hx.1], hx.2⟩).continuousAt.continuousWithinAt
    · intro x hx; rw [interior_Icc] at hx
      exact (hd2 x ⟨by linarith [hx.1], le_of_lt hx.2⟩).differentiableAt.differentiableWithinAt
    · intro x hx; rw [interior_Icc] at hx
      rw [(hd2 x ⟨by linarith [hx.1], le_of_lt hx.2⟩).deriv, ← hη_zero]
      exact h2_mono ⟨by linarith, by linarith⟩ ⟨by linarith [hx.1], le_of_lt hx.2⟩ (le_of_lt hx.1)
  -- Step 5: Sign of `ψ'` on `[a1, ξ1]` (`≥ 0`), `[ξ1, ξ2]` (`≤ 0`), `[ξ2, b3]` (`≥ 0`)
  have hpsi'_pos1 : ∀ x ∈ Set.Icc a1 ξ1, 0 ≤ ψ' x := by
    intro x hx
    rw [← hξ1_zero]
    exact h1_anti ⟨hx.1, by linarith [hx.2]⟩ ⟨by linarith, le_of_lt hη_lo⟩ hx.2
  have hpsi'_neg : ∀ x ∈ Set.Icc ξ1 ξ2, ψ' x ≤ 0 := by
    intro x hx
    rcases le_total x η with hle | hge
    · rw [← hξ1_zero]
      exact h1_anti ⟨by linarith, le_of_lt hη_lo⟩ ⟨by linarith [hx.1], hle⟩ hx.1
    · rw [← hξ2_zero]
      exact h1_mono ⟨hge, by linarith [hx.2]⟩ ⟨le_of_lt hη_hi, by linarith⟩ hx.2
  have hpsi'_pos2 : ∀ x ∈ Set.Icc ξ2 b3, 0 ≤ ψ' x := by
    intro x hx
    rw [← hξ2_zero]
    exact h1_mono ⟨le_of_lt hη_hi, by linarith⟩ ⟨by linarith [hx.1], hx.2⟩ hx.1
  -- Step 6: Monotonicity of `ψ` on `[a1, ξ1]`, `[ξ1, ξ2]`, `[ξ2, b3]`
  have hpsi_inc1 : MonotoneOn ψ (Set.Icc a1 ξ1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a1 ξ1)
    · intro x hx; exact (hd1 x ⟨hx.1, by linarith [hx.2]⟩).continuousAt.continuousWithinAt
    · intro x hx; rw [interior_Icc] at hx
      exact (hd1 x ⟨le_of_lt hx.1, by linarith [hx.2]⟩).differentiableAt.differentiableWithinAt
    · intro x hx; rw [interior_Icc] at hx
      rw [(hd1 x ⟨le_of_lt hx.1, by linarith [hx.2]⟩).deriv]
      exact hpsi'_pos1 x ⟨le_of_lt hx.1, le_of_lt hx.2⟩
  have hpsi_dec : AntitoneOn ψ (Set.Icc ξ1 ξ2) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc ξ1 ξ2)
    · intro x hx; exact (hd1 x ⟨by linarith [hx.1], by linarith [hx.2]⟩).continuousAt.continuousWithinAt
    · intro x hx; rw [interior_Icc] at hx
      exact (hd1 x ⟨by linarith [hx.1], by linarith [hx.2]⟩).differentiableAt.differentiableWithinAt
    · intro x hx; rw [interior_Icc] at hx
      rw [(hd1 x ⟨by linarith [hx.1], by linarith [hx.2]⟩).deriv]
      exact hpsi'_neg x ⟨le_of_lt hx.1, le_of_lt hx.2⟩
  have hpsi_inc2 : MonotoneOn ψ (Set.Icc ξ2 b3) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ξ2 b3)
    · intro x hx; exact (hd1 x ⟨by linarith [hx.1], hx.2⟩).continuousAt.continuousWithinAt
    · intro x hx; rw [interior_Icc] at hx
      exact (hd1 x ⟨by linarith [hx.1], le_of_lt hx.2⟩).differentiableAt.differentiableWithinAt
    · intro x hx; rw [interior_Icc] at hx
      rw [(hd1 x ⟨by linarith [hx.1], le_of_lt hx.2⟩).deriv]
      exact hpsi'_pos2 x ⟨le_of_lt hx.1, le_of_lt hx.2⟩
  -- Deduce `ψ a1 ≤ 0`, and `ψ x ≤ 0` for ALL `x ∈ [b2, b3]` (in particular `a2` and `a3`)!
  have h_a1 : ψ a1 ≤ 0 := by
    rw [← hz1]
    exact hpsi_inc1 ⟨le_rfl, by linarith⟩ ⟨le_of_lt ha1, hξ1_lo⟩ (le_of_lt ha1)
  have h_mid : ∀ x, b2 ≤ x → x ≤ b3 → ψ x ≤ 0 := by
    intro x hlo hhi
    rcases le_total x ξ2 with hle | hge
    · rw [← hz2]
      exact hpsi_dec ⟨hξ1_hi, le_of_lt hξ2_lo⟩ ⟨by linarith, hle⟩ hlo
    · rw [← hz3]
      exact hpsi_inc2 ⟨hge, hhi⟩ ⟨le_of_lt hξ2_hi, le_rfl⟩ hhi
  exact ⟨h_a1, h_mid a2 (le_of_lt ha2) (by linarith), h_mid a3 (by linarith) (le_of_lt ha3)⟩

/-- **3-Convexity Sum Inequality**:
    If `a₁ < b₁ ≤ b₂ < a₂ ≤ a₃ < b₃` have equal `p₁, p₂` and `φ''' ≥ 0` on `[a₁, b₃]`, then
    `φ(a₁) + φ(a₂) + φ(a₃) ≤ φ(b₁) + φ(b₂) + φ(b₃)`. -/
theorem three_convex_sum_le (φ φ' φ'' φ''' : ℝ → ℝ)
    (a1 a2 a3 b1 b2 b3 : ℝ)
    (ha1 : a1 < b1) (hb12 : b1 ≤ b2) (ha2 : b2 < a2) (ha23 : a2 ≤ a3) (ha3 : a3 < b3)
    (hp1 : a1 + a2 + a3 = b1 + b2 + b3)
    (hp2 : a1 ^ 2 + a2 ^ 2 + a3 ^ 2 = b1 ^ 2 + b2 ^ 2 + b3 ^ 2)
    (hd1 : ∀ x ∈ Set.Icc a1 b3, HasDerivAt φ (φ' x) x)
    (hd2 : ∀ x ∈ Set.Icc a1 b3, HasDerivAt φ' (φ'' x) x)
    (hd3 : ∀ x ∈ Set.Icc a1 b3, HasDerivAt φ'' (φ''' x) x)
    (h3nn : ∀ x ∈ Set.Icc a1 b3, 0 ≤ φ''' x) :
    φ a1 + φ a2 + φ a3 ≤ φ b1 + φ b2 + φ b3 := by
  -- Construct quadratic interpolant `q(x) = c2 * x^2 + c1 * x + c0` at `(b1, b2, b3)`
  have hex_q : ∃ c2 c1 c0 : ℝ,
      let q : ℝ → ℝ := fun x => c2 * x ^ 2 + c1 * x + c0
      q b1 = φ b1 ∧ q b2 = φ b2 ∧ q b3 = φ b3 ∧ (b1 = b2 → 2 * c2 * b1 + c1 = φ' b1) := by
    rcases eq_or_lt_of_le hb12 with heq | hlt
    · -- Hermite interpolation at `b1 = b2` and `b3 > b1`
      subst heq
      have hne : b3 - b1 ≠ 0 := by linarith
      set α : ℝ := (φ b3 - φ b1 - φ' b1 * (b3 - b1)) / (b3 - b1) ^ 2
      refine ⟨α, φ' b1 - 2 * α * b1, φ b1 - φ' b1 * b1 + α * b1 ^ 2, ?_, ?_, ?_, ?_⟩
      · ring
      · ring
      · simp only [α]; field_simp [hne]; ring
      · intro _; ring
    · -- Lagrange interpolation at distinct `b1 < b2 < b3`
      have h12 : b1 - b2 ≠ 0 := by linarith
      have h13 : b1 - b3 ≠ 0 := by linarith
      have h23 : b2 - b3 ≠ 0 := by linarith
      set A1 : ℝ := φ b1 / ((b1 - b2) * (b1 - b3))
      set A2 : ℝ := φ b2 / ((b2 - b1) * (b2 - b3))
      set A3 : ℝ := φ b3 / ((b3 - b1) * (b3 - b2))
      refine ⟨A1 + A2 + A3,
        -(A1 * (b2 + b3) + A2 * (b1 + b3) + A3 * (b1 + b2)),
        A1 * b2 * b3 + A2 * b1 * b3 + A3 * b1 * b2, ?_, ?_, ?_, ?_⟩
      · simp only [A1, A2, A3]
        have : (A1 + A2 + A3) * b1 ^ 2 + -(A1 * (b2 + b3) + A2 * (b1 + b3) + A3 * (b1 + b2)) * b1 +
            (A1 * b2 * b3 + A2 * b1 * b3 + A3 * b1 * b2) = A1 * (b1 - b2) * (b1 - b3) := by ring
        simp only [A1, A2, A3] at this ⊢
        rw [this]; field_simp [h12, h13]
      · simp only [A1, A2, A3]
        have : (A1 + A2 + A3) * b2 ^ 2 + -(A1 * (b2 + b3) + A2 * (b1 + b3) + A3 * (b1 + b2)) * b2 +
            (A1 * b2 * b3 + A2 * b1 * b3 + A3 * b1 * b2) = A2 * (b2 - b1) * (b2 - b3) := by ring
        simp only [A1, A2, A3] at this ⊢
        rw [this]; field_simp [show b2 - b1 ≠ 0 by linarith, h23]
      · simp only [A1, A2, A3]
        have : (A1 + A2 + A3) * b3 ^ 2 + -(A1 * (b2 + b3) + A2 * (b1 + b3) + A3 * (b1 + b2)) * b3 +
            (A1 * b2 * b3 + A2 * b1 * b3 + A3 * b1 * b2) = A3 * (b3 - b1) * (b3 - b2) := by ring
        simp only [A1, A2, A3] at this ⊢
        rw [this]; field_simp [show b3 - b1 ≠ 0 by linarith, show b3 - b2 ≠ 0 by linarith]
      · intro h; linarith
  rcases hex_q with ⟨c2, c1, c0, hq1, hq2, hq3, hq_dup⟩
  let q : ℝ → ℝ := fun x => c2 * x ^ 2 + c1 * x + c0
  let ψ : ℝ → ℝ := fun x => φ x - q x
  let ψ' : ℝ → ℝ := fun x => φ' x - (2 * c2 * x + c1)
  let ψ'' : ℝ → ℝ := fun x => φ'' x - 2 * c2
  have hqd1 : ∀ x, HasDerivAt q (2 * c2 * x + c1) x := fun x => by
    have h1 : HasDerivAt (fun y : ℝ => c2 * y ^ 2) (c2 * ((2 : ℕ) * x ^ 1)) x :=
      (hasDerivAt_pow 2 x).const_mul c2
    have h2 : HasDerivAt (fun y : ℝ => c1 * y) (c1 * 1) x := (hasDerivAt_id' x).const_mul c1
    have h3 := (h1.fun_add h2).fun_add (hasDerivAt_const x c0)
    refine h3.congr_deriv ?_; push_cast; ring
  have hqd2 : ∀ x, HasDerivAt (fun y => 2 * c2 * y + c1) (2 * c2) x := fun x => by
    have h1 : HasDerivAt (fun y : ℝ => 2 * c2 * y) (2 * c2 * 1) x := (hasDerivAt_id' x).const_mul (2 * c2)
    refine (h1.fun_add (hasDerivAt_const x c1)).congr_deriv ?_; ring
  have hsigns := three_convex_rolle_signs ψ ψ' ψ'' φ''' a1 a2 a3 b1 b2 b3
    ha1 hb12 ha2 ha23 ha3
    (fun x hx => (hd1 x hx).fun_sub (hqd1 x))
    (fun x hx => (hd2 x hx).fun_sub (hqd2 x))
    (fun x hx => ((hd3 x hx).fun_sub (hasDerivAt_const x (2 * c2))).congr_deriv (sub_zero _))
    h3nn
    (by simp only [ψ, q]; linarith [hq1])
    (by simp only [ψ, q]; linarith [hq2])
    (by simp only [ψ, q]; linarith [hq3])
    (fun heq => by simp only [ψ']; linarith [hq_dup heq])
  have hq_sum : q a1 + q a2 + q a3 = q b1 + q b2 + q b3 := by
    simp only [q]; linear_combination c2 * hp2 + c1 * hp1
  have hpsi_sum : ψ a1 + ψ a2 + ψ a3 ≤ 0 := by linarith [hsigns.1, hsigns.2.1, hsigns.2.2]
  have hpsi_b : ψ b1 + ψ b2 + ψ b3 = 0 := by
    simp only [ψ, q]; linarith [hq1, hq2, hq3]
  simp only [ψ] at hpsi_sum hpsi_b
  linarith

/-! ### Part 4: Unconditional `3/4 · (m + L)^(-5/2)` Bound for Equal `p₁, p₂` (ANY `L ≥ 1`!) -/

private lemma sqrt_hasDerivAt_pos (x : ℝ) (hx : 0 < x) :
    HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x := by
  have hrp : HasDerivAt (fun y : ℝ => y ^ (1 / 2 : ℝ)) ((1 / 2 : ℝ) * x ^ ((1 / 2 : ℝ) - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx))
  have hfeq : Real.sqrt =ᶠ[nhds x] (fun y : ℝ => y ^ (1 / 2 : ℝ)) :=
    Filter.Eventually.of_forall (fun y => Real.sqrt_eq_rpow y)
  refine (hrp.congr_of_eventuallyEq hfeq).congr_deriv ?_
  rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring, Real.rpow_neg (le_of_lt hx), ← Real.sqrt_eq_rpow]
  field_simp [ne_of_gt (Real.sqrt_pos.mpr hx)]

private lemma sqrt_deriv2_pos (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y => 1 / (2 * Real.sqrt y)) (-1 / (4 * x * Real.sqrt x)) x := by
  have hsq := sqrt_hasDerivAt_pos x hx
  have hden : HasDerivAt (fun y => 2 * Real.sqrt y) (1 / Real.sqrt x) x := by
    refine (hsq.const_mul 2).congr_deriv ?_
    field_simp [ne_of_gt (Real.sqrt_pos.mpr hx)]
  have hne : 2 * Real.sqrt x ≠ 0 := ne_of_gt (mul_pos (by norm_num) (Real.sqrt_pos.mpr hx))
  refine ((hasDerivAt_const x (1 : ℝ)).fun_div hden hne).congr_deriv ?_
  have hsq_eq : Real.sqrt x ^ 2 = x := Real.sq_sqrt (le_of_lt hx)
  field_simp [ne_of_gt (Real.sqrt_pos.mpr hx), ne_of_gt hx]
  rw [hsq_eq]; ring

private lemma sqrt_deriv3_pos (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y => -1 / (4 * y * Real.sqrt y)) (3 / (8 * x ^ 2 * Real.sqrt x)) x := by
  have hsq := sqrt_hasDerivAt_pos x hx
  have hmul : HasDerivAt (fun y => 4 * y * Real.sqrt y) (6 * Real.sqrt x) x := by
    have h1 : HasDerivAt (fun y => 4 * y) 4 x := by simpa using (hasDerivAt_id' x).const_mul (4 : ℝ)
    refine (h1.fun_mul hsq).congr_deriv ?_
    have hsq_eq : Real.sqrt x ^ 2 = x := Real.sq_sqrt (le_of_lt hx)
    field_simp [ne_of_gt (Real.sqrt_pos.mpr hx)]
    rw [hsq_eq]; ring
  have hne : 4 * x * Real.sqrt x ≠ 0 := ne_of_gt (by positivity)
  refine ((hasDerivAt_const x (-1 : ℝ)).fun_div hmul hne).congr_deriv ?_
  field_simp [ne_of_gt (Real.sqrt_pos.mpr hx), ne_of_gt hx]
  ring

/-- Sorting three natural numbers preserves sums, square sums, products, and sqrt sums. -/
private lemma sort3_nat (x1 x2 x3 : ℕ) :
    ∃ s1 s2 s3 : ℕ, s1 ≤ s2 ∧ s2 ≤ s3 ∧
      ({s1, s2, s3} : Multiset ℕ) = {x1, x2, x3} := by
  -- Simple 3-element sorting network
  let a := min x1 x2
  let b := max x1 x2
  let s1 := min a x3
  let t := max a x3
  let s2 := min b t
  let s3 := max b t
  refine ⟨s1, s2, s3, ?_, ?_, ?_⟩
  · simp only [s1, s2, a, b, t]; omega
  · simp only [s2, s3]; omega
  · simp only [s1, s2, s3, a, b, t]
    rcases le_total x1 x2 with h12 | h21
    · rw [min_eq_left h12, max_eq_right h12]
      rcases le_total x1 x3 with h13 | h31
      · rw [min_eq_left h13, max_eq_right h13]
        rcases le_total x2 x3 with h23 | h32
        · rw [min_eq_left h23, max_eq_right h23]
        · rw [min_eq_right h32, max_eq_left h32]
          exact Multiset.cons_swap x3 x2 {x1} |> fun h => by
            simpa [Multiset.insert_eq_cons] using congrArg (Multiset.cons x1) (Multiset.pair_comm x3 x2)
      · rw [min_eq_right h31, max_eq_left h31, min_eq_right h12, max_eq_left h12]
        ext z; simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]; split_ifs <;> omega
    · rw [min_eq_right h21, max_eq_left h21]
      rcases le_total x2 x3 with h23 | h32
      · rw [min_eq_left h23, max_eq_right h23]
        rcases le_total x1 x3 with h13 | h31
        · rw [min_eq_left h13, max_eq_right h13]
          ext z; simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]; split_ifs <;> omega
        · rw [min_eq_right h31, max_eq_left h31]
          ext z; simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]; split_ifs <;> omega
      · rw [min_eq_right h32, max_eq_left h32, min_eq_right h21, max_eq_left h21]
        ext z; simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]; split_ifs <;> omega

/-- **THEOREM (Exact `3/4 · n^(-5/2)` Bound Whenever `p₁(a) = p₁(b)` and `p₂(a) = p₂(b)`, ANY `L`!)**:
    For ALL `n ≥ 1` and ALL `1 ≤ a₁, a₂, a₃, b₁, b₂, b₃ ≤ n` with `a₁ + a₂ + a₃ = b₁ + b₂ + b₃`,
    `a₁² + a₂² + a₃² = b₁² + b₂² + b₃²`, and `Δ ≠ 0`:
      `3 / (4 · n² · √n) ≤ |√a₁ + √a₂ + √a₃ - √b₁ - √b₂ - √b₃|`. -/
theorem k3_equal_p1_p2_exact_three_quarters (n a1 a2 a3 b1 b2 b3 : ℕ) (hn : 1 ≤ n)
    (ha1 : 1 ≤ a1 ∧ a1 ≤ n) (ha2 : 1 ≤ a2 ∧ a2 ≤ n) (ha3 : 1 ≤ a3 ∧ a3 ≤ n)
    (hb1 : 1 ≤ b1 ∧ b1 ≤ n) (hb2 : 1 ≤ b2 ∧ b2 ≤ n) (hb3 : 1 ≤ b3 ∧ b3 ≤ n)
    (hp1 : a1 + a2 + a3 = b1 + b2 + b3)
    (hp2 : a1 ^ 2 + a2 ^ 2 + a3 ^ 2 = b1 ^ 2 + b2 ^ 2 + b3 ^ 2)
    (hne : Real.sqrt a1 + Real.sqrt a2 + Real.sqrt a3 - Real.sqrt b1 - Real.sqrt b2 - Real.sqrt b3 ≠ 0) :
    3 / (4 * (n : ℝ) ^ 2 * Real.sqrt n) ≤
    |Real.sqrt a1 + Real.sqrt a2 + Real.sqrt a3 - Real.sqrt b1 - Real.sqrt b2 - Real.sqrt b3| := by
  -- Sort `a` and `b`
  rcases sort3_nat a1 a2 a3 with ⟨sa1, sa2, sa3, hsa12, hsa23, hma⟩
  rcases sort3_nat b1 b2 b3 with ⟨sb1, sb2, sb3, hsb12, hsb23, hmb⟩
  have hsum_m : ∀ {x1 x2 x3 y1 y2 y3 : ℕ} {α : Type} [AddCommMonoid α] (f : ℕ → α),
      ({x1, x2, x3} : Multiset ℕ) = {y1, y2, y3} → f x1 + f x2 + f x3 = f y1 + f y2 + f y3 := by
    intro x1 x2 x3 y1 y2 y3 α _ f hm
    have := congrArg (fun M : Multiset ℕ => (M.map f).sum) hm
    simpa [add_assoc] using this
  have hprod_m : ∀ {x1 x2 x3 y1 y2 y3 : ℕ},
      ({x1, x2, x3} : Multiset ℕ) = {y1, y2, y3} → x1 * x2 * x3 = y1 * y2 * y3 := by
    intro x1 x2 x3 y1 y2 y3 hm
    have := congrArg Multiset.prod hm
    simpa [mul_assoc] using this
  have hmem_m : ∀ {x1 x2 x3 y1 y2 y3 : ℕ} {P : ℕ → Prop},
      ({x1, x2, x3} : Multiset ℕ) = {y1, y2, y3} →
      (P y1 ∧ P y2 ∧ P y3) → (P x1 ∧ P x2 ∧ P x3) := by
    intro x1 x2 x3 y1 y2 y3 P hm ⟨h1, h2, h3⟩
    have hmem : ∀ z, z ∈ ({x1, x2, x3} : Multiset ℕ) → P z := by
      intro z hz; rw [hm] at hz
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    exact ⟨hmem x1 (by simp), hmem x2 (by simp), hmem x3 (by simp)⟩
  have hsa_bnd := hmem_m (P := fun x => 1 ≤ x ∧ x ≤ n) hma ⟨ha1, ha2, ha3⟩
  have hsb_bnd := hmem_m (P := fun x => 1 ≤ x ∧ x ≤ n) hmb ⟨hb1, hb2, hb3⟩
  have hsp1 : sa1 + sa2 + sa3 = sb1 + sb2 + sb3 := by
    have ha := hsum_m (fun x : ℕ => x) hma
    have hb := hsum_m (fun x : ℕ => x) hmb
    omega
  have hsp2 : sa1 ^ 2 + sa2 ^ 2 + sa3 ^ 2 = sb1 ^ 2 + sb2 ^ 2 + sb3 ^ 2 := by
    rw [hsum_m (fun x => x ^ 2) hma, hsum_m (fun x => x ^ 2) hmb]; exact hp2
  have hsqrt_eq : Real.sqrt a1 + Real.sqrt a2 + Real.sqrt a3 - Real.sqrt b1 - Real.sqrt b2 - Real.sqrt b3 =
      (Real.sqrt sa1 + Real.sqrt sa2 + Real.sqrt sa3) - (Real.sqrt sb1 + Real.sqrt sb2 + Real.sqrt sb3) := by
    have h1 := hsum_m (fun x : ℕ => Real.sqrt (x : ℝ)) hma
    have h2 := hsum_m (fun x : ℕ => Real.sqrt (x : ℝ)) hmb
    linarith
  rw [hsqrt_eq]
  have hne_s : (Real.sqrt sa1 + Real.sqrt sa2 + Real.sqrt sa3) -
      (Real.sqrt sb1 + Real.sqrt sb2 + Real.sqrt sb3) ≠ 0 := by rwa [← hsqrt_eq]
  -- Equal `p₁, p₂` and `Δ ≠ 0` forces `sa1*sa2*sa3 ≠ sb1*sb2*sb3`
  have hprod_ne : (sa1 : ℤ) * sa2 * sa3 ≠ (sb1 : ℤ) * sb2 * sb3 := by
    intro heq
    -- Equal `e₁, e₂, e₃` forces identical root polynomials hence identical sqrt sums!
    let u : Fin 3 → ℤ := ![(sa1 : ℤ), sa2, sa3]
    let v : Fin 3 → ℤ := ![(sb1 : ℤ), sb2, sb3]
    have hp1z : (sa1 : ℤ) + sa2 + sa3 = sb1 + sb2 + sb3 := by exact_mod_cast hsp1
    have hp2z : (sa1 : ℤ) ^ 2 + sa2 ^ 2 + sa3 ^ 2 = sb1 ^ 2 + sb2 ^ 2 + sb3 ^ 2 := by exact_mod_cast hsp2
    have he2z : (sa1 : ℤ) * sa2 + sa2 * sa3 + sa3 * sa1 = sb1 * sb2 + sb2 * sb3 + sb3 * sb1 := by
      have : 2 * ((sa1 : ℤ) * sa2 + sa2 * sa3 + sa3 * sa1) =
          2 * ((sb1 : ℤ) * sb2 + sb2 * sb3 + sb3 * sb1) := by
        linear_combination ((sa1 : ℤ) + sa2 + sa3 + sb1 + sb2 + sb3) * hp1z - hp2z
      omega
    have hpoly : rootPoly u = rootPoly v := by
      unfold rootPoly
      simp only [Fin.prod_univ_three, u, v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ext d
      -- Both are `X^3 - C(e1)*X^2 + C(e2)*X - C(e3)`
      have hexp : ∀ x1 x2 x3 : ℤ,
          (Polynomial.X - Polynomial.C x1) * (Polynomial.X - Polynomial.C x2) * (Polynomial.X - Polynomial.C x3) =
          Polynomial.X ^ 3 - Polynomial.C (x1 + x2 + x3) * Polynomial.X ^ 2 +
          Polynomial.C (x1 * x2 + x2 * x3 + x3 * x1) * Polynomial.X - Polynomial.C (x1 * x2 * x3) := by
        intro x1 x2 x3; simp only [map_add, map_mul]; ring
      rw [hexp, hexp, hp1z, he2z, heq]
    have hsum_eq := sum_eq_of_rootPoly_eq u v hpoly (fun z => Real.sqrt (z : ℝ))
    simp only [Fin.sum_univ_three, u, v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Int.cast_natCast] at hsum_eq
    exact hne_s (by linarith)
  -- Core asymmetric helper: when `e3(x) < e3(y)`, prove `3 / (4 n² √n) ≤ ∑ √y - ∑ √x`!
  have hcore : ∀ x1 x2 x3 y1 y2 y3 : ℕ,
      x1 ≤ x2 → x2 ≤ x3 → y1 ≤ y2 → y2 ≤ y3 →
      (1 ≤ x1 ∧ x1 ≤ n) → (1 ≤ x2 ∧ x2 ≤ n) → (1 ≤ x3 ∧ x3 ≤ n) →
      (1 ≤ y1 ∧ y1 ≤ n) → (1 ≤ y2 ∧ y2 ≤ n) → (1 ≤ y3 ∧ y3 ≤ n) →
      x1 + x2 + x3 = y1 + y2 + y3 →
      x1 ^ 2 + x2 ^ 2 + x3 ^ 2 = y1 ^ 2 + y2 ^ 2 + y3 ^ 2 →
      (x1 : ℤ) * x2 * x3 < (y1 : ℤ) * y2 * y3 →
      3 / (4 * (n : ℝ) ^ 2 * Real.sqrt n) ≤
        (Real.sqrt y1 + Real.sqrt y2 + Real.sqrt y3) - (Real.sqrt x1 + Real.sqrt x2 + Real.sqrt x3) := by
    intro x1 x2 x3 y1 y2 y3 hx12 hx23 hy12 hy23 hx1 hx2 hx3 hy1 hy2 hy3 h1 h2 hlt
    have hge4_z : (4 : ℤ) ≤ (y1 : ℤ) * y2 * y3 - (x1 : ℤ) * x2 * x3 := by
      have h := pte3_e3_diff_ge_four x1 x2 x3 y1 y2 y3 (by exact_mod_cast h1) (by exact_mod_cast h2)
        (ne_of_lt hlt)
      rw [abs_of_pos (by omega)] at h; exact h
    have hge4 : (4 : ℝ) ≤ (y1 : ℝ) * y2 * y3 - (x1 : ℝ) * x2 * x3 := by exact_mod_cast hge4_z
    have hp1r : (x1 : ℝ) + x2 + x3 = y1 + y2 + y3 := by exact_mod_cast h1
    have hp2r : (x1 : ℝ) ^ 2 + x2 ^ 2 + x3 ^ 2 = y1 ^ 2 + y2 ^ 2 + y3 ^ 2 := by exact_mod_cast h2
    have hp3_diff : (y1 : ℝ) ^ 3 + y2 ^ 3 + y3 ^ 3 - ((x1 : ℝ) ^ 3 + x2 ^ 3 + x3 ^ 3) =
        3 * ((y1 : ℝ) * y2 * y3 - (x1 : ℝ) * x2 * x3) := by
      have he2r : (x1 : ℝ) * x2 + x2 * x3 + x3 * x1 = y1 * y2 + y2 * y3 + y3 * y1 := by
        have : 2 * ((x1 : ℝ) * x2 + x2 * x3 + x3 * x1) = 2 * ((y1 : ℝ) * y2 + y2 * y3 + y3 * y1) := by
          linear_combination ((x1 : ℝ) + x2 + x3 + y1 + y2 + y3) * hp1r - hp2r
        linarith
      -- Newton identity: `p₃ = e₁ p₂ - e₂ p₁ + 3 e₃`
      have hnewton : ∀ r1 r2 r3 : ℝ,
          r1 ^ 3 + r2 ^ 3 + r3 ^ 3 =
          (r1 + r2 + r3) * (r1 ^ 2 + r2 ^ 2 + r3 ^ 2) -
          (r1 * r2 + r2 * r3 + r3 * r1) * (r1 + r2 + r3) + 3 * (r1 * r2 * r3) := fun _ _ _ => by ring
      rw [hnewton y1 y2 y3, hnewton x1 x2 x3, hp1r, hp2r, he2r]; ring
    have hinter := cubic_interlacing_of_shift x1 x2 x3 y1 y2 y3
      (by exact_mod_cast hx12) (by exact_mod_cast hx23)
      (by exact_mod_cast hy12) (by exact_mod_cast hy23)
      hp1r hp2r (by exact_mod_cast hlt)
    -- Apply `three_convex_sum_le` to `φ(x) = √x - c · x³` with `c = 1 / (16 · n² · √n)`!
    set C : ℝ := 1 / (16 * (n : ℝ) ^ 2 * Real.sqrt n)
    let φ : ℝ → ℝ := fun x => Real.sqrt x - C * x ^ 3
    let φ' : ℝ → ℝ := fun x => 1 / (2 * Real.sqrt x) - 3 * C * x ^ 2
    let φ'' : ℝ → ℝ := fun x => -1 / (4 * x * Real.sqrt x) - 6 * C * x
    let φ''' : ℝ → ℝ := fun x => 3 / (8 * x ^ 2 * Real.sqrt x) - 6 * C
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    have h3conv := three_convex_sum_le φ φ' φ'' φ''' x1 x2 x3 y1 y2 y3
      hinter.1 hinter.2.1 hinter.2.2.1 hinter.2.2.2.1 hinter.2.2.2.2 hp1r hp2r
      (fun x hx => by
        have hx0 : 0 < x := by
          have : (1 : ℝ) ≤ x1 := by exact_mod_cast hx1.1
          linarith [hx.1]
        have h1 := sqrt_hasDerivAt_pos x hx0
        have h2 : HasDerivAt (fun y : ℝ => C * y ^ 3) (C * ((3 : ℕ) * x ^ 2)) x :=
          (hasDerivAt_pow 3 x).const_mul C
        refine (h1.fun_sub h2).congr_deriv ?_; push_cast; ring)
      (fun x hx => by
        have hx0 : 0 < x := by
          have : (1 : ℝ) ≤ x1 := by exact_mod_cast hx1.1
          linarith [hx.1]
        have h1 := sqrt_deriv2_pos x hx0
        have h2 : HasDerivAt (fun y : ℝ => 3 * C * y ^ 2) (3 * C * ((2 : ℕ) * x ^ 1)) x :=
          (hasDerivAt_pow 2 x).const_mul (3 * C)
        refine (h1.fun_sub h2).congr_deriv ?_; push_cast; ring)
      (fun x hx => by
        have hx0 : 0 < x := by
          have : (1 : ℝ) ≤ x1 := by exact_mod_cast hx1.1
          linarith [hx.1]
        have h1 := sqrt_deriv3_pos x hx0
        have h2 : HasDerivAt (fun y : ℝ => 6 * C * y) (6 * C * 1) x := (hasDerivAt_id' x).const_mul (6 * C)
        refine (h1.fun_sub h2).congr_deriv ?_; ring)
      (fun x hx => by
        simp only [φ''', C]
        have hx0 : 0 < x := by
          have : (1 : ℝ) ≤ x1 := by exact_mod_cast hx1.1
          linarith [hx.1]
        have hxn : x ≤ (n : ℝ) := le_trans hx.2 (by exact_mod_cast hy3.2)
        have hsq : x ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (le_of_lt hx0) hxn 2
        have hrt : Real.sqrt x ≤ Real.sqrt n := Real.sqrt_le_sqrt hxn
        have hden : 8 * x ^ 2 * Real.sqrt x ≤ 8 * (n : ℝ) ^ 2 * Real.sqrt n := by
          have := mul_le_mul hsq hrt (Real.sqrt_nonneg x) (by positivity)
          linarith
        have h6 : 6 * (1 / (16 * (n : ℝ) ^ 2 * Real.sqrt n)) = 3 / (8 * (n : ℝ) ^ 2 * Real.sqrt n) := by ring
        rw [h6, sub_nonneg]
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hden)
    -- Unpack `φ(x1) + φ(x2) + φ(x3) ≤ φ(y1) + φ(y2) + φ(y3)`
    have hdiff : C * ((y1 : ℝ) ^ 3 + y2 ^ 3 + y3 ^ 3 - ((x1 : ℝ) ^ 3 + x2 ^ 3 + x3 ^ 3)) ≤
        (Real.sqrt y1 + Real.sqrt y2 + Real.sqrt y3) - (Real.sqrt x1 + Real.sqrt x2 + Real.sqrt x3) := by
      simp only [φ] at h3conv; linarith
    have hC_pos : 0 < C := by simp only [C]; positivity
    have h12 : 12 * C = 3 / (4 * (n : ℝ) ^ 2 * Real.sqrt n) := by simp only [C]; ring
    rw [hp3_diff] at hdiff
    have hstep : 12 * C ≤ C * (3 * ((y1 : ℝ) * y2 * y3 - (x1 : ℝ) * x2 * x3)) := by nlinarith
    linarith
  rcases lt_or_gt_of_ne hprod_ne with hlt | hgt
  · have h := hcore sa1 sa2 sa3 sb1 sb2 sb3 hsa12 hsa23 hsb12 hsb23
      hsa_bnd.1 hsa_bnd.2.1 hsa_bnd.2.2 hsb_bnd.1 hsb_bnd.2.1 hsb_bnd.2.2 hsp1 hsp2 hlt
    rw [abs_sub_comm, abs_of_pos (lt_of_lt_of_le (by positivity) h)]
    exact h
  · have h := hcore sb1 sb2 sb3 sa1 sa2 sa3 hsb12 hsb23 hsa12 hsa23
      hsb_bnd.1 hsb_bnd.2.1 hsb_bnd.2.2 hsa_bnd.1 hsa_bnd.2.1 hsa_bnd.2.2 hsp1.symm hsp2.symm hgt
    rw [abs_of_pos (lt_of_lt_of_le (by positivity) h)]
    exact h

/-! ### Part 5: Exact Optimal `k = 3` Narrow-Window Theorem (`3/4`, ALL `m ≥ 1`, `L³ ≤ m`) -/

private lemma k3_narrow_window_ord2_case (m L a1 a2 a3 b1 b2 b3 : ℕ)
    (hm27 : 27 ≤ m) (hL3 : L ^ 3 ≤ m)
    (ha1 : m ≤ a1 ∧ a1 ≤ m + L) (ha2 : m ≤ a2 ∧ a2 ≤ m + L) (ha3 : m ≤ a3 ∧ a3 ≤ m + L)
    (hb1 : m ≤ b1 ∧ b1 ≤ m + L) (hb2 : m ≤ b2 ∧ b2 ≤ m + L) (hb3 : m ≤ b3 ∧ b3 ≤ m + L)
    (hp1 : a1 + a2 + a3 = b1 + b2 + b3)
    (hp2 : a1 ^ 2 + a2 ^ 2 + a3 ^ 2 ≠ b1 ^ 2 + b2 ^ 2 + b3 ^ 2) :
    3 / (4 * ((m + L : ℕ) : ℝ) ^ 2 * Real.sqrt (m + L)) ≤
    |Real.sqrt a1 + Real.sqrt a2 + Real.sqrt a3 - Real.sqrt b1 - Real.sqrt b2 - Real.sqrt b3| := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsm_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
  have hn_pos : (0 : ℝ) < ((m + L : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsn_pos : 0 < Real.sqrt ((m + L : ℕ) : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsn_cast : Real.sqrt ((m : ℝ) + (L : ℝ)) = Real.sqrt ((m + L : ℕ) : ℝ) := by
    rw [Nat.cast_add]
  have hexp2 : ∀ x : ℕ, m ≤ x → x ≤ m + L →
      Real.sqrt x = Real.sqrt m * (1 + (((x - m : ℕ) : ℝ) / (m : ℝ)) / 2 -
        (((x - m : ℕ) : ℝ) / (m : ℝ)) ^ 2 / 8 +
        sqrtTaylorRem 2 (((x - m : ℕ) : ℝ) / (m : ℝ))) := by
    intro x hx1 _
    simp only [sqrtTaylorRem, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, pow_zero, pow_one, mul_one, binomHalf]
    have h1 : (x : ℝ) = (m : ℝ) * (1 + ((x - m : ℕ) : ℝ) / (m : ℝ)) := by
      have hx : (x : ℝ) = (m : ℝ) + ((x - m : ℕ) : ℝ) := by exact_mod_cast (Nat.add_sub_of_le hx1).symm
      rw [hx]; field_simp [ne_of_gt hm_pos]
    rw [h1, Real.sqrt_mul (le_of_lt hm_pos)]; ring
  have hM2_even : 2 ∣ ((a1 ^ 2 + a2 ^ 2 + a3 ^ 2 : ℤ) - (b1 ^ 2 + b2 ^ 2 + b3 ^ 2 : ℤ)) := by
    have hmod : ∀ x : ℕ, ((x ^ 2 : ℕ) : ℤ) % 2 = (x : ℤ) % 2 := fun x => by
      rcases Nat.even_or_odd x with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · have hsq : (t + t) ^ 2 = 2 * (2 * t ^ 2) := by ring
        rw [hsq]; omega
      · have hsq : (2 * t + 1) ^ 2 = 2 * (2 * t ^ 2 + 2 * t) + 1 := by ring
        rw [hsq]; omega
    have hp1z : (a1 : ℤ) + a2 + a3 = b1 + b2 + b3 := by exact_mod_cast hp1
    have h1 := hmod a1; have h2 := hmod a2; have h3 := hmod a3
    have h4 := hmod b1; have h5 := hmod b2; have h6 := hmod b3
    push_cast at h1 h2 h3 h4 h5 h6
    omega
  have hM2_ge2 : (2 : ℝ) ≤ |((a1 ^ 2 + a2 ^ 2 + a3 ^ 2 : ℤ) - (b1 ^ 2 + b2 ^ 2 + b3 ^ 2 : ℤ) : ℝ)| := by
    rcases hM2_even with ⟨q, hq⟩
    have hq_ne : q ≠ 0 := by
      intro h0; apply hp2; rw [h0, mul_zero] at hq
      have : (a1 ^ 2 + a2 ^ 2 + a3 ^ 2 : ℤ) = (b1 ^ 2 + b2 ^ 2 + b3 ^ 2 : ℤ) := by linarith
      exact_mod_cast this
    have hq1 : (1 : ℤ) ≤ |q| := Int.one_le_abs hq_ne
    have h2z : (2 : ℤ) ≤ |(a1 ^ 2 + a2 ^ 2 + a3 ^ 2 : ℤ) - (b1 ^ 2 + b2 ^ 2 + b3 ^ 2 : ℤ)| := by
      rw [hq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)]; linarith
    exact_mod_cast h2z
  set ra1 := sqrtTaylorRem 2 (((a1 - m : ℕ) : ℝ) / (m : ℝ))
  set ra2 := sqrtTaylorRem 2 (((a2 - m : ℕ) : ℝ) / (m : ℝ))
  set ra3 := sqrtTaylorRem 2 (((a3 - m : ℕ) : ℝ) / (m : ℝ))
  set rb1 := sqrtTaylorRem 2 (((b1 - m : ℕ) : ℝ) / (m : ℝ))
  set rb2 := sqrtTaylorRem 2 (((b2 - m : ℕ) : ℝ) / (m : ℝ))
  set rb3 := sqrtTaylorRem 2 (((b3 - m : ℕ) : ℝ) / (m : ℝ))
  set R2 : ℝ := ra1 + ra2 + ra3 - rb1 - rb2 - rb3
  have hΔ_ord2 : Real.sqrt a1 + Real.sqrt a2 + Real.sqrt a3 - Real.sqrt b1 - Real.sqrt b2 - Real.sqrt b3 =
      Real.sqrt m * (-(((a1 ^ 2 + a2 ^ 2 + a3 ^ 2 : ℤ) - (b1 ^ 2 + b2 ^ 2 + b3 ^ 2 : ℤ) : ℝ) /
        (8 * (m : ℝ) ^ 2)) + R2) := by
    rw [hexp2 a1 ha1.1 ha1.2, hexp2 a2 ha2.1 ha2.2, hexp2 a3 ha3.1 ha3.2,
        hexp2 b1 hb1.1 hb1.2, hexp2 b2 hb2.1 hb2.2, hexp2 b3 hb3.1 hb3.2]
    have h1 : ((a1 - m : ℕ) : ℝ) = (a1 : ℝ) - m := by exact_mod_cast Nat.cast_sub ha1.1
    have h2 : ((a2 - m : ℕ) : ℝ) = (a2 : ℝ) - m := by exact_mod_cast Nat.cast_sub ha2.1
    have h3 : ((a3 - m : ℕ) : ℝ) = (a3 : ℝ) - m := by exact_mod_cast Nat.cast_sub ha3.1
    have h4 : ((b1 - m : ℕ) : ℝ) = (b1 : ℝ) - m := by exact_mod_cast Nat.cast_sub hb1.1
    have h5 : ((b2 - m : ℕ) : ℝ) = (b2 : ℝ) - m := by exact_mod_cast Nat.cast_sub hb2.1
    have h6 : ((b3 - m : ℕ) : ℝ) = (b3 : ℝ) - m := by exact_mod_cast Nat.cast_sub hb3.1
    have hp1r : (a1 : ℝ) + a2 + a3 = b1 + b2 + b3 := by exact_mod_cast hp1
    have hfac : ∀ u1 u2 u3 v1 v2 v3 : ℝ,
        Real.sqrt m * u1 + Real.sqrt m * u2 + Real.sqrt m * u3 -
        Real.sqrt m * v1 - Real.sqrt m * v2 - Real.sqrt m * v3 =
        Real.sqrt m * (u1 + u2 + u3 - v1 - v2 - v3) := fun _ _ _ _ _ _ => by ring
    rw [hfac]
    congr 1
    change (1 + ((a1 - m : ℕ) : ℝ) / (m : ℝ) / 2 - (((a1 - m : ℕ) : ℝ) / (m : ℝ)) ^ 2 / 8 + ra1) +
      (1 + ((a2 - m : ℕ) : ℝ) / (m : ℝ) / 2 - (((a2 - m : ℕ) : ℝ) / (m : ℝ)) ^ 2 / 8 + ra2) +
      (1 + ((a3 - m : ℕ) : ℝ) / (m : ℝ) / 2 - (((a3 - m : ℕ) : ℝ) / (m : ℝ)) ^ 2 / 8 + ra3) -
      (1 + ((b1 - m : ℕ) : ℝ) / (m : ℝ) / 2 - (((b1 - m : ℕ) : ℝ) / (m : ℝ)) ^ 2 / 8 + rb1) -
      (1 + ((b2 - m : ℕ) : ℝ) / (m : ℝ) / 2 - (((b2 - m : ℕ) : ℝ) / (m : ℝ)) ^ 2 / 8 + rb2) -
      (1 + ((b3 - m : ℕ) : ℝ) / (m : ℝ) / 2 - (((b3 - m : ℕ) : ℝ) / (m : ℝ)) ^ 2 / 8 + rb3) =
      -(((a1 ^ 2 + a2 ^ 2 + a3 ^ 2 : ℤ) - (b1 ^ 2 + b2 ^ 2 + b3 ^ 2 : ℤ) : ℝ) / (8 * (m : ℝ) ^ 2)) +
      (ra1 + ra2 + ra3 - rb1 - rb2 - rb3)
    rw [h1, h2, h3, h4, h5, h6]
    push_cast
    have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
    field_simp [hm_ne]
    linear_combination 12 * (m : ℝ) * hp1r
  have hrem2 : ∀ x : ℕ, m ≤ x → x ≤ m + L →
      0 ≤ sqrtTaylorRem 2 (((x - m : ℕ) : ℝ) / (m : ℝ)) ∧
      sqrtTaylorRem 2 (((x - m : ℕ) : ℝ) / (m : ℝ)) ≤ (1 / 16 : ℝ) * ((L : ℝ) / (m : ℝ)) ^ 3 := by
    intro x hx1 hx2
    have ht0 : 0 ≤ ((x - m : ℕ) : ℝ) / (m : ℝ) := by positivity
    have htL : ((x - m : ℕ) : ℝ) / (m : ℝ) ≤ (L : ℝ) / (m : ℝ) := by
      apply div_le_div_of_nonneg_right _ (le_of_lt hm_pos)
      exact_mod_cast (by omega : x - m ≤ L)
    have hb := sqrt_one_add_taylor_rem_bounds 2 (((x - m : ℕ) : ℝ) / (m : ℝ)) ht0
    have hc3 : |binomHalf 3| = 1 / 16 := by
      have : binomHalf 3 = 1 / 16 := by norm_num [binomHalf]
      rw [this]; norm_num
    rw [show (-1 : ℝ) ^ 2 = 1 by norm_num, one_mul, hc3] at hb
    exact ⟨hb.1, le_trans hb.2 (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0 htL 3) (by norm_num))⟩
  have hr_a1 : 0 ≤ ra1 ∧ ra1 ≤ (1 / 16 : ℝ) * ((L : ℝ) / (m : ℝ)) ^ 3 := hrem2 a1 ha1.1 ha1.2
  have hr_a2 : 0 ≤ ra2 ∧ ra2 ≤ (1 / 16 : ℝ) * ((L : ℝ) / (m : ℝ)) ^ 3 := hrem2 a2 ha2.1 ha2.2
  have hr_a3 : 0 ≤ ra3 ∧ ra3 ≤ (1 / 16 : ℝ) * ((L : ℝ) / (m : ℝ)) ^ 3 := hrem2 a3 ha3.1 ha3.2
  have hr_b1 : 0 ≤ rb1 ∧ rb1 ≤ (1 / 16 : ℝ) * ((L : ℝ) / (m : ℝ)) ^ 3 := hrem2 b1 hb1.1 hb1.2
  have hr_b2 : 0 ≤ rb2 ∧ rb2 ≤ (1 / 16 : ℝ) * ((L : ℝ) / (m : ℝ)) ^ 3 := hrem2 b2 hb2.1 hb2.2
  have hr_b3 : 0 ≤ rb3 ∧ rb3 ≤ (1 / 16 : ℝ) * ((L : ℝ) / (m : ℝ)) ^ 3 := hrem2 b3 hb3.1 hb3.2
  have hR2_abs : |R2| ≤ (3 / 16 : ℝ) * ((L : ℝ) / (m : ℝ)) ^ 3 := by
    rw [abs_le]
    have hR2_eq : R2 = ra1 + ra2 + ra3 - rb1 - rb2 - rb3 := rfl
    rw [hR2_eq]
    constructor <;> linarith [hr_a1.1, hr_a1.2, hr_a2.1, hr_a2.2, hr_a3.1, hr_a3.2,
      hr_b1.1, hr_b1.2, hr_b2.1, hr_b2.2, hr_b3.1, hr_b3.2]
  have hR2_le : |R2| ≤ 3 / (16 * (m : ℝ) ^ 2) := by
    refine le_trans hR2_abs ?_
    have hL3r : (L : ℝ) ^ 3 ≤ (m : ℝ) := by exact_mod_cast hL3
    rw [div_pow, show (3 / 16 : ℝ) * ((L : ℝ) ^ 3 / (m : ℝ) ^ 3) = 3 * (L : ℝ) ^ 3 / (16 * (m : ℝ) ^ 3) by ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right hL3r (show 0 ≤ (m : ℝ) ^ 2 by positivity)
    linarith
  have hmain2 : 1 / (4 * (m : ℝ) ^ 2) ≤
      |-(((a1 ^ 2 + a2 ^ 2 + a3 ^ 2 : ℤ) - (b1 ^ 2 + b2 ^ 2 + b3 ^ 2 : ℤ) : ℝ) / (8 * (m : ℝ) ^ 2))| := by
    rw [abs_neg, abs_div, abs_of_pos (show 0 < 8 * (m : ℝ) ^ 2 by positivity)]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right hM2_ge2 (show 0 ≤ 4 * (m : ℝ) ^ 2 by positivity)
    linarith
  have htri2 := abs_sub_abs_le_abs_sub
    (-(((a1 ^ 2 + a2 ^ 2 + a3 ^ 2 : ℤ) - (b1 ^ 2 + b2 ^ 2 + b3 ^ 2 : ℤ) : ℝ) / (8 * (m : ℝ) ^ 2))) (-R2)
  rw [sub_neg_eq_add, abs_neg, abs_neg] at htri2
  rw [abs_neg] at hmain2
  rw [hΔ_ord2, abs_mul, abs_of_pos hsm_pos, hsn_cast]
  have hstep2 : Real.sqrt m * (1 / (16 * (m : ℝ) ^ 2)) ≤
      Real.sqrt m * |-(((a1 ^ 2 + a2 ^ 2 + a3 ^ 2 : ℤ) - (b1 ^ 2 + b2 ^ 2 + b3 ^ 2 : ℤ) : ℝ) /
        (8 * (m : ℝ) ^ 2)) + R2| := by
    apply mul_le_mul_of_nonneg_left _ (le_of_lt hsm_pos)
    have : 1 / (4 * (m : ℝ) ^ 2) - 3 / (16 * (m : ℝ) ^ 2) = 1 / (16 * (m : ℝ) ^ 2) := by ring
    linarith
  refine le_trans ?_ hstep2
  have hsimp : Real.sqrt m * (1 / (16 * (m : ℝ) ^ 2)) = 1 / (16 * (m : ℝ) * Real.sqrt m) := by
    field_simp [ne_of_gt hm_pos, ne_of_gt hsm_pos]
    rw [Real.sq_sqrt (le_of_lt hm_pos)]
  rw [hsimp, div_le_div_iff₀ (by positivity) (by positivity)]
  have hsm_le : Real.sqrt m ≤ Real.sqrt ((m + L : ℕ) : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast (by omega : m ≤ m + L))
  have hm_le_n : (m : ℝ) ≤ ((m + L : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ m + L)
  have h12_le : 12 * (m : ℝ) ≤ ((m + L : ℕ) : ℝ) ^ 2 := by
    have hm12 : (12 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 12 ≤ m)
    have hmul1 := mul_le_mul hm12 hm_le_n (le_of_lt hm_pos) (by positivity)
    have hmul2 := mul_le_mul_of_nonneg_right hm_le_n (le_of_lt hn_pos)
    linarith [show ((m + L : ℕ) : ℝ) * ((m + L : ℕ) : ℝ) = ((m + L : ℕ) : ℝ) ^ 2 by ring]
  have hmul := mul_le_mul h12_le hsm_le (le_of_lt hsm_pos) (by positivity)
  linarith

/-- **GRAND THEOREM 3F (Exact Optimal `k = 3` Narrow-Window Bound up to `L ≤ m^(1/3)`)**:
    For EVERY `m ≥ 1`, EVERY `L ≥ 1` with `L³ ≤ m`, and all `a₁, a₂, a₃, b₁, b₂, b₃ ∈ [m, m + L]`
    with `Δ = √a₁ + √a₂ + √a₃ - √b₁ - √b₂ - √b₃ ≠ 0`:
      `3 / (4 · (m + L)² · √(m + L)) ≤ |Δ|`.
    Combined with `k3_narrow_window_upper_sharp`, this proves the exact asymptotic law
      `r_{[m, m + L]}(3) = (3/4 + o(1)) · n^(-5/2)` uniformly for `4 ≤ L ≤ m^(1/3)`. -/
theorem k3_narrow_window_exact_three_quarters (m L a1 a2 a3 b1 b2 b3 : ℕ)
    (hm : 1 ≤ m) (hL : 1 ≤ L) (hL3 : L ^ 3 ≤ m)
    (ha1 : m ≤ a1 ∧ a1 ≤ m + L) (ha2 : m ≤ a2 ∧ a2 ≤ m + L) (ha3 : m ≤ a3 ∧ a3 ≤ m + L)
    (hb1 : m ≤ b1 ∧ b1 ≤ m + L) (hb2 : m ≤ b2 ∧ b2 ≤ m + L) (hb3 : m ≤ b3 ∧ b3 ≤ m + L)
    (hne : Real.sqrt a1 + Real.sqrt a2 + Real.sqrt a3 - Real.sqrt b1 - Real.sqrt b2 - Real.sqrt b3 ≠ 0) :
    3 / (4 * ((m + L : ℕ) : ℝ) ^ 2 * Real.sqrt (m + L)) ≤
    |Real.sqrt a1 + Real.sqrt a2 + Real.sqrt a3 - Real.sqrt b1 - Real.sqrt b2 - Real.sqrt b3| := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsm_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
  have hn_pos : (0 : ℝ) < ((m + L : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsn_pos : 0 < Real.sqrt ((m + L : ℕ) : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsn_cast : Real.sqrt (m + L) = Real.sqrt ((m + L : ℕ) : ℝ) := by norm_cast
  -- Case A: `p₁(a) = p₁(b)` and `p₂(a) = p₂(b)` -> exact `3/4 · (m+L)^(-5/2)` via Theorem above!
  by_cases hp12 : a1 + a2 + a3 = b1 + b2 + b3 ∧ a1 ^ 2 + a2 ^ 2 + a3 ^ 2 = b1 ^ 2 + b2 ^ 2 + b3 ^ 2
  · rw [hsn_cast]
    exact k3_equal_p1_p2_exact_three_quarters (m + L) a1 a2 a3 b1 b2 b3 (by omega)
      ⟨by omega, ha1.2⟩ ⟨by omega, ha2.2⟩ ⟨by omega, ha3.2⟩
      ⟨by omega, hb1.2⟩ ⟨by omega, hb2.2⟩ ⟨by omega, hb3.2⟩
      hp12.1 hp12.2 hne
  -- Case B: `L = 1` (all entries in `{m, m+1}`): `Δ = c · (√(m+1) - √m)` with `|c| ≥ 1`!
  by_cases hL1 : L = 1
  · subst hL1
    have hterm : ∀ x : ℕ, m ≤ x → x ≤ m + 1 →
        Real.sqrt x = Real.sqrt m + ((x - m : ℕ) : ℝ) * (Real.sqrt (m + 1) - Real.sqrt m) := by
      intro x hx1 hx2
      have hcases : x = m ∨ x = m + 1 := by omega
      rcases hcases with rfl | rfl
      · simp
      · simp [Nat.cast_add]
    set c : ℤ := ((a1 - m : ℕ) : ℤ) + ((a2 - m : ℕ) : ℤ) + ((a3 - m : ℕ) : ℤ) -
        ((b1 - m : ℕ) : ℤ) - ((b2 - m : ℕ) : ℤ) - ((b3 - m : ℕ) : ℤ)
    have hΔ : Real.sqrt a1 + Real.sqrt a2 + Real.sqrt a3 - Real.sqrt b1 - Real.sqrt b2 - Real.sqrt b3 =
        (c : ℝ) * (Real.sqrt (m + 1) - Real.sqrt m) := by
      rw [hterm a1 ha1.1 ha1.2, hterm a2 ha2.1 ha2.2, hterm a3 ha3.1 ha3.2,
          hterm b1 hb1.1 hb1.2, hterm b2 hb2.1 hb2.2, hterm b3 hb3.1 hb3.2]
      simp only [c]; push_cast; ring
    have hc_ne : c ≠ 0 := by intro h0; apply hne; rw [hΔ, h0]; simp
    have hc_ge1 : (1 : ℝ) ≤ |(c : ℝ)| := by exact_mod_cast Int.one_le_abs hc_ne
    have hdiff_ge : 1 / (2 * Real.sqrt ((m + 1 : ℕ) : ℝ)) ≤ Real.sqrt (m + 1) - Real.sqrt m := by
      have hsq1 : Real.sqrt ((m + 1 : ℕ) : ℝ) ^ 2 = (m : ℝ) + 1 := by
        rw [Real.sq_sqrt (Nat.cast_nonneg _)]; push_cast; ring
      have hsq0 : Real.sqrt m ^ 2 = (m : ℝ) := Real.sq_sqrt (le_of_lt hm_pos)
      have hrt : Real.sqrt (m + 1) = Real.sqrt ((m + 1 : ℕ) : ℝ) := by norm_cast
      rw [hrt, div_le_iff₀ (by positivity)]
      have hle : Real.sqrt m ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast (by omega : m ≤ m + 1))
      have hprod : (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt m) *
          (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt m) = 1 := by linear_combination hsq1 - hsq0
      have hpos : 0 ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt m := by linarith
      have hsum : Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt m ≤ 2 * Real.sqrt ((m + 1 : ℕ) : ℝ) := by linarith
      nlinarith
    rw [hΔ, abs_mul, abs_of_pos (lt_of_lt_of_le (by positivity) hdiff_ge), hsn_cast]
    have hstep1 : 1 / (2 * Real.sqrt ((m + 1 : ℕ) : ℝ)) ≤ |(c : ℝ)| * (Real.sqrt (m + 1) - Real.sqrt m) :=
      le_trans hdiff_ge (le_mul_of_one_le_left (le_of_lt (lt_of_lt_of_le (by positivity) hdiff_ge)) hc_ge1)
    refine le_trans ?_ hstep1
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hn2 : (2 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ m + 1)
    have hsq : (4 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_right hsq (le_of_lt hsn_pos)
    linarith
  -- Now `L ≥ 2`, so `m ≥ L³ ≥ 8`!
  have hL2 : 2 ≤ L := by omega
  have hm8 : 8 ≤ m := by
    have : 2 ^ 3 ≤ L ^ 3 := Nat.pow_le_pow_left hL2 3
    omega
  -- Subcase B1: `p₁(a) ≠ p₁(b)` -> `|M₁| ≥ 1`, `|R₁| ≤ 3 L² / (8 m^(3/2))`!
  by_cases hp1 : a1 + a2 + a3 ≠ b1 + b2 + b3
  · let u : Fin 3 → ℤ := ![((a1 - m : ℕ) : ℤ), ((a2 - m : ℕ) : ℤ), ((a3 - m : ℕ) : ℤ)]
    let v : Fin 3 → ℤ := ![((b1 - m : ℕ) : ℤ), ((b2 - m : ℕ) : ℤ), ((b3 - m : ℕ) : ℤ)]
    have hexp : ∀ x : ℕ, m ≤ x → x ≤ m + L →
        Real.sqrt x = Real.sqrt m * (1 + (((x - m : ℕ) : ℝ) / (m : ℝ)) / 2 +
          sqrtTaylorRem 1 (((x - m : ℕ) : ℝ) / (m : ℝ))) := by
      intro x hx1 _
      simp only [sqrtTaylorRem, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        zero_add, pow_zero, pow_one, mul_one, binomHalf]
      have h1 : (x : ℝ) = (m : ℝ) * (1 + ((x - m : ℕ) : ℝ) / (m : ℝ)) := by
        have hx : (x : ℝ) = (m : ℝ) + ((x - m : ℕ) : ℝ) := by exact_mod_cast (Nat.add_sub_of_le hx1).symm
        rw [hx]; field_simp [ne_of_gt hm_pos]
      rw [h1, Real.sqrt_mul (le_of_lt hm_pos)]; ring
    set R1 : ℝ :=
      sqrtTaylorRem 1 (((a1 - m : ℕ) : ℝ) / (m : ℝ)) +
      sqrtTaylorRem 1 (((a2 - m : ℕ) : ℝ) / (m : ℝ)) +
      sqrtTaylorRem 1 (((a3 - m : ℕ) : ℝ) / (m : ℝ)) -
      sqrtTaylorRem 1 (((b1 - m : ℕ) : ℝ) / (m : ℝ)) -
      sqrtTaylorRem 1 (((b2 - m : ℕ) : ℝ) / (m : ℝ)) -
      sqrtTaylorRem 1 (((b3 - m : ℕ) : ℝ) / (m : ℝ))
    have hΔ : Real.sqrt a1 + Real.sqrt a2 + Real.sqrt a3 - Real.sqrt b1 - Real.sqrt b2 - Real.sqrt b3 =
        Real.sqrt m * ((((a1 + a2 + a3 : ℤ) - (b1 + b2 + b3 : ℤ) : ℝ) / (2 * (m : ℝ))) + R1) := by
      rw [hexp a1 ha1.1 ha1.2, hexp a2 ha2.1 ha2.2, hexp a3 ha3.1 ha3.2,
          hexp b1 hb1.1 hb1.2, hexp b2 hb2.1 hb2.2, hexp b3 hb3.1 hb3.2]
      have hsum_u : ((a1 - m : ℕ) : ℝ) + ((a2 - m : ℕ) : ℝ) + ((a3 - m : ℕ) : ℝ) -
          ((b1 - m : ℕ) : ℝ) - ((b2 - m : ℕ) : ℝ) - ((b3 - m : ℕ) : ℝ) =
          ((a1 + a2 + a3 : ℤ) - (b1 + b2 + b3 : ℤ) : ℝ) := by
        have h1 : ((a1 - m : ℕ) : ℝ) = (a1 : ℝ) - m := by exact_mod_cast Nat.cast_sub ha1.1
        have h2 : ((a2 - m : ℕ) : ℝ) = (a2 : ℝ) - m := by exact_mod_cast Nat.cast_sub ha2.1
        have h3 : ((a3 - m : ℕ) : ℝ) = (a3 : ℝ) - m := by exact_mod_cast Nat.cast_sub ha3.1
        have h4 : ((b1 - m : ℕ) : ℝ) = (b1 : ℝ) - m := by exact_mod_cast Nat.cast_sub hb1.1
        have h5 : ((b2 - m : ℕ) : ℝ) = (b2 : ℝ) - m := by exact_mod_cast Nat.cast_sub hb2.1
        have h6 : ((b3 - m : ℕ) : ℝ) = (b3 : ℝ) - m := by exact_mod_cast Nat.cast_sub hb3.1
        push_cast; linarith
      simp only [R1]
      rw [← hsum_u]; ring
    have hrem1 : ∀ x : ℕ, m ≤ x → x ≤ m + L →
        0 ≤ -sqrtTaylorRem 1 (((x - m : ℕ) : ℝ) / (m : ℝ)) ∧
        -sqrtTaylorRem 1 (((x - m : ℕ) : ℝ) / (m : ℝ)) ≤ (1 / 8 : ℝ) * ((L : ℝ) / (m : ℝ)) ^ 2 := by
      intro x hx1 hx2
      have ht0 : 0 ≤ ((x - m : ℕ) : ℝ) / (m : ℝ) := by positivity
      have htL : ((x - m : ℕ) : ℝ) / (m : ℝ) ≤ (L : ℝ) / (m : ℝ) := by
        apply div_le_div_of_nonneg_right _ (le_of_lt hm_pos)
        exact_mod_cast (by omega : x - m ≤ L)
      have hb := sqrt_one_add_taylor_rem_bounds 1 (((x - m : ℕ) : ℝ) / (m : ℝ)) ht0
      have hc2 : |binomHalf 2| = 1 / 8 := by
        have : binomHalf 2 = -(1 / 8 : ℝ) := by norm_num [binomHalf]
        rw [this]; norm_num
      rw [pow_one, neg_one_mul, hc2] at hb
      exact ⟨hb.1, le_trans hb.2 (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0 htL 2) (by norm_num))⟩
    have hr_a1 := hrem1 a1 ha1.1 ha1.2
    have hr_a2 := hrem1 a2 ha2.1 ha2.2
    have hr_a3 := hrem1 a3 ha3.1 ha3.2
    have hr_b1 := hrem1 b1 hb1.1 hb1.2
    have hr_b2 := hrem1 b2 hb2.1 hb2.2
    have hr_b3 := hrem1 b3 hb3.1 hb3.2
    have hR1_abs : |R1| ≤ (3 / 8 : ℝ) * ((L : ℝ) / (m : ℝ)) ^ 2 := by
      rw [abs_le]; simp only [R1]
      constructor <;> linarith [hr_a1.1, hr_a1.2, hr_a2.1, hr_a2.2, hr_a3.1, hr_a3.2,
        hr_b1.1, hr_b1.2, hr_b2.1, hr_b2.2, hr_b3.1, hr_b3.2]
    -- Since `L² ≤ L³/2 ≤ m/2` (`L ≥ 2`, `L³ ≤ m`), `(3/8) * (L/m)² ≤ 3 / (16 m) ≤ 1 / (4 m)`!
    have hR1_le : |R1| ≤ 1 / (4 * (m : ℝ)) := by
      refine le_trans hR1_abs ?_
      have hL2_m : 2 * (L : ℝ) ^ 2 ≤ (m : ℝ) := by
        have hnat : 2 * L ^ 2 ≤ L ^ 3 := by
          have : 2 * L ^ 2 ≤ L * L ^ 2 := Nat.mul_le_mul_right (L ^ 2) hL2
          simpa [pow_succ, mul_comm] using this
        exact_mod_cast le_trans hnat hL3
      rw [div_pow, show (3 / 8 : ℝ) * ((L : ℝ) ^ 2 / (m : ℝ) ^ 2) = 3 * (L : ℝ) ^ 2 / (8 * (m : ℝ) ^ 2) by ring]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul := mul_le_mul_of_nonneg_right hL2_m (le_of_lt hm_pos)
      have hmsq : (m : ℝ) * (m : ℝ) = (m : ℝ) ^ 2 := (sq _).symm
      have hm2 : (0 : ℝ) ≤ (m : ℝ) ^ 2 := sq_nonneg _
      have h12 : 3 * (L : ℝ) ^ 2 * (4 * (m : ℝ)) = 6 * (2 * (L : ℝ) ^ 2 * (m : ℝ)) := by ring
      linarith
    have hmain : 1 / (2 * (m : ℝ)) ≤ |((a1 + a2 + a3 : ℤ) - (b1 + b2 + b3 : ℤ) : ℝ) / (2 * (m : ℝ))| := by
      have hne_z : (a1 + a2 + a3 : ℤ) - (b1 + b2 + b3 : ℤ) ≠ 0 := by intro h; apply hp1; omega
      have hge1 : (1 : ℝ) ≤ |((a1 + a2 + a3 : ℤ) - (b1 + b2 + b3 : ℤ) : ℝ)| := by
        exact_mod_cast Int.one_le_abs hne_z
      rw [abs_div, abs_of_pos (show 0 < 2 * (m : ℝ) by positivity)]
      exact div_le_div_of_nonneg_right hge1 (show 0 ≤ 2 * (m : ℝ) by positivity)
    have htri := abs_sub_abs_le_abs_sub
      (((a1 + a2 + a3 : ℤ) - (b1 + b2 + b3 : ℤ) : ℝ) / (2 * (m : ℝ))) (-R1)
    rw [sub_neg_eq_add, abs_neg] at htri
    rw [hΔ, abs_mul, abs_of_pos hsm_pos, hsn_cast]
    have hstep : Real.sqrt m * (1 / (4 * (m : ℝ))) ≤
        Real.sqrt m * |((a1 + a2 + a3 : ℤ) - (b1 + b2 + b3 : ℤ) : ℝ) / (2 * (m : ℝ)) + R1| := by
      apply mul_le_mul_of_nonneg_left _ (le_of_lt hsm_pos)
      have : 1 / (2 * (m : ℝ)) - 1 / (4 * (m : ℝ)) = 1 / (4 * (m : ℝ)) := by ring
      linarith
    refine le_trans ?_ hstep
    have hsq_m : Real.sqrt m * Real.sqrt m = (m : ℝ) := Real.mul_self_sqrt (le_of_lt hm_pos)
    have hsimp : Real.sqrt m * (1 / (4 * (m : ℝ))) = 1 / (4 * Real.sqrt m) := by
      field_simp [ne_of_gt hm_pos, ne_of_gt hsm_pos]; linarith
    rw [hsimp, div_le_div_iff₀ (by positivity) (by positivity)]
    have hsm_le : Real.sqrt m ≤ Real.sqrt ((m + L : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast (by omega : m ≤ m + L))
    have hn_ge3 : (3 : ℝ) ≤ ((m + L : ℕ) : ℝ) ^ 2 := by
      have : (8 : ℝ) ≤ ((m + L : ℕ) : ℝ) := by exact_mod_cast (by omega : 8 ≤ m + L)
      nlinarith
    have hmul := mul_le_mul hn_ge3 hsm_le (le_of_lt hsm_pos) (by positivity)
    linarith
  -- Subcase B2: `p₁(a) = p₁(b)` and `p₂(a) ≠ p₂(b)`!
  push Not at hp1
  have hp2 : a1 ^ 2 + a2 ^ 2 + a3 ^ 2 ≠ b1 ^ 2 + b2 ^ 2 + b3 ^ 2 := fun h => hp12 ⟨hp1, h⟩
  -- Handle `L = 2` directly via `k2_narrow_window_upper_sharp` (covers `m = 8..11` cleanly!)
  by_cases hL_eq2 : L = 2
  · subst hL_eq2
    -- Every `x ∈ {m, m+1, m+2}` satisfies `√x = √m + (x-m)(√(m+1)-√m) - 1_{x=m+2} · (2√(m+1)-√m-√(m+2))`!
    let ind2 : ℕ → ℤ := fun x => if x = m + 2 then 1 else 0
    have hterm2 : ∀ x : ℕ, m ≤ x → x ≤ m + 2 →
        Real.sqrt x = Real.sqrt m + ((x - m : ℕ) : ℝ) * (Real.sqrt (m + 1) - Real.sqrt m) -
          (ind2 x : ℝ) * (2 * Real.sqrt (m + 1) - Real.sqrt m - Real.sqrt (m + 2)) := by
      intro x hx1 hx2
      have hcases : x = m ∨ x = m + 1 ∨ x = m + 2 := by omega
      rcases hcases with hx | hx | hx
      · rw [hx]; simp [ind2]
      · rw [hx]; simp [ind2, Nat.cast_add]
      · rw [hx]; simp [ind2, Nat.cast_add]; ring
    set c2 : ℤ := ind2 b1 + ind2 b2 + ind2 b3 - (ind2 a1 + ind2 a2 + ind2 a3)
    have hΔ2 : Real.sqrt a1 + Real.sqrt a2 + Real.sqrt a3 - Real.sqrt b1 - Real.sqrt b2 - Real.sqrt b3 =
        (c2 : ℝ) * (2 * Real.sqrt (m + 1) - Real.sqrt m - Real.sqrt (m + 2)) := by
      rw [hterm2 a1 ha1.1 ha1.2, hterm2 a2 ha2.1 ha2.2, hterm2 a3 ha3.1 ha3.2,
          hterm2 b1 hb1.1 hb1.2, hterm2 b2 hb2.1 hb2.2, hterm2 b3 hb3.1 hb3.2]
      have hsu : ((a1 - m : ℕ) : ℝ) + ((a2 - m : ℕ) : ℝ) + ((a3 - m : ℕ) : ℝ) =
          ((b1 - m : ℕ) : ℝ) + ((b2 - m : ℕ) : ℝ) + ((b3 - m : ℕ) : ℝ) := by
        have h1 : ((a1 - m : ℕ) : ℝ) = (a1 : ℝ) - m := by exact_mod_cast Nat.cast_sub ha1.1
        have h2 : ((a2 - m : ℕ) : ℝ) = (a2 : ℝ) - m := by exact_mod_cast Nat.cast_sub ha2.1
        have h3 : ((a3 - m : ℕ) : ℝ) = (a3 : ℝ) - m := by exact_mod_cast Nat.cast_sub ha3.1
        have h4 : ((b1 - m : ℕ) : ℝ) = (b1 : ℝ) - m := by exact_mod_cast Nat.cast_sub hb1.1
        have h5 : ((b2 - m : ℕ) : ℝ) = (b2 : ℝ) - m := by exact_mod_cast Nat.cast_sub hb2.1
        have h6 : ((b3 - m : ℕ) : ℝ) = (b3 : ℝ) - m := by exact_mod_cast Nat.cast_sub hb3.1
        have hp1r : (a1 : ℝ) + a2 + a3 = b1 + b2 + b3 := by exact_mod_cast hp1
        linarith
      simp only [c2]; push_cast
      linear_combination (Real.sqrt (m + 1) - Real.sqrt m) * hsu
    have hc2_ne : c2 ≠ 0 := by intro h0; apply hne; rw [hΔ2, h0]; simp
    have hc2_ge1 : (1 : ℝ) ≤ |(c2 : ℝ)| := by exact_mod_cast Int.one_le_abs hc2_ne
    have hlb := (k2_narrow_window_upper_sharp m hm).1
    rw [hΔ2, abs_mul, abs_of_pos (lt_of_lt_of_le (by positivity) hlb)]
    have hstep : 1 / (4 * ((m + 2 : ℕ) : ℝ) * Real.sqrt (m + 2)) ≤
        |(c2 : ℝ)| * (2 * Real.sqrt (m + 1) - Real.sqrt m - Real.sqrt (m + 2)) :=
      le_trans hlb (le_mul_of_one_le_left (le_of_lt (lt_of_lt_of_le (by positivity) hlb)) hc2_ge1)
    refine le_trans ?_ hstep
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hn10 : (10 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 10 ≤ m + 2)
    have hrt_pos : 0 < Real.sqrt (m + 2) := Real.sqrt_pos.mpr (by positivity)
    have h1 : 3 * ((m + 2 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_right (by linarith : (3 : ℝ) ≤ ((m + 2 : ℕ) : ℝ)) (by positivity : 0 ≤ ((m + 2 : ℕ) : ℝ))
      linarith [show ((m + 2 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) ^ 2 by ring]
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hrt_pos)
    rw [Nat.cast_ofNat]
    linarith
  -- Now `L ≥ 3`, hence `m ≥ L³ ≥ 27 ≥ 12`! Apply order-2 Taylor helper lemma:
  have hL3_ge : 3 ≤ L := by omega
  have hm27 : 27 ≤ m := by
    have : 3 ^ 3 ≤ L ^ 3 := Nat.pow_le_pow_left hL3_ge 3
    omega
  exact k3_narrow_window_ord2_case m L a1 a2 a3 b1 b2 b3 hm27 hL3 ha1 ha2 ha3 hb1 hb2 hb3 hp1 hp2

end SSRK3
