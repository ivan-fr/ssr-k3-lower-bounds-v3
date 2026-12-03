import SSRK3.NormAndDegeneracy
import SSRK3.PureCertS2
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Order.IntermediateValue

set_option maxHeartbeats 800000

namespace SSRK3

private lemma mul2_le {a b c d : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 ≤ c) (hcd : c ≤ d) :
    a * c ≤ b * d :=
  mul_le_mul hab hcd hc (le_trans ha hab)

private lemma mul5_le {x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 : ℝ}
    (h1 : 0 ≤ x1) (h1' : x1 ≤ y1) (h2 : 0 ≤ x2) (h2' : x2 ≤ y2)
    (h3 : 0 ≤ x3) (h3' : x3 ≤ y3) (h4 : 0 ≤ x4) (h4' : x4 ≤ y4)
    (h5 : 0 ≤ x5) (h5' : x5 ≤ y5) :
    x1 * x2 * x3 * x4 * x5 ≤ y1 * y2 * y3 * y4 * y5 := by
  have p2 := mul2_le h1 h1' h2 h2'
  have p3 := mul2_le (mul_nonneg h1 h2) p2 h3 h3'
  have p4 := mul2_le (mul_nonneg (mul_nonneg h1 h2) h3) p3 h4 h4'
  exact mul2_le (mul_nonneg (mul_nonneg (mul_nonneg h1 h2) h3) h4) p4 h5 h5'

private lemma mul8_le {x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 x6 y6 x7 y7 x8 y8 : ℝ}
    (h1 : 0 ≤ x1) (h1' : x1 ≤ y1) (h2 : 0 ≤ x2) (h2' : x2 ≤ y2)
    (h3 : 0 ≤ x3) (h3' : x3 ≤ y3) (h4 : 0 ≤ x4) (h4' : x4 ≤ y4)
    (h5 : 0 ≤ x5) (h5' : x5 ≤ y5) (h6 : 0 ≤ x6) (h6' : x6 ≤ y6)
    (h7 : 0 ≤ x7) (h7' : x7 ≤ y7) (h8 : 0 ≤ x8) (h8' : x8 ≤ y8) :
    x1 * x2 * x3 * x4 * x5 * x6 * x7 * x8 ≤ y1 * y2 * y3 * y4 * y5 * y6 * y7 * y8 := by
  have p5 := mul5_le h1 h1' h2 h2' h3 h3' h4 h4' h5 h5'
  have n5 : 0 ≤ x1 * x2 * x3 * x4 * x5 := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h1 h2) h3) h4) h5
  have p6 := mul2_le n5 p5 h6 h6'
  have p7 := mul2_le (mul_nonneg n5 h6) p6 h7 h7'
  exact mul2_le (mul_nonneg (mul_nonneg n5 h6) h7) p7 h8 h8'

private lemma quad_diff_nn {X Y : ℝ} (hX : 2 ≤ X) (hY0 : 0 ≤ Y) (hY1 : Y ≤ 1) :
    0 ≤ 2 * X^2 / 9 - Y^2 / 6 := by nlinarith

private lemma prod2_small_assoc (k a b c d e : ℝ) :
    k * a * b * c * d * e = k * (a * b * c * d * e) := by ring

/-- The 15-factor normalized conjugate product Φ₃(u, v) = (A0 + B0) ∏_{(i,j) ≠ (0,0)} |A_i² - B_j²|. -/
noncomputable def Phi3 (u1 u2 u3 v1 v2 v3 : ℝ) : ℝ :=
  let a0 := (A0 u1 u2 u3)^2; let a1 := (A1 u1 u2 u3)^2
  let a2 := (A2 u1 u2 u3)^2; let a3 := (A3 u1 u2 u3)^2
  let b0 := (A0 v1 v2 v3)^2; let b1 := (A1 v1 v2 v3)^2
  let b2 := (A2 v1 v2 v3)^2; let b3 := (A3 v1 v2 v3)^2
  (A0 u1 u2 u3 + A0 v1 v2 v3) *
  (|a1 - b0| * |a2 - b0| * |a3 - b0|) *
  (|a0 - b1| * |a1 - b1| * |a2 - b1| * |a3 - b1|) *
  (|a0 - b2| * |a1 - b2| * |a2 - b2| * |a3 - b2|) *
  (|a0 - b3| * |a1 - b3| * |a2 - b3| * |a3 - b3|)

theorem Phi3_nonneg (u1 u2 u3 v1 v2 v3 : ℝ) (h0 : 0 ≤ A0 u1 u2 u3 + A0 v1 v2 v3) :
    0 ≤ Phi3 u1 u2 u3 v1 v2 v3 := by
  unfold Phi3
  positivity

/-- Fundamental relation: |M3_real(u, v)| = |A0(u) - A0(v)| * Φ₃(u, v) when A0(u) + A0(v) ≥ 0. -/
theorem abs_M3_real_eq (u1 u2 u3 v1 v2 v3 : ℝ) (h0 : 0 ≤ A0 u1 u2 u3 + A0 v1 v2 v3) :
    |M3_real u1 u2 u3 v1 v2 v3| = |A0 u1 u2 u3 - A0 v1 v2 v3| * Phi3 u1 u2 u3 v1 v2 v3 := by
  unfold M3_real Phi3
  simp only [abs_mul]
  have hsq : |(A0 u1 u2 u3)^2 - (A0 v1 v2 v3)^2| =
      |A0 u1 u2 u3 - A0 v1 v2 v3| * (A0 u1 u2 u3 + A0 v1 v2 v3) := by
    rw [show (A0 u1 u2 u3)^2 - (A0 v1 v2 v3)^2 =
        (A0 u1 u2 u3 - A0 v1 v2 v3) * (A0 u1 u2 u3 + A0 v1 v2 v3) by ring]
    rw [abs_mul, abs_of_nonneg h0]
  rw [hsq]
  ring

/-- Homogeneity of degree 31: Φ₃(c u, c v) = c³¹ Φ₃(u, v) for c ≥ 0. -/
theorem Phi3_scale (c u1 u2 u3 v1 v2 v3 : ℝ) (hc : 0 ≤ c) :
    Phi3 (c * u1) (c * u2) (c * u3) (c * v1) (c * v2) (c * v3) =
    c ^ 31 * Phi3 u1 u2 u3 v1 v2 v3 := by
  unfold Phi3 A0 A1 A2 A3
  have hsc : ∀ x y : ℝ, |(c * x)^2 - (c * y)^2| = c^2 * |x^2 - y^2| := by
    intro x y
    rw [show (c * x)^2 - (c * y)^2 = c^2 * (x^2 - y^2) by ring, abs_mul, abs_of_nonneg (sq_nonneg c)]
  have h1 : c * u1 + c * u2 + c * u3 = c * (u1 + u2 + u3) := by ring
  have h2 : c * u1 + c * u2 - c * u3 = c * (u1 + u2 - u3) := by ring
  have h3 : c * u1 - c * u2 + c * u3 = c * (u1 - u2 + u3) := by ring
  have h4 : c * u1 - c * u2 - c * u3 = c * (u1 - u2 - u3) := by ring
  have h5 : c * v1 + c * v2 + c * v3 = c * (v1 + v2 + v3) := by ring
  have h6 : c * v1 + c * v2 - c * v3 = c * (v1 + v2 - v3) := by ring
  have h7 : c * v1 - c * v2 + c * v3 = c * (v1 - v2 + v3) := by ring
  have h8 : c * v1 - c * v2 - c * v3 = c * (v1 - v2 - v3) := by ring
  rw [h1, h2, h3, h4, h5, h6, h7, h8]
  simp only [hsc]
  ring

/-- Symmetry u ↔ v of Φ₃. -/
theorem Phi3_swap (u1 u2 u3 v1 v2 v3 : ℝ) :
    Phi3 u1 u2 u3 v1 v2 v3 = Phi3 v1 v2 v3 u1 u2 u3 := by
  unfold Phi3
  simp only [abs_sub_comm]
  ring

/-- Coordinate permutation invariance in u. -/
theorem Phi3_swap_u12 (u1 u2 u3 v1 v2 v3 : ℝ) :
    Phi3 u1 u2 u3 v1 v2 v3 = Phi3 u2 u1 u3 v1 v2 v3 := by
  unfold Phi3 A0 A1 A2 A3
  have h1 : (u2 + u1 + u3) = (u1 + u2 + u3) := by ring
  have h2 : (u2 + u1 - u3) = (u1 + u2 - u3) := by ring
  have h3 : (u2 - u1 + u3)^2 = (u1 - u2 - u3)^2 := by ring
  have h4 : (u2 - u1 - u3)^2 = (u1 - u2 + u3)^2 := by ring
  rw [h1, h2, h3, h4]; ring

theorem Phi3_swap_u23 (u1 u2 u3 v1 v2 v3 : ℝ) :
    Phi3 u1 u2 u3 v1 v2 v3 = Phi3 u1 u3 u2 v1 v2 v3 := by
  unfold Phi3 A0 A1 A2 A3
  have h1 : (u1 + u3 + u2) = (u1 + u2 + u3) := by ring
  have h2 : (u1 + u3 - u2) = (u1 - u2 + u3) := by ring
  have h3 : (u1 - u3 + u2) = (u1 + u2 - u3) := by ring
  have h4 : (u1 - u3 - u2) = (u1 - u2 - u3) := by ring
  rw [h1, h2, h3, h4]; ring

/-- Helper: any triple (x1, x2, x3) can be sorted into y1 ≤ y2 ≤ y3 with equal sum and Φ₃ preserved. -/
theorem exists_sorted_u (u1 u2 u3 v1 v2 v3 : ℝ) (h1 : 0 ≤ u1) (h1' : u1 ≤ 1)
    (h2 : 0 ≤ u2) (h2' : u2 ≤ 1) (h3 : 0 ≤ u3) (h3' : u3 ≤ 1) :
    ∃ a b c : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ c ∧ c ≤ 1 ∧
      a + b + c = u1 + u2 + u3 ∧ Phi3 a b c v1 v2 v3 = Phi3 u1 u2 u3 v1 v2 v3 := by
  by_cases h12 : u1 ≤ u2
  · by_cases h23 : u2 ≤ u3
    · exact ⟨u1, u2, u3, h1, h12, h23, h3', rfl, rfl⟩
    · by_cases h13 : u1 ≤ u3
      · refine ⟨u1, u3, u2, h1, h13, le_of_not_ge h23, h2', by ring, ?_⟩
        exact (Phi3_swap_u23 u1 u2 u3 v1 v2 v3).symm
      · refine ⟨u3, u1, u2, h3, le_of_not_ge h13, h12, h2', by ring, ?_⟩
        rw [Phi3_swap_u12 u3 u1 u2, ← Phi3_swap_u23 u1 u2 u3]
  · by_cases h13 : u1 ≤ u3
    · refine ⟨u2, u1, u3, h2, le_of_not_ge h12, h13, h3', by ring, ?_⟩
      exact (Phi3_swap_u12 u1 u2 u3 v1 v2 v3).symm
    · by_cases h23 : u2 ≤ u3
      · refine ⟨u2, u3, u1, h2, h23, le_of_not_ge h13, h1', by ring, ?_⟩
        rw [← Phi3_swap_u23 u2 u1 u3, ← Phi3_swap_u12 u1 u2 u3]
      · refine ⟨u3, u2, u1, h3, le_of_not_ge h23, le_of_not_ge h12, h1', by ring, ?_⟩
        rw [Phi3_swap_u12 u3 u2 u1, Phi3_swap_u23 u2 u3 u1, ← Phi3_swap_u12 u1 u2 u3]

/-- Exact (t, r) algebraic collapse of Φ₃ when S = u1+u2+u3 = v1+v2+v3 ≥ 0:
    setting t_i = u_i(S - u_i) and r_j = v_j(S - v_j),
    Φ₃(u, v) = 2³¹ · S · (t1 t2 t3) (r1 r2 r3) ∏_{i,j} |t_i - r_j|. -/
theorem Phi3_eq_tr_prod (u1 u2 u3 v1 v2 v3 : ℝ)
    (hS : u1 + u2 + u3 = v1 + v2 + v3)
    (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2) (hu3 : 0 ≤ u3)
    (hv1 : 0 ≤ v1) (hv2 : 0 ≤ v2) (hv3 : 0 ≤ v3) :
    let S := u1 + u2 + u3
    let t1 := u1 * (S - u1); let t2 := u2 * (S - u2); let t3 := u3 * (S - u3)
    let r1 := v1 * (S - v1); let r2 := v2 * (S - v2); let r3 := v3 * (S - v3)
    Phi3 u1 u2 u3 v1 v2 v3 =
    (2 : ℝ)^31 * S * (t1 * t2 * t3) * (r1 * r2 * r3) *
    (|t1 - r1| * |t1 - r2| * |t1 - r3|) *
    (|t2 - r1| * |t2 - r2| * |t2 - r3|) *
    (|t3 - r1| * |t3 - r2| * |t3 - r3|) := by
  dsimp only
  set S := u1 + u2 + u3
  have ht1 : 0 ≤ u1 * (S - u1) := by nlinarith
  have ht2 : 0 ≤ u2 * (S - u2) := by nlinarith
  have ht3 : 0 ≤ u3 * (S - u3) := by nlinarith
  have hr1 : 0 ≤ v1 * (S - v1) := by nlinarith
  have hr2 : 0 ≤ v2 * (S - v2) := by nlinarith
  have hr3 : 0 ≤ v3 * (S - v3) := by nlinarith
  unfold Phi3 A0 A1 A2 A3
  dsimp only
  have eA0 : u1 + u2 + u3 = S := rfl
  have eB0 : v1 + v2 + v3 = S := hS.symm
  have eA1 : u1 + u2 - u3 = S - 2*u3 := by simp only [S]; ring
  have eA2 : u1 - u2 + u3 = S - 2*u2 := by simp only [S]; ring
  have eA3 : (u1 - u2 - u3)^2 = (S - 2*u1)^2 := by simp only [S]; ring
  have eB1 : v1 + v2 - v3 = S - 2*v3 := by linarith
  have eB2 : v1 - v2 + v3 = S - 2*v2 := by linarith
  have eB3 : (v1 - v2 - v3)^2 = (S - 2*v1)^2 := by
    have : v1 - v2 - v3 = -(S - 2*v1) := by linarith
    rw [this]; ring
  rw [eA0, eB0, eA1, eA2, eA3, eB1, eB2, eB3]
  have hS_sq : ∀ x : ℝ, 0 ≤ x * (S - x) → |(S - 2*x)^2 - S^2| = 4 * (x * (S - x)) := by
    intro x hx
    rw [show (S - 2*x)^2 - S^2 = -(4 * (x * (S - x))) by ring, abs_neg, abs_of_nonneg (by linarith)]
  have hS_sq' : ∀ x : ℝ, 0 ≤ x * (S - x) → |S^2 - (S - 2*x)^2| = 4 * (x * (S - x)) := by
    intro x hx
    rw [show S^2 - (S - 2*x)^2 = 4 * (x * (S - x)) by ring, abs_of_nonneg (by linarith)]
  have hdiff : ∀ x y : ℝ, |(S - 2*x)^2 - (S - 2*y)^2| = 4 * |x*(S - x) - y*(S - y)| := by
    intro x y
    rw [show (S - 2*x)^2 - (S - 2*y)^2 = -(4 * (x*(S - x) - y*(S - y))) by ring,
        abs_neg, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4)]
  rw [hS_sq u3 ht3, hS_sq u2 ht2, hS_sq u1 ht1,
      hS_sq' v3 hr3, hS_sq' v2 hr2, hS_sq' v1 hr1,
      hdiff u3 v3, hdiff u2 v3, hdiff u1 v3,
      hdiff u3 v2, hdiff u2 v2, hdiff u1 v2,
      hdiff u3 v1, hdiff u2 v1, hdiff u1 v1]
  set t1 := u1*(S - u1); set t2 := u2*(S - u2); set t3 := u3*(S - u3)
  set r1 := v1*(S - v1); set r2 := v2*(S - v2); set r3 := v3*(S - v3)
  set d11 := |t1 - r1|; set d12 := |t1 - r2|; set d13 := |t1 - r3|
  set d21 := |t2 - r1|; set d22 := |t2 - r2|; set d23 := |t2 - r3|
  set d31 := |t3 - r1|; set d32 := |t3 - r2|; set d33 := |t3 - r3|
  ring

/-- Helper: t_i - r_j = (u_i - v_j)(S - u_i - v_j). -/
theorem tr_sub_factor (S u v : ℝ) :
    u * (S - u) - v * (S - v) = (u - v) * (S - u - v) := by
  ring

/-! ### Case 1: S ≤ 396/256 (1-Line Pure Algebraic Bound ≤ 2000 < 5800) -/

private theorem tr_cube_bound (t r M : ℝ) (ht0 : 0 ≤ t) (htM : t ≤ M)
    (hr0 : 0 ≤ r) (hrM : r ≤ M) :
    t * r * |t - r|^3 ≤ (27 / 256 : ℝ) * M^5 := by
  have h1 : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ M → a * b * (b - a)^3 ≤ (27 / 256 : ℝ) * M^5 := by
    intro a b ha hab hbM
    have hstep1 : a * b * (b - a)^3 ≤ a * M * (M - a)^3 := by
      have hba : 0 ≤ b - a := by linarith
      have hMa : 0 ≤ M - a := by linarith
      have hpow : (b - a)^3 ≤ (M - a)^3 := pow_le_pow_left₀ hba (by linarith) 3
      have hba3 : 0 ≤ (b - a)^3 := pow_nonneg hba 3
      have haM : 0 ≤ a * M := mul_nonneg ha (by linarith)
      calc a * b * (b - a)^3 ≤ a * M * (b - a)^3 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbM ha) hba3
        _ ≤ a * M * (M - a)^3 := mul_le_mul_of_nonneg_left hpow haM
    have hstep2 : a * M * (M - a)^3 ≤ (27 / 256 : ℝ) * M^5 := by
      have hM : 0 ≤ M := by linarith
      have hsos : (27 / 256 : ℝ) * M^5 - a * M * (M - a)^3 =
          (1 / 256 : ℝ) * M * (4*a - M)^2 * ((4*a - 5*M)^2 + 2*M^2) := by ring
      have hnn : 0 ≤ (1 / 256 : ℝ) * M * (4*a - M)^2 * ((4*a - 5*M)^2 + 2*M^2) := by positivity
      linarith
    linarith
  by_cases htr : t ≤ r
  · rw [abs_of_nonpos (by linarith), show -(t - r) = r - t by ring]
    exact h1 t r ht0 htr hrM
  · rw [abs_of_pos (by linarith)]
    have := h1 r t hr0 (le_of_not_ge htr) htM
    have heq : t * r * (t - r)^3 = r * t * (t - r)^3 := by ring
    linarith

theorem Phi3_le_small_S (u1 u2 u3 v1 v2 v3 : ℝ)
    (hS : u1 + u2 + u3 = v1 + v2 + v3)
    (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2) (hu3 : 0 ≤ u3)
    (hv1 : 0 ≤ v1) (hv2 : 0 ≤ v2) (hv3 : 0 ≤ v3)
    (hS_le : u1 + u2 + u3 ≤ 396 / 256) :
    Phi3 u1 u2 u3 v1 v2 v3 ≤ 5800 := by
  rw [Phi3_eq_tr_prod u1 u2 u3 v1 v2 v3 hS hu1 hu2 hu3 hv1 hv2 hv3]
  set S := u1 + u2 + u3
  set M := S^2 / 4
  have hS0 : 0 ≤ S := by linarith
  have ht : ∀ x : ℝ, 0 ≤ x → x ≤ S → 0 ≤ x*(S - x) ∧ x*(S - x) ≤ M := by
    intro x hx hxS
    refine ⟨by nlinarith, ?_⟩
    have : M - x*(S - x) = (x - S/2)^2 := by simp only [M]; ring
    nlinarith [sq_nonneg (x - S/2)]
  have ht1 := ht u1 hu1 (by linarith)
  have ht2 := ht u2 hu2 (by linarith)
  have ht3 := ht u3 hu3 (by linarith)
  have hr1 := ht v1 hv1 (by linarith)
  have hr2 := ht v2 hv2 (by linarith)
  have hr3 := ht v3 hv3 (by linarith)
  set t1 := u1*(S - u1); set t2 := u2*(S - u2); set t3 := u3*(S - u3)
  set r1 := v1*(S - v1); set r2 := v2*(S - v2); set r3 := v3*(S - v3)
  set P := (t1*t2*t3) * (r1*r2*r3) *
    (|t1 - r1| * |t1 - r2| * |t1 - r3|) *
    (|t2 - r1| * |t2 - r2| * |t2 - r3|) *
    (|t3 - r1| * |t3 - r2| * |t3 - r3|)
  have hP0 : 0 ≤ P := by
    simp only [P]
    have := ht1.1; have := ht2.1; have := ht3.1
    have := hr1.1; have := hr2.1; have := hr3.1
    positivity
  have hP3 : P^3 ≤ ((27/256 : ℝ)^3 * M^15)^3 := by
    set d11 := |t1 - r1|; set d12 := |t1 - r2|; set d13 := |t1 - r3|
    set d21 := |t2 - r1|; set d22 := |t2 - r2|; set d23 := |t2 - r3|
    set d31 := |t3 - r1|; set d32 := |t3 - r2|; set d33 := |t3 - r3|
    have hfac : P^3 =
        (t1*r1*d11^3) * (t1*r2*d12^3) * (t1*r3*d13^3) *
        (t2*r1*d21^3) * (t2*r2*d22^3) * (t2*r3*d23^3) *
        (t3*r1*d31^3) * (t3*r2*d32^3) * (t3*r3*d33^3) := by
      have halg : ∀ a1 a2 a3 b1 b2 b3 x11 x12 x13 x21 x22 x23 x31 x32 x33 : ℝ,
          ((a1*a2*a3) * (b1*b2*b3) * (x11*x12*x13) * (x21*x22*x23) * (x31*x32*x33))^3 =
          (a1*b1*x11^3) * (a1*b2*x12^3) * (a1*b3*x13^3) *
          (a2*b1*x21^3) * (a2*b2*x22^3) * (a2*b3*x23^3) *
          (a3*b1*x31^3) * (a3*b2*x32^3) * (a3*b3*x33^3) := by intros; ring
      exact halg t1 t2 t3 r1 r2 r3 d11 d12 d13 d21 d22 d23 d31 d32 d33
    rw [hfac]
    have b11 := tr_cube_bound t1 r1 M ht1.1 ht1.2 hr1.1 hr1.2
    have b12 := tr_cube_bound t1 r2 M ht1.1 ht1.2 hr2.1 hr2.2
    have b13 := tr_cube_bound t1 r3 M ht1.1 ht1.2 hr3.1 hr3.2
    have b21 := tr_cube_bound t2 r1 M ht2.1 ht2.2 hr1.1 hr1.2
    have b22 := tr_cube_bound t2 r2 M ht2.1 ht2.2 hr2.1 hr2.2
    have b23 := tr_cube_bound t2 r3 M ht2.1 ht2.2 hr3.1 hr3.2
    have b31 := tr_cube_bound t3 r1 M ht3.1 ht3.2 hr1.1 hr1.2
    have b32 := tr_cube_bound t3 r2 M ht3.1 ht3.2 hr2.1 hr2.2
    have b33 := tr_cube_bound t3 r3 M ht3.1 ht3.2 hr3.1 hr3.2
    have hB : ((27/256 : ℝ)^3 * M^15)^3 = ((27/256 : ℝ) * M^5)^9 :=
      (fun X : ℝ => by ring : ∀ X : ℝ, ((27/256 : ℝ)^3 * X^15)^3 = ((27/256 : ℝ) * X^5)^9) M
    rw [hB]
    have nn : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ a * b * |a - b|^3 := by
      intro a b ha hb; positivity
    have m9 : ∀ x1 x2 x3 x4 x5 x6 x7 x8 x9 B : ℝ,
        0 ≤ x1 → x1 ≤ B → 0 ≤ x2 → x2 ≤ B → 0 ≤ x3 → x3 ≤ B →
        0 ≤ x4 → x4 ≤ B → 0 ≤ x5 → x5 ≤ B → 0 ≤ x6 → x6 ≤ B →
        0 ≤ x7 → x7 ≤ B → 0 ≤ x8 → x8 ≤ B → 0 ≤ x9 → x9 ≤ B →
        x1 * x2 * x3 * x4 * x5 * x6 * x7 * x8 * x9 ≤ B^9 := by
      intro x1 x2 x3 x4 x5 x6 x7 x8 x9 B h1 h1' h2 h2' h3 h3' h4 h4' h5 h5' h6 h6' h7 h7' h8 h8' h9 h9'
      have hB0 : 0 ≤ B := le_trans h1 h1'
      calc x1*x2*x3*x4*x5*x6*x7*x8*x9
          ≤ B*B*B*B*B*B*B*B*B := by gcongr
        _ = B^9 := by ring
    exact m9 _ _ _ _ _ _ _ _ _ _
      (nn _ _ ht1.1 hr1.1) b11 (nn _ _ ht1.1 hr2.1) b12 (nn _ _ ht1.1 hr3.1) b13
      (nn _ _ ht2.1 hr1.1) b21 (nn _ _ ht2.1 hr2.1) b22 (nn _ _ ht2.1 hr3.1) b23
      (nn _ _ ht3.1 hr1.1) b31 (nn _ _ ht3.1 hr2.1) b32 (nn _ _ ht3.1 hr3.1) b33
  have hP_le : P ≤ (27/256 : ℝ)^3 * M^15 := by
    by_contra hlt
    push Not at hlt
    have hM0 : 0 ≤ M := by positivity
    have hR0 : 0 ≤ (27/256 : ℝ)^3 * M^15 := by positivity
    have hlt3 : ((27/256 : ℝ)^3 * M^15)^3 < P^3 := pow_lt_pow_left₀ hlt hR0 (by norm_num)
    exact not_lt_of_ge hP3 hlt3
  have hM_le : M ≤ (396 / 256 : ℝ)^2 / 4 := by
    simp only [M]; gcongr
  have hM15 : M^15 ≤ ((396 / 256 : ℝ)^2 / 4)^15 := pow_le_pow_left₀ (by positivity) hM_le 15
  calc (2:ℝ)^31 * S * (t1*t2*t3) * (r1*r2*r3) *
        (|t1 - r1| * |t1 - r2| * |t1 - r3|) *
        (|t2 - r1| * |t2 - r2| * |t2 - r3|) *
        (|t3 - r1| * |t3 - r2| * |t3 - r3|)
      = (2:ℝ)^31 * S * P := prod2_small_assoc ((2:ℝ)^31 * S) _ _ _ _ _
    _ ≤ (2:ℝ)^31 * (396/256) * ((27/256 : ℝ)^3 * ((396/256 : ℝ)^2 / 4)^15) := by
        have hP_le' : P ≤ (27/256 : ℝ)^3 * ((396/256 : ℝ)^2 / 4)^15 :=
          le_trans hP_le (mul_le_mul_of_nonneg_left hM15 (by norm_num))
        have hSP : S * P ≤ (396/256) * ((27/256 : ℝ)^3 * ((396/256 : ℝ)^2 / 4)^15) :=
          mul_le_mul hS_le hP_le' hP0 (by norm_num)
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_left hSP (by positivity)
    _ ≤ 5800 := by norm_num

/-! ### Case 2: S ∈ [396/256, 2] (Soundness of PureCertS2: 1,047 Exact-Int Leaves) -/

private def memIv (x : ℝ) (iv : PureCertS2.Iv) : Prop :=
  (iv.1 : ℝ) ≤ x ∧ x ≤ (iv.2 : ℝ)

private lemma memIv_add {x y : ℝ} {a b : PureCertS2.Iv} (hx : memIv x a) (hy : memIv y b) :
    memIv (x + y) (PureCertS2.ivAdd a b) := by
  simp only [memIv, PureCertS2.ivAdd, Int.cast_add] at hx hy ⊢
  constructor <;> linarith

private lemma memIv_sub {x y : ℝ} {a b : PureCertS2.Iv} (hx : memIv x a) (hy : memIv y b) :
    memIv (x - y) (PureCertS2.ivSub a b) := by
  simp only [memIv, PureCertS2.ivSub, Int.cast_sub] at hx hy ⊢
  constructor <;> linarith

private lemma memIv_mul {x y : ℝ} {a b : PureCertS2.Iv} (hx : memIv x a) (hy : memIv y b) :
    memIv (x * y) (PureCertS2.ivMul a b) := by
  rcases hx with ⟨hx1, hx2⟩
  rcases hy with ⟨hy1, hy2⟩
  simp only [memIv, PureCertS2.ivMul, Int.cast_min, Int.cast_max, Int.cast_mul]
  have hlin : ∀ (u l r c : ℝ), l ≤ u → u ≤ r → min (l * c) (r * c) ≤ u * c ∧ u * c ≤ max (l * c) (r * c) := by
    intro u l r c h1 h2
    by_cases hc : 0 ≤ c
    · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_right h1 hc),
             le_trans (mul_le_mul_of_nonneg_right h2 hc) (le_max_right _ _)⟩
    · have hcn : c ≤ 0 := le_of_not_ge hc
      exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_right h2 hcn),
             le_trans (mul_le_mul_of_nonpos_right h1 hcn) (le_max_left _ _)⟩
  have hxy := hlin x a.1 a.2 y hx1 hx2
  have ha1 := hlin y b.1 b.2 a.1 hy1 hy2
  have ha2 := hlin y b.1 b.2 a.2 hy1 hy2
  rw [mul_comm y (a.1 : ℝ), mul_comm (b.1 : ℝ) (a.1 : ℝ), mul_comm (b.2 : ℝ) (a.1 : ℝ)] at ha1
  rw [mul_comm y (a.2 : ℝ), mul_comm (b.1 : ℝ) (a.2 : ℝ), mul_comm (b.2 : ℝ) (a.2 : ℝ)] at ha2
  exact ⟨le_trans (min_le_min ha1.1 ha2.1) hxy.1, le_trans hxy.2 (max_le_max ha1.2 ha2.2)⟩

private lemma abs_le_ivAbsMax {x : ℝ} {a : PureCertS2.Iv} (hx : memIv x a) :
    |x| ≤ (PureCertS2.ivAbsMax a : ℝ) := by
  rcases hx with ⟨hx1, hx2⟩
  simp only [PureCertS2.ivAbsMax, Int.cast_max]
  have habs_int : ∀ k : ℤ, -(Int.ofNat k.natAbs : ℝ) ≤ (k : ℝ) ∧ (k : ℝ) ≤ (Int.ofNat k.natAbs : ℝ) := by
    intro k
    cases k with
    | ofNat m => simp
    | negSucc m => simp; linarith
  rw [abs_le]
  exact ⟨le_trans (neg_le_neg (le_max_left _ _)) (le_trans (habs_int a.1).1 hx1),
         le_trans hx2 (le_trans (habs_int a.2).2 (le_max_right _ _))⟩

private lemma checkLeaf_sound (v1I v2I u1I u2I : PureCertS2.Iv)
    (v1 v2 u1 u2 u3 : ℝ)
    (hv1 : memIv v1 v1I) (hv2 : memIv v2 v2I) (hu1 : memIv u1 u1I) (hu2 : memIv u2 u2I)
    (hv12 : v1 ≤ v2) (hv2_le : v2 ≤ 256) (hv1_nn : 0 ≤ v1)
    (hu1_nn : 0 ≤ u1) (hu12 : u1 ≤ u2) (hu23 : u2 ≤ u3) (hu3_le : u3 ≤ 256)
    (hsum : u1 + u2 + u3 = v1 + v2 + 256)
    (hSlo : (396 : ℝ) ≤ v1 + v2 + 256) (hShi : v1 + v2 + 256 ≤ 512)
    (hok : PureCertS2.checkLeaf v1I v2I u1I u2I = true) :
    Phi3 (u1 / 256) (u2 / 256) (u3 / 256) (v1 / 256) (v2 / 256) 1 ≤ 5800 := by
  unfold PureCertS2.checkLeaf at hok
  have hnot1 : ¬(v1I.1 > v2I.2) := by
    intro h; have : (v2I.2 : ℝ) < (v1I.1 : ℝ) := by exact_mod_cast h
    linarith [hv1.1, hv2.2]
  have hnot2 : ¬(u1I.1 > u2I.2) := by
    intro h; have : (u2I.2 : ℝ) < (u1I.1 : ℝ) := by exact_mod_cast h
    linarith [hu1.1, hu2.2]
  simp only [show (v1I.1 > v2I.2 || u1I.1 > u2I.2) = false by
    simp [Bool.or_eq_false_iff, decide_eq_false_iff_not, hnot1, hnot2], Bool.false_eq_true, ↓reduceIte] at hok
  set s1 : ℤ := v1I.1 + v2I.1 + PureCertS2.scale
  set s2 : ℤ := v1I.2 + v2I.2 + PureCertS2.scale
  have hnot3 : ¬(s2 < PureCertS2.sLo) := by
    intro h; have : (s2 : ℝ) < 396 := by exact_mod_cast h
    have : (s2 : ℝ) = (v1I.2 : ℝ) + v2I.2 + 256 := by simp [s2, PureCertS2.scale]
    linarith [hv1.2, hv2.2]
  have hnot4 : ¬(s1 > PureCertS2.sHi) := by
    intro h; have : (512 : ℝ) < (s1 : ℝ) := by exact_mod_cast h
    have : (s1 : ℝ) = (v1I.1 : ℝ) + v2I.1 + 256 := by simp [s1, PureCertS2.scale]
    linarith [hv1.1, hv2.1]
  simp only [show (s2 < PureCertS2.sLo || s1 > PureCertS2.sHi) = false by
    simp [Bool.or_eq_false_iff, decide_eq_false_iff_not, hnot3, hnot4], Bool.false_eq_true, ↓reduceIte] at hok
  set SI : PureCertS2.Iv := (max s1 PureCertS2.sLo, min s2 PureCertS2.sHi)
  set S : ℝ := u1 + u2 + u3
  have hmemS : memIv S SI := by
    refine ⟨?_, ?_⟩
    · simp only [SI, Int.cast_max]; exact max_le (by simp [s1, PureCertS2.scale]; linarith [hv1.1, hv2.1]) (by simp [PureCertS2.sLo]; linarith)
    · simp only [SI, Int.cast_min]; exact le_min (by simp [s2, PureCertS2.scale]; linarith [hv1.2, hv2.2]) (by simp [PureCertS2.sHi]; linarith)
  set u3Lo : ℤ := SI.1 - u1I.2 - u2I.2
  set u3Hi : ℤ := SI.2 - u1I.1 - u2I.1
  have hu3Lo_le : (u3Lo : ℝ) ≤ u3 := by
    simp only [u3Lo, Int.cast_sub]; linarith [hmemS.1, hu1.2, hu2.2]
  have hu3Hi_ge : u3 ≤ (u3Hi : ℝ) := by
    simp only [u3Hi, Int.cast_sub]; linarith [hmemS.2, hu1.1, hu2.1]
  have hnot5 : ¬(u3Hi < u2I.1) := by
    intro h; have : (u3Hi : ℝ) < (u2I.1 : ℝ) := by exact_mod_cast h
    linarith [hu2.1]
  have hnot6 : ¬(u3Lo > PureCertS2.scale) := by
    intro h; have : (256 : ℝ) < (u3Lo : ℝ) := by exact_mod_cast h
    linarith
  have hnot7 : ¬(u3Hi < 0) := by
    intro h; have : (u3Hi : ℝ) < 0 := by exact_mod_cast h
    linarith
  simp only [show (u3Hi < u2I.1 || u3Lo > PureCertS2.scale || u3Hi < 0) = false by
    simp [Bool.or_eq_false_iff, decide_eq_false_iff_not, hnot5, hnot6, hnot7], Bool.false_eq_true, ↓reduceIte] at hok
  set u3I : PureCertS2.Iv := (max (max u3Lo u2I.1) 0, min u3Hi PureCertS2.scale)
  have hu3 : memIv u3 u3I := by
    refine ⟨?_, ?_⟩
    · simp only [u3I, Int.cast_max, Int.cast_zero]
      exact max_le (max_le hu3Lo_le (le_trans hu2.1 hu23)) (by linarith)
    · simp only [u3I, Int.cast_min]
      exact le_min hu3Hi_ge (by simp [PureCertS2.scale]; exact hu3_le)
  set v3I : PureCertS2.Iv := (PureCertS2.scale, PureCertS2.scale)
  have hv3 : memIv (256 : ℝ) v3I := by simp [memIv, v3I, PureCertS2.scale]
  set M : ℤ := (SI.2 * SI.2) / 4 + 1
  have hM_ge : S^2 / 4 ≤ (M : ℝ) := by
    have hS0 : 0 ≤ S := by linarith
    have hS_le : S ≤ (SI.2 : ℝ) := hmemS.2
    have hsq : S^2 ≤ (SI.2 : ℝ)^2 := by nlinarith
    have hdiv : ((SI.2 * SI.2 : ℤ) : ℝ) / 4 ≤ ((SI.2 * SI.2) / 4 + 1 : ℤ) := by
      have h1 : (SI.2 * SI.2) ≤ 4 * ((SI.2 * SI.2) / 4 + 1) := by omega
      have h1r : ((SI.2 * SI.2 : ℤ) : ℝ) ≤ (4 : ℝ) * (((SI.2 * SI.2) / 4 + 1 : ℤ) : ℝ) := by exact_mod_cast h1
      linarith
    have hsq2 : (SI.2 : ℝ)^2 = ((SI.2 * SI.2 : ℤ) : ℝ) := by push_cast; ring
    simp only [M]; linarith
  have hmkT : ∀ (x : ℝ) (xI : PureCertS2.Iv), memIv x xI → 0 ≤ x → x ≤ S →
      memIv (x * (S - x)) (max 0 (PureCertS2.ivMul xI (PureCertS2.ivSub SI xI)).1,
                           min M (PureCertS2.ivMul xI (PureCertS2.ivSub SI xI)).2) := by
    intro x xI hx hx0 hxS
    have hm := memIv_mul hx (memIv_sub hmemS hx)
    have hnn : 0 ≤ x * (S - x) := by nlinarith
    have hleM : x * (S - x) ≤ (M : ℝ) := by
      have : S^2 / 4 - x * (S - x) = (x - S / 2)^2 := by ring
      nlinarith [sq_nonneg (x - S / 2), hM_ge]
    refine ⟨?_, ?_⟩
    · simp only [Int.cast_max, Int.cast_zero]; exact max_le hnn hm.1
    · simp only [Int.cast_min]; exact le_min hleM hm.2
  have ht1 := hmkT u1 u1I hu1 hu1_nn (by linarith)
  have ht2 := hmkT u2 u2I hu2 (by linarith) (by linarith)
  have ht3 := hmkT u3 u3I hu3 (by linarith) (by linarith)
  have hr1 := hmkT v1 v1I hv1 hv1_nn (by linarith)
  have hr2 := hmkT v2 v2I hv2 (by linarith) (by linarith)
  have hr3 := hmkT 256 v3I hv3 (by norm_num) (by linarith)
  have hpair : ∀ (ui vj : ℝ) (uiI vjI tiI rjI : PureCertS2.Iv),
      memIv ui uiI → memIv vj vjI → memIv (ui*(S-ui)) tiI → memIv (vj*(S-vj)) rjI →
      |ui*(S-ui) - vj*(S-vj)| ≤
      ((min (PureCertS2.ivAbsMax (PureCertS2.ivSub tiI rjI))
            (PureCertS2.ivAbsMax (PureCertS2.ivSub uiI vjI) *
             PureCertS2.ivAbsMax (PureCertS2.ivSub SI (PureCertS2.ivAdd uiI vjI))) : ℤ) : ℝ) := by
    intro ui vj uiI vjI tiI rjI hui hvj hti hrj
    push_cast
    apply le_min
    · exact abs_le_ivAbsMax (memIv_sub hti hrj)
    · rw [tr_sub_factor, abs_mul, show S - ui - vj = S - (ui + vj) by ring]
      exact mul_le_mul (abs_le_ivAbsMax (memIv_sub hui hvj))
        (abs_le_ivAbsMax (memIv_sub hmemS (memIv_add hui hvj))) (abs_nonneg _)
        (le_trans (abs_nonneg _) (abs_le_ivAbsMax (memIv_sub hui hvj)))
  -- Unscale Phi3 by 256^31
  have hsc := Phi3_scale (1/256 : ℝ) u1 u2 u3 v1 v2 256 (by norm_num)
  have hphi_eq : Phi3 (u1/256) (u2/256) (u3/256) (v1/256) (v2/256) 1 =
      (1/256 : ℝ)^31 * Phi3 u1 u2 u3 v1 v2 256 := by
    convert hsc using 2 <;> ring
  rw [hphi_eq, Phi3_eq_tr_prod u1 u2 u3 v1 v2 256 hsum hu1_nn (by linarith) (by linarith) hv1_nn (by linarith) (by norm_num)]
  -- Compare product against integer ub ≤ targetI = 5800 * 256^31
  let mkT : PureCertS2.Iv → PureCertS2.Iv := fun x =>
    let p := PureCertS2.ivMul x (PureCertS2.ivSub SI x)
    (max 0 p.1, min M p.2)
  let t1I := mkT u1I; let t2I := mkT u2I; let t3I := mkT u3I
  let r1I := mkT v1I; let r2I := mkT v2I; let r3I := mkT v3I
  let pairUb : PureCertS2.Iv → PureCertS2.Iv → PureCertS2.Iv → PureCertS2.Iv → ℤ := fun ui vj ti rj =>
    min (PureCertS2.ivAbsMax (PureCertS2.ivSub ti rj))
        (PureCertS2.ivAbsMax (PureCertS2.ivSub ui vj) *
         PureCertS2.ivAbsMax (PureCertS2.ivSub SI (PureCertS2.ivAdd ui vj)))
  let ub : ℤ :=
    (2 ^ 31 : ℤ) * SI.2 *
    (t1I.2 * t2I.2 * t3I.2) * (r1I.2 * r2I.2 * r3I.2) *
    (pairUb u1I v1I t1I r1I * pairUb u1I v2I t1I r2I * pairUb u1I v3I t1I r3I) *
    (pairUb u2I v1I t2I r1I * pairUb u2I v2I t2I r2I * pairUb u2I v3I t2I r3I) *
    (pairUb u3I v1I t3I r1I * pairUb u3I v2I t3I r2I * pairUb u3I v3I t3I r3I)
  have hub_int : ub ≤ PureCertS2.targetI := of_decide_eq_true hok
  have hub_real : (ub : ℝ) ≤ (PureCertS2.targetI : ℝ) := by exact_mod_cast hub_int
  have hraw : (2:ℝ)^31 * S * (u1*(S-u1) * (u2*(S-u2)) * (u3*(S-u3))) *
      (v1*(S-v1) * (v2*(S-v2)) * (256*(S-256))) *
      (|u1*(S-u1) - v1*(S-v1)| * |u1*(S-u1) - v2*(S-v2)| * |u1*(S-u1) - 256*(S-256)|) *
      (|u2*(S-u2) - v1*(S-v1)| * |u2*(S-u2) - v2*(S-v2)| * |u2*(S-u2) - 256*(S-256)|) *
      (|u3*(S-u3) - v1*(S-v1)| * |u3*(S-u3) - v2*(S-v2)| * |u3*(S-u3) - 256*(S-256)|) ≤
      (5800 : ℝ) * (256 : ℝ)^31 := by
    have htarget : (PureCertS2.targetI : ℝ) = (5800 : ℝ) * (256 : ℝ)^31 := by
      simp [PureCertS2.targetI]; norm_num
    rw [← htarget]
    refine le_trans ?_ hub_real
    simp only [ub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    have hS_nn : 0 ≤ S := by linarith
    have ht1_nn : 0 ≤ u1*(S-u1) := by nlinarith
    have ht2_nn : 0 ≤ u2*(S-u2) := by nlinarith
    have ht3_nn : 0 ≤ u3*(S-u3) := by nlinarith
    have hr1_nn : 0 ≤ v1*(S-v1) := by nlinarith
    have hr2_nn : 0 ≤ v2*(S-v2) := by nlinarith
    have hr3_nn : 0 ≤ 256*(S-256) := by nlinarith
    have hp11 : |u1*(S-u1) - v1*(S-v1)| ≤ (pairUb u1I v1I t1I r1I : ℝ) := hpair u1 v1 u1I v1I t1I r1I hu1 hv1 ht1 hr1
    have hp12 : |u1*(S-u1) - v2*(S-v2)| ≤ (pairUb u1I v2I t1I r2I : ℝ) := hpair u1 v2 u1I v2I t1I r2I hu1 hv2 ht1 hr2
    have hp13 : |u1*(S-u1) - 256*(S-256)| ≤ (pairUb u1I v3I t1I r3I : ℝ) := hpair u1 256 u1I v3I t1I r3I hu1 hv3 ht1 hr3
    have hp21 : |u2*(S-u2) - v1*(S-v1)| ≤ (pairUb u2I v1I t2I r1I : ℝ) := hpair u2 v1 u2I v1I t2I r1I hu2 hv1 ht2 hr1
    have hp22 : |u2*(S-u2) - v2*(S-v2)| ≤ (pairUb u2I v2I t2I r2I : ℝ) := hpair u2 v2 u2I v2I t2I r2I hu2 hv2 ht2 hr2
    have hp23 : |u2*(S-u2) - 256*(S-256)| ≤ (pairUb u2I v3I t2I r3I : ℝ) := hpair u2 256 u2I v3I t2I r3I hu2 hv3 ht2 hr3
    have hp31 : |u3*(S-u3) - v1*(S-v1)| ≤ (pairUb u3I v1I t3I r1I : ℝ) := hpair u3 v1 u3I v1I t3I r1I hu3 hv1 ht3 hr1
    have hp32 : |u3*(S-u3) - v2*(S-v2)| ≤ (pairUb u3I v2I t3I r2I : ℝ) := hpair u3 v2 u3I v2I t3I r2I hu3 hv2 ht3 hr2
    have hp33 : |u3*(S-u3) - 256*(S-256)| ≤ (pairUb u3I v3I t3I r3I : ℝ) := hpair u3 256 u3I v3I t3I r3I hu3 hv3 ht3 hr3
    have mul2 : ∀ {a b c d : ℝ}, 0 ≤ a → a ≤ b → 0 ≤ c → c ≤ d → a * c ≤ b * d :=
      fun ha hab hc hcd => mul_le_mul hab hcd hc (le_trans ha hab)
    have mul3 : ∀ {a1 b1 a2 b2 a3 b3 : ℝ}, 0 ≤ a1 → a1 ≤ b1 → 0 ≤ a2 → a2 ≤ b2 → 0 ≤ a3 → a3 ≤ b3 →
        a1 * a2 * a3 ≤ b1 * b2 * b3 := fun h1 h1' h2 h2' h3 h3' =>
      mul2 (mul_nonneg h1 h2) (mul2 h1 h1' h2 h2') h3 h3'
    have hT := mul3 ht1_nn ht1.2 ht2_nn ht2.2 ht3_nn ht3.2
    have hR := mul3 hr1_nn hr1.2 hr2_nn hr2.2 hr3_nn hr3.2
    have hP1 := mul3 (abs_nonneg _) hp11 (abs_nonneg _) hp12 (abs_nonneg _) hp13
    have hP2 := mul3 (abs_nonneg _) hp21 (abs_nonneg _) hp22 (abs_nonneg _) hp23
    have hP3 := mul3 (abs_nonneg _) hp31 (abs_nonneg _) hp32 (abs_nonneg _) hp33
    have hT_nn : 0 ≤ u1*(S-u1) * (u2*(S-u2)) * (u3*(S-u3)) := mul_nonneg (mul_nonneg ht1_nn ht2_nn) ht3_nn
    have hR_nn : 0 ≤ v1*(S-v1) * (v2*(S-v2)) * (256*(S-256)) := mul_nonneg (mul_nonneg hr1_nn hr2_nn) hr3_nn
    have hP1_nn : 0 ≤ |u1*(S-u1) - v1*(S-v1)| * |u1*(S-u1) - v2*(S-v2)| * |u1*(S-u1) - 256*(S-256)| :=
      mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)
    have hP2_nn : 0 ≤ |u2*(S-u2) - v1*(S-v1)| * |u2*(S-u2) - v2*(S-v2)| * |u2*(S-u2) - 256*(S-256)| :=
      mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)
    have hP3_nn : 0 ≤ |u3*(S-u3) - v1*(S-v1)| * |u3*(S-u3) - v2*(S-v2)| * |u3*(S-u3) - 256*(S-256)| :=
      mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)
    have h231 : (0 : ℝ) ≤ (2 : ℝ)^31 := pow_nonneg (by norm_num) 31
    have h0 := mul2 h231 le_rfl hS_nn hmemS.2
    have h0_nn : 0 ≤ (2:ℝ)^31 * S := mul_nonneg h231 hS_nn
    have h1 := mul2 h0_nn h0 hT_nn hT
    have h2 := mul2 (mul_nonneg h0_nn hT_nn) h1 hR_nn hR
    have h3 := mul2 (mul_nonneg (mul_nonneg h0_nn hT_nn) hR_nn) h2 hP1_nn hP1
    have h4 := mul2 (mul_nonneg (mul_nonneg (mul_nonneg h0_nn hT_nn) hR_nn) hP1_nn) h3 hP2_nn hP2
    exact mul2 (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h0_nn hT_nn) hR_nn) hP1_nn) hP2_nn) h4 hP3_nn hP3
  have hinv : (1/256 : ℝ)^31 * ((5800 : ℝ) * (256 : ℝ)^31) = 5800 := by ring
  calc (1/256 : ℝ)^31 * _ ≤ (1/256 : ℝ)^31 * ((5800 : ℝ) * (256 : ℝ)^31) := by
        gcongr
    _ = 5800 := hinv

private lemma checkTree_sound (tr : PureCertS2.Tree) (v1I v2I u1I u2I : PureCertS2.Iv)
    (v1 v2 u1 u2 u3 : ℝ)
    (hv1 : memIv v1 v1I) (hv2 : memIv v2 v2I) (hu1 : memIv u1 u1I) (hu2 : memIv u2 u2I)
    (hv12 : v1 ≤ v2) (hv2_le : v2 ≤ 256) (hv1_nn : 0 ≤ v1)
    (hu1_nn : 0 ≤ u1) (hu12 : u1 ≤ u2) (hu23 : u2 ≤ u3) (hu3_le : u3 ≤ 256)
    (hsum : u1 + u2 + u3 = v1 + v2 + 256)
    (hSlo : (396 : ℝ) ≤ v1 + v2 + 256) (hShi : v1 + v2 + 256 ≤ 512)
    (hok : PureCertS2.checkTree v1I v2I u1I u2I tr = true) :
    Phi3 (u1 / 256) (u2 / 256) (u3 / 256) (v1 / 256) (v2 / 256) 1 ≤ 5800 := by
  induction tr generalizing v1I v2I u1I u2I with
  | leaf =>
    exact checkLeaf_sound v1I v2I u1I u2I v1 v2 u1 u2 u3 hv1 hv2 hu1 hu2
      hv12 hv2_le hv1_nn hu1_nn hu12 hu23 hu3_le hsum hSlo hShi hok
  | splitV1 m l r ihl ihr =>
    simp only [PureCertS2.checkTree, Bool.and_eq_true] at hok
    by_cases hm : v1 ≤ (m : ℝ)
    · exact ihl (v1I.1, m) v2I u1I u2I ⟨hv1.1, hm⟩ hv2 hu1 hu2 hok.1
    · exact ihr (m, v1I.2) v2I u1I u2I ⟨le_of_not_ge hm, hv1.2⟩ hv2 hu1 hu2 hok.2
  | splitV2 m l r ihl ihr =>
    simp only [PureCertS2.checkTree, Bool.and_eq_true] at hok
    by_cases hm : v2 ≤ (m : ℝ)
    · exact ihl v1I (v2I.1, m) u1I u2I hv1 ⟨hv2.1, hm⟩ hu1 hu2 hok.1
    · exact ihr v1I (m, v2I.2) u1I u2I hv1 ⟨le_of_not_ge hm, hv2.2⟩ hu1 hu2 hok.2
  | splitU1 m l r ihl ihr =>
    simp only [PureCertS2.checkTree, Bool.and_eq_true] at hok
    by_cases hm : u1 ≤ (m : ℝ)
    · exact ihl v1I v2I (u1I.1, m) u2I hv1 hv2 ⟨hu1.1, hm⟩ hu2 hok.1
    · exact ihr v1I v2I (m, u1I.2) u2I hv1 hv2 ⟨le_of_not_ge hm, hu1.2⟩ hu2 hok.2
  | splitU2 m l r ihl ihr =>
    simp only [PureCertS2.checkTree, Bool.and_eq_true] at hok
    by_cases hm : u2 ≤ (m : ℝ)
    · exact ihl v1I v2I u1I (u2I.1, m) hv1 hv2 hu1 ⟨hu2.1, hm⟩ hok.1
    · exact ihr v1I v2I u1I (m, u2I.2) hv1 hv2 hu1 ⟨le_of_not_ge hm, hu2.2⟩ hok.2

theorem Phi3_le_mid_S (u1 u2 u3 v1 v2 : ℝ)
    (hu1 : 0 ≤ u1) (hu12 : u1 ≤ u2) (hu23 : u2 ≤ u3) (hu3 : u3 ≤ 1)
    (hv1 : 0 ≤ v1) (hv12 : v1 ≤ v2) (hv2 : v2 ≤ 1)
    (hsum : u1 + u2 + u3 = v1 + v2 + 1)
    (hSlo : (396 / 256 : ℝ) ≤ v1 + v2 + 1) (hShi : v1 + v2 + 1 ≤ 2) :
    Phi3 u1 u2 u3 v1 v2 1 ≤ 5800 := by
  have hv1_hi : 256 * v1 ≤ 128 := by linarith
  have hv2_lo : 64 ≤ 256 * v2 := by linarith
  have hu1_hi : 256 * u1 ≤ 176 := by linarith
  have hres := checkTree_sound PureCertS2.certTree (0, 128) (64, 256) (0, 176) (0, 256)
    (256*v1) (256*v2) (256*u1) (256*u2) (256*u3)
    ⟨by norm_num; linarith, by norm_num; exact hv1_hi⟩
    ⟨by norm_num; exact hv2_lo, by norm_num; linarith⟩
    ⟨by norm_num; linarith, by norm_num; exact hu1_hi⟩
    ⟨by norm_num; linarith, by norm_num; linarith⟩
    (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)
    PureCertS2.s2_cert_ok
  convert hres using 1 <;> ring

/-! ### Case 3: S ∈ [2, 3] — Pure Analytic AM–GM Collapse & Exact 1D Polynomial Max -/

/-- Pure algebraic 2-term AM–GM collapse for Φ₃:
    if two coordinates x, y lie on the same side of every pole {0, S, v1, v2, v3, S-v1, S-v2, S-v3},
    replacing (x, y) by ((x+y)/2, (x+y)/2) can only increase Φ₃. -/
private lemma abs_mul_le_mid_sq (x y c : ℝ) (hsame : (x - c) * (y - c) ≥ 0) :
    |x - c| * |y - c| ≤ |(x + y) / 2 - c|^2 := by
  rw [← abs_mul, abs_of_nonneg hsame, sq_abs]
  have : ((x + y) / 2 - c)^2 - (x - c) * (y - c) = ((x - y) / 2)^2 := by ring
  nlinarith [sq_nonneg ((x - y) / 2)]

/-- Pure algebraic 3-term AM–GM collapse: if a, b, c ≥ 0 then a*b*c ≤ ((a+b+c)/3)^3. -/
private lemma amgm3_nonneg (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a * b * c ≤ ((a + b + c) / 3)^3 := by
  have hwlog : ∀ x y z : ℝ, 0 ≤ x → x ≤ y → y ≤ z → x * y * z ≤ ((x + y + z) / 3)^3 := by
    intro x y z hx hxy hyz
    set p := y - x; set q := z - y
    have hp : 0 ≤ p := by linarith
    have hq : 0 ≤ q := by linarith
    have hy : y = x + p := by simp only [p]; ring
    have hz : z = x + p + q := by simp only [p, q]; ring
    rw [hy, hz]
    have hdiff : ((x + (x + p) + (x + p + q)) / 3)^3 - x * (x + p) * (x + p + q) =
        (1 / 27 : ℝ) * (9 * x * (p^2 + p*q + q^2) + (2*p + q)^3) := by ring
    nlinarith [sq_nonneg p, sq_nonneg q, mul_nonneg hp hq, pow_nonneg (by linarith : 0 ≤ 2*p + q) 3]
  by_cases hab : a ≤ b
  · by_cases hbc : b ≤ c
    · exact hwlog a b c ha hab hbc
    · by_cases hac : a ≤ c
      · have := hwlog a c b ha hac (le_of_not_ge hbc); linarith
      · have := hwlog c a b hc (le_of_not_ge hac) hab; linarith
  · by_cases hac : a ≤ c
    · have := hwlog b a c hb (le_of_not_ge hab) hac; linarith
    · by_cases hbc : b ≤ c
      · have := hwlog b c a hb hbc (le_of_not_ge hac); linarith
      · have := hwlog c b a hc (le_of_not_ge hbc) (le_of_not_ge hab); linarith

/-- 3-term pole AM–GM: if u1, u2, u3 are all ≥ c (or all ≤ c), then
    |u1 - c| * |u2 - c| * |u3 - c| ≤ |(u1+u2+u3)/3 - c|^3. -/
private lemma abs_mul3_le_avg_cube (u1 u2 u3 c : ℝ)
    (hsame : (c ≤ u1 ∧ c ≤ u2 ∧ c ≤ u3) ∨ (u1 ≤ c ∧ u2 ≤ c ∧ u3 ≤ c)) :
    |u1 - c| * |u2 - c| * |u3 - c| ≤ |(u1 + u2 + u3) / 3 - c|^3 := by
  rcases hsame with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]
    have := amgm3_nonneg (u1 - c) (u2 - c) (u3 - c) (by linarith) (by linarith) (by linarith)
    convert this using 2; ring
  · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]
    have := amgm3_nonneg (c - u1) (c - u2) (c - u3) (by linarith) (by linarith) (by linarith)
    convert this using 2 <;> ring

/-- 2-term run collapse on (u1, u2) for Φ₃ when S ≥ 2 and u1, u2 share the same side of v1, v2, v3. -/
private lemma Phi3_collapse_u12 (u1 u2 u3 v1 v2 v3 : ℝ)
    (hS : u1 + u2 + u3 = v1 + v2 + v3) (hS2 : 2 ≤ u1 + u2 + u3)
    (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2) (hu3 : 0 ≤ u3) (hu1' : u1 ≤ 1) (hu2' : u2 ≤ 1) (hu3' : u3 ≤ 1)
    (hv1 : 0 ≤ v1) (hv2 : 0 ≤ v2) (hv3 : 0 ≤ v3) (hv1' : v1 ≤ 1) (hv2' : v2 ≤ 1) (hv3' : v3 ≤ 1)
    (hs1 : (u1 - v1) * (u2 - v1) ≥ 0)
    (hs2 : (u1 - v2) * (u2 - v2) ≥ 0)
    (hs3 : (u1 - v3) * (u2 - v3) ≥ 0) :
    Phi3 u1 u2 u3 v1 v2 v3 ≤ Phi3 ((u1 + u2) / 2) ((u1 + u2) / 2) u3 v1 v2 v3 := by
  set m := (u1 + u2) / 2
  have hm0 : 0 ≤ m := by simp only [m]; linarith
  have hSm : m + m + u3 = v1 + v2 + v3 := by simp only [m]; linarith
  rw [Phi3_eq_tr_prod u1 u2 u3 v1 v2 v3 hS hu1 hu2 hu3 hv1 hv2 hv3,
      Phi3_eq_tr_prod m m u3 v1 v2 v3 hSm hm0 hm0 hu3 hv1 hv2 hv3]
  set S := u1 + u2 + u3
  have hSm_eq : m + m + u3 = S := by simp only [m, S]; ring
  rw [hSm_eq]
  -- Factor every |t_i - r_j| = |u_i - v_j| * |S - u_i - v_j|
  simp only [tr_sub_factor, abs_mul]
  -- Check same-sign for every mirror pole S - v_j ≥ 1 ≥ u1, u2 and for 0, S
  have hm_u : u1 * u2 ≤ m^2 := by
    have : m^2 - u1*u2 = ((u1-u2)/2)^2 := by simp [m]; ring
    nlinarith [sq_nonneg ((u1-u2)/2)]
  have hm_Su : (S - u1) * (S - u2) ≤ (S - m)^2 := by
    have : (S - m)^2 - (S - u1)*(S - u2) = ((u1 - u2)/2)^2 := by simp [m]; ring
    nlinarith [sq_nonneg ((u1 - u2)/2)]
  have hmir : ∀ v : ℝ, v ≤ 1 → |S - u1 - v| * |S - u2 - v| ≤ |S - m - v|^2 := by
    intro v hv
    have h1 : 0 ≤ S - u1 - v := by linarith
    have h2 : 0 ≤ S - u2 - v := by linarith
    have h3 : 0 ≤ S - m - v := by linarith
    rw [abs_of_nonneg h1, abs_of_nonneg h2, abs_of_nonneg h3]
    have : (S - m - v)^2 - (S - u1 - v)*(S - u2 - v) = ((u1 - u2)/2)^2 := by simp [m]; ring
    nlinarith [sq_nonneg ((u1 - u2)/2)]
  have hd1 := abs_mul_le_mid_sq u1 u2 v1 hs1
  have hd2 := abs_mul_le_mid_sq u1 u2 v2 hs2
  have hd3 := abs_mul_le_mid_sq u1 u2 v3 hs3
  have hM1 := hmir v1 hv1'
  have hM2 := hmir v2 hv2'
  have hM3 := hmir v3 hv3'
  -- Rearrange both sides using abstract local bindings so ring is instantaneous
  set pre := (2:ℝ)^31 * S * (u3*(S-u3)) * (v1*(S-v1) * (v2*(S-v2)) * (v3*(S-v3))) *
      (|u3 - v1| * |S - u3 - v1| * (|u3 - v2| * |S - u3 - v2|) * (|u3 - v3| * |S - u3 - v3|))
  set a1 := |u1 - v1|; set a2 := |u1 - v2|; set a3 := |u1 - v3|
  set b1 := |u2 - v1|; set b2 := |u2 - v2|; set b3 := |u2 - v3|
  set c1 := |S - u1 - v1|; set c2 := |S - u1 - v2|; set c3 := |S - u1 - v3|
  set d1 := |S - u2 - v1|; set d2 := |S - u2 - v2|; set d3 := |S - u2 - v3|
  set p1 := |m - v1|; set p2 := |m - v2|; set p3 := |m - v3|
  set q1 := |S - m - v1|; set q2 := |S - m - v2|; set q3 := |S - m - v3|
  set su1 := S - u1; set su2 := S - u2; set sm := S - m
  have hL : (2:ℝ)^31 * S * (u1*su1 * (u2*su2) * (u3*(S-u3))) *
      (v1*(S-v1) * (v2*(S-v2)) * (v3*(S-v3))) *
      (a1 * c1 * (a2 * c2) * (a3 * c3)) *
      (b1 * d1 * (b2 * d2) * (b3 * d3)) *
      (|u3 - v1| * |S - u3 - v1| * (|u3 - v2| * |S - u3 - v2|) * (|u3 - v3| * |S - u3 - v3|)) =
      pre * ((u1 * u2) * (su1 * su2) * (a1 * b1) * (a2 * b2) * (a3 * b3) *
             (c1 * d1) * (c2 * d2) * (c3 * d3)) := by
    have halg : ∀ k u1 su1 u2 su2 a1 c1 a2 c2 a3 c3 b1 d1 b2 d2 b3 d3 r1 r2 : ℝ,
        k * (u1*su1 * (u2*su2) * r1) * r2 * (a1*c1*(a2*c2)*(a3*c3)) * (b1*d1*(b2*d2)*(b3*d3)) =
        (k * r1 * r2) * ((u1*u2) * (su1*su2) * (a1*b1) * (a2*b2) * (a3*b3) * (c1*d1) * (c2*d2) * (c3*d3)) := by
      intros; ring
    have h1 := halg ((2:ℝ)^31 * S) u1 su1 u2 su2 a1 c1 a2 c2 a3 c3 b1 d1 b2 d2 b3 d3 (u3*(S-u3))
      (v1*(S-v1) * (v2*(S-v2)) * (v3*(S-v3)))
    have halg2 : ∀ A B C D : ℝ, A = B * C → A * D = (B * D) * C := fun A B C D h => by rw [h]; ring
    exact halg2 _ _ _ _ h1
  have hR : (2:ℝ)^31 * S * (m*sm * (m*sm) * (u3*(S-u3))) *
      (v1*(S-v1) * (v2*(S-v2)) * (v3*(S-v3))) *
      (p1 * q1 * (p2 * q2) * (p3 * q3)) *
      (p1 * q1 * (p2 * q2) * (p3 * q3)) *
      (|u3 - v1| * |S - u3 - v1| * (|u3 - v2| * |S - u3 - v2|) * (|u3 - v3| * |S - u3 - v3|)) =
      pre * (m^2 * sm^2 * p1^2 * p2^2 * p3^2 * q1^2 * q2^2 * q3^2) := by
    have halg : ∀ k m sm p1 q1 p2 q2 p3 q3 r1 r2 r3 : ℝ,
        k * (m*sm * (m*sm) * r1) * r2 * (p1*q1*(p2*q2)*(p3*q3)) * (p1*q1*(p2*q2)*(p3*q3)) * r3 =
        (k * r1 * r2 * r3) * (m^2 * sm^2 * p1^2 * p2^2 * p3^2 * q1^2 * q2^2 * q3^2) := by
      intros; ring
    exact halg ((2:ℝ)^31 * S) m sm p1 q1 p2 q2 p3 q3 (u3*(S-u3))
      (v1*(S-v1) * (v2*(S-v2)) * (v3*(S-v3)))
      (|u3 - v1| * |S - u3 - v1| * (|u3 - v2| * |S - u3 - v2|) * (|u3 - v3| * |S - u3 - v3|))
  rw [hL, hR]
  have hpre : 0 ≤ pre := by
    have : 0 ≤ S := by linarith
    have : 0 ≤ u3*(S-u3) := mul_nonneg hu3 (by linarith)
    have : 0 ≤ v1*(S-v1) := mul_nonneg hv1 (by linarith)
    have : 0 ≤ v2*(S-v2) := mul_nonneg hv2 (by linarith)
    have : 0 ≤ v3*(S-v3) := mul_nonneg hv3 (by linarith)
    simp only [pre]; positivity
  apply mul_le_mul_of_nonneg_left _ hpre
  have h1 : 0 ≤ u1 * u2 := mul_nonneg hu1 hu2
  have h2 : 0 ≤ su1 * su2 := mul_nonneg (by simp only [su1]; linarith) (by simp only [su2]; linarith)
  exact mul8_le
    h1 hm_u h2 hm_Su (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hd1
    (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hd2
    (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hd3
    (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hM1
    (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hM2
    (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hM3

/-- 3-term run collapse on (u1, u2, u3) for Φ₃ when S ≥ 2 and all u_i share the same side of each v_j. -/
private lemma Phi3_collapse_u123 (u1 u2 u3 v1 v2 v3 : ℝ)
    (hS : u1 + u2 + u3 = v1 + v2 + v3) (hS2 : 2 ≤ u1 + u2 + u3)
    (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2) (hu3 : 0 ≤ u3) (hu1' : u1 ≤ 1) (hu2' : u2 ≤ 1) (hu3' : u3 ≤ 1)
    (hv1 : 0 ≤ v1) (hv2 : 0 ≤ v2) (hv3 : 0 ≤ v3) (hv1' : v1 ≤ 1) (hv2' : v2 ≤ 1) (hv3' : v3 ≤ 1)
    (hs1 : (v1 ≤ u1 ∧ v1 ≤ u2 ∧ v1 ≤ u3) ∨ (u1 ≤ v1 ∧ u2 ≤ v1 ∧ u3 ≤ v1))
    (hs2 : (v2 ≤ u1 ∧ v2 ≤ u2 ∧ v2 ≤ u3) ∨ (u1 ≤ v2 ∧ u2 ≤ v2 ∧ u3 ≤ v2))
    (hs3 : (v3 ≤ u1 ∧ v3 ≤ u2 ∧ v3 ≤ u3) ∨ (u1 ≤ v3 ∧ u2 ≤ v3 ∧ u3 ≤ v3)) :
    Phi3 u1 u2 u3 v1 v2 v3 ≤ Phi3 ((u1 + u2 + u3) / 3) ((u1 + u2 + u3) / 3) ((u1 + u2 + u3) / 3) v1 v2 v3 := by
  set S := u1 + u2 + u3
  set s := S / 3
  have hs0 : 0 ≤ s := by simp only [s, S]; linarith
  have hSs : s + s + s = v1 + v2 + v3 := by simp only [s, S]; linarith
  rw [Phi3_eq_tr_prod u1 u2 u3 v1 v2 v3 hS hu1 hu2 hu3 hv1 hv2 hv3,
      Phi3_eq_tr_prod s s s v1 v2 v3 hSs hs0 hs0 hs0 hv1 hv2 hv3]
  have hSs_eq : s + s + s = S := by simp only [s, S]; ring
  rw [hSs_eq]
  simp only [tr_sub_factor, abs_mul]
  have hu_prod : u1 * u2 * u3 ≤ s^3 := by
    have := amgm3_nonneg u1 u2 u3 hu1 hu2 hu3; simpa [s, S] using this
  have hSu_prod : (S - u1) * (S - u2) * (S - u3) ≤ (S - s)^3 := by
    have := amgm3_nonneg (S - u1) (S - u2) (S - u3) (by linarith) (by linarith) (by linarith)
    convert this using 2; simp only [s, S]; ring
  have hmir : ∀ v : ℝ, v ≤ 1 →
      |S - u1 - v| * |S - u2 - v| * |S - u3 - v| ≤ |S - s - v|^3 := by
    intro v hv
    have h1 : 0 ≤ S - u1 - v := by linarith
    have h2 : 0 ≤ S - u2 - v := by linarith
    have h3 : 0 ≤ S - u3 - v := by linarith
    have h4 : 0 ≤ S - s - v := by simp only [s, S]; linarith
    rw [abs_of_nonneg h1, abs_of_nonneg h2, abs_of_nonneg h3, abs_of_nonneg h4]
    have := amgm3_nonneg (S - u1 - v) (S - u2 - v) (S - u3 - v) h1 h2 h3
    convert this using 2; simp only [s, S]; ring
  have hd1 := abs_mul3_le_avg_cube u1 u2 u3 v1 hs1
  have hd2 := abs_mul3_le_avg_cube u1 u2 u3 v2 hs2
  have hd3 := abs_mul3_le_avg_cube u1 u2 u3 v3 hs3
  have hM1 := hmir v1 hv1'
  have hM2 := hmir v2 hv2'
  have hM3 := hmir v3 hv3'
  set pre := (2:ℝ)^31 * S * (v1*(S-v1) * (v2*(S-v2)) * (v3*(S-v3)))
  set su1 := S - u1; set su2 := S - u2; set su3 := S - u3; set ss := S - s
  set a1 := |u1 - v1|; set a2 := |u1 - v2|; set a3 := |u1 - v3|
  set b1 := |u2 - v1|; set b2 := |u2 - v2|; set b3 := |u2 - v3|
  set e1 := |u3 - v1|; set e2 := |u3 - v2|; set e3 := |u3 - v3|
  set c1 := |S - u1 - v1|; set c2 := |S - u1 - v2|; set c3 := |S - u1 - v3|
  set d1 := |S - u2 - v1|; set d2 := |S - u2 - v2|; set d3 := |S - u2 - v3|
  set f1 := |S - u3 - v1|; set f2 := |S - u3 - v2|; set f3 := |S - u3 - v3|
  set p1 := |s - v1|; set p2 := |s - v2|; set p3 := |s - v3|
  set q1 := |S - s - v1|; set q2 := |S - s - v2|; set q3 := |S - s - v3|
  have hL : (2:ℝ)^31 * S * (u1*su1 * (u2*su2) * (u3*su3)) *
      (v1*(S-v1) * (v2*(S-v2)) * (v3*(S-v3))) *
      (a1 * c1 * (a2 * c2) * (a3 * c3)) *
      (b1 * d1 * (b2 * d2) * (b3 * d3)) *
      (e1 * f1 * (e2 * f2) * (e3 * f3)) =
      pre * ((u1 * u2 * u3) * (su1 * su2 * su3) *
             (a1 * b1 * e1) * (a2 * b2 * e2) * (a3 * b3 * e3) *
             (c1 * d1 * f1) * (c2 * d2 * f2) * (c3 * d3 * f3)) := by
    have halg : ∀ k u1 su1 u2 su2 u3 su3 r2 a1 c1 a2 c2 a3 c3 b1 d1 b2 d2 b3 d3 e1 f1 e2 f2 e3 f3 : ℝ,
        k * (u1*su1 * (u2*su2) * (u3*su3)) * r2 *
        (a1*c1*(a2*c2)*(a3*c3)) * (b1*d1*(b2*d2)*(b3*d3)) * (e1*f1*(e2*f2)*(e3*f3)) =
        (k * r2) * ((u1*u2*u3) * (su1*su2*su3) *
          (a1*b1*e1) * (a2*b2*e2) * (a3*b3*e3) * (c1*d1*f1) * (c2*d2*f2) * (c3*d3*f3)) := by
      intros; ring
    exact halg ((2:ℝ)^31 * S) u1 su1 u2 su2 u3 su3 (v1*(S-v1) * (v2*(S-v2)) * (v3*(S-v3)))
      a1 c1 a2 c2 a3 c3 b1 d1 b2 d2 b3 d3 e1 f1 e2 f2 e3 f3
  have hR : (2:ℝ)^31 * S * (s*ss * (s*ss) * (s*ss)) *
      (v1*(S-v1) * (v2*(S-v2)) * (v3*(S-v3))) *
      (p1 * q1 * (p2 * q2) * (p3 * q3)) *
      (p1 * q1 * (p2 * q2) * (p3 * q3)) *
      (p1 * q1 * (p2 * q2) * (p3 * q3)) =
      pre * (s^3 * ss^3 * p1^3 * p2^3 * p3^3 * q1^3 * q2^3 * q3^3) := by
    have halg : ∀ k s ss r2 p1 q1 p2 q2 p3 q3 : ℝ,
        k * (s*ss * (s*ss) * (s*ss)) * r2 *
        (p1*q1*(p2*q2)*(p3*q3)) * (p1*q1*(p2*q2)*(p3*q3)) * (p1*q1*(p2*q2)*(p3*q3)) =
        (k * r2) * (s^3 * ss^3 * p1^3 * p2^3 * p3^3 * q1^3 * q2^3 * q3^3) := by
      intros; ring
    exact halg ((2:ℝ)^31 * S) s ss (v1*(S-v1) * (v2*(S-v2)) * (v3*(S-v3))) p1 q1 p2 q2 p3 q3
  rw [hL, hR]
  have hpre : 0 ≤ pre := by
    have : 0 ≤ S := by linarith
    have : 0 ≤ v1*(S-v1) := mul_nonneg hv1 (by linarith)
    have : 0 ≤ v2*(S-v2) := mul_nonneg hv2 (by linarith)
    have : 0 ≤ v3*(S-v3) := mul_nonneg hv3 (by linarith)
    simp only [pre]; positivity
  apply mul_le_mul_of_nonneg_left _ hpre
  have h1 : 0 ≤ u1 * u2 * u3 := by positivity
  have h2 : 0 ≤ su1 * su2 * su3 := by
    have : 0 ≤ su1 := by simp only [su1]; linarith
    have : 0 ≤ su2 := by simp only [su2]; linarith
    have : 0 ≤ su3 := by simp only [su3]; linarith
    positivity
  have nn3 : ∀ x y z : ℝ, 0 ≤ |x| * |y| * |z| := fun _ _ _ => mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)
  exact mul8_le
    h1 hu_prod h2 hSu_prod (nn3 _ _ _) hd1 (nn3 _ _ _) hd2 (nn3 _ _ _) hd3
    (nn3 _ _ _) hM1 (nn3 _ _ _) hM2 (nn3 _ _ _) hM3

/-! ### Exact 1D Pattern 1 Maximum: Φ₃*(s*) ≈ 5979.85945798 < 5980 -/

/-- Exact 1D polynomial for Pattern 1: u = (s, s, s), v = (3s - 2, 1, 1), s ∈ [2/3, 1]. -/
def Phi3_1D (s : ℝ) : ℝ :=
  3 * (2 : ℝ)^38 * s^7 * (3*s - 2) * (3*s - 1)^2 * (2*s - 1)^6 * (2 - s)^3 * (1 - s)^9

/-- Critical quintic polynomial Q(s) = 504 s⁵ - 1920 s⁴ + 2491 s³ - 1409 s² + 344 s - 28. -/
def Q_crit (s : ℝ) : ℝ :=
  504 * s^5 - 1920 * s^4 + 2491 * s^3 - 1409 * s^2 + 344 * s - 28

lemma Phi3_pat1_eq_1D (s : ℝ) (hs0 : 2 / 3 ≤ s) (hs1 : s ≤ 1) :
    Phi3 s s s (3*s - 2) 1 1 = Phi3_1D s := by
  have hv1 : 0 ≤ 3*s - 2 := by linarith
  have hsum : s + s + s = (3*s - 2) + 1 + 1 := by ring
  rw [Phi3_eq_tr_prod s s s (3*s - 2) 1 1 hsum (by linarith) (by linarith) (by linarith) hv1 (by norm_num) (by norm_num)]
  simp only [tr_sub_factor, abs_mul]
  have h1 : 0 ≤ s - (3*s - 2) := by linarith
  have h2 : 0 ≤ (s + s + s) - s - (3*s - 2) := by linarith
  have h3 : s - 1 ≤ 0 := by linarith
  have h4 : 0 ≤ (s + s + s) - s - 1 := by linarith
  rw [abs_of_nonneg h1, abs_of_nonneg h2, abs_of_nonpos h3, abs_of_nonneg h4]
  unfold Phi3_1D
  ring

private lemma hasDerivAt_Phi3_1D (s : ℝ) :
    HasDerivAt Phi3_1D
      (3 * (2:ℝ)^38 * s^6 * (2 - s)^2 * (1 - s)^8 * (2*s - 1)^5 * (3*s - 1) * Q_crit s) s := by
  have heq : Phi3_1D = fun x =>
      3 * (2:ℝ)^38 * x^7 * (3*x - 2) * (3*x - 1)^2 * (2*x - 1)^6 * (2 - x)^3 * (1 - x)^9 := rfl
  rw [heq]
  have h1 := hasDerivAt_id s
  have hd := (((((((hasDerivAt_const s (3 * (2:ℝ)^38)).mul (h1.pow 7)).mul
      (((hasDerivAt_const s 3).mul h1).sub (hasDerivAt_const s 2))).mul
      ((((hasDerivAt_const s 3).mul h1).sub (hasDerivAt_const s 1)).pow 2)).mul
      ((((hasDerivAt_const s 2).mul h1).sub (hasDerivAt_const s 1)).pow 6)).mul
      (((hasDerivAt_const s 2).sub h1).pow 3)).mul
      (((hasDerivAt_const s 1).sub h1).pow 9))
  exact hd.congr_deriv (by unfold Q_crit; push_cast; norm_num; ring)

private lemma hasDerivAt_Q_crit (s : ℝ) :
    HasDerivAt Q_crit (2520 * s^4 - 7680 * s^3 + 7473 * s^2 - 2818 * s + 344) s := by
  have heq : Q_crit = fun x =>
      504 * x^5 - 1920 * x^4 + 2491 * x^3 - 1409 * x^2 + 344 * x - 28 := rfl
  rw [heq]
  have h1 := hasDerivAt_id s
  have hd := (((((hasDerivAt_const s 504).mul (h1.pow 5)).sub
    ((hasDerivAt_const s 1920).mul (h1.pow 4))).add
    ((hasDerivAt_const s 2491).mul (h1.pow 3))).sub
    ((hasDerivAt_const s 1409).mul (h1.pow 2))).add
    ((hasDerivAt_const s 344).mul h1) |>.sub (hasDerivAt_const s 28)
  exact hd.congr_deriv (by push_cast; norm_num; ring)

private lemma Q_crit_pos_left (s : ℝ) (hlo : 2 / 3 ≤ s) (hhi : s ≤ 72 / 100) :
    0 < Q_crit s := by
  set a := (72 / 100 : ℝ) - s
  set b := s - 2 / 3
  have ha : 0 ≤ a := by simp only [a]; linarith
  have hb : 0 ≤ b := by simp only [b]; linarith
  have hab : a + b = 4 / 75 := by simp only [a, b]; ring
  have hid : (4 / 75 : ℝ)^5 * Q_crit s =
      (8 / 27 : ℝ) * a^5 + (88 / 45 : ℝ) * a^4 * b + (79424 / 16875 : ℝ) * a^3 * b^2 +
      (743968 / 140625 : ℝ) * a^2 * b^3 + (656216 / 234375 : ℝ) * a * b^4 +
      (5439272 / 9765625 : ℝ) * b^5 := by
    simp only [Q_crit, a, b]; ring
  have hpos : 0 < (4 / 75 : ℝ)^5 * Q_crit s := by
    rw [hid]
    have hpow : 0 < a^5 + b^5 := by
      by_cases ha0 : a = 0
      · have hbpos : 0 < b := by linarith
        positivity
      · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        positivity
    nlinarith [pow_nonneg ha 5, pow_nonneg hb 5, mul_nonneg (pow_nonneg ha 4) hb,
      mul_nonneg (pow_nonneg ha 3) (sq_nonneg b), mul_nonneg (sq_nonneg a) (pow_nonneg hb 3),
      mul_nonneg ha (pow_nonneg hb 4)]
  nlinarith

private lemma deriv_Q_crit_neg_right (s : ℝ) (hlo : 72 / 100 ≤ s) (hhi : s ≤ 1) :
    2520 * s^4 - 7680 * s^3 + 7473 * s^2 - 2818 * s + 344 < 0 := by
  set a := (1 : ℝ) - s
  set b := s - 72 / 100
  have ha : 0 ≤ a := by simp only [a]; linarith
  have hb : 0 ≤ b := by simp only [b]; linarith
  have hab : a + b = 7 / 25 := by simp only [a, b]; ring
  have hid : -(7 / 25 : ℝ)^4 * (2520 * s^4 - 7680 * s^3 + 7473 * s^2 - 2818 * s + 344) =
      (21896 / 78125 : ℝ) * a^4 + (42434 / 625 : ℝ) * a^3 * b +
      (188853 / 625 : ℝ) * a^2 * b^2 + (10276 / 25 : ℝ) * a * b^3 + 161 * b^4 := by
    simp only [a, b]; ring
  have hpos : 0 < -(7 / 25 : ℝ)^4 * (2520 * s^4 - 7680 * s^3 + 7473 * s^2 - 2818 * s + 344) := by
    rw [hid]
    have hpow : 0 < a^4 + b^4 := by
      by_cases ha0 : a = 0
      · have hbpos : 0 < b := by linarith
        positivity
      · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        positivity
    nlinarith [pow_nonneg ha 4, pow_nonneg hb 4, mul_nonneg (pow_nonneg ha 3) hb,
      mul_nonneg (sq_nonneg a) (sq_nonneg b), mul_nonneg ha (pow_nonneg hb 3)]
  nlinarith

/-- Exact existence, uniqueness, and rational enclosure of the global maximizer s* ∈ (2/3, 1),
    together with Φ₃_1D(s) ≤ Φ₃_1D(s*) < 5980 for all s ∈ [2/3, 1]. -/
theorem Phi3_1D_exact_max :
    ∃ s_star : ℝ, (7809236 / 10000000 : ℝ) < s_star ∧ s_star < (7809237 / 10000000 : ℝ) ∧
      Q_crit s_star = 0 ∧
      (∀ s : ℝ, 2 / 3 ≤ s → s ≤ 1 → Phi3_1D s ≤ Phi3_1D s_star) ∧
      (597983 / 100 : ℝ) < Phi3_1D s_star ∧ Phi3_1D s_star < 5980 := by
  have hQ_cont : Continuous Q_crit := by unfold Q_crit; continuity
  have hQ_lo : 0 < Q_crit (7809236 / 10000000) := by unfold Q_crit; norm_num
  have hQ_hi : Q_crit (7809237 / 10000000) < 0 := by unfold Q_crit; norm_num
  have hmem : (0 : ℝ) ∈ Set.Icc (Q_crit (7809237 / 10000000)) (Q_crit (7809236 / 10000000)) :=
    ⟨le_of_lt hQ_hi, le_of_lt hQ_lo⟩
  have hivt := intermediate_value_Icc' (by norm_num : (7809236 / 10000000 : ℝ) ≤ 7809237 / 10000000)
    hQ_cont.continuousOn hmem
  rcases hivt with ⟨s_star, ⟨hs_lo, hs_hi⟩, hQ0⟩
  have hs_lo' : (7809236 / 10000000 : ℝ) < s_star :=
    lt_of_le_of_ne hs_lo (fun h => by rw [← h] at hQ0; linarith)
  have hs_hi' : s_star < (7809237 / 10000000 : ℝ) :=
    lt_of_le_of_ne hs_hi (fun h => by rw [h] at hQ0; linarith)
  -- Q_crit is strictly decreasing on [72/100, 1]
  have hQ_anti : StrictAntiOn Q_crit (Set.Icc (72 / 100) 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hQ_cont.continuousOn
    intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_Q_crit x).deriv]
    exact deriv_Q_crit_neg_right x (le_of_lt hx.1) (le_of_lt hx.2)
  have hQ_nonneg : ∀ x : ℝ, 2 / 3 ≤ x → x ≤ s_star → 0 ≤ Q_crit x := by
    intro x hx1 hx2
    by_cases h72 : x ≤ 72 / 100
    · exact le_of_lt (Q_crit_pos_left x hx1 h72)
    · by_cases heq : x = s_star
      · rw [heq, hQ0]
      · have hlt : x < s_star := lt_of_le_of_ne hx2 heq
        have := hQ_anti ⟨le_of_not_ge h72, by linarith⟩ ⟨by linarith, by linarith⟩ hlt
        linarith
  have hQ_nonpos : ∀ x : ℝ, s_star ≤ x → x ≤ 1 → Q_crit x ≤ 0 := by
    intro x hx1 hx2
    by_cases heq : x = s_star
    · rw [heq, hQ0]
    · have hlt : s_star < x := lt_of_le_of_ne hx1 (Ne.symm heq)
      have := hQ_anti ⟨by linarith, by linarith⟩ ⟨by linarith, hx2⟩ hlt
      linarith
  have hPhi_cont : Continuous Phi3_1D := by unfold Phi3_1D; continuity
  have hmono : MonotoneOn Phi3_1D (Set.Icc (2 / 3) s_star) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hPhi_cont.continuousOn
      (fun x _ => (hasDerivAt_Phi3_1D x).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_Phi3_1D x).deriv]
    have hq := hQ_nonneg x (le_of_lt hx.1) (le_of_lt hx.2)
    have h1 : 0 ≤ x := by linarith [hx.1]
    have h2 : 0 ≤ 2 - x := by linarith [hx.2, hs_hi']
    have h3 : 0 ≤ 1 - x := by linarith [hx.2, hs_hi']
    have h4 : 0 ≤ 2 * x - 1 := by linarith [hx.1]
    have h5 : 0 ≤ 3 * x - 1 := by linarith [hx.1]
    positivity
  have hanti : AntitoneOn Phi3_1D (Set.Icc s_star 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hPhi_cont.continuousOn
      (fun x _ => (hasDerivAt_Phi3_1D x).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_Phi3_1D x).deriv]
    have hq := hQ_nonpos x (le_of_lt hx.1) (le_of_lt hx.2)
    have hpref : 0 ≤ 3 * (2:ℝ)^38 * x^6 * (2 - x)^2 * (1 - x)^8 * (2*x - 1)^5 * (3*x - 1) := by
      have h1 : 0 ≤ x := by linarith [hx.1, hs_lo']
      have h2 : 0 ≤ 2 - x := by linarith [hx.2]
      have h3 : 0 ≤ 1 - x := by linarith [hx.2]
      have h4 : 0 ≤ 2 * x - 1 := by linarith [hx.1, hs_lo']
      have h5 : 0 ≤ 3 * x - 1 := by linarith [hx.1, hs_lo']
      positivity
    nlinarith
  refine ⟨s_star, hs_lo', hs_hi', hQ0, ?_, ?_, ?_⟩
  · intro s hs1 hs2
    by_cases hle : s ≤ s_star
    · exact hmono ⟨hs1, hle⟩ ⟨by linarith, le_rfl⟩ hle
    · exact hanti ⟨le_rfl, by linarith⟩ ⟨le_of_not_ge hle, hs2⟩ (le_of_not_ge hle)
  · -- Lower bound Phi3_1D s_star > 5979.83
    have h1 := hmono ⟨by norm_num, le_of_lt hs_lo'⟩ ⟨by linarith, le_rfl⟩ (le_of_lt hs_lo')
    have hval : (597983 / 100 : ℝ) < Phi3_1D (7809236 / 10000000) := by unfold Phi3_1D; norm_num
    linarith
  · -- Upper bound Phi3_1D s_star < 5980 by monotonicity of factors on [7809236/10^7, 7809237/10^7]
    unfold Phi3_1D
    set lo : ℝ := 7809236 / 10000000
    set hi : ℝ := 7809237 / 10000000
    have hs_lo_le : lo ≤ s_star := le_of_lt hs_lo'
    have hs_hi_le : s_star ≤ hi := le_of_lt hs_hi'
    have hs_nn : 0 ≤ s_star := by simp only [lo] at hs_lo_le; linarith
    have h3s2 : 0 ≤ 3*s_star - 2 := by simp only [lo] at hs_lo_le; linarith
    have h3s1 : 0 ≤ 3*s_star - 1 := by simp only [lo] at hs_lo_le; linarith
    have h2s1 : 0 ≤ 2*s_star - 1 := by simp only [lo] at hs_lo_le; linarith
    have h2ms : 0 ≤ 2 - s_star := by simp only [hi] at hs_hi_le; linarith
    have h1ms : 0 ≤ 1 - s_star := by simp only [hi] at hs_hi_le; linarith
    have hinc : s_star^7 * (3*s_star - 2) * (3*s_star - 1)^2 * (2*s_star - 1)^6 ≤
        hi^7 * (3*hi - 2) * (3*hi - 1)^2 * (2*hi - 1)^6 := by
      gcongr
    have hdec : (2 - s_star)^3 * (1 - s_star)^9 ≤ (2 - lo)^3 * (1 - lo)^9 := by
      gcongr
    have hprod : 3 * (2:ℝ)^38 * s_star^7 * (3*s_star - 2) * (3*s_star - 1)^2 * (2*s_star - 1)^6 *
        (2 - s_star)^3 * (1 - s_star)^9 ≤
        3 * (2:ℝ)^38 * (hi^7 * (3*hi - 2) * (3*hi - 1)^2 * (2*hi - 1)^6) * ((2 - lo)^3 * (1 - lo)^9) := by
      have hnn1 : 0 ≤ s_star^7 * (3*s_star - 2) * (3*s_star - 1)^2 * (2*s_star - 1)^6 := by positivity
      have hnn2 : 0 ≤ (2 - s_star)^3 * (1 - s_star)^9 := by positivity
      have hmul := mul_le_mul hinc hdec hnn2 (le_trans hnn1 hinc)
      have h38 : (0 : ℝ) ≤ 3 * (2:ℝ)^38 := by positivity
      calc 3 * (2:ℝ)^38 * s_star^7 * (3*s_star - 2) * (3*s_star - 1)^2 * (2*s_star - 1)^6 *
            (2 - s_star)^3 * (1 - s_star)^9
          = 3 * (2:ℝ)^38 * ((s_star^7 * (3*s_star - 2) * (3*s_star - 1)^2 * (2*s_star - 1)^6) *
            ((2 - s_star)^3 * (1 - s_star)^9)) := by ring
        _ ≤ 3 * (2:ℝ)^38 * ((hi^7 * (3*hi - 2) * (3*hi - 1)^2 * (2*hi - 1)^6) *
            ((2 - lo)^3 * (1 - lo)^9)) := mul_le_mul_of_nonneg_left hmul h38
        _ = _ := by ring
    have hnum : 3 * (2:ℝ)^38 * (hi^7 * (3*hi - 2) * (3*hi - 1)^2 * (2*hi - 1)^6) * ((2 - lo)^3 * (1 - lo)^9) < 5980 := by
      simp only [lo, hi]; norm_num
    linarith

/-! ### Elementary AM–GM Bounds for Patterns 2, 3, 4, 5 on S ∈ [2, 3] -/

/-- 1D calculus bound: S²² (3 - S)⁹ ≤ 22²² · 9⁹ · (3/31)³¹ for all S ∈ [0, 3]. -/
private lemma S22_3subS9_bound (S : ℝ) (h0 : 0 ≤ S) (h3 : S ≤ 3) :
    S^22 * (3 - S)^9 ≤ (22:ℝ)^22 * (9:ℝ)^9 * (3 / 31 : ℝ)^31 := by
  set f : ℝ → ℝ := fun x => x^22 * (3 - x)^9
  have hdf : ∀ x : ℝ, HasDerivAt f (x^21 * (3 - x)^8 * (66 - 31 * x)) x := by
    intro x
    have h := hasDerivAt_id x
    have hd := (h.pow 22).mul (((hasDerivAt_const x 3).sub h).pow 9)
    exact hd.congr_deriv (by push_cast; norm_num; ring)
  have hcont : Continuous f := by simp only [f]; continuity
  have hmono : MonotoneOn f (Set.Icc 0 (66 / 31)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hcont.continuousOn
      (fun x _ => (hdf x).differentiableAt.differentiableWithinAt)
    intro x hx; rw [interior_Icc] at hx; rw [(hdf x).deriv]
    have h1 : 0 ≤ x := le_of_lt hx.1
    have h2 : 0 ≤ 3 - x := by linarith [hx.2]
    have h3' : 0 ≤ 66 - 31 * x := by linarith [hx.2]
    positivity
  have hanti : AntitoneOn f (Set.Icc (66 / 31) 3) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hcont.continuousOn
      (fun x _ => (hdf x).differentiableAt.differentiableWithinAt)
    intro x hx; rw [interior_Icc] at hx; rw [(hdf x).deriv]
    have hpref : 0 ≤ x^21 * (3 - x)^8 := by
      have h1 : 0 ≤ x := by linarith [hx.1]
      have h2 : 0 ≤ 3 - x := by linarith [hx.2]
      positivity
    have hneg : 66 - 31 * x ≤ 0 := by linarith [hx.1]
    nlinarith
  have hval : f (66 / 31) = (22:ℝ)^22 * (9:ℝ)^9 * (3 / 31 : ℝ)^31 := by simp only [f]; ring
  rw [← hval]
  by_cases hS : S ≤ 66 / 31
  · exact hmono ⟨h0, hS⟩ ⟨by norm_num, le_rfl⟩ hS
  · exact hanti ⟨le_rfl, by norm_num⟩ ⟨le_of_not_ge hS, h3⟩ (le_of_not_ge hS)

/-- 9-term AM–GM on non-negative factors (S - u_i - v_j):
    ∏_{i,j} (S - u_i - v_j) ≤ (S/3)⁹ when S ≥ 2 and u_i, v_j ∈ [0, 1] with sum S. -/
private lemma prod9_S_sub_bound (u1 u2 u3 v1 v2 v3 : ℝ)
    (hS : u1 + u2 + u3 = v1 + v2 + v3) (hS2 : 2 ≤ u1 + u2 + u3)
    (hu1' : u1 ≤ 1) (hu2' : u2 ≤ 1) (hu3' : u3 ≤ 1)
    (hv1' : v1 ≤ 1) (hv2' : v2 ≤ 1) (hv3' : v3 ≤ 1) :
    let S := u1 + u2 + u3
    (|S - u1 - v1| * |S - u1 - v2| * |S - u1 - v3|) *
    (|S - u2 - v1| * |S - u2 - v2| * |S - u2 - v3|) *
    (|S - u3 - v1| * |S - u3 - v2| * |S - u3 - v3|) ≤ (S / 3)^9 := by
  dsimp only
  set S := u1 + u2 + u3
  have hnn : ∀ x y : ℝ, x ≤ 1 → y ≤ 1 → 0 ≤ S - x - y := by intro x y hx hy; linarith
  rw [abs_of_nonneg (hnn u1 v1 hu1' hv1'), abs_of_nonneg (hnn u1 v2 hu1' hv2'), abs_of_nonneg (hnn u1 v3 hu1' hv3'),
      abs_of_nonneg (hnn u2 v1 hu2' hv1'), abs_of_nonneg (hnn u2 v2 hu2' hv2'), abs_of_nonneg (hnn u2 v3 hu2' hv3'),
      abs_of_nonneg (hnn u3 v1 hu3' hv1'), abs_of_nonneg (hnn u3 v2 hu3' hv2'), abs_of_nonneg (hnn u3 v3 hu3' hv3')]
  -- Apply 3-term AM-GM to each row i, then 3-term AM-GM to the 3 row averages!
  have row1 := amgm3_nonneg (S - u1 - v1) (S - u1 - v2) (S - u1 - v3) (hnn u1 v1 hu1' hv1') (hnn u1 v2 hu1' hv2') (hnn u1 v3 hu1' hv3')
  have row2 := amgm3_nonneg (S - u2 - v1) (S - u2 - v2) (S - u2 - v3) (hnn u2 v1 hu2' hv1') (hnn u2 v2 hu2' hv2') (hnn u2 v3 hu2' hv3')
  have row3 := amgm3_nonneg (S - u3 - v1) (S - u3 - v2) (S - u3 - v3) (hnn u3 v1 hu3' hv1') (hnn u3 v2 hu3' hv2') (hnn u3 v3 hu3' hv3')
  have hr1 : (S - u1 - v1 + (S - u1 - v2) + (S - u1 - v3)) / 3 = (2*S - 3*u1) / 3 := by linarith
  have hr2 : (S - u2 - v1 + (S - u2 - v2) + (S - u2 - v3)) / 3 = (2*S - 3*u2) / 3 := by linarith
  have hr3 : (S - u3 - v1 + (S - u3 - v2) + (S - u3 - v3)) / 3 = (2*S - 3*u3) / 3 := by linarith
  rw [hr1] at row1; rw [hr2] at row2; rw [hr3] at row3
  have ha1 : 0 ≤ (2*S - 3*u1) / 3 := by linarith
  have ha2 : 0 ≤ (2*S - 3*u2) / 3 := by linarith
  have ha3 : 0 ≤ (2*S - 3*u3) / 3 := by linarith
  have hall := amgm3_nonneg ((2*S - 3*u1)/3) ((2*S - 3*u2)/3) ((2*S - 3*u3)/3) ha1 ha2 ha3
  have havg : ((2*S - 3*u1)/3 + (2*S - 3*u2)/3 + (2*S - 3*u3)/3) / 3 = S / 3 := by simp only [S]; ring
  rw [havg] at hall
  have hall3 := pow_le_pow_left₀ (by positivity) hall 3
  have h1 : 0 ≤ (S - u1 - v1) * (S - u1 - v2) * (S - u1 - v3) := by
    have := hnn u1 v1 hu1' hv1'; have := hnn u1 v2 hu1' hv2'; have := hnn u1 v3 hu1' hv3'; positivity
  have h2 : 0 ≤ (S - u2 - v1) * (S - u2 - v2) * (S - u2 - v3) := by
    have := hnn u2 v1 hu2' hv1'; have := hnn u2 v2 hu2' hv2'; have := hnn u2 v3 hu2' hv3'; positivity
  have h3 : 0 ≤ (S - u3 - v1) * (S - u3 - v2) * (S - u3 - v3) := by
    have := hnn u3 v1 hu3' hv1'; have := hnn u3 v2 hu3' hv2'; have := hnn u3 v3 hu3' hv3'; positivity
  calc _ ≤ ((2*S - 3*u1)/3)^3 * ((2*S - 3*u2)/3)^3 * ((2*S - 3*u3)/3)^3 := by gcongr
    _ = (((2*S - 3*u1)/3) * ((2*S - 3*u2)/3) * ((2*S - 3*u3)/3))^3 := by ring
    _ ≤ ((S / 3)^3)^3 := hall3
    _ = (S / 3)^9 := by ring

/-- Variance-adjusted AM–GM on t_1 t_2 t_3 where t_i = x_i(S - x_i) and x_1 ≤ x_2 ≤ x_3:
    t_1 t_2 t_3 ≤ (2 S² / 9 - (x_3 - x_1)² / 6)³. -/
private lemma prod3_t_variance_bound (x1 x2 x3 : ℝ) (h1 : 0 ≤ x1) (h12 : x1 ≤ x2) (h23 : x2 ≤ x3) :
    let S := x1 + x2 + x3
    (x1*(S - x1)) * (x2*(S - x2)) * (x3*(S - x3)) ≤
    (2 * S^2 / 9 - (x3 - x1)^2 / 6)^3 := by
  dsimp only
  set S := x1 + x2 + x3
  have ht1 : 0 ≤ x1*(S - x1) := by nlinarith
  have ht2 : 0 ≤ x2*(S - x2) := by nlinarith
  have ht3 : 0 ≤ x3*(S - x3) := by nlinarith
  have ham := amgm3_nonneg (x1*(S - x1)) (x2*(S - x2)) (x3*(S - x3)) ht1 ht2 ht3
  have hsum : (x1*(S - x1) + x2*(S - x2) + x3*(S - x3)) / 3 ≤ 2 * S^2 / 9 - (x3 - x1)^2 / 6 := by
    have hid : (2 * S^2 / 9 - (x3 - x1)^2 / 6) - (x1*(S - x1) + x2*(S - x2) + x3*(S - x3)) / 3 =
        (1 / 18 : ℝ) * (2*x2 - x1 - x3)^2 := by simp only [S]; ring
    nlinarith [sq_nonneg (2*x2 - x1 - x3)]
  have havg_nn : 0 ≤ (x1*(S - x1) + x2*(S - x2) + x3*(S - x3)) / 3 := by linarith
  exact le_trans ham (pow_le_pow_left₀ havg_nn hsum 3)

/-- Master S ≥ 2 product bound:
    Φ₃(u, v) ≤ (2³⁷ / 3²¹) · S²² · (1 - 3 D_v² / (4 S²))³ · ∏ |u_i - v_j|
    where D_v = v3 - v1. -/
private lemma Phi3_master_large_S (u1 u2 u3 v1 v2 v3 : ℝ)
    (hS : u1 + u2 + u3 = v1 + v2 + v3) (hS2 : 2 ≤ u1 + u2 + u3)
    (hu1 : 0 ≤ u1) (hu12 : u1 ≤ u2) (hu23 : u2 ≤ u3) (hu3' : u3 ≤ 1)
    (hv1 : 0 ≤ v1) (hv12 : v1 ≤ v2) (hv23 : v2 ≤ v3) (hv3' : v3 ≤ 1) :
    let S := u1 + u2 + u3
    Phi3 u1 u2 u3 v1 v2 v3 ≤
    (2:ℝ)^31 * S * (2*S^2 / 9)^3 * (2*S^2 / 9 - (v3 - v1)^2 / 6)^3 * (S / 3)^9 *
    ((|u1 - v1| * |u1 - v2| * |u1 - v3|) *
     (|u2 - v1| * |u2 - v2| * |u2 - v3|) *
     (|u3 - v1| * |u3 - v2| * |u3 - v3|)) := by
  dsimp only
  set S := u1 + u2 + u3
  rw [Phi3_eq_tr_prod u1 u2 u3 v1 v2 v3 hS hu1 (by linarith) (by linarith) hv1 (by linarith) (by linarith)]
  simp only [tr_sub_factor, abs_mul]
  have hpt : (u1*(S-u1)) * (u2*(S-u2)) * (u3*(S-u3)) ≤ (2*S^2 / 9)^3 := by
    have h1 := prod3_t_variance_bound u1 u2 u3 hu1 hu12 hu23
    have hle : 2*S^2 / 9 - (u3 - u1)^2 / 6 ≤ 2*S^2 / 9 := by nlinarith [sq_nonneg (u3 - u1)]
    have hnn : 0 ≤ 2*S^2 / 9 - (u3 - u1)^2 / 6 := by
      have : u3 - u1 ≤ 1 := by linarith
      nlinarith [sq_nonneg (u3 - u1)]
    exact le_trans h1 (pow_le_pow_left₀ hnn hle 3)
  have hpr : (v1*(S-v1)) * (v2*(S-v2)) * (v3*(S-v3)) ≤ (2*S^2 / 9 - (v3 - v1)^2 / 6)^3 := by
    have h1 := prod3_t_variance_bound v1 v2 v3 hv1 hv12 hv23
    simpa [S, hS] using h1
  have hps := prod9_S_sub_bound u1 u2 u3 v1 v2 v3 hS hS2 (by linarith) (by linarith) hu3' (by linarith) (by linarith) hv3'
  set Tprod := (u1*(S-u1)) * (u2*(S-u2)) * (u3*(S-u3))
  set Rprod := (v1*(S-v1)) * (v2*(S-v2)) * (v3*(S-v3))
  set a11 := |u1 - v1|; set a12 := |u1 - v2|; set a13 := |u1 - v3|
  set a21 := |u2 - v1|; set a22 := |u2 - v2|; set a23 := |u2 - v3|
  set a31 := |u3 - v1|; set a32 := |u3 - v2|; set a33 := |u3 - v3|
  set b11 := |S - u1 - v1|; set b12 := |S - u1 - v2|; set b13 := |S - u1 - v3|
  set b21 := |S - u2 - v1|; set b22 := |S - u2 - v2|; set b23 := |S - u2 - v3|
  set b31 := |S - u3 - v1|; set b32 := |S - u3 - v2|; set b33 := |S - u3 - v3|
  have hrearr : (2:ℝ)^31 * S * Tprod * Rprod *
      (a11 * b11 * (a12 * b12) * (a13 * b13)) *
      (a21 * b21 * (a22 * b22) * (a23 * b23)) *
      (a31 * b31 * (a32 * b32) * (a33 * b33)) =
      (2:ℝ)^31 * S * Tprod * Rprod *
      ((b11 * b12 * b13) * (b21 * b22 * b23) * (b31 * b32 * b33)) *
      ((a11 * a12 * a13) * (a21 * a22 * a23) * (a31 * a32 * a33)) := by
    have halg : ∀ k a11 b11 a12 b12 a13 b13 a21 b21 a22 b22 a23 b23 a31 b31 a32 b32 a33 b33 : ℝ,
        k * (a11*b11*(a12*b12)*(a13*b13)) * (a21*b21*(a22*b22)*(a23*b23)) * (a31*b31*(a32*b32)*(a33*b33)) =
        k * ((b11*b12*b13)*(b21*b22*b23)*(b31*b32*b33)) * ((a11*a12*a13)*(a21*a22*a23)*(a31*a32*a33)) := by
      intros; ring
    exact halg ((2:ℝ)^31 * S * Tprod * Rprod) a11 b11 a12 b12 a13 b13 a21 b21 a22 b22 a23 b23 a31 b31 a32 b32 a33 b33
  rw [hrearr]
  have hnn_t : 0 ≤ Tprod := by
    have : 0 ≤ u1*(S-u1) := mul_nonneg hu1 (by linarith)
    have : 0 ≤ u2*(S-u2) := mul_nonneg (by linarith) (by linarith)
    have : 0 ≤ u3*(S-u3) := mul_nonneg (by linarith) (by linarith)
    simp only [Tprod]; positivity
  have hnn_r : 0 ≤ Rprod := by
    have : 0 ≤ v1*(S-v1) := mul_nonneg hv1 (by linarith)
    have : 0 ≤ v2*(S-v2) := mul_nonneg (by linarith) (by linarith)
    have : 0 ≤ v3*(S-v3) := mul_nonneg (by linarith) (by linarith)
    simp only [Rprod]; positivity
  have hnn_S : 0 ≤ S := by linarith
  have hnn_a : 0 ≤ (a11 * a12 * a13) * (a21 * a22 * a23) * (a31 * a32 * a33) := by
    have nn3 : ∀ x y z : ℝ, 0 ≤ |x| * |y| * |z| := fun _ _ _ => mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)
    exact mul_nonneg (mul_nonneg (nn3 _ _ _) (nn3 _ _ _)) (nn3 _ _ _)
  have hnn_b : 0 ≤ (b11 * b12 * b13) * (b21 * b22 * b23) * (b31 * b32 * b33) := by
    have nn3 : ∀ x y z : ℝ, 0 ≤ |x| * |y| * |z| := fun _ _ _ => mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)
    exact mul_nonneg (mul_nonneg (nn3 _ _ _) (nn3 _ _ _)) (nn3 _ _ _)
  exact mul5_le (mul_nonneg (pow_nonneg (by norm_num) 31) hnn_S) le_rfl
    hnn_t hpt hnn_r hpr hnn_b hps hnn_a le_rfl

/-- Pattern 2 bound: v1 ≤ v2 ≤ u1 ≤ u2 ≤ u3 ≤ v3 ≤ 1, S ≥ 2 ⇒ Φ₃ ≤ 50. -/
private lemma Phi3_pat2_bound (u1 u2 u3 v1 v2 v3 : ℝ)
    (hS : u1 + u2 + u3 = v1 + v2 + v3) (hS2 : 2 ≤ u1 + u2 + u3)
    (hv1 : 0 ≤ v1) (h1 : v1 ≤ v2) (h2 : v2 ≤ u1) (h3 : u1 ≤ u2) (h4 : u2 ≤ u3) (h5 : u3 ≤ v3) (hv3 : v3 ≤ 1) :
    Phi3 u1 u2 u3 v1 v2 v3 ≤ 5800 := by
  -- Step 1: collapse u1, u2, u3 -> s = S/3
  set S := u1 + u2 + u3; set s := S / 3
  have hc1 := Phi3_collapse_u123 u1 u2 u3 v1 v2 v3 hS hS2 (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) hv1 (by linarith) (by linarith) (by linarith) (by linarith) hv3
    (Or.inl ⟨by linarith, by linarith, by linarith⟩)
    (Or.inl ⟨by linarith, by linarith, by linarith⟩)
    (Or.inr ⟨by linarith, by linarith, by linarith⟩)
  -- Step 2: collapse v1, v2 -> a = (v1+v2)/2 (via Phi3_swap)
  set a := (v1 + v2) / 2
  have hc2 : Phi3 s s s v1 v2 v3 ≤ Phi3 s s s a a v3 := by
    rw [Phi3_swap s s s v1 v2 v3, Phi3_swap s s s a a v3]
    have hvs : (v1 - s) * (v2 - s) ≥ 0 := by
      have hv1s : v1 ≤ s := by simp [s, S]; linarith
      have hv2s : v2 ≤ s := by simp [s, S]; linarith
      nlinarith
    exact Phi3_collapse_u12 v1 v2 v3 s s s (by simp [s, S]; linarith) (by linarith)
      hv1 (by linarith) (by linarith) (by linarith) (by linarith) hv3
      (by simp [s, S]; linarith) (by simp [s, S]; linarith) (by simp [s, S]; linarith)
      (by simp [s, S]; linarith) (by simp [s, S]; linarith) (by simp [s, S]; linarith)
      hvs hvs hvs
  -- Step 3: apply master bound on (s, s, s; a, a, v3) where d = s - a ≥ 0, v3 - s = 2d ≤ 1 - s = (3-S)/3
  have hm := Phi3_master_large_S s s s a a v3 (by simp [s, a, S]; linarith) (by simp [s, S]; linarith)
    (by simp [s, S]; linarith) le_rfl le_rfl (by simp [s, S]; linarith)
    (by simp [a]; linarith) le_rfl (by simp [a]; linarith) hv3
  have hS_eq : s + s + s = S := by simp [s, S]; ring
  rw [hS_eq] at hm
  set d := s - a
  have hd0 : 0 ≤ d := by simp [d, s, a, S]; linarith
  have hv3s : v3 - s = 2 * d := by simp [d, s, a, S]; linarith
  have hd_le : d ≤ (3 - S) / 6 := by
    have : 2 * d ≤ 1 - s := by linarith
    simp only [s, S] at this ⊢; linarith
  have hdist : (|s - a| * |s - a| * |s - v3|) * (|s - a| * |s - a| * |s - v3|) *
      (|s - a| * |s - a| * |s - v3|) = 8 * d^9 := by
    have h1 : |s - a| = d := abs_of_nonneg hd0
    have h2 : |s - v3| = 2 * d := by
      have : s - v3 = -(2 * d) := by linarith
      rw [this, abs_neg, abs_of_nonneg (by linarith)]
    rw [h1, h2]
    have halg : ∀ x : ℝ, (x * x * (2 * x)) * (x * x * (2 * x)) * (x * x * (2 * x)) = 8 * x^9 := fun _ => by ring
    exact halg d
  rw [hdist] at hm
  have hS3 : S ≤ 3 := by linarith [h1, h2, h3, h4, h5, hv3]
  have hv_le : (2*S^2 / 9 - (v3 - a)^2 / 6)^3 ≤ (2*S^2 / 9)^3 := by
    have h1a : 0 ≤ v3 - a := by simp only [a]; linarith [h1, h2, h3, h4, h5]
    have h2a : v3 - a ≤ 1 := by simp only [a]; linarith [hv1, h1, hv3]
    have hnn : 0 ≤ 2*S^2 / 9 - (v3 - a)^2 / 6 := quad_diff_nn hS2 h1a h2a
    have hle : 2*S^2 / 9 - (v3 - a)^2 / 6 ≤ 2*S^2 / 9 := sub_le_self _ (div_nonneg (sq_nonneg _) (by norm_num))
    exact pow_le_pow_left₀ hnn hle 3
  have hd9 : 8 * d^9 ≤ 8 * ((3 - S) / 6)^9 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd0 hd_le 9) (by norm_num)
  have hbase := S22_3subS9_bound S (le_trans (by norm_num) hS2) hS3
  have halg_pat2 : ∀ X : ℝ,
      (2:ℝ)^31 * X * (2*X^2 / 9)^3 * (2*X^2 / 9)^3 * (X / 3)^9 * (8 * ((3 - X) / 6)^9) =
      ((2:ℝ)^37 / (3:ℝ)^21) * (8 / (6:ℝ)^9) * (X^22 * (3 - X)^9) := fun _ => by ring
  calc Phi3 u1 u2 u3 v1 v2 v3 ≤ Phi3 s s s a a v3 := le_trans hc1 hc2
    _ ≤ (2:ℝ)^31 * S * (2*S^2 / 9)^3 * (2*S^2 / 9)^3 * (S / 3)^9 * (8 * ((3 - S) / 6)^9) := by
        have hS0 : 0 ≤ S := le_trans (by norm_num) hS2
        refine le_trans hm ?_
        have hmul1 : (2:ℝ)^31 * S * (2*S^2 / 9)^3 * (2*S^2 / 9 - (v3 - a)^2 / 6)^3 * (S / 3)^9 ≤
            (2:ℝ)^31 * S * (2*S^2 / 9)^3 * (2*S^2 / 9)^3 * (S / 3)^9 := by
          have hpref : 0 ≤ (2:ℝ)^31 * S * (2*S^2 / 9)^3 := by positivity
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv_le hpref) (by positivity)
        exact mul_le_mul hmul1 hd9 (by positivity) (by positivity)
    _ = ((2:ℝ)^37 / (3:ℝ)^21) * (8 / (6:ℝ)^9) * (S^22 * (3 - S)^9) := halg_pat2 S
    _ ≤ ((2:ℝ)^37 / (3:ℝ)^21) * (8 / (6:ℝ)^9) * ((22:ℝ)^22 * (9:ℝ)^9 * (3 / 31 : ℝ)^31) :=
        mul_le_mul_of_nonneg_left hbase (by positivity)
    _ ≤ 5800 := by norm_num

/-- Helper for Pattern 3: (1 - q)^5 * (1 - 2q)^2 * q^2 ≤ (5/6)^5 * (2/3)^2 * (1/6)^2 on [0, 1/2]. -/
private lemma pat3_q_bound (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1 / 2) :
    (1 - q)^5 * (1 - 2*q)^2 * q^2 ≤ (5/6 : ℝ)^5 * (2/3 : ℝ)^2 * (1/6 : ℝ)^2 := by
  -- Use weighted AM-GM with weights (5, 2, 2) on ((1-q)/5, (1-2q)/2, q/2)?
  -- Wait: 5*(1-q)/5 + ... Check! Instead use exact polynomial SOS:
  -- max is at q = 1/6, so (6q - 1)^2 divides (3125/629856 - (1-q)^5 (1-2q)^2 q^2)!
  -- Even simpler: direct 1D derivative! f'(q) = -q(q-1)^4(2q-1)(3q-2)(6q-1),
  -- ≥ 0 on [0, 1/6] and ≤ 0 on [1/6, 1/2]!
  set f : ℝ → ℝ := fun x => (1 - x)^5 * (1 - 2*x)^2 * x^2
  have hdf : ∀ x, HasDerivAt f (-x * (x - 1)^4 * (2*x - 1) * (3*x - 2) * (6*x - 1)) x := by
    intro x
    have h := hasDerivAt_id x
    have hd := ((((hasDerivAt_const x 1).sub h).pow 5).mul
      ((((hasDerivAt_const x 1).sub ((hasDerivAt_const x 2).mul h)).pow 2))).mul (h.pow 2)
    exact hd.congr_deriv (by push_cast; norm_num; ring)
  have hcont : Continuous f := by simp only [f]; continuity
  have hmono : MonotoneOn f (Set.Icc 0 (1/6)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hcont.continuousOn
      (fun x _ => (hdf x).differentiableAt.differentiableWithinAt)
    intro x hx; rw [interior_Icc] at hx; rw [(hdf x).deriv]
    have hx0 : 0 ≤ x := le_of_lt hx.1
    have h2 : 0 ≤ 1 - 2*x := by linarith [hx.2]
    have h3 : 0 ≤ 2 - 3*x := by linarith [hx.2]
    have h6 : 0 ≤ 1 - 6*x := by linarith [hx.2]
    have heq : -x * (x - 1)^4 * (2*x - 1) * (3*x - 2) * (6*x - 1) =
        x * (x - 1)^4 * (1 - 2*x) * (2 - 3*x) * (1 - 6*x) := by ring
    rw [heq]; positivity
  have hanti : AntitoneOn f (Set.Icc (1/6) (1/2)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hcont.continuousOn
      (fun x _ => (hdf x).differentiableAt.differentiableWithinAt)
    intro x hx; rw [interior_Icc] at hx; rw [(hdf x).deriv]
    have hx0 : 0 ≤ x := by linarith [hx.1]
    have h2 : 0 ≤ 1 - 2*x := by linarith [hx.2]
    have h3 : 0 ≤ 2 - 3*x := by linarith [hx.2]
    have h6 : 0 ≤ 6*x - 1 := by linarith [hx.1]
    have heq : -x * (x - 1)^4 * (2*x - 1) * (3*x - 2) * (6*x - 1) =
        -(x * (x - 1)^4 * (1 - 2*x) * (2 - 3*x) * (6*x - 1)) := by ring
    rw [heq]; linarith [show 0 ≤ x * (x - 1)^4 * (1 - 2*x) * (2 - 3*x) * (6*x - 1) by positivity]
  have hval : f (1/6) = (5/6 : ℝ)^5 * (2/3 : ℝ)^2 * (1/6 : ℝ)^2 := by simp only [f]; norm_num
  rw [← hval]
  by_cases hq : q ≤ 1/6
  · exact hmono ⟨h0, hq⟩ ⟨by norm_num, le_rfl⟩ hq
  · exact hanti ⟨le_rfl, by norm_num⟩ ⟨le_of_not_ge hq, h1⟩ (le_of_not_ge hq)

private lemma pat3_const_le :
    ((2:ℝ)^37 / (3:ℝ)^21) * ((2 / 512 : ℝ) * ((5/6 : ℝ)^5 * (2/3 : ℝ)^2 * (1/6 : ℝ)^2)) *
      ((22:ℝ)^22 * (9:ℝ)^9 * (3 / 31 : ℝ)^31) ≤ 5800 := by
  norm_num

/-- Normalized Pattern 3 bound: 0 ≤ v1 ≤ a ≤ b ≤ 1, 2a + 1 = v1 + 2b, 2 ≤ 2a + 1 ⇒ Φ₃(a,a,1;v1,b,b) ≤ 5800. -/
private lemma Phi3_pat3_norm (a b v1 : ℝ)
    (hS : a + a + 1 = v1 + b + b) (hS2 : 2 ≤ a + a + 1)
    (hv1 : 0 ≤ v1) (h1 : v1 ≤ a) (h2 : a ≤ b) (h3 : b ≤ 1) :
    Phi3 a a 1 v1 b b ≤ 5800 := by
  set S := a + a + 1
  have hm := Phi3_master_large_S a a 1 v1 b b hS hS2 (by linarith) le_rfl (by linarith) le_rfl
    hv1 (by linarith) le_rfl h3
  set w := 3 - S
  set z := 1 - b
  set y := b - a
  set x := a - v1
  have hz0 : 0 ≤ z := by linarith
  have hy0 : 0 ≤ y := by linarith
  have hx0 : 0 ≤ x := by linarith
  have hxy : x = y - z := by simp only [x, y, z]; linarith
  have hyz : y + z = w / 2 := by simp only [y, z, w, S]; ring
  have hw0 : 0 ≤ w := by simp only [w, S]; linarith
  have hdist_eq : ((|a - v1| * |a - b| * |a - b|) *
      (|a - v1| * |a - b| * |a - b|) *
      (|1 - v1| * |1 - b| * |1 - b|)) = 2 * y^5 * x^2 * z^2 := by
    have h1' : |a - v1| = x := abs_of_nonneg hx0
    have h2' : |a - b| = y := by rw [show a - b = -y by simp only [y]; ring, abs_neg, abs_of_nonneg hy0]
    have h3' : |1 - b| = z := abs_of_nonneg hz0
    have h4' : |1 - v1| = 2 * y := by
      rw [show 1 - v1 = 2 * y by simp only [y]; linarith, abs_of_nonneg (by linarith)]
    rw [h1', h2', h3', h4']; ring
  have hdist_le : 2 * y^5 * x^2 * z^2 ≤ (2 / 512 : ℝ) * ((5/6 : ℝ)^5 * (2/3 : ℝ)^2 * (1/6 : ℝ)^2) * w^9 := by
    by_cases hw_zero : w = 0
    · have : y = 0 := by linarith
      rw [this, hw_zero]; norm_num
    · have hw_pos : 0 < w := lt_of_le_of_ne hw0 (Ne.symm hw_zero)
      set q := 2 * z / w
      have hq0 : 0 ≤ q := by positivity
      have hq1 : q ≤ 1 / 2 := by
        simp only [q]; rw [div_le_iff₀ hw_pos]; linarith
      have hq_b := pat3_q_bound q hq0 hq1
      have hz_eq : z = q * (w / 2) := by simp only [q]; field_simp
      have hy_eq : y = (1 - q) * (w / 2) := by linarith
      have hx_eq : x = (1 - 2*q) * (w / 2) := by linarith
      have halg : ∀ X Y Z W Q : ℝ, Z = Q * (W / 2) → Y = (1 - Q) * (W / 2) → X = (1 - 2*Q) * (W / 2) →
          2 * Y^5 * X^2 * Z^2 = (2 / 512 : ℝ) * W^9 * ((1 - Q)^5 * (1 - 2*Q)^2 * Q^2) := by
        intro X Y Z W Q hZ hY hX; rw [hZ, hY, hX]; ring
      rw [halg x y z w q hz_eq hy_eq hx_eq]
      have hmul := mul_le_mul_of_nonneg_left hq_b (show 0 ≤ (2 / 512 : ℝ) * w^9 by positivity)
      calc (2 / 512 : ℝ) * w^9 * ((1 - q)^5 * (1 - 2*q)^2 * q^2)
          ≤ (2 / 512 : ℝ) * w^9 * ((5/6 : ℝ)^5 * (2/3 : ℝ)^2 * (1/6 : ℝ)^2) := hmul
        _ = (2 / 512 : ℝ) * ((5/6 : ℝ)^5 * (2/3 : ℝ)^2 * (1/6 : ℝ)^2) * w^9 := by ring
  have hv_le : (2*S^2 / 9 - (b - v1)^2 / 6)^3 ≤ (2*S^2 / 9)^3 := by
    have hnn : 0 ≤ 2*S^2 / 9 - (b - v1)^2 / 6 := quad_diff_nn hS2 (by linarith) (by linarith)
    have hle : 2*S^2 / 9 - (b - v1)^2 / 6 ≤ 2*S^2 / 9 := sub_le_self _ (div_nonneg (sq_nonneg _) (by norm_num))
    exact pow_le_pow_left₀ hnn hle 3
  have hS0 : 0 ≤ S := le_trans (by norm_num) hS2
  have hS3 : S ≤ 3 := by simp only [S]; linarith
  have hbase := S22_3subS9_bound S hS0 hS3
  have halg_pat3 : ∀ X : ℝ,
      (2:ℝ)^31 * X * (2*X^2 / 9)^3 * (2*X^2 / 9)^3 * (X / 3)^9 *
        ((2 / 512 : ℝ) * ((5/6 : ℝ)^5 * (2/3 : ℝ)^2 * (1/6 : ℝ)^2) * (3 - X)^9) =
      ((2:ℝ)^37 / (3:ℝ)^21) * ((2 / 512 : ℝ) * ((5/6 : ℝ)^5 * (2/3 : ℝ)^2 * (1/6 : ℝ)^2)) *
        (X^22 * (3 - X)^9) := fun _ => by ring
  rw [hdist_eq] at hm
  have hnn_d : 0 ≤ 2 * y^5 * x^2 * z^2 := by positivity
  have hmul1 : (2:ℝ)^31 * S * (2*S^2 / 9)^3 * (2*S^2 / 9 - (b - v1)^2 / 6)^3 * (S / 3)^9 ≤
      (2:ℝ)^31 * S * (2*S^2 / 9)^3 * (2*S^2 / 9)^3 * (S / 3)^9 := by
    have hpref : 0 ≤ (2:ℝ)^31 * S * (2*S^2 / 9)^3 := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv_le hpref) (by positivity)
  have hstep1 : Phi3 a a 1 v1 b b ≤
      (2:ℝ)^31 * S * (2*S^2 / 9)^3 * (2*S^2 / 9)^3 * (S / 3)^9 *
        ((2 / 512 : ℝ) * ((5/6 : ℝ)^5 * (2/3 : ℝ)^2 * (1/6 : ℝ)^2) * (3 - S)^9) :=
    le_trans hm (mul_le_mul hmul1 hdist_le hnn_d (by positivity))
  calc Phi3 a a 1 v1 b b
      ≤ (2:ℝ)^31 * S * (2*S^2 / 9)^3 * (2*S^2 / 9)^3 * (S / 3)^9 *
        ((2 / 512 : ℝ) * ((5/6 : ℝ)^5 * (2/3 : ℝ)^2 * (1/6 : ℝ)^2) * (3 - S)^9) := hstep1
    _ = ((2:ℝ)^37 / (3:ℝ)^21) * ((2 / 512 : ℝ) * ((5/6 : ℝ)^5 * (2/3 : ℝ)^2 * (1/6 : ℝ)^2)) *
        (S^22 * (3 - S)^9) := halg_pat3 S
    _ ≤ ((2:ℝ)^37 / (3:ℝ)^21) * ((2 / 512 : ℝ) * ((5/6 : ℝ)^5 * (2/3 : ℝ)^2 * (1/6 : ℝ)^2)) *
        ((22:ℝ)^22 * (9:ℝ)^9 * (3 / 31 : ℝ)^31) := mul_le_mul_of_nonneg_left hbase (by positivity)
    _ ≤ 5800 := pat3_const_le

/-- Pattern 3 bound: v1 ≤ u1 ≤ u2 ≤ v2 ≤ v3 ≤ u3 ≤ 1, S ≥ 2 ⇒ Φ₃ ≤ 1220 < 5800. -/
private lemma Phi3_pat3_bound (u1 u2 u3 v1 v2 v3 : ℝ)
    (hS : u1 + u2 + u3 = v1 + v2 + v3) (hS2 : 2 ≤ u1 + u2 + u3)
    (hv1 : 0 ≤ v1) (h1 : v1 ≤ u1) (h2 : u1 ≤ u2) (h3 : u2 ≤ v2) (h4 : v2 ≤ v3) (h5 : v3 ≤ u3) (hu3 : u3 ≤ 1) :
    Phi3 u1 u2 u3 v1 v2 v3 ≤ 5800 := by
  -- Step 1: collapse (u1, u2) -> (a, a)
  set a := (u1 + u2) / 2
  have hc1 := Phi3_collapse_u12 u1 u2 u3 v1 v2 v3 hS hS2 (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) hu3 hv1 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by nlinarith) (by nlinarith) (by nlinarith)
  -- Step 2: collapse (v2, v3) -> (b, b)
  set b := (v2 + v3) / 2
  have hc2 : Phi3 a a u3 v1 v2 v3 ≤ Phi3 a a u3 v1 b b := by
    rw [Phi3_swap a a u3 v1 v2 v3, Phi3_swap a a u3 v1 b b,
        Phi3_swap_u12 v1 v2 v3, Phi3_swap_u23 v2 v1 v3,
        Phi3_swap_u12 v1 b b, Phi3_swap_u23 b v1 b]
    have hva : (v2 - a) * (v3 - a) ≥ 0 := by
      have h2a : a ≤ v2 := by simp [a]; linarith
      have h3a : a ≤ v3 := by simp [a]; linarith
      nlinarith
    have hcol := Phi3_collapse_u12 v2 v3 v1 a a u3 (by simp [a]; linarith) (by linarith)
      (by linarith) (by linarith) hv1 (by linarith) (by linarith) (by linarith)
      (by simp [a]; linarith) (by simp [a]; linarith) (by linarith)
      (by simp [a]; linarith) (by simp [a]; linarith) hu3
      hva hva (by nlinarith)
    simpa [b] using hcol
  -- Step 3: scale by 1/u3 ≥ 1 (homogeneity!) so u3' = 1!
  have hu3_pos : 0 < u3 := by linarith
  have hsc : Phi3 a a u3 v1 b b ≤ Phi3 (a / u3) (a / u3) 1 (v1 / u3) (b / u3) (b / u3) := by
    have h1' := Phi3_scale (1 / u3) a a u3 v1 b b (by positivity)
    have hphi_nn : 0 ≤ Phi3 a a u3 v1 b b := Phi3_nonneg _ _ _ _ _ _ (by unfold A0; simp [a, b]; linarith)
    have hge1 : (1 : ℝ) ≤ (1 / u3)^31 := one_le_pow₀ ((one_le_div hu3_pos).mpr hu3)
    have heq : Phi3 ((1/u3)*a) ((1/u3)*a) ((1/u3)*u3) ((1/u3)*v1) ((1/u3)*b) ((1/u3)*b) =
        Phi3 (a / u3) (a / u3) 1 (v1 / u3) (b / u3) (b / u3) := by
      congr 1 <;> field_simp
    rw [← heq, h1']
    nlinarith
  have hv1'_nn : 0 ≤ v1 / u3 := div_nonneg hv1 (le_of_lt hu3_pos)
  have hv1'a : v1 / u3 ≤ a / u3 := div_le_div_of_nonneg_right (by simp [a]; linarith) (le_of_lt hu3_pos)
  have ha'b : a / u3 ≤ b / u3 := div_le_div_of_nonneg_right (by simp [a, b]; linarith) (le_of_lt hu3_pos)
  have hb'1 : b / u3 ≤ 1 := by rw [div_le_one hu3_pos]; simp [b]; linarith
  have hS'_eq : a / u3 + a / u3 + 1 = v1 / u3 + b / u3 + b / u3 := by
    simp only [a, b]; field_simp; linarith
  have hS'2 : 2 ≤ a / u3 + a / u3 + 1 := by
    simp only [a]
    have hS_div : 2 ≤ (u1 + u2 + u3) / u3 := by rw [le_div_iff₀ hu3_pos]; linarith
    have : (u1 + u2) / 2 / u3 + (u1 + u2) / 2 / u3 + 1 = (u1 + u2 + u3) / u3 := by field_simp; ring
    linarith
  exact le_trans (le_trans (le_trans hc1 hc2) hsc)
    (Phi3_pat3_norm (a / u3) (b / u3) (v1 / u3) hS'_eq hS'2 hv1'_nn hv1'a ha'b hb'1)

/-- Elementary 1D bound for Patterns 4 & 5: (4/27) A⁵ (1 - 2A) (1 - A)² ≤ 1/8900 on [0, 1/2]. -/
private lemma pat45_B4_bound (A : ℝ) (h0 : 0 ≤ A) (h1 : A ≤ 1 / 2) :
    (4 / 27 : ℝ) * A^5 * (1 - 2*A) * (1 - A)^2 ≤ 1 / 8900 := by
  -- Use weighted AM-GM or direct derivative on [0, 1/2]:
  -- f'(A) = -4/27 * A^4 * (A - 1) * (16 A^2 - 19 A + 5), unique root A* = (19 - √41)/32 ∈ (393/1000, 394/1000)!
  -- Even simpler: pure SOS/monotonicity with rational split at A = 3937/10000!
  set f : ℝ → ℝ := fun x => (4 / 27 : ℝ) * x^5 * (1 - 2*x) * (1 - x)^2
  have hdf : ∀ x, HasDerivAt f ((4 / 27 : ℝ) * x^4 * (1 - x) * (16*x^2 - 19*x + 5)) x := by
    intro x
    have h := hasDerivAt_id x
    have hd := ((((hasDerivAt_const x (4/27 : ℝ)).mul (h.pow 5)).mul
      ((hasDerivAt_const x 1).sub ((hasDerivAt_const x 2).mul h))).mul
      (((hasDerivAt_const x 1).sub h).pow 2))
    exact hd.congr_deriv (by push_cast; norm_num; ring)
  have hcont : Continuous f := by simp only [f]; continuity
  have hpos_l : ∀ x : ℝ, 0 ≤ x → x ≤ 393/1000 → 0 ≤ 16*x^2 - 19*x + 5 := by
    intro x hx0 hx1
    have hid : 16*x^2 - 19*x + 5 = (19/2 - 16*x)^2 / 16 - 41/64 := by ring
    have h1 : (19/2 : ℝ) - 16*(393/1000) ≤ 19/2 - 16*x := by linarith
    have h2 : (0 : ℝ) ≤ 19/2 - 16*(393/1000) := by norm_num
    nlinarith
  have hneg_r : ∀ x : ℝ, 394/1000 ≤ x → x ≤ 1/2 → 16*x^2 - 19*x + 5 ≤ 0 := by
    intro x hx0 hx1
    have hid : 16*x^2 - 19*x + 5 = (19/2 - 16*x)^2 / 16 - 41/64 := by ring
    have h1 : (0 : ℝ) ≤ 19/2 - 16*x := by linarith
    have h2 : 19/2 - 16*x ≤ 19/2 - 16*(394/1000 : ℝ) := by linarith
    nlinarith
  by_cases hA1 : A ≤ 393/1000
  · have hmono : MonotoneOn f (Set.Icc 0 (393/1000)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hcont.continuousOn
        (fun x _ => (hdf x).differentiableAt.differentiableWithinAt)
      intro x hx; rw [interior_Icc] at hx; rw [(hdf x).deriv]
      have hq := hpos_l x (le_of_lt hx.1) (le_of_lt hx.2)
      have hx0 : 0 ≤ x := le_of_lt hx.1
      have h1x : 0 ≤ 1 - x := by linarith [hx.2]
      positivity
    have h1 := hmono ⟨h0, hA1⟩ ⟨by norm_num, le_rfl⟩ hA1
    have hval : f (393/1000) ≤ 1/8900 := by simp only [f]; norm_num
    exact le_trans h1 hval
  · by_cases hA2 : 394/1000 ≤ A
    · have hanti : AntitoneOn f (Set.Icc (394/1000) (1/2)) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hcont.continuousOn
          (fun x _ => (hdf x).differentiableAt.differentiableWithinAt)
        intro x hx; rw [interior_Icc] at hx; rw [(hdf x).deriv]
        have hq := hneg_r x (le_of_lt hx.1) (le_of_lt hx.2)
        have hpref : 0 ≤ (4/27 : ℝ) * x^4 * (1 - x) := by
          have : 0 ≤ x := by linarith [hx.1]
          have : 0 ≤ 1 - x := by linarith [hx.2]
          positivity
        nlinarith
      have h1 := hanti ⟨le_rfl, by norm_num⟩ ⟨hA2, h1⟩ hA2
      have hval : f (394/1000) ≤ 1/8900 := by simp only [f]; norm_num
      exact le_trans h1 hval
    · -- A ∈ (393/1000, 394/1000): direct factor monotonicity!
      have hlo : (393/1000 : ℝ) ≤ A := le_of_not_ge hA1
      have hhi : A ≤ (394/1000 : ℝ) := le_of_not_ge hA2
      have h1 : A^5 ≤ (394/1000 : ℝ)^5 := pow_le_pow_left₀ h0 hhi 5
      have h2 : (1 - 2*A) * (1 - A)^2 ≤ (1 - 2*(393/1000 : ℝ)) * (1 - (393/1000 : ℝ))^2 := by
        have : 0 ≤ 1 - 2*A := by linarith
        have : 0 ≤ 1 - A := by linarith
        gcongr
      calc (4/27 : ℝ) * A^5 * (1 - 2*A) * (1 - A)^2
          = (4/27 : ℝ) * (A^5 * ((1 - 2*A) * (1 - A)^2)) := by ring
        _ ≤ (4/27 : ℝ) * ((394/1000 : ℝ)^5 * ((1 - 2*(393/1000 : ℝ)) * (1 - (393/1000 : ℝ))^2)) := by
            have : 0 ≤ (1 - 2*A) * (1 - A)^2 := by
              have : 0 ≤ 1 - 2*A := by linarith
              have : 0 ≤ 1 - A := by linarith
              positivity
            gcongr
        _ ≤ 1 / 8900 := by norm_num

/-- 1D bound for Patterns 4 & 5:
    (2³¹/8900) · S · (2S²/9)³ · (2S²/9 - D²/6)³ · (S/3)⁹ · D⁹ ≤ 5800 for S ∈ [2, 3], D ∈ [0, 3-S]. -/
private lemma pat45_SD_bound (S D : ℝ) (hS2 : 2 ≤ S) (hS3 : S ≤ 3) (hD0 : 0 ≤ D) (hDw : D ≤ 3 - S) :
    (2:ℝ)^31 * S * (2*S^2 / 9)^3 * (2*S^2 / 9 - D^2 / 6)^3 * (S / 3)^9 * (D^9 / 8900) ≤ 5800 := by
  -- Step 1: For fixed S ∈ [2, 3], D ↦ (2S²/9 - D²/6)^3 * D^9 is increasing on [0, 3-S] (since D ≤ 1 < 2S/√5)!
  have hD_inc : (2*S^2 / 9 - D^2 / 6)^3 * D^9 ≤ (2*S^2 / 9 - (3 - S)^2 / 6)^3 * (3 - S)^9 := by
    set g : ℝ → ℝ := fun x => (2*S^2 / 9 - x^2 / 6)^3 * x^9
    have hdg : ∀ x, HasDerivAt g (x^8 * (2*S^2 / 9 - x^2 / 6)^2 * (2*S^2 - 5/2 * x^2)) x := by
      intro x
      have h := hasDerivAt_id x
      have hd := (((hasDerivAt_const x (2*S^2 / 9)).sub ((h.pow 2).div_const 6)).pow 3).mul (h.pow 9)
      exact hd.congr_deriv (by push_cast; norm_num; ring)
    have hcont : Continuous g := by simp only [g]; continuity
    have hmono : MonotoneOn g (Set.Icc 0 (3 - S)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hcont.continuousOn
        (fun x _ => (hdg x).differentiableAt.differentiableWithinAt)
      intro x hx; rw [interior_Icc] at hx; rw [(hdg x).deriv]
      have hx0 : 0 ≤ x := le_of_lt hx.1
      have hx1 : x ≤ 1 := by linarith [hx.2]
      have hpos : 0 ≤ 2*S^2 - 5/2 * x^2 := by nlinarith
      positivity
    exact hmono ⟨hD0, hDw⟩ ⟨by linarith, le_rfl⟩ hDw
  have hstep1 : (2:ℝ)^31 * S * (2*S^2 / 9)^3 * (2*S^2 / 9 - D^2 / 6)^3 * (S / 3)^9 * (D^9 / 8900) ≤
      (2:ℝ)^31 * S * (2*S^2 / 9)^3 * (S / 3)^9 / 8900 * ((2*S^2 / 9 - (3 - S)^2 / 6)^3 * (3 - S)^9) := by
    have hpref : 0 ≤ (2:ℝ)^31 * S * (2*S^2 / 9)^3 * (S / 3)^9 / 8900 := by positivity
    calc _ = ((2:ℝ)^31 * S * (2*S^2 / 9)^3 * (S / 3)^9 / 8900) * ((2*S^2 / 9 - D^2 / 6)^3 * D^9) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hD_inc hpref
  -- Step 2: Bound the 1D function f(S) on [2, 3] using its exact cubic derivative factor:
  -- f'(S) has sign of g(S) = -31 S^3 - 438 S^2 + 1701 S - 1296, which is strictly decreasing on [2, 3],
  -- positive at S = 2.19 (g = +2.891) and negative at S = 2.20 (g = -3.808)!
  -- Hence f increases on [2, 2.19], decreases on [2.20, 3], and on [2.19, 2.20] box-bound is 5530.5 < 5800!
  refine le_trans hstep1 ?_
  set f : ℝ → ℝ := fun x => (2:ℝ)^31 * x * (2*x^2 / 9)^3 * (x / 3)^9 / 8900 *
      ((2*x^2 / 9 - (3 - x)^2 / 6)^3 * (3 - x)^9)
  have hdf : ∀ x : ℝ, HasDerivAt f
      (((2:ℝ)^31 * (2/9 : ℝ)^3 * (1/3 : ℝ)^9 / (8900 * 18^3)) *
        x^15 * (x^2 + 18*x - 27)^2 * (3 - x)^8 * (-31*x^3 - 438*x^2 + 1701*x - 1296)) x := by
    intro x
    have hf_eq : f = fun t => ((2:ℝ)^31 * (2/9 : ℝ)^3 * (1/3 : ℝ)^9 / (8900 * 18^3)) *
        t^16 * (t^2 + 18*t - 27)^3 * (3 - t)^9 := by
      ext t; simp only [f]; ring
    rw [hf_eq]
    have h := hasDerivAt_id x
    have hd := ((((hasDerivAt_const x ((2:ℝ)^31 * (2/9 : ℝ)^3 * (1/3 : ℝ)^9 / (8900 * 18^3))).mul
      (h.pow 16)).mul ((((h.pow 2).add ((hasDerivAt_const x 18).mul h)).sub (hasDerivAt_const x 27)).pow 3)).mul
      (((hasDerivAt_const x 3).sub h).pow 9))
    exact hd.congr_deriv (by push_cast; norm_num; ring)
  have hcont_f : Continuous f := by simp only [f]; continuity
  have hcub_anti : ∀ a b : ℝ, 2 ≤ a → a ≤ b →
      -31*b^3 - 438*b^2 + 1701*b - 1296 ≤ -31*a^3 - 438*a^2 + 1701*a - 1296 := by
    intro a b ha hab
    have hid : (-31*a^3 - 438*a^2 + 1701*a - 1296) - (-31*b^3 - 438*b^2 + 1701*b - 1296) =
        (b - a) * (31*(b^2 + b*a + a^2) + 438*(b + a) - 1701) := by ring
    have hpos : 0 ≤ 31*(b^2 + b*a + a^2) + 438*(b + a) - 1701 := by nlinarith
    have hba : 0 ≤ b - a := by linarith
    nlinarith
  by_cases c1 : S ≤ 219/100
  · have hmono : MonotoneOn f (Set.Icc 2 (219/100)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hcont_f.continuousOn
        (fun x _ => (hdf x).differentiableAt.differentiableWithinAt)
      intro x hx; rw [interior_Icc] at hx; rw [(hdf x).deriv]
      have hcub : 0 ≤ -31*x^3 - 438*x^2 + 1701*x - 1296 := by
        have h1 := hcub_anti x (219/100) (le_of_lt hx.1) (le_of_lt hx.2)
        have h2 : (0 : ℝ) ≤ -31*(219/100 : ℝ)^3 - 438*(219/100)^2 + 1701*(219/100) - 1296 := by norm_num
        linarith
      have hx0 : 0 ≤ x := by linarith [hx.1]
      have h3x : 0 ≤ 3 - x := by linarith [hx.2]
      positivity
    have hle := hmono ⟨hS2, c1⟩ ⟨by norm_num, le_rfl⟩ c1
    have hval : f (219/100) ≤ 5800 := by simp only [f]; norm_num
    exact le_trans hle hval
  · by_cases c2 : 220/100 ≤ S
    · have hanti : AntitoneOn f (Set.Icc (220/100) 3) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hcont_f.continuousOn
          (fun x _ => (hdf x).differentiableAt.differentiableWithinAt)
        intro x hx; rw [interior_Icc] at hx; rw [(hdf x).deriv]
        have hcub : -31*x^3 - 438*x^2 + 1701*x - 1296 ≤ 0 := by
          have h1 := hcub_anti (220/100) x (by norm_num) (le_of_lt hx.1)
          have h2 : -31*(220/100 : ℝ)^3 - 438*(220/100)^2 + 1701*(220/100) - 1296 ≤ 0 := by norm_num
          linarith
        have hpref : 0 ≤ ((2:ℝ)^31 * (2/9 : ℝ)^3 * (1/3 : ℝ)^9 / (8900 * 18^3)) *
            x^15 * (x^2 + 18*x - 27)^2 * (3 - x)^8 := by
          have hx0 : 0 ≤ x := by linarith [hx.1]
          have h3x : 0 ≤ 3 - x := by linarith [hx.2]
          positivity
        nlinarith
      have hle := hanti ⟨le_rfl, by norm_num⟩ ⟨c2, hS3⟩ c2
      have hval : f (220/100) ≤ 5800 := by simp only [f]; norm_num
      exact le_trans hle hval
    · -- S ∈ (2.19, 2.20): box-bound gives 5530.5 < 5800!
      have haS : (219/100 : ℝ) ≤ S := le_of_not_ge c1
      have hSb : S ≤ (220/100 : ℝ) := le_of_not_ge c2
      have hnn1 : 0 ≤ 2*S^2 / 9 - (3 - S)^2 / 6 := by nlinarith
      have hinc : 2*S^2 / 9 - (3 - S)^2 / 6 ≤ 2*(220/100 : ℝ)^2 / 9 - (3 - 220/100)^2 / 6 := by nlinarith
      have hinc3 : (2*S^2 / 9 - (3 - S)^2 / 6)^3 ≤ (2*(220/100 : ℝ)^2 / 9 - (3 - 220/100)^2 / 6)^3 :=
        pow_le_pow_left₀ hnn1 hinc 3
      have hdec9 : (3 - S)^9 ≤ (3 - 219/100 : ℝ)^9 := pow_le_pow_left₀ (by linarith) (by linarith) 9
      have h1 : (2:ℝ)^31 * S * (2*S^2 / 9)^3 * (S / 3)^9 / 8900 ≤
          (2:ℝ)^31 * (220/100) * (2*(220/100)^2 / 9)^3 * ((220/100) / 3)^9 / 8900 := by
        have : 0 ≤ S := by linarith
        gcongr
      have h2 : (2*S^2 / 9 - (3 - S)^2 / 6)^3 * (3 - S)^9 ≤
          (2*(220/100 : ℝ)^2 / 9 - (3 - 220/100)^2 / 6)^3 * (3 - 219/100 : ℝ)^9 :=
        mul_le_mul hinc3 hdec9 (pow_nonneg (by linarith) 9) (by norm_num)
      have hbox : (2:ℝ)^31 * (220/100 : ℝ) * (2*(220/100)^2 / 9)^3 * ((220/100) / 3)^9 / 8900 *
          ((2*(220/100 : ℝ)^2 / 9 - (3 - 220/100)^2 / 6)^3 * (3 - 219/100 : ℝ)^9) ≤ 5800 := by norm_num
      exact le_trans (mul_le_mul h1 h2 (mul_nonneg (pow_nonneg hnn1 3) (pow_nonneg (by linarith) 9)) (by norm_num)) hbox

/-- Pattern 4 bound: v1 ≤ u1 ≤ u2 ≤ v2 ≤ u3 ≤ v3 ≤ 1, S ≥ 2 ⇒ Φ₃ ≤ 5800. -/
private lemma Phi3_pat4_bound (u1 u2 u3 v1 v2 v3 : ℝ)
    (hS : u1 + u2 + u3 = v1 + v2 + v3) (hS2 : 2 ≤ u1 + u2 + u3)
    (hv1 : 0 ≤ v1) (h1 : v1 ≤ u1) (h2 : u1 ≤ u2) (h3 : u2 ≤ v2) (h4 : v2 ≤ u3) (h5 : u3 ≤ v3) (hv3 : v3 ≤ 1) :
    Phi3 u1 u2 u3 v1 v2 v3 ≤ 5800 := by
  set a := (u1 + u2) / 2
  have hc1 := Phi3_collapse_u12 u1 u2 u3 v1 v2 v3 hS hS2 (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) hv1 (by linarith) (by linarith) (by linarith) (by linarith) hv3
    (by nlinarith) (by nlinarith) (by nlinarith)
  set S := a + a + u3
  have hSa : S = u1 + u2 + u3 := by simp only [S, a]; ring
  have hm := Phi3_master_large_S a a u3 v1 v2 v3 (by linarith) (by linarith)
    (by simp [a]; linarith) le_rfl (by simp [a]; linarith) (by linarith)
    hv1 (by linarith) (by linarith) hv3
  -- Gaps: x = a - v1, y = v2 - a, z = u3 - v2, t = v3 - u3; equal sum => x = y + t, D = v3 - v1 = 2(y+t)+z ≤ 3 - S
  set x := a - v1; set y := v2 - a; set z := u3 - v2; set t := v3 - u3
  set D := v3 - v1
  have hy0 : 0 ≤ y := by simp [y, a]; linarith
  have hz0 : 0 ≤ z := by linarith
  have ht0 : 0 ≤ t := by linarith
  have hx_eq : x = y + t := by simp only [x, y, t]; linarith
  have hD_eq : D = 2 * (y + t) + z := by simp only [D, y, z, t]; linarith
  have hD0 : 0 ≤ D := by linarith
  have hDw : D ≤ 3 - S := by
    have : v1 ≥ S - 2 := by linarith
    linarith
  have hdist_eq : ((|a - v1| * |a - v2| * |a - v3|) *
      (|a - v1| * |a - v2| * |a - v3|) *
      (|u3 - v1| * |u3 - v2| * |u3 - v3|)) =
      (y + t)^2 * y^2 * (y + z + t)^2 * (2*y + z + t) * z * t := by
    have e1 : |a - v1| = y + t := by rw [show a - v1 = y + t by linarith, abs_of_nonneg (by linarith)]
    have e2 : |a - v2| = y := by rw [show a - v2 = -y by simp only [y]; ring, abs_neg, abs_of_nonneg hy0]
    have e3 : |a - v3| = y + z + t := by
      rw [show a - v3 = -(y + z + t) by simp only [y, z, t]; ring, abs_neg, abs_of_nonneg (by linarith)]
    have e4 : |u3 - v1| = 2*y + z + t := by
      rw [show u3 - v1 = 2*y + z + t by simp only [y, z, t]; linarith, abs_of_nonneg (by linarith)]
    have e5 : |u3 - v2| = z := abs_of_nonneg hz0
    have e6 : |u3 - v3| = t := by rw [show u3 - v3 = -t by simp only [t]; ring, abs_neg, abs_of_nonneg ht0]
    rw [e1, e2, e3, e4, e5, e6]; ring
  have hdist_le : (y + t)^2 * y^2 * (y + z + t)^2 * (2*y + z + t) * z * t ≤ D^9 / 8900 := by
    by_cases hDzero : D = 0
    · have : y + t = 0 := by linarith
      rw [this, hDzero]; norm_num
    · have hDpos : 0 < D := lt_of_le_of_ne hD0 (Ne.symm hDzero)
      set A := (y + t) / D
      have hA0 : 0 ≤ A := by positivity
      have hA1 : A ≤ 1/2 := by simp only [A]; rw [div_le_iff₀ hDpos]; linarith
      have hy2t : y^2 * t ≤ (4/27 : ℝ) * (y + t)^3 := by
        have := amgm3_nonneg (y / 2) (y / 2) t (by linarith) (by linarith) ht0
        have heq : (y / 2 + y / 2 + t) / 3 = (y + t) / 3 := by ring
        rw [heq] at this; linarith
      have h2yzt : 2*y + z + t ≤ D := by linarith
      have hB := pat45_B4_bound A hA0 hA1
      have hyt : y + t = A * D := by simp only [A]; field_simp
      have hz_eq : z = (1 - 2*A) * D := by linarith
      have hyzt : y + z + t = (1 - A) * D := by linarith
      have hrew : (4/27 : ℝ) * (y + t)^5 * (y + z + t)^2 * D * z =
          D^9 * ((4/27 : ℝ) * A^5 * (1 - 2*A) * (1 - A)^2) := by
        have halg : ∀ p q r D' A' : ℝ, p = A' * D' → q = (1 - A') * D' → r = (1 - 2*A') * D' →
            (4/27 : ℝ) * p^5 * q^2 * D' * r = D'^9 * ((4/27 : ℝ) * A'^5 * (1 - 2*A') * (1 - A')^2) := by
          intro p q r D' A' h1 h2 h3; rw [h1, h2, h3]; ring
        exact halg (y + t) (y + z + t) z D A hyt hyzt hz_eq
      have hstepA : (y + t)^2 * y^2 * (y + z + t)^2 * (2*y + z + t) * z * t ≤
          (4/27 : ℝ) * (y + t)^5 * (y + z + t)^2 * D * z := by
        have halg1 : ∀ p q r y' t' w : ℝ, p^2 * y'^2 * q^2 * w * r * t' = (p^2 * q^2 * r) * (y'^2 * t') * w := by intros; ring
        have halg2 : ∀ p q r D' : ℝ, (p^2 * q^2 * r) * ((4/27 : ℝ) * p^3) * D' = (4/27 : ℝ) * p^5 * q^2 * D' * r := by intros; ring
        rw [halg1 (y+t) (y+z+t) z y t (2*y+z+t), ← halg2 (y+t) (y+z+t) z D]
        have hnn_pre : 0 ≤ (y + t)^2 * (y + z + t)^2 * z := mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hz0
        have hnn_mid : 0 ≤ (4/27 : ℝ) * (y + t)^3 := mul_nonneg (by norm_num) (pow_nonneg (by linarith) 3)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hy2t hnn_pre) h2yzt (by linarith) (mul_nonneg hnn_pre hnn_mid)
      calc (y + t)^2 * y^2 * (y + z + t)^2 * (2*y + z + t) * z * t
          ≤ (4/27 : ℝ) * (y + t)^5 * (y + z + t)^2 * D * z := hstepA
        _ = D^9 * ((4/27 : ℝ) * A^5 * (1 - 2*A) * (1 - A)^2) := hrew
        _ ≤ D^9 * (1 / 8900) := mul_le_mul_of_nonneg_left hB (pow_nonneg hD0 9)
        _ = D^9 / 8900 := by ring
  refine le_trans hc1 (le_trans hm ?_)
  rw [hdist_eq]
  have hstep : (2:ℝ)^31 * S * (2*S^2 / 9)^3 * (2*S^2 / 9 - D^2 / 6)^3 * (S / 3)^9 *
      ((y + t)^2 * y^2 * (y + z + t)^2 * (2*y + z + t) * z * t) ≤
      (2:ℝ)^31 * S * (2*S^2 / 9)^3 * (2*S^2 / 9 - D^2 / 6)^3 * (S / 3)^9 * (D^9 / 8900) := by
    have hnn_v : 0 ≤ 2*S^2 / 9 - D^2 / 6 := quad_diff_nn (by linarith) hD0 (by linarith)
    have hnn_S : 0 ≤ S := by linarith
    exact mul_le_mul_of_nonneg_left hdist_le (by positivity)
  exact le_trans hstep (pat45_SD_bound S D (by linarith) (by linarith) hD0 hDw)

/-- Pattern 5 bound: v1 ≤ u1 ≤ v2 ≤ u2 ≤ u3 ≤ v3 ≤ 1, S ≥ 2 ⇒ Φ₃ ≤ 5800. -/
private lemma Phi3_pat5_bound (u1 u2 u3 v1 v2 v3 : ℝ)
    (hS : u1 + u2 + u3 = v1 + v2 + v3) (hS2 : 2 ≤ u1 + u2 + u3)
    (hv1 : 0 ≤ v1) (h1 : v1 ≤ u1) (h2 : u1 ≤ v2) (h3 : v2 ≤ u2) (h4 : u2 ≤ u3) (h5 : u3 ≤ v3) (hv3 : v3 ≤ 1) :
    Phi3 u1 u2 u3 v1 v2 v3 ≤ 5800 := by
  -- Collapse (u2, u3) -> (c, c) via Phi3_swap_u12/u23
  set c := (u2 + u3) / 2
  have hc1 : Phi3 u1 u2 u3 v1 v2 v3 ≤ Phi3 u1 c c v1 v2 v3 := by
    rw [Phi3_swap_u12 u1 u2 u3, Phi3_swap_u23 u2 u1 u3,
        Phi3_swap_u12 u1 c c, Phi3_swap_u23 c u1 c]
    exact Phi3_collapse_u12 u2 u3 u1 v1 v2 v3 (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      hv1 (by linarith) (by linarith) (by linarith) (by linarith) hv3
      (by nlinarith) (by nlinarith) (by nlinarith)
  set S := u1 + c + c
  have hSc : S = u1 + u2 + u3 := by simp [S, c]; ring
  have hm := Phi3_master_large_S u1 c c v1 v2 v3 (by linarith) (by linarith)
    (by linarith) (by simp [c]; linarith) le_rfl (by simp [c]; linarith)
    hv1 (by linarith) (by linarith) hv3
  -- Gaps: x = u1 - v1, y = v2 - u1, z = c - v2, t = v3 - c; equal sum => t = x + z, D = v3 - v1 = 2(x+z)+y ≤ 3 - S
  set x := u1 - v1; set y := v2 - u1; set z := c - v2; set t := v3 - c
  set D := v3 - v1
  have hx0 : 0 ≤ x := by linarith
  have hy0 : 0 ≤ y := by linarith
  have hz0 : 0 ≤ z := by simp [z, c]; linarith
  have ht_eq : t = x + z := by simp only [x, z, t]; linarith
  have hD_eq : D = 2 * (x + z) + y := by simp only [D, x, y, z]; linarith
  have hD0 : 0 ≤ D := by linarith
  have hDw : D ≤ 3 - S := by
    have : v1 ≥ S - 2 := by linarith
    linarith
  have hdist_eq : ((|u1 - v1| * |u1 - v2| * |u1 - v3|) *
      (|c - v1| * |c - v2| * |c - v3|) *
      (|c - v1| * |c - v2| * |c - v3|)) =
      (x + z)^2 * z^2 * (x + y + z)^2 * (x + y + 2*z) * y * x := by
    have e1 : |u1 - v1| = x := abs_of_nonneg hx0
    have e2 : |u1 - v2| = y := by rw [show u1 - v2 = -y by simp only [y]; ring, abs_neg, abs_of_nonneg hy0]
    have e3 : |u1 - v3| = x + y + 2*z := by
      rw [show u1 - v3 = -(x + y + 2*z) by simp only [x, y, z]; linarith, abs_neg, abs_of_nonneg (by linarith)]
    have e4 : |c - v1| = x + y + z := by
      rw [show c - v1 = x + y + z by simp only [x, y, z]; ring, abs_of_nonneg (by linarith)]
    have e5 : |c - v2| = z := abs_of_nonneg hz0
    have e6 : |c - v3| = x + z := by
      rw [show c - v3 = -(x + z) by simp only [x, z]; linarith, abs_neg, abs_of_nonneg (by linarith)]
    rw [e1, e2, e3, e4, e5, e6]; ring
  have hdist_le : (x + z)^2 * z^2 * (x + y + z)^2 * (x + y + 2*z) * y * x ≤ D^9 / 8900 := by
    by_cases hDzero : D = 0
    · have : x + z = 0 := by linarith
      rw [this, hDzero]; norm_num
    · have hDpos : 0 < D := lt_of_le_of_ne hD0 (Ne.symm hDzero)
      set A := (x + z) / D
      have hA0 : 0 ≤ A := by positivity
      have hA1 : A ≤ 1/2 := by simp only [A]; rw [div_le_iff₀ hDpos]; linarith
      have hz2x : z^2 * x ≤ (4/27 : ℝ) * (x + z)^3 := by
        have := amgm3_nonneg (z / 2) (z / 2) x (by linarith) (by linarith) hx0
        have heq : (z / 2 + z / 2 + x) / 3 = (x + z) / 3 := by ring
        rw [heq] at this; linarith
      have hxy2z : x + y + 2*z ≤ D := by linarith
      have hB := pat45_B4_bound A hA0 hA1
      have hxz : x + z = A * D := by simp only [A]; field_simp
      have hy_eq : y = (1 - 2*A) * D := by linarith
      have hxyz : x + y + z = (1 - A) * D := by linarith
      have hrew : (4/27 : ℝ) * (x + z)^5 * (x + y + z)^2 * D * y =
          D^9 * ((4/27 : ℝ) * A^5 * (1 - 2*A) * (1 - A)^2) := by
        have halg : ∀ p q r D' A' : ℝ, p = A' * D' → q = (1 - A') * D' → r = (1 - 2*A') * D' →
            (4/27 : ℝ) * p^5 * q^2 * D' * r = D'^9 * ((4/27 : ℝ) * A'^5 * (1 - 2*A') * (1 - A')^2) := by
          intro p q r D' A' h1 h2 h3; rw [h1, h2, h3]; ring
        exact halg (x + z) (x + y + z) y D A hxz hxyz hy_eq
      have hstepA : (x + z)^2 * z^2 * (x + y + z)^2 * (x + y + 2*z) * y * x ≤
          (4/27 : ℝ) * (x + z)^5 * (x + y + z)^2 * D * y := by
        have halg1 : ∀ p q r z' x' w : ℝ, p^2 * z'^2 * q^2 * w * r * x' = (p^2 * q^2 * r) * (z'^2 * x') * w := by intros; ring
        have halg2 : ∀ p q r D' : ℝ, (p^2 * q^2 * r) * ((4/27 : ℝ) * p^3) * D' = (4/27 : ℝ) * p^5 * q^2 * D' * r := by intros; ring
        rw [halg1 (x+z) (x+y+z) y z x (x+y+2*z), ← halg2 (x+z) (x+y+z) y D]
        have hnn_pre : 0 ≤ (x + z)^2 * (x + y + z)^2 * y := mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hy0
        have hnn_mid : 0 ≤ (4/27 : ℝ) * (x + z)^3 := mul_nonneg (by norm_num) (pow_nonneg (by linarith) 3)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hz2x hnn_pre) hxy2z (by linarith) (mul_nonneg hnn_pre hnn_mid)
      calc (x + z)^2 * z^2 * (x + y + z)^2 * (x + y + 2*z) * y * x
          ≤ (4/27 : ℝ) * (x + z)^5 * (x + y + z)^2 * D * y := hstepA
        _ = D^9 * ((4/27 : ℝ) * A^5 * (1 - 2*A) * (1 - A)^2) := hrew
        _ ≤ D^9 * (1 / 8900) := mul_le_mul_of_nonneg_left hB (pow_nonneg hD0 9)
        _ = D^9 / 8900 := by ring
  refine le_trans hc1 (le_trans hm ?_)
  rw [hdist_eq]
  have hstep : (2:ℝ)^31 * S * (2*S^2 / 9)^3 * (2*S^2 / 9 - D^2 / 6)^3 * (S / 3)^9 *
      ((x + z)^2 * z^2 * (x + y + z)^2 * (x + y + 2*z) * y * x) ≤
      (2:ℝ)^31 * S * (2*S^2 / 9)^3 * (2*S^2 / 9 - D^2 / 6)^3 * (S / 3)^9 * (D^9 / 8900) := by
    have hnn_v : 0 ≤ 2*S^2 / 9 - D^2 / 6 := quad_diff_nn (by linarith) hD0 (by linarith)
    have hnn_S : 0 ≤ S := by linarith
    exact mul_le_mul_of_nonneg_left hdist_le (by positivity)
  exact le_trans hstep (pat45_SD_bound S D (by linarith) (by linarith) hD0 hDw)

/-- Pattern 1 bound: v1 ≤ u1 ≤ u2 ≤ u3 ≤ v2 ≤ v3 ≤ 1, S ≥ 2 ⇒ Φ₃ ≤ Φ₃_1D(s*). -/
private lemma Phi3_pat1_bound (s_star : ℝ)
    (hmax : ∀ s : ℝ, 2 / 3 ≤ s → s ≤ 1 → Phi3_1D s ≤ Phi3_1D s_star)
    (u1 u2 u3 v1 v2 v3 : ℝ)
    (hS : u1 + u2 + u3 = v1 + v2 + v3) (hS2 : 2 ≤ u1 + u2 + u3)
    (hv1 : 0 ≤ v1) (h1 : v1 ≤ u1) (h2 : u1 ≤ u2) (h3 : u2 ≤ u3) (h4 : u3 ≤ v2) (h5 : v2 ≤ v3) (hv3 : v3 ≤ 1) :
    Phi3 u1 u2 u3 v1 v2 v3 ≤ Phi3_1D s_star := by
  set S := u1 + u2 + u3; set s := S / 3
  have hc1 := Phi3_collapse_u123 u1 u2 u3 v1 v2 v3 hS hS2 (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) hv1 (by linarith) (by linarith) (by linarith) (by linarith) hv3
    (Or.inl ⟨by linarith, by linarith, by linarith⟩)
    (Or.inr ⟨by linarith, by linarith, by linarith⟩)
    (Or.inr ⟨by linarith, by linarith, by linarith⟩)
  set b := (v2 + v3) / 2
  have hc2 : Phi3 s s s v1 v2 v3 ≤ Phi3 s s s v1 b b := by
    rw [Phi3_swap s s s v1 v2 v3, Phi3_swap s s s v1 b b,
        Phi3_swap_u12 v1 v2 v3, Phi3_swap_u23 v2 v1 v3,
        Phi3_swap_u12 v1 b b, Phi3_swap_u23 b v1 b]
    have hvs : (v2 - s) * (v3 - s) ≥ 0 := by
      have h2s : s ≤ v2 := by simp [s, S]; linarith
      have h3s : s ≤ v3 := by simp [s, S]; linarith
      nlinarith
    have hcol := Phi3_collapse_u12 v2 v3 v1 s s s (by simp [s, S]; linarith) (by linarith)
      (by linarith) (by linarith) hv1 (by linarith) hv3 (by linarith)
      (by simp [s, S]; linarith) (by simp [s, S]; linarith) (by simp [s, S]; linarith)
      (by simp [s, S]; linarith) (by simp [s, S]; linarith) (by simp [s, S]; linarith)
      hvs hvs hvs
    simpa [b] using hcol
  -- Homogeneity of degree 31: scale by 1 / b ≥ 1!
  have hb_pos : 0 < b := by simp [b]; linarith
  have hb_le1 : b ≤ 1 := by simp [b]; linarith
  have hsc : Phi3 s s s v1 b b ≤ Phi3 (s / b) (s / b) (s / b) (3 * (s / b) - 2) 1 1 := by
    have h1 := Phi3_scale (1 / b) s s s v1 b b (by positivity)
    have hphi_nn : 0 ≤ Phi3 s s s v1 b b := Phi3_nonneg _ _ _ _ _ _ (by unfold A0; simp [s, S, b]; linarith)
    have hge1 : (1 : ℝ) ≤ (1 / b)^31 := one_le_pow₀ ((one_le_div hb_pos).mpr hb_le1)
    have hv1_eq : v1 / b = 3 * (s / b) - 2 := by
      have : v1 = 3 * s - 2 * b := by simp [s, S, b]; linarith
      rw [this]; field_simp
    have heq : Phi3 ((1/b)*s) ((1/b)*s) ((1/b)*s) ((1/b)*v1) ((1/b)*b) ((1/b)*b) =
        Phi3 (s / b) (s / b) (s / b) (3 * (s / b) - 2) 1 1 := by
      rw [← hv1_eq]; congr 1 <;> field_simp
    rw [← heq, h1]
    nlinarith
  have hsb_lo : 2 / 3 ≤ s / b := by
    rw [div_le_div_iff₀ (by norm_num) hb_pos]
    have : 2 * b ≤ 3 * s := by simp [s, S, b]; linarith
    linarith
  have hsb_hi : s / b ≤ 1 := by
    rw [div_le_one hb_pos]; simp [s, S, b]; linarith
  rw [Phi3_pat1_eq_1D (s / b) hsb_lo hsb_hi] at hsc
  exact le_trans (le_trans (le_trans hc1 hc2) hsc) (hmax (s / b) hsb_lo hsb_hi)

/-- Complete Case 3 (S ≥ 2): exhaustive 10-ordering classification proves Φ₃(u, v) ≤ Φ₃_1D(s*). -/
private lemma Phi3_le_large_S (s_star : ℝ)
    (hmax : ∀ s : ℝ, 2 / 3 ≤ s → s ≤ 1 → Phi3_1D s ≤ Phi3_1D s_star)
    (hge : 5800 ≤ Phi3_1D s_star)
    (u1 u2 u3 v1 v2 v3 : ℝ)
    (hS : u1 + u2 + u3 = v1 + v2 + v3) (hS2 : 2 ≤ u1 + u2 + u3)
    (hu1 : 0 ≤ u1) (hu12 : u1 ≤ u2) (hu23 : u2 ≤ u3) (hu3 : u3 ≤ 1)
    (hv1 : 0 ≤ v1) (hv12 : v1 ≤ v2) (hv23 : v2 ≤ v3) (hv3 : v3 ≤ 1)
    (hv1u1 : v1 ≤ u1) :
    Phi3 u1 u2 u3 v1 v2 v3 ≤ Phi3_1D s_star := by
  -- Helper: if v1 ≤ u1, v2 ≤ u2, v3 ≤ u3 and equal sum, then u = v so Φ₃ = 0
  have hdom : v2 ≤ u2 → v3 ≤ u3 → Phi3 u1 u2 u3 v1 v2 v3 ≤ Phi3_1D s_star := by
    intro h2 h3
    have e1 : u1 = v1 := by linarith
    have e2 : u2 = v2 := by linarith
    have e3 : u3 = v3 := by linarith
    rw [e1, e2, e3]
    have h0 : Phi3 v1 v2 v3 v1 v2 v3 = 0 := by unfold Phi3; simp
    rw [h0]; linarith
  by_cases h_v2_u1 : v2 ≤ u1
  · by_cases h_v3_u3 : v3 ≤ u3
    · exact hdom (by linarith) h_v3_u3
    · -- v1 ≤ v2 ≤ u1 ≤ u2 ≤ u3 ≤ v3: Pattern 2!
      exact le_trans (Phi3_pat2_bound u1 u2 u3 v1 v2 v3 hS hS2 hv1 hv12 h_v2_u1 hu12 hu23 (le_of_not_ge h_v3_u3) hv3) hge
  · have h_u1_v2 : u1 ≤ v2 := le_of_not_ge h_v2_u1
    by_cases h_u2_v2 : u2 ≤ v2
    · by_cases h_u3_v2 : u3 ≤ v2
      · -- v1 ≤ u1 ≤ u2 ≤ u3 ≤ v2 ≤ v3: Pattern 1!
        exact Phi3_pat1_bound s_star hmax u1 u2 u3 v1 v2 v3 hS hS2 hv1 hv1u1 hu12 hu23 h_u3_v2 hv23 hv3
      · have h_v2_u3 : v2 ≤ u3 := le_of_not_ge h_u3_v2
        by_cases h_v3_u3 : v3 ≤ u3
        · -- v1 ≤ u1 ≤ u2 ≤ v2 ≤ v3 ≤ u3: Pattern 3!
          exact le_trans (Phi3_pat3_bound u1 u2 u3 v1 v2 v3 hS hS2 hv1 hv1u1 hu12 h_u2_v2 hv23 h_v3_u3 hu3) hge
        · -- v1 ≤ u1 ≤ u2 ≤ v2 ≤ u3 ≤ v3: Pattern 4!
          exact le_trans (Phi3_pat4_bound u1 u2 u3 v1 v2 v3 hS hS2 hv1 hv1u1 hu12 h_u2_v2 h_v2_u3 (le_of_not_ge h_v3_u3) hv3) hge
    · have h_v2_u2 : v2 ≤ u2 := le_of_not_ge h_u2_v2
      by_cases h_v3_u3 : v3 ≤ u3
      · exact hdom h_v2_u2 h_v3_u3
      · -- v1 ≤ u1 ≤ v2 ≤ u2 ≤ u3 ≤ v3: Pattern 5!
        exact le_trans (Phi3_pat5_bound u1 u2 u3 v1 v2 v3 hS hS2 hv1 hv1u1 h_u1_v2 h_v2_u2 hu23 (le_of_not_ge h_v3_u3) hv3) hge

/-! ### GRAND EXACT GLOBAL MAXIMUM THEOREM FOR Φ₃ -/

/-- Exact Sharp Global Maximum of Φ₃ on the equal-sum cube {u, v ∈ [0, 1]³ : ∑ u_i = ∑ v_j}:
    Φ₃(u, v) ≤ Φ₃_1D(s*) ≈ 5979.85945798 < 5980, attained at u = (s*, s*, s*), v = (3s*-2, 1, 1). -/
theorem Phi3_global_max_exact :
    ∃ s_star : ℝ, (7809236 / 10000000 : ℝ) < s_star ∧ s_star < (7809237 / 10000000 : ℝ) ∧
      Q_crit s_star = 0 ∧
      (597983 / 100 : ℝ) < Phi3_1D s_star ∧ Phi3_1D s_star < 5980 ∧
      Phi3 s_star s_star s_star (3*s_star - 2) 1 1 = Phi3_1D s_star ∧
      (∀ u1 u2 u3 v1 v2 v3 : ℝ,
        0 ≤ u1 → u1 ≤ 1 → 0 ≤ u2 → u2 ≤ 1 → 0 ≤ u3 → u3 ≤ 1 →
        0 ≤ v1 → v1 ≤ 1 → 0 ≤ v2 → v2 ≤ 1 → 0 ≤ v3 → v3 ≤ 1 →
        u1 + u2 + u3 = v1 + v2 + v3 →
        Phi3 u1 u2 u3 v1 v2 v3 ≤ Phi3_1D s_star) := by
  rcases Phi3_1D_exact_max with ⟨s_star, hs_lo, hs_hi, hQ0, hmax, hlb, hub⟩
  have hge5800 : 5800 ≤ Phi3_1D s_star := by linarith
  refine ⟨s_star, hs_lo, hs_hi, hQ0, hlb, hub,
    Phi3_pat1_eq_1D s_star (by linarith) (by linarith), ?_⟩
  intro u1 u2 u3 v1 v2 v3 hu1 hu1' hu2 hu2' hu3 hu3' hv1 hv1' hv2 hv2' hv3 hv3' hsum
  -- Sort u and v
  rcases exists_sorted_u u1 u2 u3 v1 v2 v3 hu1 hu1' hu2 hu2' hu3 hu3' with
    ⟨a1, a2, a3, ha1, ha12, ha23, ha3, hsuma, hphia⟩
  rw [← hphia, Phi3_swap]
  rcases exists_sorted_u v1 v2 v3 a1 a2 a3 hv1 hv1' hv2 hv2' hv3 hv3' with
    ⟨b1, b2, b3, hb1, hb12, hb23, hb3, hsumb, hphib⟩
  rw [← hphib, Phi3_swap]
  have hsum' : a1 + a2 + a3 = b1 + b2 + b3 := by linarith
  -- Normalize by M = max(a3, b3)
  set M := max a3 b3
  by_cases hM0 : M = 0
  · have : a3 = 0 := le_antisymm (hM0 ▸ le_max_left a3 b3) (by linarith)
    have : b3 = 0 := le_antisymm (hM0 ▸ le_max_right a3 b3) (by linarith)
    have : a1 = 0 := by linarith
    have : a2 = 0 := by linarith
    have : b1 = 0 := by linarith
    have : b2 = 0 := by linarith
    subst_vars; unfold Phi3 A0 A1 A2 A3; norm_num; linarith
  · have hM_pos : 0 < M := lt_of_le_of_ne (le_trans (by linarith) (le_max_left a3 b3)) (Ne.symm hM0)
    have hM_le1 : M ≤ 1 := max_le ha3 hb3
    have hscale : Phi3 a1 a2 a3 b1 b2 b3 ≤ Phi3 (a1/M) (a2/M) (a3/M) (b1/M) (b2/M) (b3/M) := by
      have h1 := Phi3_scale (1/M) a1 a2 a3 b1 b2 b3 (by positivity)
      have hnn := Phi3_nonneg a1 a2 a3 b1 b2 b3 (by unfold A0; linarith)
      have hge1 : (1 : ℝ) ≤ (1 / M)^31 := one_le_pow₀ ((one_le_div hM_pos).mpr hM_le1)
      have heq : Phi3 ((1/M)*a1) ((1/M)*a2) ((1/M)*a3) ((1/M)*b1) ((1/M)*b2) ((1/M)*b3) =
          Phi3 (a1/M) (a2/M) (a3/M) (b1/M) (b2/M) (b3/M) := by congr 1 <;> ring
      rw [← heq, h1]; nlinarith
    refine le_trans hscale ?_
    set x1 := a1/M; set x2 := a2/M; set x3 := a3/M
    set y1 := b1/M; set y2 := b2/M; set y3 := b3/M
    have hx1 : 0 ≤ x1 := div_nonneg ha1 (le_of_lt hM_pos)
    have hx12 : x1 ≤ x2 := div_le_div_of_nonneg_right ha12 (le_of_lt hM_pos)
    have hx23 : x2 ≤ x3 := div_le_div_of_nonneg_right ha23 (le_of_lt hM_pos)
    have hx3 : x3 ≤ 1 := (div_le_one hM_pos).mpr (le_max_left a3 b3)
    have hy1 : 0 ≤ y1 := div_nonneg hb1 (le_of_lt hM_pos)
    have hy12 : y1 ≤ y2 := div_le_div_of_nonneg_right hb12 (le_of_lt hM_pos)
    have hy23 : y2 ≤ y3 := div_le_div_of_nonneg_right hb23 (le_of_lt hM_pos)
    have hy3 : y3 ≤ 1 := (div_le_one hM_pos).mpr (le_max_right a3 b3)
    have hxy_sum : x1 + x2 + x3 = y1 + y2 + y3 := by
      simp only [x1, x2, x3, y1, y2, y3]; field_simp; exact hsum'
    have hmax1 : x3 = 1 ∨ y3 = 1 := by
      rcases max_choice a3 b3 with h | h
      · left; simp only [x3, M, h]; exact div_self (by linarith)
      · right; simp only [y3, M, h]; exact div_self (by linarith)
    -- Split by S = x1 + x2 + x3
    by_cases hS_small : x1 + x2 + x3 ≤ 396 / 256
    · exact le_trans (Phi3_le_small_S x1 x2 x3 y1 y2 y3 hxy_sum hx1 (by linarith) (by linarith)
        hy1 (by linarith) (by linarith) hS_small) hge5800
    · by_cases hS_mid : x1 + x2 + x3 ≤ 2
      · rcases hmax1 with hx3_1 | hy3_1
        · rw [Phi3_swap, hx3_1]
          exact le_trans (Phi3_le_mid_S y1 y2 y3 x1 x2 hy1 hy12 hy23 hy3 hx1 hx12 (by linarith)
            (by linarith) (by linarith) (by linarith)) hge5800
        · rw [hy3_1]
          exact le_trans (Phi3_le_mid_S x1 x2 x3 y1 y2 hx1 hx12 hx23 hx3 hy1 hy12 (by linarith)
            (by linarith) (by linarith) (by linarith)) hge5800
      · have hS2 : 2 ≤ x1 + x2 + x3 := le_of_not_ge hS_mid
        by_cases hyx : y1 ≤ x1
        · exact Phi3_le_large_S s_star hmax hge5800 x1 x2 x3 y1 y2 y3 hxy_sum hS2
            hx1 hx12 hx23 hx3 hy1 hy12 hy23 hy3 hyx
        · rw [Phi3_swap]
          exact Phi3_le_large_S s_star hmax hge5800 y1 y2 y3 x1 x2 x3 hxy_sum.symm (by linarith)
            hy1 hy12 hy23 hy3 hx1 hx12 hx23 hx3 (le_of_not_ge hyx)

/-- Corollary: Φ₃(u, v) < 5980 on the entire equal-sum unit cube. -/
theorem Phi3_le_5980 (u1 u2 u3 v1 v2 v3 : ℝ)
    (hu1 : 0 ≤ u1) (hu1' : u1 ≤ 1) (hu2 : 0 ≤ u2) (hu2' : u2 ≤ 1) (hu3 : 0 ≤ u3) (hu3' : u3 ≤ 1)
    (hv1 : 0 ≤ v1) (hv1' : v1 ≤ 1) (hv2 : 0 ≤ v2) (hv2' : v2 ≤ 1) (hv3 : 0 ≤ v3) (hv3' : v3 ≤ 1)
    (hsum : u1 + u2 + u3 = v1 + v2 + v3) :
    Phi3 u1 u2 u3 v1 v2 v3 < 5980 := by
  rcases Phi3_global_max_exact with ⟨s_star, _, _, _, _, hub, _, hall⟩
  exact lt_of_le_of_lt (hall u1 u2 u3 v1 v2 v3 hu1 hu1' hu2 hu2' hu3 hu3' hv1 hv1' hv2 hv2' hv3 hv3' hsum) hub

end SSRK3
