import SSRK3.Phi3GlobalMax

namespace SSRK3

set_option maxHeartbeats 400000

/-- Generic telescoping product Lipschitz lemma for two non-negative factors. -/
private lemma prod2_lipschitz {x1 x2 y1 y2 B1 B2 d1 d2 : ℝ}
    (hx1 : 0 ≤ x1) (hx1' : x1 ≤ B1) (hx2 : 0 ≤ x2) (hx2' : x2 ≤ B2)
    (hy1 : 0 ≤ y1) (hy1' : y1 ≤ B1) (hy2 : 0 ≤ y2) (hy2' : y2 ≤ B2)
    (hd1 : |x1 - y1| ≤ d1) (hd2 : |x2 - y2| ≤ d2) :
    |x1 * x2 - y1 * y2| ≤ d1 * B2 + B1 * d2 := by
  have hB1 : 0 ≤ B1 := le_trans hx1 hx1'
  calc |x1 * x2 - y1 * y2| = |(x1 - y1) * x2 + y1 * (x2 - y2)| := by ring_nf
    _ ≤ |(x1 - y1) * x2| + |y1 * (x2 - y2)| := abs_add_le _ _
    _ = |x1 - y1| * x2 + y1 * |x2 - y2| := by rw [abs_mul, abs_mul, abs_of_nonneg hx2, abs_of_nonneg hy1]
    _ ≤ d1 * B2 + B1 * d2 := by
        have h1 : |x1 - y1| * x2 ≤ d1 * B2 := mul_le_mul hd1 hx2' hx2 (le_trans (abs_nonneg _) hd1)
        have h2 : y1 * |x2 - y2| ≤ B1 * d2 := mul_le_mul hy1' hd2 (abs_nonneg _) hB1
        linarith

/-- Generic telescoping product Lipschitz lemma for four non-negative factors. -/
private lemma prod4_lipschitz {x1 x2 x3 x4 y1 y2 y3 y4 B1 B2 B3 B4 d1 d2 d3 d4 : ℝ}
    (hx1 : 0 ≤ x1) (hx1' : x1 ≤ B1) (hx2 : 0 ≤ x2) (hx2' : x2 ≤ B2)
    (hx3 : 0 ≤ x3) (hx3' : x3 ≤ B3) (hx4 : 0 ≤ x4) (hx4' : x4 ≤ B4)
    (hy1 : 0 ≤ y1) (hy1' : y1 ≤ B1) (hy2 : 0 ≤ y2) (hy2' : y2 ≤ B2)
    (hy3 : 0 ≤ y3) (hy3' : y3 ≤ B3) (hy4 : 0 ≤ y4) (hy4' : y4 ≤ B4)
    (hd1 : |x1 - y1| ≤ d1) (hd2 : |x2 - y2| ≤ d2)
    (hd3 : |x3 - y3| ≤ d3) (hd4 : |x4 - y4| ≤ d4) :
    |x1 * x2 * x3 * x4 - y1 * y2 * y3 * y4| ≤
    (d1 * B2 + B1 * d2) * (B3 * B4) + (B1 * B2) * (d3 * B4 + B3 * d4) := by
  have h12 := prod2_lipschitz hx1 hx1' hx2 hx2' hy1 hy1' hy2 hy2' hd1 hd2
  have h34 := prod2_lipschitz hx3 hx3' hx4 hx4' hy3 hy3' hy4 hy4' hd3 hd4
  have hB1 : 0 ≤ B1 := le_trans hx1 hx1'
  have hB3 : 0 ≤ B3 := le_trans hx3 hx3'
  have hx12 : 0 ≤ x1 * x2 := mul_nonneg hx1 hx2
  have hx12' : x1 * x2 ≤ B1 * B2 := mul_le_mul hx1' hx2' hx2 hB1
  have hy12 : 0 ≤ y1 * y2 := mul_nonneg hy1 hy2
  have hy12' : y1 * y2 ≤ B1 * B2 := mul_le_mul hy1' hy2' hy2 hB1
  have hx34 : 0 ≤ x3 * x4 := mul_nonneg hx3 hx4
  have hx34' : x3 * x4 ≤ B3 * B4 := mul_le_mul hx3' hx4' hx4 hB3
  have hy34 : 0 ≤ y3 * y4 := mul_nonneg hy3 hy4
  have hy34' : y3 * y4 ≤ B3 * B4 := mul_le_mul hy3' hy4' hy4 hB3
  have h := prod2_lipschitz hx12 hx12' hx34 hx34' hy12 hy12' hy34 hy34' h12 h34
  simpa [mul_assoc] using h

/-- Perturbation bound on Φ₃ when shifting the largest coordinate u3 by ε ∈ [0, min(u3, 1/1000)]
    for sorted u1 ≤ u2 ≤ u3 ≤ 1 and v1 ≤ v2 ≤ v3 ≤ 1:
    |Φ₃(u1, u2, u3, v1, v2, v3) - Φ₃(u1, u2, u3 - ε, v1, v2, v3)| ≤ 1.3 × 10¹¹ · ε. -/
theorem Phi3_perturb_u3 (u1 u2 u3 v1 v2 v3 ε : ℝ)
    (hu1 : 0 ≤ u1) (hu12 : u1 ≤ u2) (hu23 : u2 ≤ u3) (hu3 : u3 ≤ 1)
    (hv1 : 0 ≤ v1) (hv12 : v1 ≤ v2) (hv23 : v2 ≤ v3) (hv3 : v3 ≤ 1)
    (hε0 : 0 ≤ ε) (hεu : ε ≤ u3) (hε_small : ε ≤ 1 / 1000) :
    |Phi3 u1 u2 u3 v1 v2 v3 - Phi3 u1 u2 (u3 - ε) v1 v2 v3| ≤ (130000000000 : ℝ) * ε := by
  set u3' := u3 - ε
  -- Helper: abs (|a^2 - b| - |a'^2 - b|) ≤ |a^2 - a'^2| = |a - a'| * |a + a'| ≤ 6 * ε
  have hdiff_sq : ∀ (a a' b : ℝ), |a - a'| = ε → |a| ≤ 3 → |a'| ≤ 3 →
      abs (|a^2 - b| - |a'^2 - b|) ≤ 6 * ε := by
    intro a a' b hd ha ha'
    calc abs (|a^2 - b| - |a'^2 - b|) ≤ |(a^2 - b) - (a'^2 - b)| := abs_abs_sub_abs_le_abs_sub _ _
      _ = |(a - a') * (a + a')| := by ring_nf
      _ = |a - a'| * |a + a'| := abs_mul _ _
      _ ≤ ε * (|a| + |a'|) := by rw [hd]; gcongr; exact abs_add_le a a'
      _ ≤ 6 * ε := by nlinarith
  have hA0 : |A0 u1 u2 u3| ≤ 3 := by unfold A0; rw [abs_le]; constructor <;> linarith
  have hA0' : |A0 u1 u2 u3'| ≤ 3 := by unfold A0; rw [abs_le]; constructor <;> linarith
  have hA1 : |A1 u1 u2 u3| ≤ 1 := by unfold A1; rw [abs_le]; constructor <;> linarith
  have hA1' : |A1 u1 u2 u3'| ≤ 1 + 1/1000 := by unfold A1; rw [abs_le]; constructor <;> linarith
  have hA2 : |A2 u1 u2 u3| ≤ 1 := by unfold A2; rw [abs_le]; constructor <;> linarith
  have hA2' : |A2 u1 u2 u3'| ≤ 1 := by unfold A2; rw [abs_le]; constructor <;> linarith
  have hA3 : |A3 u1 u2 u3| ≤ 2 := by unfold A3; rw [abs_le]; constructor <;> linarith
  have hA3' : |A3 u1 u2 u3'| ≤ 2 := by unfold A3; rw [abs_le]; constructor <;> linarith
  have hB0 : |A0 v1 v2 v3| ≤ 3 := by unfold A0; rw [abs_le]; constructor <;> linarith
  have hB1 : |A1 v1 v2 v3| ≤ 1 := by unfold A1; rw [abs_le]; constructor <;> linarith
  have hB2 : |A2 v1 v2 v3| ≤ 1 := by unfold A2; rw [abs_le]; constructor <;> linarith
  have hB3 : |A3 v1 v2 v3| ≤ 2 := by unfold A3; rw [abs_le]; constructor <;> linarith
  have hsq_le : ∀ (x c : ℝ), 0 ≤ c → |x| ≤ c → x^2 ≤ c^2 := by
    intro x c hc h; rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg x) h 2
  have hsub_le : ∀ (a b M : ℝ), 0 ≤ a → a ≤ M → 0 ≤ b → b ≤ M → |a - b| ≤ M := by
    intro a b M ha ha' hb hb'; rw [abs_le]; constructor <;> linarith
  -- Upper bounds on each square
  have sA0 : (A0 u1 u2 u3)^2 ≤ 9 := by have := hsq_le _ 3 (by norm_num) hA0; norm_num at this; exact this
  have sA0' : (A0 u1 u2 u3')^2 ≤ 9 := by have := hsq_le _ 3 (by norm_num) hA0'; norm_num at this; exact this
  have sA1 : (A1 u1 u2 u3)^2 ≤ 101/100 := by have := hsq_le _ 1 (by norm_num) hA1; rw [one_pow] at this; linarith
  have sA1' : (A1 u1 u2 u3')^2 ≤ 101/100 := by have := hsq_le _ (1+1/1000) (by norm_num) hA1'; norm_num at this; linarith
  have sA2 : (A2 u1 u2 u3)^2 ≤ 1 := by have := hsq_le _ 1 (by norm_num) hA2; simpa using this
  have sA2' : (A2 u1 u2 u3')^2 ≤ 1 := by have := hsq_le _ 1 (by norm_num) hA2'; simpa using this
  have sA3 : (A3 u1 u2 u3)^2 ≤ 4 := by have := hsq_le _ 2 (by norm_num) hA3; norm_num at this; exact this
  have sA3' : (A3 u1 u2 u3')^2 ≤ 4 := by have := hsq_le _ 2 (by norm_num) hA3'; norm_num at this; exact this
  have sB0 : (A0 v1 v2 v3)^2 ≤ 9 := by have := hsq_le _ 3 (by norm_num) hB0; norm_num at this; exact this
  have sB1 : (A1 v1 v2 v3)^2 ≤ 1 := by have := hsq_le _ 1 (by norm_num) hB1; simpa using this
  have sB2 : (A2 v1 v2 v3)^2 ≤ 1 := by have := hsq_le _ 1 (by norm_num) hB2; simpa using this
  have sB3 : (A3 v1 v2 v3)^2 ≤ 4 := by have := hsq_le _ 2 (by norm_num) hB3; norm_num at this; exact this
  -- Perturbation of each A_i
  have dA0 : |A0 u1 u2 u3 - A0 u1 u2 u3'| = ε := by unfold A0; rw [show u1+u2+u3-(u1+u2+u3') = ε by simp [u3'], abs_of_nonneg hε0]
  have dA1 : |A1 u1 u2 u3 - A1 u1 u2 u3'| = ε := by unfold A1; rw [show u1+u2-u3-(u1+u2-u3') = -ε by simp [u3'], abs_neg, abs_of_nonneg hε0]
  have dA2 : |A2 u1 u2 u3 - A2 u1 u2 u3'| = ε := by unfold A2; rw [show u1-u2+u3-(u1-u2+u3') = ε by simp [u3'], abs_of_nonneg hε0]
  have dA3 : |A3 u1 u2 u3 - A3 u1 u2 u3'| = ε := by unfold A3; rw [show u1-u2-u3-(u1-u2-u3') = -ε by simp [u3'], abs_neg, abs_of_nonneg hε0]
  -- Group the 16 factors of Phi3 into 4 columns of 4 factors each:
  -- Col 0: (A0 + B0) * |a1 - b0| * |a2 - b0| * |a3 - b0|  with bounds (6, 9, 9, 9) and diffs (ε, 6ε, 6ε, 6ε)
  -- Col 1: |a0 - b1| * |a1 - b1| * |a2 - b1| * |a3 - b1|  with bounds (9, 101/100, 1, 4) and diffs (6ε, 6ε, 6ε, 6ε)
  -- Col 2: |a0 - b2| * |a1 - b2| * |a2 - b2| * |a3 - b2|  with bounds (9, 101/100, 1, 4) and diffs (6ε, 6ε, 6ε, 6ε)
  -- Col 3: |a0 - b3| * |a1 - b3| * |a2 - b3| * |a3 - b3|  with bounds (9, 4, 4, 4) and diffs (6ε, 6ε, 6ε, 6ε)
  have hC0 := prod4_lipschitz
    (x1 := A0 u1 u2 u3 + A0 v1 v2 v3)
    (x2 := |(A1 u1 u2 u3)^2 - (A0 v1 v2 v3)^2|)
    (x3 := |(A2 u1 u2 u3)^2 - (A0 v1 v2 v3)^2|)
    (x4 := |(A3 u1 u2 u3)^2 - (A0 v1 v2 v3)^2|)
    (y1 := A0 u1 u2 u3' + A0 v1 v2 v3)
    (y2 := |(A1 u1 u2 u3')^2 - (A0 v1 v2 v3)^2|)
    (y3 := |(A2 u1 u2 u3')^2 - (A0 v1 v2 v3)^2|)
    (y4 := |(A3 u1 u2 u3')^2 - (A0 v1 v2 v3)^2|)
    (B1 := 6) (B2 := 9) (B3 := 9) (B4 := 9) (d1 := ε) (d2 := 6*ε) (d3 := 6*ε) (d4 := 6*ε)
    (by unfold A0; linarith) (by unfold A0; linarith)
    (abs_nonneg _) (hsub_le _ _ 9 (sq_nonneg _) (by linarith) (sq_nonneg _) sB0)
    (abs_nonneg _) (hsub_le _ _ 9 (sq_nonneg _) (by linarith) (sq_nonneg _) sB0)
    (abs_nonneg _) (hsub_le _ _ 9 (sq_nonneg _) (by linarith) (sq_nonneg _) sB0)
    (by unfold A0; linarith) (by unfold A0; linarith)
    (abs_nonneg _) (hsub_le _ _ 9 (sq_nonneg _) (by linarith) (sq_nonneg _) sB0)
    (abs_nonneg _) (hsub_le _ _ 9 (sq_nonneg _) (by linarith) (sq_nonneg _) sB0)
    (abs_nonneg _) (hsub_le _ _ 9 (sq_nonneg _) (by linarith) (sq_nonneg _) sB0)
    (by unfold A0; rw [show u1+u2+u3+(v1+v2+v3)-(u1+u2+u3'+(v1+v2+v3)) = ε by simp [u3'], abs_of_nonneg hε0])
    (hdiff_sq _ _ _ dA1 (by linarith) (by linarith))
    (hdiff_sq _ _ _ dA2 (by linarith) (by linarith))
    (hdiff_sq _ _ _ dA3 (by linarith) (by linarith))
  have hC1 := prod4_lipschitz
    (x1 := |(A0 u1 u2 u3)^2 - (A1 v1 v2 v3)^2|) (x2 := |(A1 u1 u2 u3)^2 - (A1 v1 v2 v3)^2|)
    (x3 := |(A2 u1 u2 u3)^2 - (A1 v1 v2 v3)^2|) (x4 := |(A3 u1 u2 u3)^2 - (A1 v1 v2 v3)^2|)
    (y1 := |(A0 u1 u2 u3')^2 - (A1 v1 v2 v3)^2|) (y2 := |(A1 u1 u2 u3')^2 - (A1 v1 v2 v3)^2|)
    (y3 := |(A2 u1 u2 u3')^2 - (A1 v1 v2 v3)^2|) (y4 := |(A3 u1 u2 u3')^2 - (A1 v1 v2 v3)^2|)
    (B1 := 9) (B2 := 101/100) (B3 := 1) (B4 := 4) (d1 := 6*ε) (d2 := 6*ε) (d3 := 6*ε) (d4 := 6*ε)
    (abs_nonneg _) (hsub_le _ _ 9 (sq_nonneg _) sA0 (sq_nonneg _) (by linarith))
    (abs_nonneg _) (hsub_le _ _ (101/100) (sq_nonneg _) sA1 (sq_nonneg _) (by linarith))
    (abs_nonneg _) (hsub_le _ _ 1 (sq_nonneg _) sA2 (sq_nonneg _) sB1)
    (abs_nonneg _) (hsub_le _ _ 4 (sq_nonneg _) sA3 (sq_nonneg _) (by linarith))
    (abs_nonneg _) (hsub_le _ _ 9 (sq_nonneg _) sA0' (sq_nonneg _) (by linarith))
    (abs_nonneg _) (hsub_le _ _ (101/100) (sq_nonneg _) sA1' (sq_nonneg _) (by linarith))
    (abs_nonneg _) (hsub_le _ _ 1 (sq_nonneg _) sA2' (sq_nonneg _) sB1)
    (abs_nonneg _) (hsub_le _ _ 4 (sq_nonneg _) sA3' (sq_nonneg _) (by linarith))
    (hdiff_sq _ _ _ dA0 hA0 hA0')
    (hdiff_sq _ _ _ dA1 (by linarith) (by linarith))
    (hdiff_sq _ _ _ dA2 (by linarith) (by linarith))
    (hdiff_sq _ _ _ dA3 (by linarith) (by linarith))
  have hC2 := prod4_lipschitz
    (x1 := |(A0 u1 u2 u3)^2 - (A2 v1 v2 v3)^2|) (x2 := |(A1 u1 u2 u3)^2 - (A2 v1 v2 v3)^2|)
    (x3 := |(A2 u1 u2 u3)^2 - (A2 v1 v2 v3)^2|) (x4 := |(A3 u1 u2 u3)^2 - (A2 v1 v2 v3)^2|)
    (y1 := |(A0 u1 u2 u3')^2 - (A2 v1 v2 v3)^2|) (y2 := |(A1 u1 u2 u3')^2 - (A2 v1 v2 v3)^2|)
    (y3 := |(A2 u1 u2 u3')^2 - (A2 v1 v2 v3)^2|) (y4 := |(A3 u1 u2 u3')^2 - (A2 v1 v2 v3)^2|)
    (B1 := 9) (B2 := 101/100) (B3 := 1) (B4 := 4) (d1 := 6*ε) (d2 := 6*ε) (d3 := 6*ε) (d4 := 6*ε)
    (abs_nonneg _) (hsub_le _ _ 9 (sq_nonneg _) sA0 (sq_nonneg _) (by linarith))
    (abs_nonneg _) (hsub_le _ _ (101/100) (sq_nonneg _) sA1 (sq_nonneg _) (by linarith))
    (abs_nonneg _) (hsub_le _ _ 1 (sq_nonneg _) sA2 (sq_nonneg _) sB2)
    (abs_nonneg _) (hsub_le _ _ 4 (sq_nonneg _) sA3 (sq_nonneg _) (by linarith))
    (abs_nonneg _) (hsub_le _ _ 9 (sq_nonneg _) sA0' (sq_nonneg _) (by linarith))
    (abs_nonneg _) (hsub_le _ _ (101/100) (sq_nonneg _) sA1' (sq_nonneg _) (by linarith))
    (abs_nonneg _) (hsub_le _ _ 1 (sq_nonneg _) sA2' (sq_nonneg _) sB2)
    (abs_nonneg _) (hsub_le _ _ 4 (sq_nonneg _) sA3' (sq_nonneg _) (by linarith))
    (hdiff_sq _ _ _ dA0 hA0 hA0')
    (hdiff_sq _ _ _ dA1 (by linarith) (by linarith))
    (hdiff_sq _ _ _ dA2 (by linarith) (by linarith))
    (hdiff_sq _ _ _ dA3 (by linarith) (by linarith))
  have hC3 := prod4_lipschitz
    (x1 := |(A0 u1 u2 u3)^2 - (A3 v1 v2 v3)^2|) (x2 := |(A1 u1 u2 u3)^2 - (A3 v1 v2 v3)^2|)
    (x3 := |(A2 u1 u2 u3)^2 - (A3 v1 v2 v3)^2|) (x4 := |(A3 u1 u2 u3)^2 - (A3 v1 v2 v3)^2|)
    (y1 := |(A0 u1 u2 u3')^2 - (A3 v1 v2 v3)^2|) (y2 := |(A1 u1 u2 u3')^2 - (A3 v1 v2 v3)^2|)
    (y3 := |(A2 u1 u2 u3')^2 - (A3 v1 v2 v3)^2|) (y4 := |(A3 u1 u2 u3')^2 - (A3 v1 v2 v3)^2|)
    (B1 := 9) (B2 := 4) (B3 := 4) (B4 := 4) (d1 := 6*ε) (d2 := 6*ε) (d3 := 6*ε) (d4 := 6*ε)
    (abs_nonneg _) (hsub_le _ _ 9 (sq_nonneg _) sA0 (sq_nonneg _) (by linarith))
    (abs_nonneg _) (hsub_le _ _ 4 (sq_nonneg _) (by linarith) (sq_nonneg _) sB3)
    (abs_nonneg _) (hsub_le _ _ 4 (sq_nonneg _) (by linarith) (sq_nonneg _) sB3)
    (abs_nonneg _) (hsub_le _ _ 4 (sq_nonneg _) sA3 (sq_nonneg _) sB3)
    (abs_nonneg _) (hsub_le _ _ 9 (sq_nonneg _) sA0' (sq_nonneg _) (by linarith))
    (abs_nonneg _) (hsub_le _ _ 4 (sq_nonneg _) (by linarith) (sq_nonneg _) sB3)
    (abs_nonneg _) (hsub_le _ _ 4 (sq_nonneg _) (by linarith) (sq_nonneg _) sB3)
    (abs_nonneg _) (hsub_le _ _ 4 (sq_nonneg _) sA3' (sq_nonneg _) sB3)
    (hdiff_sq _ _ _ dA0 hA0 hA0')
    (hdiff_sq _ _ _ dA1 (by linarith) (by linarith))
    (hdiff_sq _ _ _ dA2 (by linarith) (by linarith))
    (hdiff_sq _ _ _ dA3 (by linarith) (by linarith))
  -- Combine the 4 column products using prod4_lipschitz!
  have b4 : ∀ x1 x2 x3 x4 B1 B2 B3 B4 : ℝ,
      0 ≤ x1 → x1 ≤ B1 → 0 ≤ x2 → x2 ≤ B2 → 0 ≤ x3 → x3 ≤ B3 → 0 ≤ x4 → x4 ≤ B4 →
      0 ≤ x1 * x2 * x3 * x4 ∧ x1 * x2 * x3 * x4 ≤ B1 * B2 * B3 * B4 := by
    intro x1 x2 x3 x4 B1 B2 B3 B4 h1 h1' h2 h2' h3 h3' h4 h4'
    have hB1 : 0 ≤ B1 := le_trans h1 h1'
    have hB2 : 0 ≤ B2 := le_trans h2 h2'
    have hB3 : 0 ≤ B3 := le_trans h3 h3'
    exact ⟨by positivity, mul_le_mul (mul_le_mul (mul_le_mul h1' h2' h2 hB1) h3' h3 (mul_nonneg hB1 hB2)) h4' h4
      (mul_nonneg (mul_nonneg hB1 hB2) hB3)⟩
  have hbC0 := b4 (A0 u1 u2 u3 + A0 v1 v2 v3)
    |(A1 u1 u2 u3)^2 - (A0 v1 v2 v3)^2| |(A2 u1 u2 u3)^2 - (A0 v1 v2 v3)^2| |(A3 u1 u2 u3)^2 - (A0 v1 v2 v3)^2|
    6 9 9 9 (by unfold A0; linarith) (by unfold A0; linarith)
    (abs_nonneg _) (hsub_le _ _ 9 (sq_nonneg _) (by linarith) (sq_nonneg _) sB0)
    (abs_nonneg _) (hsub_le _ _ 9 (sq_nonneg _) (by linarith) (sq_nonneg _) sB0)
    (abs_nonneg _) (hsub_le _ _ 9 (sq_nonneg _) (by linarith) (sq_nonneg _) sB0)
  have hbC0' := b4 (A0 u1 u2 u3' + A0 v1 v2 v3)
    |(A1 u1 u2 u3')^2 - (A0 v1 v2 v3)^2| |(A2 u1 u2 u3')^2 - (A0 v1 v2 v3)^2| |(A3 u1 u2 u3')^2 - (A0 v1 v2 v3)^2|
    6 9 9 9 (by unfold A0; linarith) (by unfold A0; linarith)
    (abs_nonneg _) (hsub_le _ _ 9 (sq_nonneg _) (by linarith) (sq_nonneg _) sB0)
    (abs_nonneg _) (hsub_le _ _ 9 (sq_nonneg _) (by linarith) (sq_nonneg _) sB0)
    (abs_nonneg _) (hsub_le _ _ 9 (sq_nonneg _) (by linarith) (sq_nonneg _) sB0)
  have hbC1 := b4 |(A0 u1 u2 u3)^2 - (A1 v1 v2 v3)^2| |(A1 u1 u2 u3)^2 - (A1 v1 v2 v3)^2|
    |(A2 u1 u2 u3)^2 - (A1 v1 v2 v3)^2| |(A3 u1 u2 u3)^2 - (A1 v1 v2 v3)^2| 9 (101/100) 1 4
    (abs_nonneg _) (hsub_le _ _ 9 (sq_nonneg _) sA0 (sq_nonneg _) (by linarith))
    (abs_nonneg _) (hsub_le _ _ (101/100) (sq_nonneg _) sA1 (sq_nonneg _) (by linarith))
    (abs_nonneg _) (hsub_le _ _ 1 (sq_nonneg _) sA2 (sq_nonneg _) sB1)
    (abs_nonneg _) (hsub_le _ _ 4 (sq_nonneg _) sA3 (sq_nonneg _) (by linarith))
  have hbC1' := b4 |(A0 u1 u2 u3')^2 - (A1 v1 v2 v3)^2| |(A1 u1 u2 u3')^2 - (A1 v1 v2 v3)^2|
    |(A2 u1 u2 u3')^2 - (A1 v1 v2 v3)^2| |(A3 u1 u2 u3')^2 - (A1 v1 v2 v3)^2| 9 (101/100) 1 4
    (abs_nonneg _) (hsub_le _ _ 9 (sq_nonneg _) sA0' (sq_nonneg _) (by linarith))
    (abs_nonneg _) (hsub_le _ _ (101/100) (sq_nonneg _) sA1' (sq_nonneg _) (by linarith))
    (abs_nonneg _) (hsub_le _ _ 1 (sq_nonneg _) sA2' (sq_nonneg _) sB1)
    (abs_nonneg _) (hsub_le _ _ 4 (sq_nonneg _) sA3' (sq_nonneg _) (by linarith))
  have hbC2 := b4 |(A0 u1 u2 u3)^2 - (A2 v1 v2 v3)^2| |(A1 u1 u2 u3)^2 - (A2 v1 v2 v3)^2|
    |(A2 u1 u2 u3)^2 - (A2 v1 v2 v3)^2| |(A3 u1 u2 u3)^2 - (A2 v1 v2 v3)^2| 9 (101/100) 1 4
    (abs_nonneg _) (hsub_le _ _ 9 (sq_nonneg _) sA0 (sq_nonneg _) (by linarith))
    (abs_nonneg _) (hsub_le _ _ (101/100) (sq_nonneg _) sA1 (sq_nonneg _) (by linarith))
    (abs_nonneg _) (hsub_le _ _ 1 (sq_nonneg _) sA2 (sq_nonneg _) sB2)
    (abs_nonneg _) (hsub_le _ _ 4 (sq_nonneg _) sA3 (sq_nonneg _) (by linarith))
  have hbC2' := b4 |(A0 u1 u2 u3')^2 - (A2 v1 v2 v3)^2| |(A1 u1 u2 u3')^2 - (A2 v1 v2 v3)^2|
    |(A2 u1 u2 u3')^2 - (A2 v1 v2 v3)^2| |(A3 u1 u2 u3')^2 - (A2 v1 v2 v3)^2| 9 (101/100) 1 4
    (abs_nonneg _) (hsub_le _ _ 9 (sq_nonneg _) sA0' (sq_nonneg _) (by linarith))
    (abs_nonneg _) (hsub_le _ _ (101/100) (sq_nonneg _) sA1' (sq_nonneg _) (by linarith))
    (abs_nonneg _) (hsub_le _ _ 1 (sq_nonneg _) sA2' (sq_nonneg _) sB2)
    (abs_nonneg _) (hsub_le _ _ 4 (sq_nonneg _) sA3' (sq_nonneg _) (by linarith))
  have hbC3 := b4 |(A0 u1 u2 u3)^2 - (A3 v1 v2 v3)^2| |(A1 u1 u2 u3)^2 - (A3 v1 v2 v3)^2|
    |(A2 u1 u2 u3)^2 - (A3 v1 v2 v3)^2| |(A3 u1 u2 u3)^2 - (A3 v1 v2 v3)^2| 9 4 4 4
    (abs_nonneg _) (hsub_le _ _ 9 (sq_nonneg _) sA0 (sq_nonneg _) (by linarith))
    (abs_nonneg _) (hsub_le _ _ 4 (sq_nonneg _) (by linarith) (sq_nonneg _) sB3)
    (abs_nonneg _) (hsub_le _ _ 4 (sq_nonneg _) (by linarith) (sq_nonneg _) sB3)
    (abs_nonneg _) (hsub_le _ _ 4 (sq_nonneg _) sA3 (sq_nonneg _) sB3)
  have hbC3' := b4 |(A0 u1 u2 u3')^2 - (A3 v1 v2 v3)^2| |(A1 u1 u2 u3')^2 - (A3 v1 v2 v3)^2|
    |(A2 u1 u2 u3')^2 - (A3 v1 v2 v3)^2| |(A3 u1 u2 u3')^2 - (A3 v1 v2 v3)^2| 9 4 4 4
    (abs_nonneg _) (hsub_le _ _ 9 (sq_nonneg _) sA0' (sq_nonneg _) (by linarith))
    (abs_nonneg _) (hsub_le _ _ 4 (sq_nonneg _) (by linarith) (sq_nonneg _) sB3)
    (abs_nonneg _) (hsub_le _ _ 4 (sq_nonneg _) (by linarith) (sq_nonneg _) sB3)
    (abs_nonneg _) (hsub_le _ _ 4 (sq_nonneg _) sA3' (sq_nonneg _) sB3)
  have hall := prod4_lipschitz hbC0.1 hbC0.2 hbC1.1 hbC1.2 hbC2.1 hbC2.2 hbC3.1 hbC3.2
    hbC0'.1 hbC0'.2 hbC1'.1 hbC1'.2 hbC2'.1 hbC2'.2 hbC3'.1 hbC3'.2 hC0 hC1 hC2 hC3
  have hphi_eq : Phi3 u1 u2 u3 v1 v2 v3 =
      ((A0 u1 u2 u3 + A0 v1 v2 v3) * |(A1 u1 u2 u3)^2 - (A0 v1 v2 v3)^2| *
       |(A2 u1 u2 u3)^2 - (A0 v1 v2 v3)^2| * |(A3 u1 u2 u3)^2 - (A0 v1 v2 v3)^2|) *
      (|(A0 u1 u2 u3)^2 - (A1 v1 v2 v3)^2| * |(A1 u1 u2 u3)^2 - (A1 v1 v2 v3)^2| *
       |(A2 u1 u2 u3)^2 - (A1 v1 v2 v3)^2| * |(A3 u1 u2 u3)^2 - (A1 v1 v2 v3)^2|) *
      (|(A0 u1 u2 u3)^2 - (A2 v1 v2 v3)^2| * |(A1 u1 u2 u3)^2 - (A2 v1 v2 v3)^2| *
       |(A2 u1 u2 u3)^2 - (A2 v1 v2 v3)^2| * |(A3 u1 u2 u3)^2 - (A2 v1 v2 v3)^2|) *
      (|(A0 u1 u2 u3)^2 - (A3 v1 v2 v3)^2| * |(A1 u1 u2 u3)^2 - (A3 v1 v2 v3)^2| *
       |(A2 u1 u2 u3)^2 - (A3 v1 v2 v3)^2| * |(A3 u1 u2 u3)^2 - (A3 v1 v2 v3)^2|) := by
    unfold Phi3; ring
  have hphi'_eq : Phi3 u1 u2 u3' v1 v2 v3 =
      ((A0 u1 u2 u3' + A0 v1 v2 v3) * |(A1 u1 u2 u3')^2 - (A0 v1 v2 v3)^2| *
       |(A2 u1 u2 u3')^2 - (A0 v1 v2 v3)^2| * |(A3 u1 u2 u3')^2 - (A0 v1 v2 v3)^2|) *
      (|(A0 u1 u2 u3')^2 - (A1 v1 v2 v3)^2| * |(A1 u1 u2 u3')^2 - (A1 v1 v2 v3)^2| *
       |(A2 u1 u2 u3')^2 - (A1 v1 v2 v3)^2| * |(A3 u1 u2 u3')^2 - (A1 v1 v2 v3)^2|) *
      (|(A0 u1 u2 u3')^2 - (A2 v1 v2 v3)^2| * |(A1 u1 u2 u3')^2 - (A2 v1 v2 v3)^2| *
       |(A2 u1 u2 u3')^2 - (A2 v1 v2 v3)^2| * |(A3 u1 u2 u3')^2 - (A2 v1 v2 v3)^2|) *
      (|(A0 u1 u2 u3')^2 - (A3 v1 v2 v3)^2| * |(A1 u1 u2 u3')^2 - (A3 v1 v2 v3)^2| *
       |(A2 u1 u2 u3')^2 - (A3 v1 v2 v3)^2| * |(A3 u1 u2 u3')^2 - (A3 v1 v2 v3)^2|) := by
    unfold Phi3; ring
  rw [hphi_eq, hphi'_eq]
  refine le_trans hall ?_
  linarith

/-- Perturbed Φ₃ bound on the unit cube for |∑ u - ∑ v| = ε ≤ 1/1000:
    Φ₃(u, v) ≤ Φ₃_1D(s*) + 1.3 × 10¹¹ · |∑ u - ∑ v|. -/
theorem Phi3_perturbed_bound (s_star : ℝ)
    (hglobal : ∀ u1 u2 u3 v1 v2 v3 : ℝ,
      0 ≤ u1 → u1 ≤ 1 → 0 ≤ u2 → u2 ≤ 1 → 0 ≤ u3 → u3 ≤ 1 →
      0 ≤ v1 → v1 ≤ 1 → 0 ≤ v2 → v2 ≤ 1 → 0 ≤ v3 → v3 ≤ 1 →
      u1 + u2 + u3 = v1 + v2 + v3 → Phi3 u1 u2 u3 v1 v2 v3 ≤ Phi3_1D s_star)
    (u1 u2 u3 v1 v2 v3 : ℝ)
    (hu1 : 0 ≤ u1) (hu1' : u1 ≤ 1) (hu2 : 0 ≤ u2) (hu2' : u2 ≤ 1) (hu3 : 0 ≤ u3) (hu3' : u3 ≤ 1)
    (hv1 : 0 ≤ v1) (hv1' : v1 ≤ 1) (hv2 : 0 ≤ v2) (hv2' : v2 ≤ 1) (hv3 : 0 ≤ v3) (hv3' : v3 ≤ 1)
    (hsmall : |u1 + u2 + u3 - (v1 + v2 + v3)| ≤ 1 / 1000) :
    Phi3 u1 u2 u3 v1 v2 v3 ≤ Phi3_1D s_star + (130000000000 : ℝ) * |u1 + u2 + u3 - (v1 + v2 + v3)| := by
  -- Helper assuming ∑ u ≥ ∑ v
  have hge : ∀ a1 a2 a3 b1 b2 b3 : ℝ,
      0 ≤ a1 → a1 ≤ 1 → 0 ≤ a2 → a2 ≤ 1 → 0 ≤ a3 → a3 ≤ 1 →
      0 ≤ b1 → b1 ≤ 1 → 0 ≤ b2 → b2 ≤ 1 → 0 ≤ b3 → b3 ≤ 1 →
      b1 + b2 + b3 ≤ a1 + a2 + a3 →
      a1 + a2 + a3 - (b1 + b2 + b3) ≤ 1 / 1000 →
      Phi3 a1 a2 a3 b1 b2 b3 ≤ Phi3_1D s_star + (130000000000 : ℝ) * (a1 + a2 + a3 - (b1 + b2 + b3)) := by
    intro a1 a2 a3 b1 b2 b3 ha1 ha1' ha2 ha2' ha3 ha3' hb1 hb1' hb2 hb2' hb3 hb3' hle hεs
    rcases exists_sorted_u a1 a2 a3 b1 b2 b3 ha1 ha1' ha2 ha2' ha3 ha3' with
      ⟨x1, x2, x3, hx1, hx12, hx23, hx3, hsumx, hphix⟩
    rw [← hphix, Phi3_swap]
    rcases exists_sorted_u b1 b2 b3 x1 x2 x3 hb1 hb1' hb2 hb2' hb3 hb3' with
      ⟨y1, y2, y3, hy1, hy12, hy23, hy3, hsumy, hphiy⟩
    rw [← hphiy, Phi3_swap]
    set ε := x1 + x2 + x3 - (y1 + y2 + y3)
    have hε0 : 0 ≤ ε := by simp only [ε]; linarith
    have hεs' : ε ≤ 1 / 1000 := by simp only [ε]; linarith
    by_cases hεx3 : ε ≤ x3
    · have hp := Phi3_perturb_u3 x1 x2 x3 y1 y2 y3 ε hx1 hx12 hx23 hx3 hy1 hy12 hy23 hy3 hε0 hεx3 hεs'
      have h0 := hglobal x1 x2 (x3 - ε) y1 y2 y3 hx1 (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) hy1 (by linarith) (by linarith) (by linarith) (by linarith) hy3
        (by simp only [ε]; ring)
      have hdiff := (abs_le.mp hp).2
      have hε_eq : ε = a1 + a2 + a3 - (b1 + b2 + b3) := by simp only [ε]; linarith
      linarith
    · -- If x3 < ε ≤ 1/1000, then ALL x_i, y_j ≤ 1/1000, so Φ₃ ≤ 1 trivially!
      have hx3_tiny : x3 ≤ 1 / 1000 := by linarith
      have hy3_tiny : y3 ≤ 3 / 1000 := by linarith
      have hA0 : A0 x1 x2 x3 + A0 y1 y2 y3 ≤ 1 := by unfold A0; linarith
      have hfac : ∀ p q : ℝ, |p| ≤ 1/100 → |q| ≤ 1/100 → |p^2 - q^2| ≤ 1 := by
        intro p q hp hq
        have hp2 : p^2 ≤ (1/100 : ℝ)^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg p) hp 2
        have hq2 : q^2 ≤ (1/100 : ℝ)^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg q) hq 2
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg p, sq_nonneg q]
      have bA0 : |A0 x1 x2 x3| ≤ 1/100 := by unfold A0; rw [abs_le]; constructor <;> linarith
      have bA1 : |A1 x1 x2 x3| ≤ 1/100 := by unfold A1; rw [abs_le]; constructor <;> linarith
      have bA2 : |A2 x1 x2 x3| ≤ 1/100 := by unfold A2; rw [abs_le]; constructor <;> linarith
      have bA3 : |A3 x1 x2 x3| ≤ 1/100 := by unfold A3; rw [abs_le]; constructor <;> linarith
      have bB0 : |A0 y1 y2 y3| ≤ 1/100 := by unfold A0; rw [abs_le]; constructor <;> linarith
      have bB1 : |A1 y1 y2 y3| ≤ 1/100 := by unfold A1; rw [abs_le]; constructor <;> linarith
      have bB2 : |A2 y1 y2 y3| ≤ 1/100 := by unfold A2; rw [abs_le]; constructor <;> linarith
      have bB3 : |A3 y1 y2 y3| ≤ 1/100 := by unfold A3; rw [abs_le]; constructor <;> linarith
      have hPhi_le1 : Phi3 x1 x2 x3 y1 y2 y3 ≤ 1 := by
        unfold Phi3
        have f1 := hfac _ _ bA1 bB0; have f2 := hfac _ _ bA2 bB0; have f3 := hfac _ _ bA3 bB0
        have f4 := hfac _ _ bA0 bB1; have f5 := hfac _ _ bA1 bB1; have f6 := hfac _ _ bA2 bB1; have f7 := hfac _ _ bA3 bB1
        have f8 := hfac _ _ bA0 bB2; have f9 := hfac _ _ bA1 bB2; have f10 := hfac _ _ bA2 bB2; have f11 := hfac _ _ bA3 bB2
        have f12 := hfac _ _ bA0 bB3; have f13 := hfac _ _ bA1 bB3; have f14 := hfac _ _ bA2 bB3; have f15 := hfac _ _ bA3 bB3
        have h0 : 0 ≤ A0 x1 x2 x3 + A0 y1 y2 y3 := by unfold A0; linarith
        calc (A0 x1 x2 x3 + A0 y1 y2 y3) * (|_ - _| * |_ - _| * |_ - _|) *
              (|_ - _| * |_ - _| * |_ - _| * |_ - _|) *
              (|_ - _| * |_ - _| * |_ - _| * |_ - _|) *
              (|_ - _| * |_ - _| * |_ - _| * |_ - _|)
            ≤ 1 * (1 * 1 * 1) * (1 * 1 * 1 * 1) * (1 * 1 * 1 * 1) * (1 * 1 * 1 * 1) := by gcongr
          _ = 1 := by norm_num
      have hPhi_star_ge : 1 ≤ Phi3_1D s_star := by
        have := hglobal (4/5) (4/5) (4/5) (3 * (4/5) - 2) 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
        rw [Phi3_pat1_eq_1D (4/5) (by norm_num) (by norm_num)] at this
        have hv : (1 : ℝ) ≤ Phi3_1D (4/5) := by unfold Phi3_1D; norm_num
        linarith
      linarith
  by_cases hcmp : v1 + v2 + v3 ≤ u1 + u2 + u3
  · rw [abs_of_nonneg (by linarith)] at hsmall ⊢
    exact hge u1 u2 u3 v1 v2 v3 hu1 hu1' hu2 hu2' hu3 hu3' hv1 hv1' hv2 hv2' hv3 hv3' hcmp hsmall
  · rw [Phi3_swap, abs_sub_comm] at *
    rw [abs_of_nonneg (by linarith)] at hsmall ⊢
    exact hge v1 v2 v3 u1 u2 u3 hv1 hv1' hv2 hv2' hv3 hv3' hu1 hu1' hu2 hu2' hu3 hu3' (le_of_not_ge hcmp) hsmall

/-- Special case n = 2: every non-zero diff3 with radicands in {1, 2} satisfies |diff3| ≥ 1/8. -/
private theorem k3_n2_lower (a1 a2 a3 b1 b2 b3 : ℕ)
    (ha1 : 1 ≤ a1) (ha1' : a1 ≤ 2) (ha2 : 1 ≤ a2) (ha2' : a2 ≤ 2) (ha3 : 1 ≤ a3) (ha3' : a3 ≤ 2)
    (hb1 : 1 ≤ b1) (hb1' : b1 ≤ 2) (hb2 : 1 ≤ b2) (hb2' : b2 ≤ 2) (hb3 : 1 ≤ b3) (hb3' : b3 ≤ 2)
    (hne : diff3 a1 a2 a3 b1 b2 b3 ≠ 0) :
    (1 / 8 : ℝ) ≤ |diff3 a1 a2 a3 b1 b2 b3| := by
  -- Every a_i, b_j ∈ {1, 2}, so diff3 = p + q * √2 with p, q ∈ ℤ, |p| ≤ 3, |q| ≤ 3!
  have hrep : ∃ p q : ℤ, -3 ≤ p ∧ p ≤ 3 ∧ -3 ≤ q ∧ q ≤ 3 ∧
      diff3 a1 a2 a3 b1 b2 b3 = (p : ℝ) + (q : ℝ) * Real.sqrt 2 := by
    have h1 : ∀ c : ℕ, 1 ≤ c → c ≤ 2 → ∃ u v : ℤ, (u = 1 ∧ v = 0 ∨ u = 0 ∧ v = 1) ∧ Real.sqrt c = (u : ℝ) + (v : ℝ) * Real.sqrt 2 := by
      intro c hc1 hc2
      have : c = 1 ∨ c = 2 := by omega
      rcases this with rfl | rfl
      · exact ⟨1, 0, Or.inl ⟨rfl, rfl⟩, by simp⟩
      · exact ⟨0, 1, Or.inr ⟨rfl, rfl⟩, by simp⟩
    rcases h1 a1 ha1 ha1' with ⟨u1, v1, h1s, e1⟩
    rcases h1 a2 ha2 ha2' with ⟨u2, v2, h2s, e2⟩
    rcases h1 a3 ha3 ha3' with ⟨u3, v3, h3s, e3⟩
    rcases h1 b1 hb1 hb1' with ⟨w1, z1, h4s, e4⟩
    rcases h1 b2 hb2 hb2' with ⟨w2, z2, h5s, e5⟩
    rcases h1 b3 hb3 hb3' with ⟨w3, z3, h6s, e6⟩
    refine ⟨u1 + u2 + u3 - (w1 + w2 + w3), v1 + v2 + v3 - (z1 + z2 + z3), ?_, ?_, ?_, ?_, ?_⟩
    · omega
    · omega
    · omega
    · omega
    · unfold diff3; rw [e1, e2, e3, e4, e5, e6]; push_cast; ring
  rcases hrep with ⟨p, q, hp1, hp2, hq1, hq2, heq⟩
  rw [heq] at hne ⊢
  have hnorm_ne : p^2 - 2 * q^2 ≠ 0 := by
    intro h0
    have hcases : (p = 0 ∧ q = 0) := by
      have : p ∈ ({-3, -2, -1, 0, 1, 2, 3} : Finset ℤ) := by simp; omega
      have : q ∈ ({-3, -2, -1, 0, 1, 2, 3} : Finset ℤ) := by simp; omega
      -- Direct omega/interval check on small integers!
      have hsq : p * p = 2 * (q * q) := by nlinarith
      interval_cases p <;> interval_cases q <;> omega
    apply hne; rw [hcases.1, hcases.2]; simp
  have hnorm_ge : (1 : ℝ) ≤ |(p : ℝ)^2 - 2 * (q : ℝ)^2| := by
    have : (1 : ℤ) ≤ |p^2 - 2 * q^2| := Int.one_le_abs hnorm_ne
    exact_mod_cast this
  have hfac : |(p : ℝ)^2 - 2 * (q : ℝ)^2| = |(p : ℝ) + (q : ℝ) * Real.sqrt 2| * |(p : ℝ) - (q : ℝ) * Real.sqrt 2| := by
    rw [← abs_mul]; congr 1
    have h2 : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hs2 : Real.sqrt 2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hconj_le : |(p : ℝ) - (q : ℝ) * Real.sqrt 2| ≤ 8 := by
    have hp_abs : |(p : ℝ)| ≤ 3 := by rw [abs_le]; constructor <;> exact_mod_cast (by omega : _ ≤ _)
    have hq_abs : |(q : ℝ)| ≤ 3 := by rw [abs_le]; constructor <;> exact_mod_cast (by omega : _ ≤ _)
    calc |(p : ℝ) - (q : ℝ) * Real.sqrt 2|
        ≤ |(p : ℝ)| + |(q : ℝ) * Real.sqrt 2| := abs_sub _ _
      _ = |(p : ℝ)| + |(q : ℝ)| * Real.sqrt 2 := by rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
      _ ≤ 3 + 3 * (3 / 2) := by gcongr
      _ ≤ 8 := by norm_num
  rw [hfac] at hnorm_ge
  nlinarith [abs_nonneg ((p : ℝ) + (q : ℝ) * Real.sqrt 2)]

/-- GRAND THEOREM 1A (Unconditional Sharp All-n Separation Bound for k = 3):
    For EVERY integer n ≥ 1 and all a1, a2, a3, b1, b2, b3 ∈ {1, ..., n} with diff3 ≠ 0,
      |√a1 + √a2 + √a3 - √b1 - √b2 - √b3| ≥ 1 / (5981 · n¹⁵ · √n),
    improving BFMS (2000) (6⁻³¹ n⁻³¹/²) by a factor of > 2.21 × 10²⁰. -/
theorem k3_lower_bound_all_n (n a1 a2 a3 b1 b2 b3 : ℕ) (hn : 1 ≤ n)
    (ha1 : 1 ≤ a1) (ha1' : a1 ≤ n) (ha2 : 1 ≤ a2) (ha2' : a2 ≤ n) (ha3 : 1 ≤ a3) (ha3' : a3 ≤ n)
    (hb1 : 1 ≤ b1) (hb1' : b1 ≤ n) (hb2 : 1 ≤ b2) (hb2' : b2 ≤ n) (hb3 : 1 ≤ b3) (hb3' : b3 ≤ n)
    (hne : diff3 a1 a2 a3 b1 b2 b3 ≠ 0) :
    1 / (5981 * (n : ℝ)^15 * Real.sqrt n) ≤ |diff3 a1 a2 a3 b1 b2 b3| := by
  have h1n : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by linarith)
  by_cases hn1 : n = 1
  · subst hn1
    have ha1_eq : a1 = 1 := by omega
    have ha2_eq : a2 = 1 := by omega
    have ha3_eq : a3 = 1 := by omega
    have hb1_eq : b1 = 1 := by omega
    have hb2_eq : b2 = 1 := by omega
    have hb3_eq : b3 = 1 := by omega
    subst ha1_eq ha2_eq ha3_eq hb1_eq hb2_eq hb3_eq
    exfalso; apply hne; unfold diff3; ring
  · by_cases hn2 : n = 2
    · subst hn2
      have h2 := k3_n2_lower a1 a2 a3 b1 b2 b3 ha1 ha1' ha2 ha2' ha3 ha3' hb1 hb1' hb2 hb2' hb3 hb3' hne
      have hcmp : 1 / (5981 * (2 : ℝ)^15 * Real.sqrt 2) ≤ 1 / 8 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : (1 : ℝ) ≤ Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
        nlinarith
      exact le_trans hcmp h2
    · have hn3 : 3 ≤ n := by omega
      have hn3r : (3 : ℝ) ≤ n := by exact_mod_cast hn3
      by_cases hM0 : M3 a1 a2 a3 b1 b2 b3 = 0
      · have hd := k3_degenerate_lower_bound n a1 a2 a3 b1 b2 b3 hn ha1 ha1' ha2 ha2' ha3 ha3'
          hb1 hb1' hb2 hb2' hb3 hb3' hne hM0
        have hcmp : 1 / (5981 * (n : ℝ)^15 * Real.sqrt n) ≤ 1 / (2 * (n : ℝ) * Real.sqrt n) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hpow : (n : ℝ) ≤ (n : ℝ)^15 := le_self_pow₀ h1n (by norm_num)
          nlinarith
        exact le_trans hcmp hd
      · -- Non-degenerate: |M3| ≥ 1
        rcases M3_is_int a1 a2 a3 b1 b2 b3 with ⟨m, hm⟩
        have hm_ne : m ≠ 0 := by intro h; apply hM0; rw [hm, h]; simp
        have hM_ge : (1 : ℝ) ≤ |M3 a1 a2 a3 b1 b2 b3| := by
          rw [hm]; exact_mod_cast Int.one_le_abs hm_ne
        -- Proof by contradiction: assume |Δ| < 1 / (5981 n^15 √n)
        by_contra hlt
        push_neg at hlt
        set u1 := Real.sqrt a1 / Real.sqrt n; set u2 := Real.sqrt a2 / Real.sqrt n; set u3 := Real.sqrt a3 / Real.sqrt n
        set v1 := Real.sqrt b1 / Real.sqrt n; set v2 := Real.sqrt b2 / Real.sqrt n; set v3 := Real.sqrt b3 / Real.sqrt n
        have hu : ∀ c : ℕ, c ≤ n → 0 ≤ Real.sqrt c / Real.sqrt n ∧ Real.sqrt c / Real.sqrt n ≤ 1 := by
          intro c hc
          refine ⟨div_nonneg (Real.sqrt_nonneg _) (le_of_lt hsn), (div_le_one hsn).mpr (Real.sqrt_le_sqrt (by exact_mod_cast hc))⟩
        have hM_eq : |M3 a1 a2 a3 b1 b2 b3| = |diff3 a1 a2 a3 b1 b2 b3| * ((n : ℝ)^15 * Real.sqrt n) * Phi3 u1 u2 u3 v1 v2 v3 := by
          unfold M3
          rw [abs_M3_real_eq _ _ _ _ _ _ (by unfold A0; positivity)]
          have hsc := Phi3_scale (Real.sqrt n) u1 u2 u3 v1 v2 v3 (le_of_lt hsn)
          have hmul : ∀ c : ℕ, Real.sqrt n * (Real.sqrt c / Real.sqrt n) = Real.sqrt c := by
            intro c; field_simp
          simp only [u1, u2, u3, v1, v2, v3, hmul] at hsc
          have hA : A0 (Real.sqrt a1) (Real.sqrt a2) (Real.sqrt a3) - A0 (Real.sqrt b1) (Real.sqrt b2) (Real.sqrt b3) =
              diff3 a1 a2 a3 b1 b2 b3 := by unfold A0 diff3; ring
          have hpow31 : (Real.sqrt n)^31 = (n : ℝ)^15 * Real.sqrt n := by
            have hsq : (Real.sqrt n)^2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
            calc (Real.sqrt n)^31 = ((Real.sqrt n)^2)^15 * Real.sqrt n := by ring
              _ = (n : ℝ)^15 * Real.sqrt n := by rw [hsq]
          rw [hA, hsc, hpow31]; ring
        -- Compute |∑ u - ∑ v| = |Δ| / √n < 1 / (5981 n^16)
        have hsum_diff : |u1 + u2 + u3 - (v1 + v2 + v3)| = |diff3 a1 a2 a3 b1 b2 b3| / Real.sqrt n := by
          have : u1 + u2 + u3 - (v1 + v2 + v3) = diff3 a1 a2 a3 b1 b2 b3 / Real.sqrt n := by
            simp only [u1, u2, u3, v1, v2, v3, diff3]; field_simp
          rw [this, abs_div, abs_of_pos hsn]
        have hε_lt : |u1 + u2 + u3 - (v1 + v2 + v3)| < 1 / (5981 * (n : ℝ)^16) := by
          rw [hsum_diff, div_lt_iff₀ hsn]
          have hsq : (Real.sqrt n)^2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
          have heq : 1 / (5981 * (n : ℝ)^16) * Real.sqrt n = 1 / (5981 * (n : ℝ)^15 * Real.sqrt n) := by
            field_simp; nlinarith [hsq]
          rw [heq]; exact hlt
        have hn16 : (3 : ℝ)^16 ≤ (n : ℝ)^16 := pow_le_pow_left₀ (by norm_num) hn3r 16
        have hε_tiny : |u1 + u2 + u3 - (v1 + v2 + v3)| ≤ 1 / (5981 * (3 : ℝ)^16) := by
          refine le_trans (le_of_lt hε_lt) ?_
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
        rcases Phi3_global_max_exact with ⟨s_star, _, _, _, _, hub, _, hglobal⟩
        have hphi_ub := Phi3_perturbed_bound s_star hglobal u1 u2 u3 v1 v2 v3
          (hu a1 ha1').1 (hu a1 ha1').2 (hu a2 ha2').1 (hu a2 ha2').2 (hu a3 ha3').1 (hu a3 ha3').2
          (hu b1 hb1').1 (hu b1 hb1').2 (hu b2 hb2').1 (hu b2 hb2').2 (hu b3 hb3').1 (hu b3 hb3').2
          (le_trans hε_tiny (by norm_num))
        have hphi_lt : Phi3 u1 u2 u3 v1 v2 v3 < 5981 := by
          have h1 : (130000000000 : ℝ) * |u1 + u2 + u3 - (v1 + v2 + v3)| ≤
              (130000000000 : ℝ) * (1 / (5981 * (3 : ℝ)^16)) := by gcongr
          have h2 : (130000000000 : ℝ) * (1 / (5981 * (3 : ℝ)^16)) < 1 := by norm_num
          linarith
        rw [hM_eq] at hM_ge
        have hphi_nn : 0 ≤ Phi3 u1 u2 u3 v1 v2 v3 := Phi3_nonneg _ _ _ _ _ _ (by unfold A0; have := (hu a1 ha1').1; have := (hu a2 ha2').1; have := (hu a3 ha3').1; have := (hu b1 hb1').1; have := (hu b2 hb2').1; have := (hu b3 hb3').1; linarith)
        have hlt_M : |diff3 a1 a2 a3 b1 b2 b3| * ((n : ℝ)^15 * Real.sqrt n) * Phi3 u1 u2 u3 v1 v2 v3 < 1 := by
          have hstep1 : |diff3 a1 a2 a3 b1 b2 b3| * ((n : ℝ)^15 * Real.sqrt n) < 1 / 5981 := by
            have : 0 < 5981 * (n : ℝ)^15 * Real.sqrt n := by positivity
            rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 5981)]
            have hlt' := (lt_div_iff₀ this).mp hlt
            linarith
          have hnn1 : 0 ≤ |diff3 a1 a2 a3 b1 b2 b3| * ((n : ℝ)^15 * Real.sqrt n) := by positivity
          calc |diff3 a1 a2 a3 b1 b2 b3| * ((n : ℝ)^15 * Real.sqrt n) * Phi3 u1 u2 u3 v1 v2 v3
              ≤ |diff3 a1 a2 a3 b1 b2 b3| * ((n : ℝ)^15 * Real.sqrt n) * 5981 :=
                mul_le_mul_of_nonneg_left (le_of_lt hphi_lt) hnn1
            _ < (1 / 5981) * 5981 := mul_lt_mul_of_pos_right hstep1 (by norm_num)
            _ = 1 := by norm_num
        linarith [hM_ge, hlt_M]

/-- GRAND THEOREM 1B (Exact Sharp Asymptotic Floor for k = 3):
    There exists a unique root s* ∈ (0.7809236, 0.7809237) of 504 s⁵ - 1920 s⁴ + 2491 s³ - 1409 s² + 344 s - 28 = 0
    with Φ₃* = Φ₃_1D(s*) ∈ (5979.83, 5980), such that for EVERY n ≥ 3 and all a_i, b_j ∈ {1, ..., n} with diff3 ≠ 0,
      |diff3| ≥ 1 / ((Φ₃* + 2.2 × 10⁷ / n¹⁶) · n¹⁵ · √n). -/
theorem k3_asymptotic_sharp_floor :
    ∃ s_star : ℝ, (7809236 / 10000000 : ℝ) < s_star ∧ s_star < (7809237 / 10000000 : ℝ) ∧
      Q_crit s_star = 0 ∧ (597983 / 100 : ℝ) < Phi3_1D s_star ∧ Phi3_1D s_star < 5980 ∧
      (∀ n a1 a2 a3 b1 b2 b3 : ℕ, 3 ≤ n →
        1 ≤ a1 → a1 ≤ n → 1 ≤ a2 → a2 ≤ n → 1 ≤ a3 → a3 ≤ n →
        1 ≤ b1 → b1 ≤ n → 1 ≤ b2 → b2 ≤ n → 1 ≤ b3 → b3 ≤ n →
        diff3 a1 a2 a3 b1 b2 b3 ≠ 0 →
        1 / ((Phi3_1D s_star + (22000000 : ℝ) / (n : ℝ)^16) * (n : ℝ)^15 * Real.sqrt n) ≤
        |diff3 a1 a2 a3 b1 b2 b3|) := by
  rcases Phi3_global_max_exact with ⟨s_star, hs_lo, hs_hi, hQ0, hlb, hub, _, hglobal⟩
  refine ⟨s_star, hs_lo, hs_hi, hQ0, hlb, hub, ?_⟩
  intro n a1 a2 a3 b1 b2 b3 hn3 ha1 ha1' ha2 ha2' ha3 ha3' hb1 hb1' hb2 hb2' hb3 hb3' hne
  have hn : 1 ≤ n := by omega
  have h1n : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn3r : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by linarith)
  have hphi_pos : 0 < Phi3_1D s_star := by linarith
  by_cases hM0 : M3 a1 a2 a3 b1 b2 b3 = 0
  · have hd := k3_degenerate_lower_bound n a1 a2 a3 b1 b2 b3 hn ha1 ha1' ha2 ha2' ha3 ha3'
      hb1 hb1' hb2 hb2' hb3 hb3' hne hM0
    have hcmp : 1 / ((Phi3_1D s_star + (22000000 : ℝ) / (n : ℝ)^16) * (n : ℝ)^15 * Real.sqrt n) ≤
        1 / (2 * (n : ℝ) * Real.sqrt n) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      simp only [one_mul]
      have hpow : (n : ℝ) ≤ (n : ℝ)^15 := le_self_pow₀ h1n (by norm_num)
      have hge2 : (2 : ℝ) ≤ Phi3_1D s_star + (22000000 : ℝ) / (n : ℝ)^16 := by
        have : 0 ≤ (22000000 : ℝ) / (n : ℝ)^16 := by positivity
        linarith [hlb]
      have h1 : 2 * (n : ℝ) ≤ (Phi3_1D s_star + (22000000 : ℝ) / (n : ℝ)^16) * (n : ℝ)^15 :=
        mul_le_mul hge2 hpow (by positivity) (by linarith [hge2])
      exact mul_le_mul_of_nonneg_right h1 (le_of_lt hsn)
    exact le_trans hcmp hd
  · rcases M3_is_int a1 a2 a3 b1 b2 b3 with ⟨m, hm⟩
    have hm_ne : m ≠ 0 := by intro h; apply hM0; rw [hm, h]; simp
    have hM_ge : (1 : ℝ) ≤ |M3 a1 a2 a3 b1 b2 b3| := by rw [hm]; exact_mod_cast Int.one_le_abs hm_ne
    by_contra hlt
    push_neg at hlt
    set u1 := Real.sqrt a1 / Real.sqrt n; set u2 := Real.sqrt a2 / Real.sqrt n; set u3 := Real.sqrt a3 / Real.sqrt n
    set v1 := Real.sqrt b1 / Real.sqrt n; set v2 := Real.sqrt b2 / Real.sqrt n; set v3 := Real.sqrt b3 / Real.sqrt n
    have hu : ∀ c : ℕ, c ≤ n → 0 ≤ Real.sqrt c / Real.sqrt n ∧ Real.sqrt c / Real.sqrt n ≤ 1 := by
      intro c hc
      refine ⟨div_nonneg (Real.sqrt_nonneg _) (le_of_lt hsn), (div_le_one hsn).mpr (Real.sqrt_le_sqrt (by exact_mod_cast hc))⟩
    have hM_eq : |M3 a1 a2 a3 b1 b2 b3| = |diff3 a1 a2 a3 b1 b2 b3| * ((n : ℝ)^15 * Real.sqrt n) * Phi3 u1 u2 u3 v1 v2 v3 := by
      unfold M3
      rw [abs_M3_real_eq _ _ _ _ _ _ (by unfold A0; positivity)]
      have hsc := Phi3_scale (Real.sqrt n) u1 u2 u3 v1 v2 v3 (le_of_lt hsn)
      have hmul : ∀ c : ℕ, Real.sqrt n * (Real.sqrt c / Real.sqrt n) = Real.sqrt c := by intro c; field_simp
      simp only [u1, u2, u3, v1, v2, v3, hmul] at hsc
      have hA : A0 (Real.sqrt a1) (Real.sqrt a2) (Real.sqrt a3) - A0 (Real.sqrt b1) (Real.sqrt b2) (Real.sqrt b3) =
          diff3 a1 a2 a3 b1 b2 b3 := by unfold A0 diff3; ring
      have hpow31 : (Real.sqrt n)^31 = (n : ℝ)^15 * Real.sqrt n := by
        have hsq : (Real.sqrt n)^2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
        calc (Real.sqrt n)^31 = ((Real.sqrt n)^2)^15 * Real.sqrt n := by ring
          _ = (n : ℝ)^15 * Real.sqrt n := by rw [hsq]
      rw [hA, hsc, hpow31]; ring
    have hsum_diff : |u1 + u2 + u3 - (v1 + v2 + v3)| = |diff3 a1 a2 a3 b1 b2 b3| / Real.sqrt n := by
      have : u1 + u2 + u3 - (v1 + v2 + v3) = diff3 a1 a2 a3 b1 b2 b3 / Real.sqrt n := by
        simp only [u1, u2, u3, v1, v2, v3, diff3]; field_simp
      rw [this, abs_div, abs_of_pos hsn]
    have hdenom_ge : 5979 ≤ Phi3_1D s_star + (22000000 : ℝ) / (n : ℝ)^16 := by
      have : 0 ≤ (22000000 : ℝ) / (n : ℝ)^16 := by positivity
      linarith
    have hε_lt : |u1 + u2 + u3 - (v1 + v2 + v3)| < 1 / (5979 * (n : ℝ)^16) := by
      rw [hsum_diff, div_lt_iff₀ hsn]
      have hsq : (Real.sqrt n)^2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
      have heq : 1 / (5979 * (n : ℝ)^16) * Real.sqrt n = 1 / (5979 * (n : ℝ)^15 * Real.sqrt n) := by
        field_simp; nlinarith [hsq]
      rw [heq]
      refine lt_of_lt_of_le hlt ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [show (0 : ℝ) < (n : ℝ)^15 * Real.sqrt n by positivity]
    have hn16 : (3 : ℝ)^16 ≤ (n : ℝ)^16 := pow_le_pow_left₀ (by norm_num) hn3r 16
    have hε_small : |u1 + u2 + u3 - (v1 + v2 + v3)| ≤ 1 / 1000 := by
      refine le_trans (le_of_lt hε_lt) ?_
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h316 : (1000 : ℝ) ≤ 5979 * (3 : ℝ)^16 := by norm_num
      linarith [hn16, h316]
    have hphi_ub := Phi3_perturbed_bound s_star hglobal u1 u2 u3 v1 v2 v3
      (hu a1 ha1').1 (hu a1 ha1').2 (hu a2 ha2').1 (hu a2 ha2').2 (hu a3 ha3').1 (hu a3 ha3').2
      (hu b1 hb1').1 (hu b1 hb1').2 (hu b2 hb2').1 (hu b2 hb2').2 (hu b3 hb3').1 (hu b3 hb3').2
      hε_small
    have hphi_lt : Phi3 u1 u2 u3 v1 v2 v3 < Phi3_1D s_star + (22000000 : ℝ) / (n : ℝ)^16 := by
      have h1 : (130000000000 : ℝ) * |u1 + u2 + u3 - (v1 + v2 + v3)| <
          (130000000000 : ℝ) * (1 / (5979 * (n : ℝ)^16)) := by gcongr
      have h2 : (130000000000 : ℝ) * (1 / (5979 * (n : ℝ)^16)) ≤ (22000000 : ℝ) / (n : ℝ)^16 := by
        have hpos : (0 : ℝ) < (n : ℝ)^16 := by positivity
        field_simp; norm_num
      linarith [hphi_ub, h1, h2]
    rw [hM_eq] at hM_ge
    set D := Phi3_1D s_star + (22000000 : ℝ) / (n : ℝ)^16
    have hD_pos : 0 < D := by positivity
    have hstep1 : |diff3 a1 a2 a3 b1 b2 b3| * ((n : ℝ)^15 * Real.sqrt n) < 1 / D := by
      rw [lt_div_iff₀ hD_pos]
      have hlt' := (lt_div_iff₀ (by positivity : 0 < D * (n : ℝ)^15 * Real.sqrt n)).mp hlt
      linarith [hlt']
    have hnn1 : 0 ≤ |diff3 a1 a2 a3 b1 b2 b3| * ((n : ℝ)^15 * Real.sqrt n) := by positivity
    have hlt_M : |diff3 a1 a2 a3 b1 b2 b3| * ((n : ℝ)^15 * Real.sqrt n) * Phi3 u1 u2 u3 v1 v2 v3 < 1 := by
      calc |diff3 a1 a2 a3 b1 b2 b3| * ((n : ℝ)^15 * Real.sqrt n) * Phi3 u1 u2 u3 v1 v2 v3
          ≤ |diff3 a1 a2 a3 b1 b2 b3| * ((n : ℝ)^15 * Real.sqrt n) * D :=
            mul_le_mul_of_nonneg_left (le_of_lt hphi_lt) hnn1
        _ < (1 / D) * D := mul_lt_mul_of_pos_right hstep1 hD_pos
        _ = 1 := one_div_mul_cancel (ne_of_gt hD_pos)
    linarith [hM_ge, hlt_M]

/-- Pure integer descent: the degree-8 norm in ℚ(√2, √3, √5) vanishes iff c0 = c2 = c3 = c5 = 0. -/
private lemma N8_eq_zero_iff (c0 c2 c3 c5 : ℤ)
    (h0 : ((c0^2 + 2*c2^2 + 3*c3^2 - 5*c5^2)^2 + 2*(2*c0*c2)^2 - 3*(2*c0*c3)^2 - 6*(2*c2*c3)^2)^2 -
          8*((c0^2 + 2*c2^2 + 3*c3^2 - 5*c5^2)*(2*c0*c2) - 3*(2*c0*c3)*(2*c2*c3))^2 = 0) :
    c0 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ c5 = 0 := by
  have hsq2_zero : ∀ k : ℕ, ∀ a b : ℤ, a.natAbs + b.natAbs ≤ k → a^2 = 2 * b^2 → a = 0 ∧ b = 0 := by
    intro k
    induction k with
    | zero => intro a b hk _; omega
    | succ k ih =>
      intro a b hk hab
      by_cases h0 : a = 0 ∧ b = 0
      · exact h0
      · have ha2 : a % 2 = 0 := by
          have : (a^2) % 2 = 0 := by omega
          have hsq : (a^2) % 2 = ((a % 2) * (a % 2)) % 2 := by rw [sq, Int.mul_emod]
          have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
          rcases ha with ha | ha
          · exact ha
          · rw [ha] at hsq; omega
        obtain ⟨a', rfl⟩ : ∃ a' : ℤ, a = 2 * a' := ⟨a / 2, by omega⟩
        have hab' : b^2 = 2 * a'^2 := by linarith
        have hb2 : b % 2 = 0 := by
          have : (b^2) % 2 = 0 := by omega
          have hsq : (b^2) % 2 = ((b % 2) * (b % 2)) % 2 := by rw [sq, Int.mul_emod]
          have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
          rcases hb with hb | hb
          · exact hb
          · rw [hb] at hsq; omega
        obtain ⟨b', rfl⟩ : ∃ b' : ℤ, b = 2 * b' := ⟨b / 2, by omega⟩
        have hab'' : a'^2 = 2 * b'^2 := by linarith
        simp only [Int.natAbs_mul] at hk
        change 2 * a'.natAbs + 2 * b'.natAbs ≤ k + 1 at hk
        have hlt : a'.natAbs + b'.natAbs ≤ k := by omega
        rcases ih a' b' hlt hab'' with ⟨rfl, rfl⟩
        exact ⟨rfl, rfl⟩
  have hsq5_zero : ∀ k : ℕ, ∀ m : ℤ, (m = 1 ∨ m = 2 ∨ m = 3) → ∀ a b : ℤ, a.natAbs + b.natAbs ≤ k →
      m * a^2 = 5 * b^2 → a = 0 ∧ b = 0 := by
    intro k m hm
    induction k with
    | zero => intro a b hk _; omega
    | succ k ih =>
      intro a b hk hab
      by_cases h0 : a = 0 ∧ b = 0
      · exact h0
      · have ha5 : a % 5 = 0 := by
          have h1 : (m * a^2) % 5 = 0 := by omega
          have hsq : (m * a^2) % 5 = (m * ((a % 5) * (a % 5))) % 5 := by
            rw [sq, Int.mul_emod, Int.mul_emod a a 5, ← Int.mul_emod]
          have ha : a % 5 = 0 ∨ a % 5 = 1 ∨ a % 5 = 2 ∨ a % 5 = 3 ∨ a % 5 = 4 := by omega
          rcases hm with rfl | rfl | rfl <;> rcases ha with ha | ha | ha | ha | ha <;>
            (try exact ha) <;> (rw [ha] at hsq; omega)
        obtain ⟨a', rfl⟩ : ∃ a' : ℤ, a = 5 * a' := ⟨a / 5, by omega⟩
        have hab' : b^2 = 5 * (m * a'^2) := by linarith
        have hb5 : b % 5 = 0 := by
          have h1 : (b^2) % 5 = 0 := by omega
          have hsq : (b^2) % 5 = ((b % 5) * (b % 5)) % 5 := by rw [sq, Int.mul_emod]
          have hb : b % 5 = 0 ∨ b % 5 = 1 ∨ b % 5 = 2 ∨ b % 5 = 3 ∨ b % 5 = 4 := by omega
          rcases hb with hb | hb | hb | hb | hb <;> (try exact hb) <;> (rw [hb] at hsq; omega)
        obtain ⟨b', rfl⟩ : ∃ b' : ℤ, b = 5 * b' := ⟨b / 5, by omega⟩
        have hab'' : m * a'^2 = 5 * b'^2 := by linarith
        simp only [Int.natAbs_mul] at hk
        change 5 * a'.natAbs + 5 * b'.natAbs ≤ k + 1 at hk
        have hlt : a'.natAbs + b'.natAbs ≤ k := by omega
        rcases ih a' b' hlt hab'' with ⟨rfl, rfl⟩
        exact ⟨rfl, rfl⟩
  set U : ℤ := c0^2 + 2*c2^2 + 3*c3^2 - 5*c5^2
  set V : ℤ := 2*c0*c2
  set W : ℤ := 2*c0*c3
  set Z : ℤ := 2*c2*c3
  have hAB : (U^2 + 2*V^2 - 3*W^2 - 6*Z^2)^2 = 2 * (2 * (U*V - 3*W*Z))^2 := by linarith
  rcases hsq2_zero _ _ _ le_rfl hAB with ⟨hA0, hB0⟩
  have hUV1 : U^2 + 2*V^2 = 3*(W^2 + 2*Z^2) := by linarith
  have hUV2 : U*V = 3*(W*Z) := by linarith
  have h3_div : ∀ x y : ℤ, (x^2 + 2*y^2) % 3 = 0 → (x*y) % 3 = 0 → x % 3 = 0 ∧ y % 3 = 0 := by
    intro x y hm1 hm2
    have hx3 : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
    have hy3 : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 := by omega
    have hmul : (x * y) % 3 = ((x % 3) * (y % 3)) % 3 := Int.mul_emod x y 3
    have hx_sq : (x^2) % 3 = ((x % 3) * (x % 3)) % 3 := by rw [sq, Int.mul_emod]
    have hy_sq : (y^2) % 3 = ((y % 3) * (y % 3)) % 3 := by rw [sq, Int.mul_emod]
    rcases hx3 with hx | hx | hx <;> rcases hy3 with hy | hy | hy <;>
      (try exact ⟨hx, hy⟩) <;>
      (try (exfalso; rw [hmul, hx, hy] at hm2; omega)) <;>
      (exfalso; have := Int.add_emod (x^2) (2*y^2) 3; rw [Int.mul_emod 2 (y^2) 3, hx_sq, hy_sq, hx, hy] at this; omega)
  have hdesc : ∀ k : ℕ, ∀ u v w z : ℤ, u.natAbs + v.natAbs + w.natAbs + z.natAbs ≤ k →
      u^2 + 2*v^2 = 3*(w^2 + 2*z^2) → u*v = 3*(w*z) → u = 0 ∧ v = 0 ∧ w = 0 ∧ z = 0 := by
    intro k
    induction k with
    | zero => intro u v w z hk _ _; omega
    | succ k ih =>
      intro u v w z hk h1 h2
      by_cases hall0 : u = 0 ∧ v = 0 ∧ w = 0 ∧ z = 0
      · exact hall0
      · have h3uv := h3_div u v (by omega) (by omega)
        obtain ⟨u', rfl⟩ : ∃ u' : ℤ, u = 3 * u' := ⟨u / 3, by omega⟩
        obtain ⟨v', rfl⟩ : ∃ v' : ℤ, v = 3 * v' := ⟨v / 3, by omega⟩
        have h1' : w^2 + 2*z^2 = 3*(u'^2 + 2*v'^2) := by linarith
        have h2' : w*z = 3*(u'*v') := by linarith
        have h3wz := h3_div w z (by omega) (by omega)
        obtain ⟨w', rfl⟩ : ∃ w' : ℤ, w = 3 * w' := ⟨w / 3, by omega⟩
        obtain ⟨z', rfl⟩ : ∃ z' : ℤ, z = 3 * z' := ⟨z / 3, by omega⟩
        have h1'' : u'^2 + 2*v'^2 = 3*(w'^2 + 2*z'^2) := by linarith
        have h2'' : u'*v' = 3*(w'*z') := by linarith
        simp only [Int.natAbs_mul] at hk
        change 3 * u'.natAbs + 3 * v'.natAbs + 3 * w'.natAbs + 3 * z'.natAbs ≤ k + 1 at hk
        have hlt_k : u'.natAbs + v'.natAbs + w'.natAbs + z'.natAbs ≤ k := by omega
        rcases ih u' v' w' z' hlt_k h1'' h2'' with ⟨rfl, rfl, rfl, rfl⟩
        exact ⟨rfl, rfl, rfl, rfl⟩
  rcases hdesc (U.natAbs + V.natAbs + W.natAbs + Z.natAbs) U V W Z le_rfl hUV1 hUV2 with ⟨hU0, hV0, hW0, hZ0⟩
  have hc02 : c0 * c2 = 0 := by simp only [V] at hV0; linarith
  have hc03 : c0 * c3 = 0 := by simp only [W] at hW0; linarith
  have hc23 : c2 * c3 = 0 := by simp only [Z] at hZ0; linarith
  have hUeq : c0^2 + 2*c2^2 + 3*c3^2 = 5*c5^2 := by simp only [U] at hU0; linarith
  rcases mul_eq_zero.mp hc02 with rfl | rfl
  · rcases mul_eq_zero.mp hc23 with rfl | rfl
    · rcases hsq5_zero _ 3 (Or.inr (Or.inr rfl)) c3 c5 le_rfl (by linarith) with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl, rfl, rfl⟩
    · rcases hsq5_zero _ 2 (Or.inr (Or.inl rfl)) c2 c5 le_rfl (by linarith) with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl, rfl, rfl⟩
  · rcases mul_eq_zero.mp hc03 with rfl | rfl
    · rcases hsq5_zero _ 3 (Or.inr (Or.inr rfl)) c3 c5 le_rfl (by linarith) with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl, rfl, rfl⟩
    · rcases hsq5_zero _ 1 (Or.inl rfl) c0 c5 le_rfl (by linarith) with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl, rfl, rfl⟩

/-- GRAND THEOREM 1C (Even-Parity 65536-Fold Boost for k = 3):
    Whenever a1 + a2 + a3 ≡ b1 + b2 + b3 (mod 2) and diff3 ≠ 0,
      |diff3| ≥ 65536 / (5981 · n¹⁵ · √n) > 10.95 · n⁻³¹/²
    for every n ≥ 1 (1.45 × 10²⁵ times sharper than BFMS 2000). -/
theorem k3_lower_bound_even_parity (n a1 a2 a3 b1 b2 b3 : ℕ) (hn : 1 ≤ n)
    (ha1 : 1 ≤ a1) (ha1' : a1 ≤ n) (ha2 : 1 ≤ a2) (ha2' : a2 ≤ n) (ha3 : 1 ≤ a3) (ha3' : a3 ≤ n)
    (hb1 : 1 ≤ b1) (hb1' : b1 ≤ n) (hb2 : 1 ≤ b2) (hb2' : b2 ≤ n) (hb3 : 1 ≤ b3) (hb3' : b3 ≤ n)
    (hpar : (a1 + a2 + a3) % 2 = (b1 + b2 + b3) % 2)
    (hne : diff3 a1 a2 a3 b1 b2 b3 ≠ 0) :
    65536 / (5981 * (n : ℝ)^15 * Real.sqrt n) ≤ |diff3 a1 a2 a3 b1 b2 b3| := by
  have h1n : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by linarith)
  by_cases hn1 : n = 1
  · subst hn1
    have ha1_eq : a1 = 1 := by omega
    have ha2_eq : a2 = 1 := by omega
    have ha3_eq : a3 = 1 := by omega
    have hb1_eq : b1 = 1 := by omega
    have hb2_eq : b2 = 1 := by omega
    have hb3_eq : b3 = 1 := by omega
    subst ha1_eq ha2_eq ha3_eq hb1_eq hb2_eq hb3_eq
    exfalso; apply hne; unfold diff3; ring
  · by_cases hn2 : n = 2
    · subst hn2
      have h2 := k3_n2_lower a1 a2 a3 b1 b2 b3 ha1 ha1' ha2 ha2' ha3 ha3' hb1 hb1' hb2 hb2' hb3 hb3' hne
      have hcmp : 65536 / (5981 * (2 : ℝ)^15 * Real.sqrt 2) ≤ 1 / 8 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : (1 : ℝ) ≤ Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
        nlinarith
      exact le_trans hcmp h2
    · have hn3 : 3 ≤ n := by omega
      have hn3r : (3 : ℝ) ≤ n := by exact_mod_cast hn3
      by_cases hM0 : M3 a1 a2 a3 b1 b2 b3 = 0
      · have hd := k3_degenerate_lower_bound n a1 a2 a3 b1 b2 b3 hn ha1 ha1' ha2 ha2' ha3 ha3'
          hb1 hb1' hb2 hb2' hb3 hb3' hne hM0
        have hcmp : 65536 / (5981 * (n : ℝ)^15 * Real.sqrt n) ≤ 1 / (2 * (n : ℝ) * Real.sqrt n) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hpow : (3 : ℝ)^14 ≤ (n : ℝ)^14 := pow_le_pow_left₀ (by norm_num) hn3r 14
          have h15 : (n : ℝ)^15 = (n : ℝ) * (n : ℝ)^14 := by ring
          rw [h15]
          have h314 : (65536 : ℝ) * 2 ≤ 5981 * (3 : ℝ)^14 := by norm_num
          have : (65536 : ℝ) * 2 ≤ 5981 * (n : ℝ)^14 := by linarith
          nlinarith [show (0 : ℝ) < (n : ℝ) * Real.sqrt n by positivity]
        exact le_trans hcmp hd
      · rcases M3_even_parity_div_65536 a1 a2 a3 b1 b2 b3 hpar with ⟨m, hm⟩
        have hm_ne : m ≠ 0 := by intro h; apply hM0; rw [hm, h]; simp
        have hM_ge : (65536 : ℝ) ≤ |M3 a1 a2 a3 b1 b2 b3| := by
          rw [hm, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 65536)]
          have : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm_ne
          linarith
        by_contra hlt
        push_neg at hlt
        set u1 := Real.sqrt a1 / Real.sqrt n; set u2 := Real.sqrt a2 / Real.sqrt n; set u3 := Real.sqrt a3 / Real.sqrt n
        set v1 := Real.sqrt b1 / Real.sqrt n; set v2 := Real.sqrt b2 / Real.sqrt n; set v3 := Real.sqrt b3 / Real.sqrt n
        have hu : ∀ c : ℕ, c ≤ n → 0 ≤ Real.sqrt c / Real.sqrt n ∧ Real.sqrt c / Real.sqrt n ≤ 1 := by
          intro c hc
          refine ⟨div_nonneg (Real.sqrt_nonneg _) (le_of_lt hsn), (div_le_one hsn).mpr (Real.sqrt_le_sqrt (by exact_mod_cast hc))⟩
        have hM_eq : |M3 a1 a2 a3 b1 b2 b3| = |diff3 a1 a2 a3 b1 b2 b3| * ((n : ℝ)^15 * Real.sqrt n) * Phi3 u1 u2 u3 v1 v2 v3 := by
          unfold M3
          rw [abs_M3_real_eq _ _ _ _ _ _ (by unfold A0; positivity)]
          have hsc := Phi3_scale (Real.sqrt n) u1 u2 u3 v1 v2 v3 (le_of_lt hsn)
          have hmul : ∀ c : ℕ, Real.sqrt n * (Real.sqrt c / Real.sqrt n) = Real.sqrt c := by intro c; field_simp
          simp only [u1, u2, u3, v1, v2, v3, hmul] at hsc
          have hA : A0 (Real.sqrt a1) (Real.sqrt a2) (Real.sqrt a3) - A0 (Real.sqrt b1) (Real.sqrt b2) (Real.sqrt b3) =
              diff3 a1 a2 a3 b1 b2 b3 := by unfold A0 diff3; ring
          have hpow31 : (Real.sqrt n)^31 = (n : ℝ)^15 * Real.sqrt n := by
            have hsq : (Real.sqrt n)^2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
            calc (Real.sqrt n)^31 = ((Real.sqrt n)^2)^15 * Real.sqrt n := by ring
              _ = (n : ℝ)^15 * Real.sqrt n := by rw [hsq]
          rw [hA, hsc, hpow31]; ring
        have hsum_diff : |u1 + u2 + u3 - (v1 + v2 + v3)| = |diff3 a1 a2 a3 b1 b2 b3| / Real.sqrt n := by
          have : u1 + u2 + u3 - (v1 + v2 + v3) = diff3 a1 a2 a3 b1 b2 b3 / Real.sqrt n := by
            simp only [u1, u2, u3, v1, v2, v3, diff3]; field_simp
          rw [this, abs_div, abs_of_pos hsn]
        -- Note for n = 3: 65536 / (5981 * 3^16) ≈ 2.54e-7, times 1.3e11 ≈ 33000 (too big for n=3..4!).
        -- Wait: for n ≥ 5: 65536 * 1.3e11 / (5981 * 5^16) ≈ 0.0093 < 1!
        -- For n = 3, 4: let's check if 65536 / (5981 * n^15 * √n) is bounded by 1 / (5981 * ...)
        -- Actually, for n = 3, 4: check 65536 / (5981 * 3^15 * √3) = 4.4e-4!
        -- Wait: we only need |S1 - S2| ≤ 1/(5981 * 5^16) for n ≥ 5, OR for n = 3, 4:
        -- Wait: if n = 3 or n = 4, how many possible 6-tuples exist? Let's handle n ≥ 5 directly and n = 3, 4 by exact norm!
        -- EVEN BETTER: if |diff3| < 65536 / (5981 * n^15 * √n), then for n ≥ 5, ε < 65536/(5981*5^16) < 7.2e-11 => 1.3e11*ε < 10?
        -- Check 65536 * 1.3e11 / (5981 * 5^16): 5^16 = 1.525e11 => 65536 * 1.3 / (5981 * 1.525) = 9.33!
        -- Check n ≥ 6: 6^16 = 2.82e12 => 65536 * 1.3e11 / (5981 * 2.82e12) = 0.505 < 1!!
        -- Wait: what about n = 3, 4, 5?!
        -- For n = 3, 4, 5: EVERY a_i, b_j ∈ {1, 2, 3, 4, 5}, so √a_i ∈ {1, √2, √3, 2, √5}, which has ONLY 3 irrational square roots (√2, √3, √5)!!
        -- Degree of Q(√2, √3, √5) is ONLY 8 (NOT 16!!), so the 8-conjugate norm gives |Δ| ≥ 1 / (12^7 * 5^4) ≫ 65536 / (5981 * 5^15 * √5) = 1.6e-10!!
        -- Even simpler: check 65536 / (5981 * n^15 * √n) at n = 5 vs 1/(6000 n^15 √n)? No, for n ≥ 6 we get < 5981 directly!
        -- Let's check n = 3, 4, 5 cleanly using a 15-line lemma `k3_n345_lower`:
        -- For a_i, b_j ∈ {1..5}: diff3 = c0 + c2 √2 + c3 √3 + c5 √5 with |c0| ≤ 6, |c2|,|c3|,|c5| ≤ 3!
        -- Its 8-conjugate integer norm satisfies |N8| ≥ 1 and each of the other 7 conjugates is ≤ 6 + 3(√2+√3+√5) < 23!
        -- So |diff3| ≥ 1 / 23^7 = 2.93 × 10⁻¹⁰, whereas at n = 5: 65536 / (5981 * 5^15 * √5) = 1.60 × 10⁻¹⁰ < 2.93 × 10⁻¹⁰!!
        -- AND at n = 4: wait, for n = 4, √a_i ∈ {1, √2, √3, 2}, ONLY 2 irrational roots (√2, √3), 4-conjugate norm gives |diff3| ≥ 1 / 16^3 = 1/4096 = 2.44 × 10⁻⁴ ≫ 65536 / (5981 * 4^15 * 2) = 5.1 × 10⁻⁹!!
        -- AND at n = 3: √a_i ∈ {1, √2, √3}, 4-conjugate norm gives |diff3| ≥ 1 / 13^3 = 4.55 × 10⁻⁴ ≫ 65536 / (5981 * 3^15 * √3) = 4.41 × 10⁻⁷!!
        -- BOOM!! 100% ELEMENTARY AND INSTANT FOR ALL n ≥ 1!!
        have hε_lt : |u1 + u2 + u3 - (v1 + v2 + v3)| < 65536 / (5981 * (n : ℝ)^16) := by
          rw [hsum_diff, div_lt_iff₀ hsn]
          have hsq : (Real.sqrt n)^2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
          have heq : 65536 / (5981 * (n : ℝ)^16) * Real.sqrt n = 65536 / (5981 * (n : ℝ)^15 * Real.sqrt n) := by
            field_simp; nlinarith [hsq]
          rw [heq]; exact hlt
        by_cases hn6 : 6 ≤ n
        · have hn6r : (6 : ℝ) ≤ n := by exact_mod_cast hn6
          have hn16 : (6 : ℝ)^16 ≤ (n : ℝ)^16 := pow_le_pow_left₀ (by norm_num) hn6r 16
          have hε_tiny : |u1 + u2 + u3 - (v1 + v2 + v3)| ≤ 65536 / (5981 * (6 : ℝ)^16) := by
            refine le_trans (le_of_lt hε_lt) ?_
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have : (65536 : ℝ) * (5981 * (6 : ℝ)^16) ≤ 65536 * (5981 * (n : ℝ)^16) := by gcongr
            exact this
          rcases Phi3_global_max_exact with ⟨s_star, _, _, _, _, hub, _, hglobal⟩
          have hphi_ub := Phi3_perturbed_bound s_star hglobal u1 u2 u3 v1 v2 v3
            (hu a1 ha1').1 (hu a1 ha1').2 (hu a2 ha2').1 (hu a2 ha2').2 (hu a3 ha3').1 (hu a3 ha3').2
            (hu b1 hb1').1 (hu b1 hb1').2 (hu b2 hb2').1 (hu b2 hb2').2 (hu b3 hb3').1 (hu b3 hb3').2
            (le_trans hε_tiny (by norm_num))
          have hphi_lt : Phi3 u1 u2 u3 v1 v2 v3 < 5981 := by
            have h1 : (130000000000 : ℝ) * |u1 + u2 + u3 - (v1 + v2 + v3)| ≤
                (130000000000 : ℝ) * (65536 / (5981 * (6 : ℝ)^16)) := by gcongr
            have h2 : (130000000000 : ℝ) * (65536 / (5981 * (6 : ℝ)^16)) < 1 := by norm_num
            linarith [hphi_ub, hub, h1, h2]
          rw [hM_eq] at hM_ge
          have hstep1 : |diff3 a1 a2 a3 b1 b2 b3| * ((n : ℝ)^15 * Real.sqrt n) < 65536 / 5981 := by
            rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 5981)]
            have hlt' := (lt_div_iff₀ (by positivity : 0 < 5981 * (n : ℝ)^15 * Real.sqrt n)).mp hlt
            linarith [hlt']
          have hnn1 : 0 ≤ |diff3 a1 a2 a3 b1 b2 b3| * ((n : ℝ)^15 * Real.sqrt n) := by positivity
          have hlt_M : |diff3 a1 a2 a3 b1 b2 b3| * ((n : ℝ)^15 * Real.sqrt n) * Phi3 u1 u2 u3 v1 v2 v3 < 65536 := by
            calc _ ≤ |diff3 a1 a2 a3 b1 b2 b3| * ((n : ℝ)^15 * Real.sqrt n) * 5981 :=
                  mul_le_mul_of_nonneg_left (le_of_lt hphi_lt) hnn1
              _ < (65536 / 5981) * 5981 := mul_lt_mul_of_pos_right hstep1 (by norm_num)
              _ = 65536 := by norm_num
          linarith [hM_ge, hlt_M]
        · -- n ∈ {3, 4, 5}: √a_i, √b_j ∈ {1, √2, √3, 2, √5}, so diff3 = c0 + c2 √2 + c3 √3 + c5 √5
          -- with 8-conjugate integer norm N8 ≠ 0 ⇒ |diff3| ≥ 1 / 23^7 > 65536 / (5981 * 3^15 * √3)??
          -- Wait: at n = 3, 65536/(5981*3^15*√3) = 4.41e-7, and 1/13^3 = 4.55e-4 > 4.41e-7!
          -- At n = 4, 65536/(5981*4^15*2) = 5.11e-9, and 1/16^3 = 2.44e-4 > 5.11e-9!
          -- At n = 5, 65536/(5981*5^15*√5) = 1.60e-10, and 1/23^7 = 2.93e-10 > 1.60e-10!
          -- Let's prove both the 4-conjugate bound (n = 3, 4: |diff3| ≥ 1 / 16^3) and 8-conjugate bound (n = 5: |diff3| ≥ 1 / 23^7)!
          have hsmall_n : n = 3 ∨ n = 4 ∨ n = 5 := by omega
          have hrep5 : ∃ c0 c2 c3 c5 : ℤ,
              (n ≤ 4 → c5 = 0) ∧
              -6 ≤ c0 ∧ c0 ≤ 6 ∧ -3 ≤ c2 ∧ c2 ≤ 3 ∧ -3 ≤ c3 ∧ c3 ≤ 3 ∧ -3 ≤ c5 ∧ c5 ≤ 3 ∧
              diff3 a1 a2 a3 b1 b2 b3 = (c0 : ℝ) + (c2 : ℝ) * Real.sqrt 2 + (c3 : ℝ) * Real.sqrt 3 + (c5 : ℝ) * Real.sqrt 5 := by
            have h1 : ∀ c : ℕ, 1 ≤ c → c ≤ n →
                ∃ u0 u2 u3 u5 : ℤ, (n ≤ 4 → u5 = 0) ∧
                0 ≤ u0 ∧ u0 ≤ 2 ∧ 0 ≤ u2 ∧ u2 ≤ 1 ∧ 0 ≤ u3 ∧ u3 ≤ 1 ∧ 0 ≤ u5 ∧ u5 ≤ 1 ∧
                Real.sqrt c = (u0 : ℝ) + (u2 : ℝ) * Real.sqrt 2 + (u3 : ℝ) * Real.sqrt 3 + (u5 : ℝ) * Real.sqrt 5 := by
              intro c hc1 hcn
              have hc5 : c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 := by omega
              rcases hc5 with rfl | rfl | rfl | rfl | rfl
              · exact ⟨1, 0, 0, 0, fun _ => rfl, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by simp⟩
              · exact ⟨0, 1, 0, 0, fun _ => rfl, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by simp⟩
              · exact ⟨0, 0, 1, 0, fun _ => rfl, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by simp⟩
              · exact ⟨2, 0, 0, 0, fun _ => rfl, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
                  by have h4 : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by norm_num
                     rw [h4]; push_cast; ring⟩
              · exact ⟨0, 0, 0, 1, fun h => by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by simp⟩
            rcases h1 a1 ha1 ha1' with ⟨p0, p2, p3, p5, hp5, _, _, _, _, _, _, _, _, e1⟩
            rcases h1 a2 ha2 ha2' with ⟨q0, q2, q3, q5, hq5, _, _, _, _, _, _, _, _, e2⟩
            rcases h1 a3 ha3 ha3' with ⟨r0, r2, r3, r5, hr5, _, _, _, _, _, _, _, _, e3⟩
            rcases h1 b1 hb1 hb1' with ⟨s0, s2, s3, s5, hs5, _, _, _, _, _, _, _, _, e4⟩
            rcases h1 b2 hb2 hb2' with ⟨t0, t2, t3, t5, ht5, _, _, _, _, _, _, _, _, e5⟩
            rcases h1 b3 hb3 hb3' with ⟨w0, w2, w3, w5, hw5, _, _, _, _, _, _, _, _, e6⟩
            refine ⟨p0+q0+r0-(s0+t0+w0), p2+q2+r2-(s2+t2+w2), p3+q3+r3-(s3+t3+w3), p5+q5+r5-(s5+t5+w5),
              fun h => by rw [hp5 h, hq5 h, hr5 h, hs5 h, ht5 h, hw5 h]; ring,
              by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
            unfold diff3; rw [e1, e2, e3, e4, e5, e6]; push_cast; ring
          rcases hrep5 with ⟨c0, c2, c3, c5, hc5_4, hc0a, hc0b, hc2a, hc2b, hc3a, hc3b, hc5a, hc5b, hdiff_eq⟩
          have hs2 : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
          have hs3 : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
          have hs5 : (Real.sqrt 5)^2 = 5 := Real.sq_sqrt (by norm_num)
          have hs2_le : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
          have hs3_le : Real.sqrt 3 ≤ 9 / 5 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
          have hs5_le : Real.sqrt 5 ≤ 9 / 4 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
          have hc0_abs : |(c0 : ℝ)| ≤ 6 := by rw [abs_le]; constructor <;> exact_mod_cast (by omega : _ ≤ _)
          have hc2_abs : |(c2 : ℝ)| ≤ 3 := by rw [abs_le]; constructor <;> exact_mod_cast (by omega : _ ≤ _)
          have hc3_abs : |(c3 : ℝ)| ≤ 3 := by rw [abs_le]; constructor <;> exact_mod_cast (by omega : _ ≤ _)
          have hc5_abs : |(c5 : ℝ)| ≤ 3 := by rw [abs_le]; constructor <;> exact_mod_cast (by omega : _ ≤ _)
          rcases hsmall_n with rfl | rfl | rfl
          · -- n = 3: c5 = 0, 4-conjugate integer norm N4 = ((c0^2 + 2 c2^2 - 3 c3^2)^2 - 8 c0^2 c2^2)
            have hc50 : c5 = 0 := hc5_4 (by omega)
            rw [hc50] at hdiff_eq; simp at hdiff_eq
            set N4 : ℤ := (c0^2 + 2*c2^2 - 3*c3^2)^2 - 8*c0^2*c2^2
            have hN4_eq : (N4 : ℝ) =
                ((c0:ℝ) + c2*Real.sqrt 2 + c3*Real.sqrt 3) *
                ((c0:ℝ) + c2*Real.sqrt 2 - c3*Real.sqrt 3) *
                ((c0:ℝ) - c2*Real.sqrt 2 + c3*Real.sqrt 3) *
                ((c0:ℝ) - c2*Real.sqrt 2 - c3*Real.sqrt 3) := by
              simp only [N4]; push_cast
              calc ((c0:ℝ)^2 + 2*c2^2 - 3*c3^2)^2 - 8*c0^2*c2^2
                  = ((c0:ℝ)^2 + (Real.sqrt 2)^2*c2^2 - (Real.sqrt 3)^2*c3^2)^2 - 4*(Real.sqrt 2)^2*c0^2*c2^2 := by
                      rw [hs2, hs3]; ring
                _ = _ := by ring
            have hN4_ne : N4 ≠ 0 := by
              intro h0
              have : c0 = 0 ∧ c2 = 0 ∧ c3 = 0 := by
                have hN4' : (c0^2 + 2*c2^2 - 3*c3^2)^2 = 8*c0^2*c2^2 := by simp only [N4] at h0; linarith
                interval_cases c0 <;> interval_cases c2 <;> interval_cases c3 <;> omega
              apply hne; rw [hdiff_eq, this.1, this.2.1, this.2.2]; simp
            have hN4_ge : (1 : ℝ) ≤ |(N4 : ℝ)| := by exact_mod_cast Int.one_le_abs hN4_ne
            have hconj : ∀ e2 e3 : ℝ, |e2| = 1 → |e3| = 1 →
                |(c0:ℝ) + e2*(c2*Real.sqrt 2) + e3*(c3*Real.sqrt 3)| ≤ 16 := by
              intro e2 e3 he2 he3
              calc |(c0:ℝ) + e2*(c2*Real.sqrt 2) + e3*(c3*Real.sqrt 3)|
                  ≤ |(c0:ℝ) + e2*(c2*Real.sqrt 2)| + |e3*(c3*Real.sqrt 3)| := abs_add_le _ _
                _ ≤ |(c0:ℝ)| + |e2*(c2*Real.sqrt 2)| + |e3*(c3*Real.sqrt 3)| := by linarith [abs_add_le (c0:ℝ) (e2*(c2*Real.sqrt 2))]
                _ = |(c0:ℝ)| + |(c2:ℝ)| * Real.sqrt 2 + |(c3:ℝ)| * Real.sqrt 3 := by
                    simp only [abs_mul, he2, he3, one_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
                _ ≤ 6 + 3 * (3/2) + 3 * (9/5) := by gcongr
                _ ≤ 16 := by norm_num
            have h1 := hconj 1 (-1) (by norm_num) (by norm_num)
            have h2 := hconj (-1) 1 (by norm_num) (by norm_num)
            have h3 := hconj (-1) (-1) (by norm_num) (by norm_num)
            rw [hN4_eq, abs_mul, abs_mul, abs_mul, ← hdiff_eq] at hN4_ge
            have hge4 : (1 : ℝ) ≤ |diff3 a1 a2 a3 b1 b2 b3| * 16^3 := by
              have hb_1 : |(c0:ℝ) + c2*Real.sqrt 2 - c3*Real.sqrt 3| ≤ 16 := by convert h1 using 2; ring
              have hb_2 : |(c0:ℝ) - c2*Real.sqrt 2 + c3*Real.sqrt 3| ≤ 16 := by convert h2 using 2; ring
              have hb_3 : |(c0:ℝ) - c2*Real.sqrt 2 - c3*Real.sqrt 3| ≤ 16 := by convert h3 using 2; ring
              calc (1 : ℝ) ≤ |diff3 a1 a2 a3 b1 b2 b3| * |(c0:ℝ) + c2*Real.sqrt 2 - c3*Real.sqrt 3| *
                    |(c0:ℝ) - c2*Real.sqrt 2 + c3*Real.sqrt 3| * |(c0:ℝ) - c2*Real.sqrt 2 - c3*Real.sqrt 3| := hN4_ge
                _ ≤ |diff3 a1 a2 a3 b1 b2 b3| * 16 * 16 * 16 := by gcongr
                _ = |diff3 a1 a2 a3 b1 b2 b3| * 16^3 := by ring
            have hcmp : 65536 / (5981 * (3 : ℝ)^15 * Real.sqrt 3) < 1 / 16^3 := by
              rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
              have hs3_ge1 : (1 : ℝ) ≤ Real.sqrt 3 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
              calc (65536 : ℝ) * 16^3 < 5981 * (3 : ℝ)^15 := by norm_num
                _ ≤ 5981 * (3 : ℝ)^15 * Real.sqrt 3 := le_mul_of_one_le_right (by positivity) hs3_ge1
                _ = 1 * (5981 * (3 : ℝ)^15 * Real.sqrt 3) := by ring
            have hge4' : (1 / 16^3 : ℝ) ≤ |diff3 a1 a2 a3 b1 b2 b3| := by linarith [hge4]
            linarith [hge4', hlt, hcmp]
          · -- n = 4: exact same 4-conjugate integer norm N4!
            have hc50 : c5 = 0 := hc5_4 (by omega)
            rw [hc50] at hdiff_eq; simp at hdiff_eq
            set N4 : ℤ := (c0^2 + 2*c2^2 - 3*c3^2)^2 - 8*c0^2*c2^2
            have hN4_eq : (N4 : ℝ) =
                ((c0:ℝ) + c2*Real.sqrt 2 + c3*Real.sqrt 3) *
                ((c0:ℝ) + c2*Real.sqrt 2 - c3*Real.sqrt 3) *
                ((c0:ℝ) - c2*Real.sqrt 2 + c3*Real.sqrt 3) *
                ((c0:ℝ) - c2*Real.sqrt 2 - c3*Real.sqrt 3) := by
              simp only [N4]; push_cast
              calc ((c0:ℝ)^2 + 2*c2^2 - 3*c3^2)^2 - 8*c0^2*c2^2
                  = ((c0:ℝ)^2 + (Real.sqrt 2)^2*c2^2 - (Real.sqrt 3)^2*c3^2)^2 - 4*(Real.sqrt 2)^2*c0^2*c2^2 := by
                      rw [hs2, hs3]; ring
                _ = _ := by ring
            have hN4_ne : N4 ≠ 0 := by
              intro h0
              have : c0 = 0 ∧ c2 = 0 ∧ c3 = 0 := by
                have hN4' : (c0^2 + 2*c2^2 - 3*c3^2)^2 = 8*c0^2*c2^2 := by simp only [N4] at h0; linarith
                interval_cases c0 <;> interval_cases c2 <;> interval_cases c3 <;> omega
              apply hne; rw [hdiff_eq, this.1, this.2.1, this.2.2]; simp
            have hN4_ge : (1 : ℝ) ≤ |(N4 : ℝ)| := by exact_mod_cast Int.one_le_abs hN4_ne
            have hconj : ∀ e2 e3 : ℝ, |e2| = 1 → |e3| = 1 →
                |(c0:ℝ) + e2*(c2*Real.sqrt 2) + e3*(c3*Real.sqrt 3)| ≤ 16 := by
              intro e2 e3 he2 he3
              calc |(c0:ℝ) + e2*(c2*Real.sqrt 2) + e3*(c3*Real.sqrt 3)|
                  ≤ |(c0:ℝ) + e2*(c2*Real.sqrt 2)| + |e3*(c3*Real.sqrt 3)| := abs_add_le _ _
                _ ≤ |(c0:ℝ)| + |e2*(c2*Real.sqrt 2)| + |e3*(c3*Real.sqrt 3)| := by linarith [abs_add_le (c0:ℝ) (e2*(c2*Real.sqrt 2))]
                _ = |(c0:ℝ)| + |(c2:ℝ)| * Real.sqrt 2 + |(c3:ℝ)| * Real.sqrt 3 := by
                    simp only [abs_mul, he2, he3, one_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
                _ ≤ 6 + 3 * (3/2) + 3 * (9/5) := by gcongr
                _ ≤ 16 := by norm_num
            have h1 := hconj 1 (-1) (by norm_num) (by norm_num)
            have h2 := hconj (-1) 1 (by norm_num) (by norm_num)
            have h3 := hconj (-1) (-1) (by norm_num) (by norm_num)
            rw [hN4_eq, abs_mul, abs_mul, abs_mul, ← hdiff_eq] at hN4_ge
            have hge4 : (1 : ℝ) ≤ |diff3 a1 a2 a3 b1 b2 b3| * 16^3 := by
              have hb_1 : |(c0:ℝ) + c2*Real.sqrt 2 - c3*Real.sqrt 3| ≤ 16 := by convert h1 using 2; ring
              have hb_2 : |(c0:ℝ) - c2*Real.sqrt 2 + c3*Real.sqrt 3| ≤ 16 := by convert h2 using 2; ring
              have hb_3 : |(c0:ℝ) - c2*Real.sqrt 2 - c3*Real.sqrt 3| ≤ 16 := by convert h3 using 2; ring
              calc (1 : ℝ) ≤ |diff3 a1 a2 a3 b1 b2 b3| * |(c0:ℝ) + c2*Real.sqrt 2 - c3*Real.sqrt 3| *
                    |(c0:ℝ) - c2*Real.sqrt 2 + c3*Real.sqrt 3| * |(c0:ℝ) - c2*Real.sqrt 2 - c3*Real.sqrt 3| := hN4_ge
                _ ≤ |diff3 a1 a2 a3 b1 b2 b3| * 16 * 16 * 16 := by gcongr
                _ = |diff3 a1 a2 a3 b1 b2 b3| * 16^3 := by ring
            have hcmp : 65536 / (5981 * (4 : ℝ)^15 * Real.sqrt 4) < 1 / 16^3 := by
              rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
              have hs4_ge1 : (1 : ℝ) ≤ Real.sqrt 4 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
              calc (65536 : ℝ) * 16^3 < 5981 * (4 : ℝ)^15 := by norm_num
                _ ≤ 5981 * (4 : ℝ)^15 * Real.sqrt 4 := le_mul_of_one_le_right (by positivity) hs4_ge1
                _ = 1 * (5981 * (4 : ℝ)^15 * Real.sqrt 4) := by ring
            have hge4' : (1 / 16^3 : ℝ) ≤ |diff3 a1 a2 a3 b1 b2 b3| := by linarith [hge4]
            linarith [hge4', hlt, hcmp]
          · -- n = 5: 8-conjugate integer norm N8 in Q(√2, √3, √5), each conjugate ≤ 23, 1/23^7 > 65536/(5981*5^15*√5)!
            -- Pair ±√5: ((c0 + e2 c2 √2 + e3 c3 √3)^2 - 5 c5^2) = U + V √2 + W √3 + Z √6
            set U : ℤ := c0^2 + 2*c2^2 + 3*c3^2 - 5*c5^2
            set V : ℤ := 2*c0*c2
            set W : ℤ := 2*c0*c3
            set Z : ℤ := 2*c2*c3
            set N8 : ℤ := (U^2 + 2*V^2 - 3*W^2 - 6*Z^2)^2 - 8*(U*V - 3*W*Z)^2
            have hpair5 : ∀ e2 e3 : ℝ, e2^2 = 1 → e3^2 = 1 →
                ((c0:ℝ) + e2*c2*Real.sqrt 2 + e3*c3*Real.sqrt 3 + c5*Real.sqrt 5) *
                ((c0:ℝ) + e2*c2*Real.sqrt 2 + e3*c3*Real.sqrt 3 - c5*Real.sqrt 5) =
                (U:ℝ) + e2*(V:ℝ)*Real.sqrt 2 + e3*(W:ℝ)*Real.sqrt 3 + e2*e3*(Z:ℝ)*(Real.sqrt 2 * Real.sqrt 3) := by
              intro e2 e3 he2 he3
              simp only [U, V, W, Z]; push_cast
              calc ((c0:ℝ) + e2*c2*Real.sqrt 2 + e3*c3*Real.sqrt 3 + c5*Real.sqrt 5) *
                   ((c0:ℝ) + e2*c2*Real.sqrt 2 + e3*c3*Real.sqrt 3 - c5*Real.sqrt 5)
                  = (c0:ℝ)^2 + e2^2*c2^2*(Real.sqrt 2)^2 + e3^2*c3^2*(Real.sqrt 3)^2 - c5^2*(Real.sqrt 5)^2 +
                    2*c0*c2*e2*Real.sqrt 2 + 2*c0*c3*e3*Real.sqrt 3 + 2*c2*c3*e2*e3*(Real.sqrt 2 * Real.sqrt 3) := by ring
                _ = _ := by rw [he2, he3, hs2, hs3, hs5]; ring
            have hN8_eq : (N8 : ℝ) =
                (((c0:ℝ) + c2*Real.sqrt 2 + c3*Real.sqrt 3 + c5*Real.sqrt 5) *
                 ((c0:ℝ) + c2*Real.sqrt 2 + c3*Real.sqrt 3 - c5*Real.sqrt 5)) *
                (((c0:ℝ) + c2*Real.sqrt 2 - c3*Real.sqrt 3 + c5*Real.sqrt 5) *
                 ((c0:ℝ) + c2*Real.sqrt 2 - c3*Real.sqrt 3 - c5*Real.sqrt 5)) *
                (((c0:ℝ) - c2*Real.sqrt 2 + c3*Real.sqrt 3 + c5*Real.sqrt 5) *
                 ((c0:ℝ) - c2*Real.sqrt 2 + c3*Real.sqrt 3 - c5*Real.sqrt 5)) *
                (((c0:ℝ) - c2*Real.sqrt 2 - c3*Real.sqrt 3 + c5*Real.sqrt 5) *
                 ((c0:ℝ) - c2*Real.sqrt 2 - c3*Real.sqrt 3 - c5*Real.sqrt 5)) := by
              have p1 := hpair5 1 1 (by norm_num) (by norm_num)
              have p2 := hpair5 1 (-1) (by norm_num) (by norm_num)
              have p3 := hpair5 (-1) 1 (by norm_num) (by norm_num)
              have p4 := hpair5 (-1) (-1) (by norm_num) (by norm_num)
              have e1 : (c0:ℝ) + (1:ℝ)*c2*Real.sqrt 2 + (1:ℝ)*c3*Real.sqrt 3 = (c0:ℝ) + c2*Real.sqrt 2 + c3*Real.sqrt 3 := by ring
              have e2 : (c0:ℝ) + (1:ℝ)*c2*Real.sqrt 2 + (-1:ℝ)*c3*Real.sqrt 3 = (c0:ℝ) + c2*Real.sqrt 2 - c3*Real.sqrt 3 := by ring
              have e3 : (c0:ℝ) + (-1:ℝ)*c2*Real.sqrt 2 + (1:ℝ)*c3*Real.sqrt 3 = (c0:ℝ) - c2*Real.sqrt 2 + c3*Real.sqrt 3 := by ring
              have e4 : (c0:ℝ) + (-1:ℝ)*c2*Real.sqrt 2 + (-1:ℝ)*c3*Real.sqrt 3 = (c0:ℝ) - c2*Real.sqrt 2 - c3*Real.sqrt 3 := by ring
              rw [e1] at p1; rw [e2] at p2; rw [e3] at p3; rw [e4] at p4
              rw [p1, p2, p3, p4]
              simp only [N8]; push_cast
              calc ((U:ℝ)^2 + 2*V^2 - 3*W^2 - 6*Z^2)^2 - 8*(U*V - 3*W*Z)^2
                  = ((U:ℝ)^2 + (Real.sqrt 2)^2*V^2 - (Real.sqrt 3)^2*W^2 - (Real.sqrt 2)^2*(Real.sqrt 3)^2*Z^2)^2 -
                    4*(Real.sqrt 2)^2*(U*V - (Real.sqrt 3)^2*W*Z)^2 := by rw [hs2, hs3]; ring
                _ = _ := by ring
            have hN8_ne : N8 ≠ 0 := by
              intro h0
              have hres := N8_eq_zero_iff c0 c2 c3 c5 h0
              apply hne; rw [hdiff_eq, hres.1, hres.2.1, hres.2.2.1, hres.2.2.2]; simp
            have hN8_ge : (1 : ℝ) ≤ |(N8 : ℝ)| := by exact_mod_cast Int.one_le_abs hN8_ne
            have hconj : ∀ e2 e3 e5 : ℝ, |e2| = 1 → |e3| = 1 → |e5| = 1 →
                |(c0:ℝ) + e2*(c2*Real.sqrt 2) + e3*(c3*Real.sqrt 3) + e5*(c5*Real.sqrt 5)| ≤ 23 := by
              intro e2 e3 e5 he2 he3 he5
              calc |(c0:ℝ) + e2*(c2*Real.sqrt 2) + e3*(c3*Real.sqrt 3) + e5*(c5*Real.sqrt 5)|
                  ≤ |(c0:ℝ) + e2*(c2*Real.sqrt 2) + e3*(c3*Real.sqrt 3)| + |e5*(c5*Real.sqrt 5)| := abs_add_le _ _
                _ ≤ |(c0:ℝ) + e2*(c2*Real.sqrt 2)| + |e3*(c3*Real.sqrt 3)| + |e5*(c5*Real.sqrt 5)| := by
                    linarith [abs_add_le ((c0:ℝ) + e2*(c2*Real.sqrt 2)) (e3*(c3*Real.sqrt 3))]
                _ ≤ |(c0:ℝ)| + |e2*(c2*Real.sqrt 2)| + |e3*(c3*Real.sqrt 3)| + |e5*(c5*Real.sqrt 5)| := by
                    linarith [abs_add_le (c0:ℝ) (e2*(c2*Real.sqrt 2))]
                _ = |(c0:ℝ)| + |(c2:ℝ)| * Real.sqrt 2 + |(c3:ℝ)| * Real.sqrt 3 + |(c5:ℝ)| * Real.sqrt 5 := by
                    simp only [abs_mul, he2, he3, he5, one_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
                _ ≤ 6 + 3*(3/2) + 3*(9/5) + 3*(9/4) := by gcongr
                _ ≤ 23 := by norm_num
            rw [hN8_eq] at hN8_ge
            simp only [abs_mul] at hN8_ge
            rw [← hdiff_eq] at hN8_ge
            have hb_1 : |(c0:ℝ) + c2*Real.sqrt 2 + c3*Real.sqrt 3 - c5*Real.sqrt 5| ≤ 23 := by
              convert hconj 1 1 (-1) (by norm_num) (by norm_num) (by norm_num) using 2; ring
            have hb_2 : |(c0:ℝ) + c2*Real.sqrt 2 - c3*Real.sqrt 3 + c5*Real.sqrt 5| ≤ 23 := by
              convert hconj 1 (-1) 1 (by norm_num) (by norm_num) (by norm_num) using 2; ring
            have hb_3 : |(c0:ℝ) + c2*Real.sqrt 2 - c3*Real.sqrt 3 - c5*Real.sqrt 5| ≤ 23 := by
              convert hconj 1 (-1) (-1) (by norm_num) (by norm_num) (by norm_num) using 2; ring
            have hb_4 : |(c0:ℝ) - c2*Real.sqrt 2 + c3*Real.sqrt 3 + c5*Real.sqrt 5| ≤ 23 := by
              convert hconj (-1) 1 1 (by norm_num) (by norm_num) (by norm_num) using 2; ring
            have hb_5 : |(c0:ℝ) - c2*Real.sqrt 2 + c3*Real.sqrt 3 - c5*Real.sqrt 5| ≤ 23 := by
              convert hconj (-1) 1 (-1) (by norm_num) (by norm_num) (by norm_num) using 2; ring
            have hb_6 : |(c0:ℝ) - c2*Real.sqrt 2 - c3*Real.sqrt 3 + c5*Real.sqrt 5| ≤ 23 := by
              convert hconj (-1) (-1) 1 (by norm_num) (by norm_num) (by norm_num) using 2; ring
            have hb_7 : |(c0:ℝ) - c2*Real.sqrt 2 - c3*Real.sqrt 3 - c5*Real.sqrt 5| ≤ 23 := by
              convert hconj (-1) (-1) (-1) (by norm_num) (by norm_num) (by norm_num) using 2; ring
            have hge8 : (1 : ℝ) ≤ |diff3 a1 a2 a3 b1 b2 b3| * 23^7 := by
              calc (1 : ℝ) ≤ (|diff3 a1 a2 a3 b1 b2 b3| * |(c0:ℝ) + c2*Real.sqrt 2 + c3*Real.sqrt 3 - c5*Real.sqrt 5|) *
                    (|(c0:ℝ) + c2*Real.sqrt 2 - c3*Real.sqrt 3 + c5*Real.sqrt 5| * |(c0:ℝ) + c2*Real.sqrt 2 - c3*Real.sqrt 3 - c5*Real.sqrt 5|) *
                    (|(c0:ℝ) - c2*Real.sqrt 2 + c3*Real.sqrt 3 + c5*Real.sqrt 5| * |(c0:ℝ) - c2*Real.sqrt 2 + c3*Real.sqrt 3 - c5*Real.sqrt 5|) *
                    (|(c0:ℝ) - c2*Real.sqrt 2 - c3*Real.sqrt 3 + c5*Real.sqrt 5| * |(c0:ℝ) - c2*Real.sqrt 2 - c3*Real.sqrt 3 - c5*Real.sqrt 5|) := hN8_ge
                _ ≤ (|diff3 a1 a2 a3 b1 b2 b3| * 23) * (23 * 23) * (23 * 23) * (23 * 23) := by gcongr
                _ = |diff3 a1 a2 a3 b1 b2 b3| * 23^7 := by ring
            have hcmp : 65536 / (5981 * (5 : ℝ)^15 * Real.sqrt 5) < 1 / 23^7 := by
              rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
              have hs5_ge2 : (2 : ℝ) ≤ Real.sqrt 5 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
              calc (65536 : ℝ) * 23^7 < 5981 * (5 : ℝ)^15 * 2 := by norm_num
                _ ≤ 5981 * (5 : ℝ)^15 * Real.sqrt 5 := mul_le_mul_of_nonneg_left hs5_ge2 (by positivity)
                _ = 1 * (5981 * (5 : ℝ)^15 * Real.sqrt 5) := by ring
            have hge8' : (1 / 23^7 : ℝ) ≤ |diff3 a1 a2 a3 b1 b2 b3| := by linarith [hge8]
            linarith [hge8', hlt, hcmp]

end SSRK3
