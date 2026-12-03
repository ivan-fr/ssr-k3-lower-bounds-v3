import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace SSRK3

/-- The k = 3 sum-of-square-roots difference. -/
noncomputable def diff3 (a1 a2 a3 b1 b2 b3 : ℕ) : ℝ :=
  Real.sqrt a1 + Real.sqrt a2 + Real.sqrt a3 -
  (Real.sqrt b1 + Real.sqrt b2 + Real.sqrt b3)

/-- The four signed sums A_ε = √a1 + ε₂ √a2 + ε₃ √a3. -/
noncomputable def A0 (x1 x2 x3 : ℝ) : ℝ := x1 + x2 + x3
noncomputable def A1 (x1 x2 x3 : ℝ) : ℝ := x1 + x2 - x3
noncomputable def A2 (x1 x2 x3 : ℝ) : ℝ := x1 - x2 + x3
noncomputable def A3 (x1 x2 x3 : ℝ) : ℝ := x1 - x2 - x3

/-- The 16-factor conjugate norm M3 = ∏_{i,j ∈ {0,1,2,3}} (A_i² - B_j²). -/
noncomputable def M3_real (x1 x2 x3 y1 y2 y3 : ℝ) : ℝ :=
  ((A0 x1 x2 x3)^2 - (A0 y1 y2 y3)^2) * ((A1 x1 x2 x3)^2 - (A0 y1 y2 y3)^2) *
  ((A2 x1 x2 x3)^2 - (A0 y1 y2 y3)^2) * ((A3 x1 x2 x3)^2 - (A0 y1 y2 y3)^2) *
  (((A0 x1 x2 x3)^2 - (A1 y1 y2 y3)^2) * ((A1 x1 x2 x3)^2 - (A1 y1 y2 y3)^2) *
   ((A2 x1 x2 x3)^2 - (A1 y1 y2 y3)^2) * ((A3 x1 x2 x3)^2 - (A1 y1 y2 y3)^2)) *
  (((A0 x1 x2 x3)^2 - (A2 y1 y2 y3)^2) * ((A1 x1 x2 x3)^2 - (A2 y1 y2 y3)^2) *
   ((A2 x1 x2 x3)^2 - (A2 y1 y2 y3)^2) * ((A3 x1 x2 x3)^2 - (A2 y1 y2 y3)^2)) *
  (((A0 x1 x2 x3)^2 - (A3 y1 y2 y3)^2) * ((A1 x1 x2 x3)^2 - (A3 y1 y2 y3)^2) *
   ((A2 x1 x2 x3)^2 - (A3 y1 y2 y3)^2) * ((A3 x1 x2 x3)^2 - (A3 y1 y2 y3)^2))

noncomputable def M3 (a1 a2 a3 b1 b2 b3 : ℕ) : ℝ :=
  M3_real (Real.sqrt a1) (Real.sqrt a2) (Real.sqrt a3)
          (Real.sqrt b1) (Real.sqrt b2) (Real.sqrt b3)

/-- Exact quartic factorization: ∏_i (T - A_i²) = ((T - s)² - 4q)² - 64 p T. -/
theorem quartic_A_eq_prod (x1 x2 x3 T : ℝ) :
    ((A0 x1 x2 x3)^2 - T) * ((A1 x1 x2 x3)^2 - T) *
    ((A2 x1 x2 x3)^2 - T) * ((A3 x1 x2 x3)^2 - T) =
    ((T - (x1^2 + x2^2 + x3^2))^2 - 4 * (x1^2*x2^2 + x1^2*x3^2 + x2^2*x3^2))^2 -
    64 * (x1^2 * x2^2 * x3^2) * T := by
  unfold A0 A1 A2 A3
  ring

/-- Four-sign biquadratic product identity. -/
theorem biquad_norm_identity (c0 c1 c2 c3 y1 y2 y3 : ℝ) :
    (c0 + c1*(y1*y2) + c2*(y1*y3) + c3*(y2*y3)) *
    (c0 + c1*(y1*y2) - c2*(y1*y3) - c3*(y2*y3)) *
    (c0 - c1*(y1*y2) + c2*(y1*y3) - c3*(y2*y3)) *
    (c0 - c1*(y1*y2) - c2*(y1*y3) + c3*(y2*y3)) =
    (c0^2 + c1^2*(y1^2*y2^2) - c2^2*(y1^2*y3^2) - c3^2*(y2^2*y3^2))^2 -
    4 * (c0*c1 - c2*c3*y3^2)^2 * (y1^2*y2^2) := by
  ring

/-- Exact powers v², v³, v⁴ for v = d2*y1*y2 + d3*y1*y3 + d2*d3*y2*y3 with d2² = d3² = 1. -/
private theorem biquad_unit_pow (y1 y2 y3 d2 d3 : ℝ)
    (hd2 : d2^2 = 1) (hd3 : d3^2 = 1) :
    let v := d2 * (y1*y2) + d3 * (y1*y3) + d2*d3 * (y2*y3)
    let q := y1^2*y2^2 + y1^2*y3^2 + y2^2*y3^2
    let p := y1^2*y2^2*y3^2
    (v^2 = q + 2*y3^2*(d2*(y1*y2)) + 2*y2^2*(d3*(y1*y3)) + 2*y1^2*(d2*d3*(y2*y3))) ∧
    (v^3 = 6*p +
      (3*q - 2*y1^2*y2^2)*(d2*(y1*y2)) +
      (3*q - 2*y1^2*y3^2)*(d3*(y1*y3)) +
      (3*q - 2*y2^2*y3^2)*(d2*d3*(y2*y3))) ∧
    (v^4 = (q^2 + 4*p*(y1^2 + y2^2 + y3^2)) +
      (4*y3^2*(q + 2*y1^2*y2^2))*(d2*(y1*y2)) +
      (4*y2^2*(q + 2*y1^2*y3^2))*(d3*(y1*y3)) +
      (4*y1^2*(q + 2*y2^2*y3^2))*(d2*d3*(y2*y3))) := by
  dsimp only
  set a := y1*y2; set b := y1*y3; set c := y2*y3
  have hv2 : (d2*a + d3*b + d2*d3*c)^2 =
      (y1^2*y2^2 + y1^2*y3^2 + y2^2*y3^2) +
      2*y3^2*(d2*a) + 2*y2^2*(d3*b) + 2*y1^2*(d2*d3*c) := by
    calc (d2*a + d3*b + d2*d3*c)^2
        = d2^2*a^2 + d3^2*b^2 + d2^2*d3^2*c^2 +
          2*(d2*d3^2*(b*c) + d2^2*d3*(a*c) + d2*d3*(a*b)) := by ring
      _ = 1*a^2 + 1*b^2 + 1*1*c^2 + 2*(d2*1*(b*c) + 1*d3*(a*c) + d2*d3*(a*b)) := by
          rw [hd2, hd3]
      _ = _ := by simp only [a, b, c]; ring
  refine ⟨hv2, ?_, ?_⟩
  · have h3 : (d2*a + d3*b + d2*d3*c)^3 = (d2*a + d3*b + d2*d3*c)^2 * (d2*a + d3*b + d2*d3*c) := by ring
    rw [h3, hv2]
    calc ((y1^2*y2^2 + y1^2*y3^2 + y2^2*y3^2) +
          2*y3^2*(d2*a) + 2*y2^2*(d3*b) + 2*y1^2*(d2*d3*c)) * (d2*a + d3*b + d2*d3*c)
        = 2*(d2^2*y3^2*a^2 + d3^2*y2^2*b^2 + d2^2*d3^2*y1^2*c^2) +
          (y1^2*y2^2 + y1^2*y3^2 + y2^2*y3^2)*(d2*a + d3*b + d2*d3*c) +
          2*(d2*d3^2*(y2^2 + y1^2)*(b*c) + d2^2*d3*(y3^2 + y1^2)*(a*c) + d2*d3*(y3^2 + y2^2)*(a*b)) := by ring
      _ = 2*(1*y3^2*a^2 + 1*y2^2*b^2 + 1*1*y1^2*c^2) +
          (y1^2*y2^2 + y1^2*y3^2 + y2^2*y3^2)*(d2*a + d3*b + d2*d3*c) +
          2*(d2*1*(y2^2 + y1^2)*(b*c) + 1*d3*(y3^2 + y1^2)*(a*c) + d2*d3*(y3^2 + y2^2)*(a*b)) := by
          rw [hd2, hd3]
      _ = _ := by simp only [a, b, c]; ring
  · have h4 : (d2*a + d3*b + d2*d3*c)^4 = ((d2*a + d3*b + d2*d3*c)^2)^2 := by ring
    rw [h4, hv2]
    calc ((y1^2*y2^2 + y1^2*y3^2 + y2^2*y3^2) +
          2*y3^2*(d2*a) + 2*y2^2*(d3*b) + 2*y1^2*(d2*d3*c))^2
        = (y1^2*y2^2 + y1^2*y3^2 + y2^2*y3^2)^2 +
          4*(d2^2*y3^4*a^2 + d3^2*y2^4*b^2 + d2^2*d3^2*y1^4*c^2) +
          4*(y1^2*y2^2 + y1^2*y3^2 + y2^2*y3^2)*(y3^2*(d2*a) + y2^2*(d3*b) + y1^2*(d2*d3*c)) +
          8*(d2*d3^2*y1^2*y2^2*(b*c) + d2^2*d3*y1^2*y3^2*(a*c) + d2*d3*y2^2*y3^2*(a*b)) := by ring
      _ = (y1^2*y2^2 + y1^2*y3^2 + y2^2*y3^2)^2 +
          4*(1*y3^4*a^2 + 1*y2^4*b^2 + 1*1*y1^4*c^2) +
          4*(y1^2*y2^2 + y1^2*y3^2 + y2^2*y3^2)*(y3^2*(d2*a) + y2^2*(d3*b) + y1^2*(d2*d3*c)) +
          8*(d2*1*y1^2*y2^2*(b*c) + 1*d3*y1^2*y3^2*(a*c) + d2*d3*y2^2*y3^2*(a*b)) := by
          rw [hd2, hd3]
      _ = _ := by simp only [a, b, c]; ring

/-- Theorem: M3(a1, a2, a3, b1, b2, b3) is ALWAYS an integer. -/
theorem M3_is_int (a1 a2 a3 b1 b2 b3 : ℕ) :
    ∃ m : ℤ, M3 a1 a2 a3 b1 b2 b3 = (m : ℝ) := by
  unfold M3 M3_real
  set x1 := Real.sqrt a1; set x2 := Real.sqrt a2; set x3 := Real.sqrt a3
  set y1 := Real.sqrt b1; set y2 := Real.sqrt b2; set y3 := Real.sqrt b3
  have hx1 : x1^2 = (a1 : ℝ) := Real.sq_sqrt (Nat.cast_nonneg a1)
  have hx2 : x2^2 = (a2 : ℝ) := Real.sq_sqrt (Nat.cast_nonneg a2)
  have hx3 : x3^2 = (a3 : ℝ) := Real.sq_sqrt (Nat.cast_nonneg a3)
  have hy1 : y1^2 = (b1 : ℝ) := Real.sq_sqrt (Nat.cast_nonneg b1)
  have hy2 : y2^2 = (b2 : ℝ) := Real.sq_sqrt (Nat.cast_nonneg b2)
  have hy3 : y3^2 = (b3 : ℝ) := Real.sq_sqrt (Nat.cast_nonneg b3)
  rw [quartic_A_eq_prod x1 x2 x3 ((A0 y1 y2 y3)^2),
      quartic_A_eq_prod x1 x2 x3 ((A1 y1 y2 y3)^2),
      quartic_A_eq_prod x1 x2 x3 ((A2 y1 y2 y3)^2),
      quartic_A_eq_prod x1 x2 x3 ((A3 y1 y2 y3)^2)]
  set sa : ℤ := (a1 : ℤ) + a2 + a3
  set qa : ℤ := (a1 : ℤ)*a2 + a1*a3 + a2*a3
  set pa : ℤ := (a1 : ℤ)*a2*a3
  set sb : ℤ := (b1 : ℤ) + b2 + b3
  set qb : ℤ := (b1 : ℤ)*b2 + b1*b3 + b2*b3
  set pb : ℤ := (b1 : ℤ)*b2*b3
  set Δs : ℤ := sb - sa
  set k0 : ℤ := (Δs^2 - 4*qa)^2 - 64*pa*sb
  set k1 : ℤ := 8*Δs*(Δs^2 - 4*qa) - 128*pa
  set k2 : ℤ := 24*Δs^2 - 32*qa
  set k3 : ℤ := 32*Δs
  set C0 : ℤ := k0 + k2*qb + 6*k3*pb + 16*(qb^2 + 4*pb*sb)
  set C1 : ℤ := k1 + 2*k2*b3 + k3*(3*qb - 2*(b1:ℤ)*b2) + 64*(b3:ℤ)*(qb + 2*(b1:ℤ)*b2)
  set C2 : ℤ := k1 + 2*k2*b2 + k3*(3*qb - 2*(b1:ℤ)*b3) + 64*(b2:ℤ)*(qb + 2*(b1:ℤ)*b3)
  set C3 : ℤ := k1 + 2*k2*b1 + k3*(3*qb - 2*(b2:ℤ)*b3) + 64*(b1:ℤ)*(qb + 2*(b2:ℤ)*b3)
  have hcol : ∀ d2 d3 : ℝ, d2^2 = 1 → d3^2 = 1 →
      let T := (y1 + d2*y2 + d3*y3)^2
      ((T - (x1^2 + x2^2 + x3^2))^2 - 4*(x1^2*x2^2 + x1^2*x3^2 + x2^2*x3^2))^2 -
      64*(x1^2*x2^2*x3^2)*T =
      (C0:ℝ) + (C1:ℝ)*(d2*(y1*y2)) + (C2:ℝ)*(d3*(y1*y3)) + (C3:ℝ)*(d2*d3*(y2*y3)) := by
    intro d2 d3 hd2 hd3; dsimp only
    set v := d2*(y1*y2) + d3*(y1*y3) + d2*d3*(y2*y3)
    have hT : (y1 + d2*y2 + d3*y3)^2 = (sb : ℝ) + 2*v := by
      calc (y1 + d2*y2 + d3*y3)^2
          = y1^2 + d2^2*y2^2 + d3^2*y3^2 + 2*v := by simp only [v]; ring
        _ = y1^2 + 1*y2^2 + 1*y3^2 + 2*v := by rw [hd2, hd3]
        _ = (sb : ℝ) + 2*v := by rw [hy1, hy2, hy3]; simp only [sb]; push_cast; ring
    rw [hT, hx1, hx2, hx3]
    have hstep : (((sb:ℝ) + 2*v - ((a1:ℝ) + a2 + a3))^2 - 4*((a1:ℝ)*a2 + a1*a3 + a2*a3))^2 -
        64*((a1:ℝ)*a2*a3)*((sb:ℝ) + 2*v) =
        (k0:ℝ) + (k1:ℝ)*v + (k2:ℝ)*v^2 + (k3:ℝ)*v^3 + 16*v^4 := by
      simp only [k0, k1, k2, k3, Δs, sa, qa, pa, sb]; push_cast; ring
    rw [hstep]
    rcases biquad_unit_pow y1 y2 y3 d2 d3 hd2 hd3 with ⟨hv2, hv3, hv4⟩
    rw [hv2, hv3, hv4, hy1, hy2, hy3]
    simp only [C0, C1, C2, C3, sb, qb, pb, v]
    push_cast; ring
  have h0 := hcol 1 1 (by norm_num) (by norm_num)
  have h1 := hcol 1 (-1) (by norm_num) (by norm_num)
  have h2 := hcol (-1) 1 (by norm_num) (by norm_num)
  have h3 := hcol (-1) (-1) (by norm_num) (by norm_num)
  unfold A0 A1 A2 A3
  have e0 : (y1 + y2 + y3)^2 = (y1 + (1:ℝ)*y2 + (1:ℝ)*y3)^2 := by ring
  have e1 : (y1 + y2 - y3)^2 = (y1 + (1:ℝ)*y2 + (-1:ℝ)*y3)^2 := by ring
  have e2 : (y1 - y2 + y3)^2 = (y1 + (-1:ℝ)*y2 + (1:ℝ)*y3)^2 := by ring
  have e3 : (y1 - y2 - y3)^2 = (y1 + (-1:ℝ)*y2 + (-1:ℝ)*y3)^2 := by ring
  rw [e0, e1, e2, e3, h0, h1, h2, h3]
  refine ⟨(C0^2 + C1^2*((b1:ℤ)*b2) - C2^2*((b1:ℤ)*b3) - C3^2*((b2:ℤ)*b3))^2 -
      4 * (C0*C1 - C2*C3*(b3:ℤ))^2 * ((b1:ℤ)*b2), ?_⟩
  have hbn := biquad_norm_identity (C0 : ℝ) (C1 : ℝ) (C2 : ℝ) (C3 : ℝ) y1 y2 y3
  have hrhs : ((C0:ℝ)^2 + (C1:ℝ)^2*(y1^2*y2^2) - (C2:ℝ)^2*(y1^2*y3^2) - (C3:ℝ)^2*(y2^2*y3^2))^2 -
      4*((C0:ℝ)*(C1:ℝ) - (C2:ℝ)*(C3:ℝ)*y3^2)^2*(y1^2*y2^2) =
      (((C0^2 + C1^2*((b1:ℤ)*b2) - C2^2*((b1:ℤ)*b3) - C3^2*((b2:ℤ)*b3))^2 -
        4*(C0*C1 - C2*C3*(b3:ℤ))^2*((b1:ℤ)*b2) : ℤ) : ℝ) := by
    rw [hy1, hy2, hy3]; push_cast; ring
  calc _ = ((C0:ℝ) + (C1:ℝ)*(y1*y2) + (C2:ℝ)*(y1*y3) + (C3:ℝ)*(y2*y3)) *
           ((C0:ℝ) + (C1:ℝ)*(y1*y2) - (C2:ℝ)*(y1*y3) - (C3:ℝ)*(y2*y3)) *
           ((C0:ℝ) - (C1:ℝ)*(y1*y2) + (C2:ℝ)*(y1*y3) - (C3:ℝ)*(y2*y3)) *
           ((C0:ℝ) - (C1:ℝ)*(y1*y2) - (C2:ℝ)*(y1*y3) + (C3:ℝ)*(y2*y3)) := by ring
    _ = _ := by rw [hbn, hrhs]

/-- Theorem (Even-Parity 65536-Divisibility Boost):
    Whenever a1 + a2 + a3 ≡ b1 + b2 + b3 (mod 2), 65536 = 2^16 divides M3. -/
theorem M3_even_parity_div_65536 (a1 a2 a3 b1 b2 b3 : ℕ)
    (hpar : (a1 + a2 + a3) % 2 = (b1 + b2 + b3) % 2) :
    ∃ m : ℤ, M3 a1 a2 a3 b1 b2 b3 = 65536 * (m : ℝ) := by
  unfold M3 M3_real
  set x1 := Real.sqrt a1; set x2 := Real.sqrt a2; set x3 := Real.sqrt a3
  set y1 := Real.sqrt b1; set y2 := Real.sqrt b2; set y3 := Real.sqrt b3
  have hx1 : x1^2 = (a1 : ℝ) := Real.sq_sqrt (Nat.cast_nonneg a1)
  have hx2 : x2^2 = (a2 : ℝ) := Real.sq_sqrt (Nat.cast_nonneg a2)
  have hx3 : x3^2 = (a3 : ℝ) := Real.sq_sqrt (Nat.cast_nonneg a3)
  have hy1 : y1^2 = (b1 : ℝ) := Real.sq_sqrt (Nat.cast_nonneg b1)
  have hy2 : y2^2 = (b2 : ℝ) := Real.sq_sqrt (Nat.cast_nonneg b2)
  have hy3 : y3^2 = (b3 : ℝ) := Real.sq_sqrt (Nat.cast_nonneg b3)
  rw [quartic_A_eq_prod x1 x2 x3 ((A0 y1 y2 y3)^2),
      quartic_A_eq_prod x1 x2 x3 ((A1 y1 y2 y3)^2),
      quartic_A_eq_prod x1 x2 x3 ((A2 y1 y2 y3)^2),
      quartic_A_eq_prod x1 x2 x3 ((A3 y1 y2 y3)^2)]
  set sa : ℤ := (a1 : ℤ) + a2 + a3
  set qa : ℤ := (a1 : ℤ)*a2 + a1*a3 + a2*a3
  set pa : ℤ := (a1 : ℤ)*a2*a3
  set sb : ℤ := (b1 : ℤ) + b2 + b3
  set qb : ℤ := (b1 : ℤ)*b2 + b1*b3 + b2*b3
  set pb : ℤ := (b1 : ℤ)*b2*b3
  have heven : ∃ r : ℤ, sb - sa = 2 * r := by
    refine ⟨(sb - sa) / 2, ?_⟩
    have : (sb - sa) % 2 = 0 := by simp only [sa, sb]; omega
    omega
  rcases heven with ⟨r, hr⟩
  set f0 : ℤ := r^4 - 2*qa*r^2 - 8*pa*r + qa^2 - 4*pa*sa
  set f1 : ℤ := 4*r^3 - 4*qa*r - 8*pa
  set f2 : ℤ := 6*r^2 - 2*qa
  set f3 : ℤ := 4*r
  set C0 : ℤ := f0 + f2*qb + 6*f3*pb + (qb^2 + 4*pb*sb)
  set C1 : ℤ := f1 + 2*f2*b3 + f3*(3*qb - 2*(b1:ℤ)*b2) + 4*(b3:ℤ)*(qb + 2*(b1:ℤ)*b2)
  set C2 : ℤ := f1 + 2*f2*b2 + f3*(3*qb - 2*(b1:ℤ)*b3) + 4*(b2:ℤ)*(qb + 2*(b1:ℤ)*b3)
  set C3 : ℤ := f1 + 2*f2*b1 + f3*(3*qb - 2*(b2:ℤ)*b3) + 4*(b1:ℤ)*(qb + 2*(b2:ℤ)*b3)
  have hcol16 : ∀ d2 d3 : ℝ, d2^2 = 1 → d3^2 = 1 →
      let T := (y1 + d2*y2 + d3*y3)^2
      ((T - (x1^2 + x2^2 + x3^2))^2 - 4*(x1^2*x2^2 + x1^2*x3^2 + x2^2*x3^2))^2 -
      64*(x1^2*x2^2*x3^2)*T =
      16 * ((C0:ℝ) + (C1:ℝ)*(d2*(y1*y2)) + (C2:ℝ)*(d3*(y1*y3)) + (C3:ℝ)*(d2*d3*(y2*y3))) := by
    intro d2 d3 hd2 hd3; dsimp only
    set v := d2*(y1*y2) + d3*(y1*y3) + d2*d3*(y2*y3)
    have hT : (y1 + d2*y2 + d3*y3)^2 = (sa : ℝ) + 2*((r : ℝ) + v) := by
      have hsb_sa : (sb : ℝ) = (sa : ℝ) + 2*(r : ℝ) := by exact_mod_cast (by linarith [hr] : sb = sa + 2*r)
      calc (y1 + d2*y2 + d3*y3)^2
          = y1^2 + d2^2*y2^2 + d3^2*y3^2 + 2*v := by simp only [v]; ring
        _ = y1^2 + 1*y2^2 + 1*y3^2 + 2*v := by rw [hd2, hd3]
        _ = (sb : ℝ) + 2*v := by rw [hy1, hy2, hy3]; simp only [sb]; push_cast; ring
        _ = (sa : ℝ) + 2*((r : ℝ) + v) := by rw [hsb_sa]; ring
    rw [hT, hx1, hx2, hx3]
    have hstep : (((sa:ℝ) + 2*((r:ℝ) + v) - ((a1:ℝ) + a2 + a3))^2 -
        4*((a1:ℝ)*a2 + a1*a3 + a2*a3))^2 -
        64*((a1:ℝ)*a2*a3)*((sa:ℝ) + 2*((r:ℝ) + v)) =
        16 * ((f0:ℝ) + (f1:ℝ)*v + (f2:ℝ)*v^2 + (f3:ℝ)*v^3 + v^4) := by
      simp only [f0, f1, f2, f3, sa, qa, pa]; push_cast; ring
    rw [hstep]
    rcases biquad_unit_pow y1 y2 y3 d2 d3 hd2 hd3 with ⟨hv2, hv3, hv4⟩
    rw [hv2, hv3, hv4, hy1, hy2, hy3]
    simp only [C0, C1, C2, C3, sb, qb, pb, v]
    push_cast; ring
  have h0 := hcol16 1 1 (by norm_num) (by norm_num)
  have h1 := hcol16 1 (-1) (by norm_num) (by norm_num)
  have h2 := hcol16 (-1) 1 (by norm_num) (by norm_num)
  have h3 := hcol16 (-1) (-1) (by norm_num) (by norm_num)
  unfold A0 A1 A2 A3
  have e0 : (y1 + y2 + y3)^2 = (y1 + (1:ℝ)*y2 + (1:ℝ)*y3)^2 := by ring
  have e1 : (y1 + y2 - y3)^2 = (y1 + (1:ℝ)*y2 + (-1:ℝ)*y3)^2 := by ring
  have e2 : (y1 - y2 + y3)^2 = (y1 + (-1:ℝ)*y2 + (1:ℝ)*y3)^2 := by ring
  have e3 : (y1 - y2 - y3)^2 = (y1 + (-1:ℝ)*y2 + (-1:ℝ)*y3)^2 := by ring
  rw [e0, e1, e2, e3, h0, h1, h2, h3]
  refine ⟨(C0^2 + C1^2*((b1:ℤ)*b2) - C2^2*((b1:ℤ)*b3) - C3^2*((b2:ℤ)*b3))^2 -
      4 * (C0*C1 - C2*C3*(b3:ℤ))^2 * ((b1:ℤ)*b2), ?_⟩
  have hbn := biquad_norm_identity (C0 : ℝ) (C1 : ℝ) (C2 : ℝ) (C3 : ℝ) y1 y2 y3
  have hrhs : ((C0:ℝ)^2 + (C1:ℝ)^2*(y1^2*y2^2) - (C2:ℝ)^2*(y1^2*y3^2) - (C3:ℝ)^2*(y2^2*y3^2))^2 -
      4*((C0:ℝ)*(C1:ℝ) - (C2:ℝ)*(C3:ℝ)*y3^2)^2*(y1^2*y2^2) =
      (((C0^2 + C1^2*((b1:ℤ)*b2) - C2^2*((b1:ℤ)*b3) - C3^2*((b2:ℤ)*b3))^2 -
        4*(C0*C1 - C2*C3*(b3:ℤ))^2*((b1:ℤ)*b2) : ℤ) : ℝ) := by
    rw [hy1, hy2, hy3]; push_cast; ring
  calc _ = 65536 * (((C0:ℝ) + (C1:ℝ)*(y1*y2) + (C2:ℝ)*(y1*y3) + (C3:ℝ)*(y2*y3)) *
                    ((C0:ℝ) + (C1:ℝ)*(y1*y2) - (C2:ℝ)*(y1*y3) - (C3:ℝ)*(y2*y3)) *
                    ((C0:ℝ) - (C1:ℝ)*(y1*y2) + (C2:ℝ)*(y1*y3) - (C3:ℝ)*(y2*y3)) *
                    ((C0:ℝ) - (C1:ℝ)*(y1*y2) - (C2:ℝ)*(y1*y3) + (C3:ℝ)*(y2*y3))) := by ring
    _ = 65536 * _ := by rw [hbn, hrhs]

/-! ### Complete Degeneracy Elimination (M3 = 0 ⇒ |Δ| ≥ 1 / (2 n √n)) -/

/-- Lower bound for a non-zero difference of two square roots: |√c1 - √c2| ≥ 1 / (2 √n). -/
theorem two_sqrt_diff_lower (n c1 c2 : ℕ) (hn : 1 ≤ n)
    (h1 : 1 ≤ c1) (h1' : c1 ≤ n) (h2 : 1 ≤ c2) (h2' : c2 ≤ n)
    (hne : Real.sqrt c1 - Real.sqrt c2 ≠ 0) :
    1 / (2 * Real.sqrt n) ≤ |Real.sqrt c1 - Real.sqrt c2| := by
  have hne_nat : c1 ≠ c2 := by intro h; apply hne; rw [h]; ring
  have hdiff : (1 : ℝ) ≤ |(c1 : ℝ) - c2| := by
    have hne_z : (c1 : ℤ) - c2 ≠ 0 := by omega
    exact_mod_cast Int.one_le_abs hne_z
  have hprod : |(Real.sqrt c1 - Real.sqrt c2) * (Real.sqrt c1 + Real.sqrt c2)| = |(c1 : ℝ) - c2| := by
    congr 1
    have s1 := Real.sq_sqrt (Nat.cast_nonneg c1)
    have s2 := Real.sq_sqrt (Nat.cast_nonneg c2)
    nlinarith
  have hsum_pos : 0 < Real.sqrt c1 + Real.sqrt c2 := by
    have : (0 : ℝ) < Real.sqrt c1 := Real.sqrt_pos.mpr (by exact_mod_cast h1)
    linarith [Real.sqrt_nonneg (c2 : ℝ)]
  have hsum_le : Real.sqrt c1 + Real.sqrt c2 ≤ 2 * Real.sqrt n := by
    have a : Real.sqrt c1 ≤ Real.sqrt n := Real.sqrt_le_sqrt (by exact_mod_cast h1')
    have b : Real.sqrt c2 ≤ Real.sqrt n := Real.sqrt_le_sqrt (by exact_mod_cast h2')
    linarith
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  rw [abs_mul, abs_of_pos hsum_pos] at hprod
  rw [div_le_iff₀ (by positivity)]
  calc (1 : ℝ) ≤ |(c1 : ℝ) - c2| := hdiff
    _ = |Real.sqrt c1 - Real.sqrt c2| * (Real.sqrt c1 + Real.sqrt c2) := hprod.symm
    _ ≤ |Real.sqrt c1 - Real.sqrt c2| * (2 * Real.sqrt n) := by gcongr

/-- Lower bound for a non-zero signed sum of 3 square roots: |√c1 + √c2 - √c3| ≥ 1 / (4 n √n). -/
theorem three_sqrt_lower (n c1 c2 c3 : ℕ) (hn : 1 ≤ n)
    (h1 : 1 ≤ c1) (h1' : c1 ≤ n) (h2 : 1 ≤ c2) (h2' : c2 ≤ n)
    (h3 : 1 ≤ c3) (h3' : c3 ≤ n)
    (hne : Real.sqrt c1 + Real.sqrt c2 - Real.sqrt c3 ≠ 0) :
    1 / (4 * (n : ℝ) * Real.sqrt n) ≤ |Real.sqrt c1 + Real.sqrt c2 - Real.sqrt c3| := by
  set x1 := Real.sqrt c1; set x2 := Real.sqrt c2; set x3 := Real.sqrt c3
  have sx1 : x1^2 = c1 := Real.sq_sqrt (Nat.cast_nonneg c1)
  have sx2 : x2^2 = c2 := Real.sq_sqrt (Nat.cast_nonneg c2)
  have sx3 : x3^2 = c3 := Real.sq_sqrt (Nat.cast_nonneg c3)
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hx1_le : x1 ≤ Real.sqrt n := Real.sqrt_le_sqrt (by exact_mod_cast h1')
  have hx2_le : x2 ≤ Real.sqrt n := Real.sqrt_le_sqrt (by exact_mod_cast h2')
  have hx3_le : x3 ≤ Real.sqrt n := Real.sqrt_le_sqrt (by exact_mod_cast h3')
  have hx1_nn : 0 ≤ x1 := Real.sqrt_nonneg _
  have hx2_nn : 0 ≤ x2 := Real.sqrt_nonneg _
  have hx3_nn : 0 ≤ x3 := Real.sqrt_nonneg _
  set Mz : ℤ := ((c1 : ℤ) + c2 - c3)^2 - 4 * (c1 : ℤ) * c2
  have hM : (Mz : ℝ) = (x1 + x2 - x3) * (x1 + x2 + x3) * ((x1 - x2)^2 - x3^2) := by
    simp only [Mz]; push_cast; rw [← sx1, ← sx2, ← sx3]; ring
  by_cases hMz : Mz = 0
  · have h0 : (x1 + x2 - x3) * (x1 + x2 + x3) * ((x1 - x2)^2 - x3^2) = 0 := by
      rw [← hM, hMz]; simp
    have hsum_pos : 0 < x1 + x2 + x3 := by
      have : 0 < x1 := Real.sqrt_pos.mpr (by exact_mod_cast h1); linarith
    have hfac : (x1 - x2)^2 - x3^2 = 0 := by
      rcases mul_eq_zero.mp h0 with h0' | h
      · rcases mul_eq_zero.mp h0' with h' | h'
        · exact absurd h' hne
        · linarith
      · exact h
    have hden : (1 : ℝ) ≤ 4 * (n : ℝ) * Real.sqrt n := by
      have h1n : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have h1sn : (1 : ℝ) ≤ Real.sqrt n := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h1n
      nlinarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith : (x1 - x2)^2 = x3^2) with heq | heq
    · have hval : x1 + x2 - x3 = 2 * x2 := by linarith
      have hx2_ge1 : (1 : ℝ) ≤ x2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast h2)
      rw [hval, abs_of_nonneg (by linarith), div_le_iff₀ (by positivity)]; nlinarith
    · have hval : x1 + x2 - x3 = 2 * x1 := by linarith
      have hx1_ge1 : (1 : ℝ) ≤ x1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast h1)
      rw [hval, abs_of_nonneg (by linarith), div_le_iff₀ (by positivity)]; nlinarith
  · have hMz_ge : (1 : ℝ) ≤ |(Mz : ℝ)| := by exact_mod_cast Int.one_le_abs hMz
    have hsum_le : |x1 + x2 + x3| ≤ 3 * Real.sqrt n := by rw [abs_of_nonneg (by linarith)]; linarith
    have hdiff_le : |(x1 - x2)^2 - x3^2| ≤ (n : ℝ) := by
      have hsq1_le : (x1 - x2)^2 ≤ (n : ℝ) := by
        have h3 : (x1 - x2)^2 ≤ (Real.sqrt n)^2 := by nlinarith
        rwa [Real.sq_sqrt (Nat.cast_nonneg n)] at h3
      have hsq3_le : x3^2 ≤ (n : ℝ) := by rw [sx3]; exact_mod_cast h3'
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg x3, sq_nonneg (x1 - x2)]
    rw [hM, abs_mul, abs_mul] at hMz_ge
    rw [div_le_iff₀ (by positivity)]
    calc (1 : ℝ) ≤ |x1 + x2 - x3| * |x1 + x2 + x3| * |(x1 - x2)^2 - x3^2| := hMz_ge
      _ ≤ |x1 + x2 - x3| * (3 * Real.sqrt n) * (n : ℝ) := by
          have h12 : |x1 + x2 - x3| * |x1 + x2 + x3| ≤ |x1 + x2 - x3| * (3 * Real.sqrt n) :=
            mul_le_mul_of_nonneg_left hsum_le (abs_nonneg _)
          calc |x1 + x2 - x3| * |x1 + x2 + x3| * |(x1 - x2)^2 - x3^2|
              ≤ (|x1 + x2 - x3| * (3 * Real.sqrt n)) * |(x1 - x2)^2 - x3^2| :=
                mul_le_mul_of_nonneg_right h12 (abs_nonneg _)
            _ ≤ (|x1 + x2 - x3| * (3 * Real.sqrt n)) * (n : ℝ) :=
                mul_le_mul_of_nonneg_left hdiff_le (by positivity)
      _ ≤ |x1 + x2 - x3| * (4 * (n : ℝ) * Real.sqrt n) := by
          have : 0 ≤ |x1 + x2 - x3| * ((n : ℝ) * Real.sqrt n) := by positivity
          linarith

/-- Sign factor ±1 from a Bool. -/
def bsign (b : Bool) : ℝ := if b then 1 else -1

/-- Lower bound for any non-zero signed sum of 1, 2, or 3 square roots in [1, n]. -/
theorem signed_list_lower (n : ℕ) (hn : 1 ≤ n)
    (L : List (Bool × ℕ)) (hlen : L.length ≤ 3)
    (hbounds : ∀ p ∈ L, 1 ≤ p.2 ∧ p.2 ≤ n)
    (hne : (L.map (fun p => bsign p.1 * Real.sqrt p.2)).sum ≠ 0) :
    1 / (4 * (n : ℝ) * Real.sqrt n) ≤ |(L.map (fun p => bsign p.1 * Real.sqrt p.2)).sum| := by
  have h1n : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsn : (1 : ℝ) ≤ Real.sqrt n := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h1n
  have h1le : 1 / (4 * (n : ℝ) * Real.sqrt n) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have h2to4 : 1 / (4 * (n : ℝ) * Real.sqrt n) ≤ 1 / (2 * Real.sqrt n) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  match L with
  | [] => simp at hne
  | [(s1, c1)] =>
    have hc1 := hbounds (s1, c1) (by simp)
    have hx1 : (1 : ℝ) ≤ Real.sqrt c1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hc1.1)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, bsign]
    cases s1 <;> simp only [↓reduceIte, Bool.false_eq_true, one_mul, neg_mul]
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  | [(s1, c1), (s2, c2)] =>
    have hc1 := hbounds (s1, c1) (by simp)
    have hc2 := hbounds (s2, c2) (by simp)
    have hx1 : (1 : ℝ) ≤ Real.sqrt c1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hc1.1)
    have hx2 : (1 : ℝ) ≤ Real.sqrt c2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hc2.1)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, bsign] at hne ⊢
    cases s1 <;> cases s2 <;> simp only [↓reduceIte, Bool.false_eq_true, one_mul, neg_mul] at hne ⊢
    · rw [abs_of_neg (by linarith)]; linarith
    · have hne' : Real.sqrt c2 - Real.sqrt c1 ≠ 0 := by intro h; apply hne; linarith
      have hb := two_sqrt_diff_lower n c2 c1 hn hc2.1 hc2.2 hc1.1 hc1.2 hne'
      have heq : |-Real.sqrt c1 + Real.sqrt c2| = |Real.sqrt c2 - Real.sqrt c1| := by ring_nf
      linarith
    · have hne' : Real.sqrt c1 - Real.sqrt c2 ≠ 0 := by intro h; apply hne; linarith
      have hb := two_sqrt_diff_lower n c1 c2 hn hc1.1 hc1.2 hc2.1 hc2.2 hne'
      have heq : |Real.sqrt c1 + -Real.sqrt c2| = |Real.sqrt c1 - Real.sqrt c2| := by ring_nf
      linarith
    · rw [abs_of_pos (by linarith)]; linarith
  | [(s1, c1), (s2, c2), (s3, c3)] =>
    have hc1 := hbounds (s1, c1) (by simp)
    have hc2 := hbounds (s2, c2) (by simp)
    have hc3 := hbounds (s3, c3) (by simp)
    have hx1 : (1 : ℝ) ≤ Real.sqrt c1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hc1.1)
    have hx2 : (1 : ℝ) ≤ Real.sqrt c2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hc2.1)
    have hx3 : (1 : ℝ) ≤ Real.sqrt c3 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hc3.1)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, bsign] at hne ⊢
    cases s1 <;> cases s2 <;> cases s3 <;> simp only [↓reduceIte, Bool.false_eq_true, one_mul, neg_mul] at hne ⊢
    · rw [abs_of_neg (by linarith)]; linarith
    · have hb := three_sqrt_lower n c1 c2 c3 hn hc1.1 hc1.2 hc2.1 hc2.2 hc3.1 hc3.2 (by intro h; apply hne; linarith)
      have heq : |-Real.sqrt c1 + (-Real.sqrt c2 + Real.sqrt c3)| = |Real.sqrt c1 + Real.sqrt c2 - Real.sqrt c3| := by
        rw [← abs_neg]; congr 1; ring
      linarith
    · have hb := three_sqrt_lower n c1 c3 c2 hn hc1.1 hc1.2 hc3.1 hc3.2 hc2.1 hc2.2 (by intro h; apply hne; linarith)
      have heq : |-Real.sqrt c1 + (Real.sqrt c2 + -Real.sqrt c3)| = |Real.sqrt c1 + Real.sqrt c3 - Real.sqrt c2| := by
        rw [← abs_neg]; congr 1; ring
      linarith
    · have hb := three_sqrt_lower n c2 c3 c1 hn hc2.1 hc2.2 hc3.1 hc3.2 hc1.1 hc1.2 (by intro h; apply hne; linarith)
      have heq : |-Real.sqrt c1 + (Real.sqrt c2 + Real.sqrt c3)| = |Real.sqrt c2 + Real.sqrt c3 - Real.sqrt c1| := by
        congr 1; ring
      linarith
    · have hb := three_sqrt_lower n c2 c3 c1 hn hc2.1 hc2.2 hc3.1 hc3.2 hc1.1 hc1.2 (by intro h; apply hne; linarith)
      have heq : |Real.sqrt c1 + (-Real.sqrt c2 + -Real.sqrt c3)| = |Real.sqrt c2 + Real.sqrt c3 - Real.sqrt c1| := by
        rw [← abs_neg]; congr 1; ring
      linarith
    · have hb := three_sqrt_lower n c1 c3 c2 hn hc1.1 hc1.2 hc3.1 hc3.2 hc2.1 hc2.2 (by intro h; apply hne; linarith)
      have heq : |Real.sqrt c1 + (-Real.sqrt c2 + Real.sqrt c3)| = |Real.sqrt c1 + Real.sqrt c3 - Real.sqrt c2| := by
        congr 1; ring
      linarith
    · have hb := three_sqrt_lower n c1 c2 c3 hn hc1.1 hc1.2 hc2.1 hc2.2 hc3.1 hc3.2 (by intro h; apply hne; linarith)
      have heq : |Real.sqrt c1 + (Real.sqrt c2 + -Real.sqrt c3)| = |Real.sqrt c1 + Real.sqrt c2 - Real.sqrt c3| := by
        congr 1; ring
      linarith
    · rw [abs_of_pos (by linarith)]; linarith
  | _ :: _ :: _ :: _ :: _ => simp at hlen; omega

/-- Hamming-distance halving lemma for ANY 6-element list of square roots:
    if a signed sum with signs σ vanishes while signs v do not vanish, then
    |∑ bsign(v_i) √c_i| ≥ 1 / (2 n √n). -/
theorem hamming_halving_6 (n : ℕ) (hn : 1 ≤ n)
    (items : List (Bool × Bool × ℕ)) (hlen : items.length = 6)
    (hbounds : ∀ p ∈ items, 1 ≤ p.2.2 ∧ p.2.2 ≤ n)
    (hne : (items.map (fun p => bsign p.1 * Real.sqrt p.2.2)).sum ≠ 0)
    (hzero : (items.map (fun p => bsign p.2.1 * Real.sqrt p.2.2)).sum = 0) :
    1 / (2 * (n : ℝ) * Real.sqrt n) ≤ |(items.map (fun p => bsign p.1 * Real.sqrt p.2.2)).sum| := by
  -- Helper: ∑ (bsign v_i - bsign σ_i) * √c_i = 2 * ∑_{v_i ≠ σ_i} bsign v_i * √c_i
  have hdiff_id : ∀ (L : List (Bool × Bool × ℕ)),
      (L.map (fun p => bsign p.1 * Real.sqrt p.2.2)).sum -
      (L.map (fun p => bsign p.2.1 * Real.sqrt p.2.2)).sum =
      2 * ((L.filter (fun p => p.1 != p.2.1)).map (fun p => bsign p.1 * Real.sqrt p.2.2)).sum := by
    intro L; induction L with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons]
      rcases p with ⟨v, s, c⟩
      cases v <;> cases s <;> simp [bsign] at ih ⊢ <;> linarith
  have hsum_id : ∀ (L : List (Bool × Bool × ℕ)),
      (L.map (fun p => bsign p.1 * Real.sqrt p.2.2)).sum +
      (L.map (fun p => bsign p.2.1 * Real.sqrt p.2.2)).sum =
      2 * ((L.filter (fun p => p.1 == p.2.1)).map (fun p => bsign p.1 * Real.sqrt p.2.2)).sum := by
    intro L; induction L with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons]
      rcases p with ⟨v, s, c⟩
      cases v <;> cases s <;> simp [bsign] at ih ⊢ <;> linarith
  have hpart : (items.filter (fun p => p.1 != p.2.1)).length +
      (items.filter (fun p => p.1 == p.2.1)).length = items.length := by
    clear hlen hbounds hne hzero
    induction items with
    | nil => simp
    | cons p ps ih =>
      simp only [List.filter_cons, List.length_cons]
      rcases p with ⟨v, s, c⟩
      cases v <;> cases s <;> simp <;> omega
  by_cases hle : (items.filter (fun p => p.1 != p.2.1)).length ≤ 3
  · set sub := (items.filter (fun p => p.1 != p.2.1)).map (fun p => (p.1, p.2.2))
    have hsub_eq : (items.map (fun p => bsign p.1 * Real.sqrt p.2.2)).sum =
        2 * (sub.map (fun p => bsign p.1 * Real.sqrt p.2)).sum := by
      have h1 := hdiff_id items
      rw [hzero, sub_zero] at h1
      rw [h1]; congr 1
      simp only [sub, List.map_map]; rfl
    have hsub_ne : (sub.map (fun p => bsign p.1 * Real.sqrt p.2)).sum ≠ 0 := by
      intro h; apply hne; rw [hsub_eq, h, mul_zero]
    have hsub_b : ∀ q ∈ sub, 1 ≤ q.2 ∧ q.2 ≤ n := by
      intro q hq
      simp only [sub, List.mem_map, List.mem_filter] at hq
      rcases hq with ⟨p, ⟨hp, _⟩, rfl⟩
      exact hbounds p hp
    have hb := signed_list_lower n hn sub (by simp [sub, hle]) hsub_b hsub_ne
    rw [hsub_eq, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have h2 : 2 * (1 / (4 * (n : ℝ) * Real.sqrt n)) = 1 / (2 * (n : ℝ) * Real.sqrt n) := by ring
    linarith
  · have hle2 : (items.filter (fun p => p.1 == p.2.1)).length ≤ 3 := by omega
    set sub := (items.filter (fun p => p.1 == p.2.1)).map (fun p => (p.1, p.2.2))
    have hsub_eq : (items.map (fun p => bsign p.1 * Real.sqrt p.2.2)).sum =
        2 * (sub.map (fun p => bsign p.1 * Real.sqrt p.2)).sum := by
      have h1 := hsum_id items
      rw [hzero, add_zero] at h1
      rw [h1]; congr 1
      simp only [sub, List.map_map]; rfl
    have hsub_ne : (sub.map (fun p => bsign p.1 * Real.sqrt p.2)).sum ≠ 0 := by
      intro h; apply hne; rw [hsub_eq, h, mul_zero]
    have hsub_b : ∀ q ∈ sub, 1 ≤ q.2 ∧ q.2 ≤ n := by
      intro q hq
      simp only [sub, List.mem_map, List.mem_filter] at hq
      rcases hq with ⟨p, ⟨hp, _⟩, rfl⟩
      exact hbounds p hp
    have hb := signed_list_lower n hn sub (by simp [sub, hle2]) hsub_b hsub_ne
    rw [hsub_eq, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have h2 : 2 * (1 / (4 * (n : ℝ) * Real.sqrt n)) = 1 / (2 * (n : ℝ) * Real.sqrt n) := by ring
    linarith

/-- Helper connecting a signed 6-term vanishing conjugate directly to `hamming_halving_6`. -/
private theorem degenerate_from_signs (n a1 a2 a3 b1 b2 b3 : ℕ) (hn : 1 ≤ n)
    (ha1 : 1 ≤ a1) (ha1' : a1 ≤ n) (ha2 : 1 ≤ a2) (ha2' : a2 ≤ n) (ha3 : 1 ≤ a3) (ha3' : a3 ≤ n)
    (hb1 : 1 ≤ b1) (hb1' : b1 ≤ n) (hb2 : 1 ≤ b2) (hb2' : b2 ≤ n) (hb3 : 1 ≤ b3) (hb3' : b3 ≤ n)
    (hne : diff3 a1 a2 a3 b1 b2 b3 ≠ 0)
    (s1 s2 s3 t1 t2 t3 : Bool)
    (hz : bsign s1 * Real.sqrt a1 + bsign s2 * Real.sqrt a2 + bsign s3 * Real.sqrt a3 +
          bsign t1 * Real.sqrt b1 + bsign t2 * Real.sqrt b2 + bsign t3 * Real.sqrt b3 = 0) :
    1 / (2 * (n : ℝ) * Real.sqrt n) ≤ |diff3 a1 a2 a3 b1 b2 b3| := by
  let items : List (Bool × Bool × ℕ) :=
    [(true, s1, a1), (true, s2, a2), (true, s3, a3),
     (false, t1, b1), (false, t2, b2), (false, t3, b3)]
  have hsum_v : (items.map (fun p => bsign p.1 * Real.sqrt p.2.2)).sum = diff3 a1 a2 a3 b1 b2 b3 := by
    simp only [items, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, bsign, diff3]
    simp only [↓reduceIte, Bool.false_eq_true, one_mul, neg_mul]
    ring
  have hsum_s : (items.map (fun p => bsign p.2.1 * Real.sqrt p.2.2)).sum = 0 := by
    simp only [items, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    linarith
  have hb : ∀ p ∈ items, 1 ≤ p.2.2 ∧ p.2.2 ≤ n := by
    intro p hp
    simp only [items, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by assumption, by assumption⟩
  have res := hamming_halving_6 n hn items rfl hb (by rw [hsum_v]; exact hne) hsum_s
  rwa [hsum_v] at res

/-- Complete Degeneracy Elimination Theorem for k = 3:
    If M3 = 0 and diff3 ≠ 0, then |diff3| ≥ 1 / (2 n √n). -/
theorem k3_degenerate_lower_bound (n a1 a2 a3 b1 b2 b3 : ℕ)
    (hn : 1 ≤ n)
    (ha1 : 1 ≤ a1) (ha1' : a1 ≤ n) (ha2 : 1 ≤ a2) (ha2' : a2 ≤ n) (ha3 : 1 ≤ a3) (ha3' : a3 ≤ n)
    (hb1 : 1 ≤ b1) (hb1' : b1 ≤ n) (hb2 : 1 ≤ b2) (hb2' : b2 ≤ n) (hb3 : 1 ≤ b3) (hb3' : b3 ≤ n)
    (hne : diff3 a1 a2 a3 b1 b2 b3 ≠ 0)
    (hM0 : M3 a1 a2 a3 b1 b2 b3 = 0) :
    1 / (2 * (n : ℝ) * Real.sqrt n) ≤ |diff3 a1 a2 a3 b1 b2 b3| := by
  have hstep : ∀ s2 s3 t2 t3 : Bool,
      ((Real.sqrt a1 + bsign s2 * Real.sqrt a2 + bsign s3 * Real.sqrt a3)^2 -
       (Real.sqrt b1 + bsign t2 * Real.sqrt b2 + bsign t3 * Real.sqrt b3)^2 = 0) →
      1 / (2 * (n : ℝ) * Real.sqrt n) ≤ |diff3 a1 a2 a3 b1 b2 b3| := by
    intro s2 s3 t2 t3 hsq
    have hprod : ((Real.sqrt a1 + bsign s2 * Real.sqrt a2 + bsign s3 * Real.sqrt a3) +
                  (Real.sqrt b1 + bsign t2 * Real.sqrt b2 + bsign t3 * Real.sqrt b3)) *
                 ((Real.sqrt a1 + bsign s2 * Real.sqrt a2 + bsign s3 * Real.sqrt a3) -
                  (Real.sqrt b1 + bsign t2 * Real.sqrt b2 + bsign t3 * Real.sqrt b3)) = 0 := by
      linarith
    rcases mul_eq_zero.mp hprod with hz | hz
    · exact degenerate_from_signs n a1 a2 a3 b1 b2 b3 hn ha1 ha1' ha2 ha2' ha3 ha3'
        hb1 hb1' hb2 hb2' hb3 hb3' hne true s2 s3 true t2 t3 (by simp [bsign] at hz ⊢; linarith)
    · exact degenerate_from_signs n a1 a2 a3 b1 b2 b3 hn ha1 ha1' ha2 ha2' ha3 ha3'
        hb1 hb1' hb2 hb2' hb3 hb3' hne true s2 s3 false (!t2) (!t3)
        (by cases t2 <;> cases t3 <;> simp [bsign] at hz ⊢ <;> linarith)
  unfold M3 M3_real at hM0
  simp only [mul_eq_zero, A0, A1, A2, A3] at hM0
  rcases hM0 with ((((((h|h)|h)|h)|(((h|h)|h)|h))|(((h|h)|h)|h))|(((h|h)|h)|h))
  · exact hstep true true true true (by simp [bsign]; exact h)
  · exact hstep true false true true (by simp [bsign]; convert h using 2)
  · exact hstep false true true true (by simp [bsign]; convert h using 2)
  · exact hstep false false true true (by simp [bsign]; convert h using 2)
  · exact hstep true true true false (by simp [bsign]; convert h using 2)
  · exact hstep true false true false (by simp [bsign]; convert h using 2)
  · exact hstep false true true false (by simp [bsign]; convert h using 2)
  · exact hstep false false true false (by simp [bsign]; convert h using 2)
  · exact hstep true true false true (by simp [bsign]; convert h using 2)
  · exact hstep true false false true (by simp [bsign]; convert h using 2)
  · exact hstep false true false true (by simp [bsign]; convert h using 2)
  · exact hstep false false false true (by simp [bsign]; convert h using 2)
  · exact hstep true true false false (by simp [bsign]; convert h using 2)
  · exact hstep true false false false (by simp [bsign]; convert h using 2)
  · exact hstep false true false false (by simp [bsign]; convert h using 2)
  · exact hstep false false false false (by simp [bsign]; convert h using 2)

end SSRK3
