/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Class.Sections
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # The reference triangle (Section 2.3)

The three reference vertices `D h` have `|D h|² = t` and `∑ q_h D_h = 0` with positive horizontal
weights `q_h`. Their Gram matrix is fixed by the weights:
`2 q_j q_k ⟪D_j, D_k⟫ = t (q_h² - q_j² - q_k²)`, and distinct vertices force the strict triangle
inequalities on `q`. The reference triangle is inscribed in the circle of radius `√t` with angles
`A_h`, where
`cos² A_h = (q_h + q_k - q_j)(q_h + q_j - q_k)/(4 q_j q_k)` and
`sin² A_h = (q_j + q_k - q_h)(q_0 + q_1 + q_2)/(4 q_j q_k)`.
All needed identities between these cosines and sines are products of two square roots. -/

@[expose] public section
noncomputable section
namespace FiveZones.Class

open Real SphericalZones FiveZones
open scoped RealInnerProductSpace

/-- `√x √y = c √w` when `x y = c² w`. -/
theorem sqrt_mul_sqrt_of {x y w c : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (h : x * y = c ^ 2 * w) :
    √x * √y = c * √w := by
  rw [← Real.sqrt_mul hx, h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

/-- `cos A` at the vertex of weight `a` (other weights `b`, `c`). -/
def zc (a b c : ℝ) : ℝ := √((a + c - b) * (a + b - c) / (4 * b * c))

/-- `sin A` at the vertex of weight `a` (other weights `b`, `c`). -/
def zs (a b c : ℝ) : ℝ := √((b + c - a) * (a + b + c) / (4 * b * c))

/-- Positive weights with the strict triangle inequalities. -/
structure Tri (q0 q1 q2 : ℝ) : Prop where
  pos0 : 0 < q0
  pos1 : 0 < q1
  pos2 : 0 < q2
  u0 : q0 < q1 + q2
  u1 : q1 < q0 + q2
  u2 : q2 < q0 + q1

namespace Tri

variable {q0 q1 q2 : ℝ}

theorem zc_pos {a b c : ℝ} (hb : 0 < b) (hc : 0 < c) (h1 : b < a + c) (h2 : c < a + b) :
    0 < zc a b c :=
  Real.sqrt_pos.mpr (div_pos (mul_pos (by linarith) (by linarith)) (by positivity))

theorem zs_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : a < b + c) :
    0 < zs a b c :=
  Real.sqrt_pos.mpr (div_pos (mul_pos (by linarith) (by linarith)) (by positivity))

/-- `cos² A + sin² A = 1`. -/
theorem zc_sq_add_zs_sq {a b c : ℝ} (hb : 0 < b) (hc : 0 < c) (h1 : b < a + c) (h2 : c < a + b)
    (h0 : a < b + c) : zc a b c ^ 2 + zs a b c ^ 2 = 1 := by
  rw [zc, zs, Real.sq_sqrt (div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)),
    Real.sq_sqrt (div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity))]
  have := hb.ne'; have := hc.ne'
  field_simp
  ring

theorem zc_lt_one {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h1 : b < a + c)
    (h2 : c < a + b) (h0 : a < b + c) : zc a b c < 1 := by
  have h := zc_sq_add_zs_sq hb hc h1 h2 h0
  have hs := zs_pos ha hb hc h0
  have hz := zc_pos hb hc h1 h2
  nlinarith

theorem z0 (h : Tri q0 q1 q2) : 0 < zc q0 q1 q2 := zc_pos h.pos1 h.pos2 h.u1 h.u2
theorem z1 (h : Tri q0 q1 q2) : 0 < zc q1 q0 q2 := zc_pos h.pos0 h.pos2 (by linarith [h.u0]) (by linarith [h.u2])
theorem z2 (h : Tri q0 q1 q2) : 0 < zc q2 q0 q1 := zc_pos h.pos0 h.pos1 (by linarith [h.u0]) (by linarith [h.u1])
theorem s0 (h : Tri q0 q1 q2) : 0 < zs q0 q1 q2 := zs_pos h.pos0 h.pos1 h.pos2 h.u0
theorem s1 (h : Tri q0 q1 q2) : 0 < zs q1 q0 q2 := zs_pos h.pos1 h.pos0 h.pos2 h.u1
theorem s2 (h : Tri q0 q1 q2) : 0 < zs q2 q0 q1 := zs_pos h.pos2 h.pos0 h.pos1 h.u2

theorem zs0_sq (h : Tri q0 q1 q2) : zc q0 q1 q2 ^ 2 + zs q0 q1 q2 ^ 2 = 1 :=
  zc_sq_add_zs_sq h.pos1 h.pos2 h.u1 h.u2 h.u0
theorem zs1_sq (h : Tri q0 q1 q2) : zc q1 q0 q2 ^ 2 + zs q1 q0 q2 ^ 2 = 1 :=
  zc_sq_add_zs_sq h.pos0 h.pos2 (by linarith [h.u0]) (by linarith [h.u2]) h.u1
theorem zs2_sq (h : Tri q0 q1 q2) : zc q2 q0 q1 ^ 2 + zs q2 q0 q1 ^ 2 = 1 :=
  zc_sq_add_zs_sq h.pos0 h.pos1 (by linarith [h.u0]) (by linarith [h.u1]) h.u2

theorem zc0_lt (h : Tri q0 q1 q2) : zc q0 q1 q2 < 1 :=
  zc_lt_one h.pos0 h.pos1 h.pos2 h.u1 h.u2 h.u0
theorem zc1_lt (h : Tri q0 q1 q2) : zc q1 q0 q2 < 1 :=
  zc_lt_one h.pos1 h.pos0 h.pos2 (by linarith [h.u0]) (by linarith [h.u2]) h.u1
theorem zc2_lt (h : Tri q0 q1 q2) : zc q2 q0 q1 < 1 :=
  zc_lt_one h.pos2 h.pos0 h.pos1 (by linarith [h.u0]) (by linarith [h.u1]) h.u2

/-- `z₀ z₁ = (u₂/(2q₂)) z₂`. -/
theorem z0z1 (h : Tri q0 q1 q2) :
    zc q0 q1 q2 * zc q1 q0 q2 = (q0 + q1 - q2) / (2 * q2) * zc q2 q0 q1 := by
  have := h.pos0; have := h.pos1; have := h.pos2
  have := h.pos0.ne'; have := h.pos1.ne'; have := h.pos2.ne'
  refine sqrt_mul_sqrt_of (div_nonneg (mul_nonneg (by linarith [h.u1]) (by linarith [h.u2]))
    (by positivity)) (div_nonneg (by linarith [h.u2]) (by positivity)) ?_
  field_simp
  ring

/-- `z₀ z₂ = (u₁/(2q₁)) z₁`. -/
theorem z0z2 (h : Tri q0 q1 q2) :
    zc q0 q1 q2 * zc q2 q0 q1 = (q0 + q2 - q1) / (2 * q1) * zc q1 q0 q2 := by
  have := h.pos0; have := h.pos1; have := h.pos2
  have := h.pos0.ne'; have := h.pos1.ne'; have := h.pos2.ne'
  refine sqrt_mul_sqrt_of (div_nonneg (mul_nonneg (by linarith [h.u1]) (by linarith [h.u2]))
    (by positivity)) (div_nonneg (by linarith [h.u1]) (by positivity)) ?_
  field_simp
  ring

/-- `S₀ S₁ = (Q/(2q₂)) z₂`. -/
theorem s0s1 (h : Tri q0 q1 q2) :
    zs q0 q1 q2 * zs q1 q0 q2 = (q0 + q1 + q2) / (2 * q2) * zc q2 q0 q1 := by
  have := h.pos0; have := h.pos1; have := h.pos2
  have := h.pos0.ne'; have := h.pos1.ne'; have := h.pos2.ne'
  refine sqrt_mul_sqrt_of (div_nonneg (mul_nonneg (by linarith [h.u0]) (by linarith))
    (by positivity)) (div_nonneg (by linarith) (by positivity)) ?_
  field_simp
  ring

/-- `S₀ S₂ = (Q/(2q₁)) z₁`. -/
theorem s0s2 (h : Tri q0 q1 q2) :
    zs q0 q1 q2 * zs q2 q0 q1 = (q0 + q1 + q2) / (2 * q1) * zc q1 q0 q2 := by
  have := h.pos0; have := h.pos1; have := h.pos2
  have := h.pos0.ne'; have := h.pos1.ne'; have := h.pos2.ne'
  refine sqrt_mul_sqrt_of (div_nonneg (mul_nonneg (by linarith [h.u0]) (by linarith))
    (by positivity)) (div_nonneg (by linarith) (by positivity)) ?_
  field_simp
  ring

/-- The angles of the reference triangle. -/
def angles (q0 q1 q2 : ℝ) : Fin 3 → ℝ :=
  ![arccos (zc q0 q1 q2), arccos (zc q1 q0 q2), arccos (zc q2 q0 q1)]

theorem cos_arccos_of {z : ℝ} (hz : 0 < z) (hz1 : z < 1) : cos (arccos z) = z :=
  Real.cos_arccos (by linarith) hz1.le

theorem sin_arccos_of {z w : ℝ} (hw : 0 ≤ w) (h : z ^ 2 + w ^ 2 = 1) : sin (arccos z) = w := by
  rw [Real.sin_arccos, show 1 - z ^ 2 = w ^ 2 by linarith, Real.sqrt_sq hw]

theorem angle_pos {z : ℝ} (hz1 : z < 1) : 0 < arccos z := Real.arccos_pos.mpr hz1
theorem angle_lt {z : ℝ} (hz : 0 < z) : arccos z < π / 2 := Real.arccos_lt_pi_div_two.mpr hz

theorem cos_angles (h : Tri q0 q1 q2) :
    cos (angles q0 q1 q2 0) = zc q0 q1 q2 ∧ cos (angles q0 q1 q2 1) = zc q1 q0 q2 ∧
      cos (angles q0 q1 q2 2) = zc q2 q0 q1 :=
  ⟨cos_arccos_of h.z0 h.zc0_lt, cos_arccos_of h.z1 h.zc1_lt, cos_arccos_of h.z2 h.zc2_lt⟩

theorem sin_angles (h : Tri q0 q1 q2) :
    sin (angles q0 q1 q2 0) = zs q0 q1 q2 ∧ sin (angles q0 q1 q2 1) = zs q1 q0 q2 ∧
      sin (angles q0 q1 q2 2) = zs q2 q0 q1 :=
  ⟨sin_arccos_of h.s0.le h.zs0_sq, sin_arccos_of h.s1.le h.zs1_sq, sin_arccos_of h.s2.le h.zs2_sq⟩

theorem angles_pos (h : Tri q0 q1 q2) : ∀ i, 0 < angles q0 q1 q2 i :=
  fin3_cases (angle_pos h.zc0_lt) (angle_pos h.zc1_lt) (angle_pos h.zc2_lt)

theorem angles_lt (h : Tri q0 q1 q2) : ∀ i, angles q0 q1 q2 i < π / 2 :=
  fin3_cases (angle_lt h.z0) (angle_lt h.z1) (angle_lt h.z2)

/-- **The angle sum.** `cos (A₀ + A₁) = z₀ z₁ - S₀ S₁ = -z₂`. -/
theorem angles_sum (h : Tri q0 q1 q2) :
    angles q0 q1 q2 0 + angles q0 q1 q2 1 + angles q0 q1 q2 2 = π := by
  obtain ⟨c0, c1, c2⟩ := cos_angles h
  obtain ⟨n0, n1, -⟩ := sin_angles h
  have p0 := angles_pos h 0; have p1 := angles_pos h 1; have p2 := angles_pos h 2
  have l0 := angles_lt h 0; have l1 := angles_lt h 1; have l2 := angles_lt h 2
  have hcos : cos (angles q0 q1 q2 0 + angles q0 q1 q2 1) = cos (π - angles q0 q1 q2 2) := by
    rw [Real.cos_add, Real.cos_pi_sub, c0, c1, c2, n0, n1, z0z1 h, s0s1 h]
    have := h.pos2.ne'
    field_simp
    ring
  have := Real.pi_pos
  have := Real.injOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hcos
  linarith

end Tri

variable {d : ℕ}

/-- **The Gram matrix of the reference vertices.** -/
theorem vertex_gram {D0 D1 D2 : Vec d} {q0 q1 q2 t : ℝ} (h0 : ⟪D0, D0⟫ = t) (h1 : ⟪D1, D1⟫ = t)
    (h2 : ⟪D2, D2⟫ = t) (hsum : q0 • D0 + q1 • D1 + q2 • D2 = 0) :
    2 * q1 * q2 * ⟪D1, D2⟫ = t * (q0 ^ 2 - q1 ^ 2 - q2 ^ 2) ∧
      2 * q0 * q2 * ⟪D0, D2⟫ = t * (q1 ^ 2 - q0 ^ 2 - q2 ^ 2) ∧
      2 * q0 * q1 * ⟪D0, D1⟫ = t * (q2 ^ 2 - q0 ^ 2 - q1 ^ 2) := by
  have e (D : Vec d) := congrArg (fun z => ⟪D, z⟫) hsum
  have E0 := e D0; have E1 := e D1; have E2 := e D2
  simp only [inner_add_right, real_inner_smul_right, inner_zero_right] at E0 E1 E2
  rw [real_inner_comm D0 D1] at E1
  rw [real_inner_comm D0 D2, real_inner_comm D1 D2] at E2
  rw [h0] at E0; rw [h1] at E1; rw [h2] at E2
  refine ⟨?_, ?_, ?_⟩
  · linear_combination q1 * E1 + q2 * E2 - q0 * E0
  · linear_combination q0 * E0 + q2 * E2 - q1 * E1
  · linear_combination q0 * E0 + q1 * E1 - q2 * E2

/-- Two distinct vertices force the triangle inequality on the weights. -/
theorem tri_of_ne {Dj Dk : Vec d} {qh qj qk t : ℝ} (ht : 0 < t) (hj : 0 < qj) (hk : 0 < qk)
    (hh : 0 < qh) (hjj : ⟪Dj, Dj⟫ = t) (hkk : ⟪Dk, Dk⟫ = t)
    (hjk : 2 * qj * qk * ⟪Dj, Dk⟫ = t * (qh ^ 2 - qj ^ 2 - qk ^ 2)) (hne : Dj ≠ Dk) :
    qh < qj + qk := by
  have hpos : 0 < ⟪Dj - Dk, Dj - Dk⟫ := by
    rw [real_inner_self_eq_norm_sq]; exact pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) 2
  have hexp : ⟪Dj - Dk, Dj - Dk⟫ = 2 * t - 2 * ⟪Dj, Dk⟫ := by
    simp only [inner_sub_left, inner_sub_right, real_inner_comm Dj Dk, hjj, hkk]; ring
  rw [hexp] at hpos
  have h1 : 0 < t * ((qj + qk) ^ 2 - qh ^ 2) := by
    have := mul_pos (mul_pos hj hk) hpos
    nlinarith only [this, hjk]
  have h2 : 0 < (qj + qk) ^ 2 - qh ^ 2 := by
    by_contra hc
    push Not at hc
    nlinarith only [h1, ht, hc]
  nlinarith only [h2, hh, hj, hk]

/-- The reference vertices give a weight triangle. -/
theorem tri_of_vertices {D0 D1 D2 : Vec d} {q0 q1 q2 t : ℝ} (ht : 0 < t) (hq0 : 0 < q0)
    (hq1 : 0 < q1) (hq2 : 0 < q2) (h0 : ⟪D0, D0⟫ = t) (h1 : ⟪D1, D1⟫ = t) (h2 : ⟪D2, D2⟫ = t)
    (hsum : q0 • D0 + q1 • D1 + q2 • D2 = 0) (n01 : D0 ≠ D1) (n02 : D0 ≠ D2) (n12 : D1 ≠ D2) :
    Tri q0 q1 q2 := by
  obtain ⟨g12, g02, g01⟩ := vertex_gram h0 h1 h2 hsum
  exact ⟨hq0, hq1, hq2, tri_of_ne ht hq1 hq2 hq0 h1 h2 g12 n12,
    tri_of_ne ht hq0 hq2 hq1 h0 h2 g02 n02, tri_of_ne ht hq0 hq1 hq2 h0 h1 g01 n01⟩

end FiveZones.Class
