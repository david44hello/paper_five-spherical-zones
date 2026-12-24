/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Lens.Numeric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! # The lens identities (Section 5.2)

For the two walls `j, k` alone the lens centers `X = Y / D` are tight on both walls, `|Y|² = D² (1 +
T²)`, and the two lens radii `arctan T_s`, `arctan T_o` add up to `π/2 - β_j - β_k`. All are
polynomial identities modulo `T G = …`, `D² = (1 + t)(1 - z²)` and the triangle identity. -/

@[expose] public section
noncomputable section
namespace FiveZones.Lens

open Real

namespace Base

variable {s x V z D : ℝ}

/-- `T_s (1 + z - 2 t x V) = D - s p`, i.e. `T_s T_o G = D - s p`. -/
theorem aux_S (hb : Base s x V z D) {T : ℝ} (hT : T * (D + s * (x + V)) = 1 - z) :
    T * (1 + z - 2 * s ^ 2 * x * V) = D - s * (x + V) := by
  have hG : 0 < D + s * (x + V) := by
    have := hb.D_pos; have := hb.s_pos; have := hb.x_pos; have := hb.V_pos; positivity
  have h : (D + s * (x + V)) * (T * (1 + z - 2 * s ^ 2 * x * V) - (D - s * (x + V))) = 0 := by
    linear_combination (s ^ 2) * hb.tri + (-1) * hb.D_sq + (-2 * V * s ^ 2 * x + z + 1) * hT
  rcases mul_eq_zero.mp h with h | h
  · linarith
  · linarith

/-- `T_o (1 - z) = D - s p`. -/
theorem aux_O (hb : Base s x V z D) {T : ℝ}
    (hT : T * (D + s * (x + V)) = 1 + z - 2 * s ^ 2 * x * V) :
    T * (1 - z) = D - s * (x + V) := by
  have hG : 0 < D + s * (x + V) := by
    have := hb.D_pos; have := hb.s_pos; have := hb.x_pos; have := hb.V_pos; positivity
  have h : (D + s * (x + V)) * (T * (1 - z) - (D - s * (x + V))) = 0 := by
    linear_combination (s ^ 2) * hb.tri + (-1) * hb.D_sq + (1 - z) * hT
  rcases mul_eq_zero.mp h with h | h
  · linarith
  · linarith

section S

variable (hb : Base s x V z D) {T : ℝ} (hT : T * (D + s * (x + V)) = 1 - z)
include hb hT

theorem S_norm :
    (s * (x + V) - 2 * s ^ 2 * x * V * T) ^ 2 + (-(1 - s * V * T)) ^ 2 + (-(1 - s * x * T)) ^ 2 -
      2 * z * (-(1 - s * V * T)) * (-(1 - s * x * T)) = D ^ 2 * (1 + T ^ 2) := by
  have haux := aux_S hb hT
  have htri := hb.tri
  have hD2 := hb.D_sq
  linear_combination (-D * T + T * V * s + T * s * x - 2 * V * s ^ 2 * x + z - 1) * hT +
    (-2 * T * V * s ^ 2 * x) * haux + (-1) * hD2 + (s ^ 2) * htri

theorem S_j :
    (s * x + T) * D = -1 * ((-(1 - s * V * T)) * 1 + (-(1 - s * x * T)) * (-z) -
      s * x * (s * (x + V) - 2 * s ^ 2 * x * V * T)) := by
  have haux := aux_S hb hT
  linear_combination (-s * x) * haux + (1) * hT

theorem S_k :
    (s * V + T) * D = -1 * ((-(1 - s * V * T)) * (-z) + (-(1 - s * x * T)) * 1 -
      s * V * (s * (x + V) - 2 * s ^ 2 * x * V * T)) := by
  have haux := aux_S hb hT
  linear_combination (1) * hT + (-V * s) * haux

end S

section O

variable (hb : Base s x V z D) {T : ℝ} (hT : T * (D + s * (x + V)) = 1 + z - 2 * s ^ 2 * x * V)
include hb hT

theorem O_norm :
    (s * (V - x)) ^ 2 + (1 - s * V * T) ^ 2 + (-(1 - s * x * T)) ^ 2 -
      2 * z * (1 - s * V * T) * (-(1 - s * x * T)) = D ^ 2 * (1 + T ^ 2) := by
  have haux := aux_O hb hT
  have htri := hb.tri
  have hD2 := hb.D_sq
  linear_combination (T ^ 2 * s ^ 2) * htri + (-T ^ 2) * hD2 +
    (D - T * z - T + V * s + s * x) * haux + (-2) * hT

theorem O_j :
    (s * x + T) * D = 1 * ((1 - s * V * T) * 1 + (-(1 - s * x * T)) * (-z) -
      s * x * (s * (V - x))) := by
  have haux := aux_O hb hT
  linear_combination (-s * x) * haux + (1) * hT

theorem O_k :
    (s * V + T) * D = -1 * ((1 - s * V * T) * (-z) + (-(1 - s * x * T)) * 1 -
      s * V * (s * (V - x))) := by
  have haux := aux_O hb hT
  linear_combination (-V * s) * haux + (1) * hT

end O

/-- **The two lens radii fill the right angle** (Section 5.2):
`arctan T_s + arctan T_o + β_j + β_k = π / 2` with `β_j = arctan (s x)`, `β_k = arctan (s V)`. -/
theorem lens_sum (hb : Base s x V z D) {Ts To : ℝ} (hTs0 : 0 ≤ Ts) (hTo0 : 0 ≤ To)
    (hTs : Ts * (D + s * (x + V)) = 1 - z)
    (hTo : To * (D + s * (x + V)) = 1 + z - 2 * s ^ 2 * x * V) :
    arctan Ts + arctan To + arctan (s * x) + arctan (s * V) = π / 2 := by
  have hs := hb.s_pos
  have hx := hb.x_pos
  have hV := hb.V_pos
  have hD := hb.D_pos
  have hG : 0 < D + s * (x + V) := by positivity
  have haux := aux_S hb hTs
  have hsp : 0 < s * (x + V) := by positivity
  have hxV := hb.xV_le
  have hs2 := hb.s_sq_le
  have hq : s ^ 2 * x * V < 1 := by
    have : s ^ 2 * (x * V) ≤ x * V := mul_le_of_le_one_left (by positivity) hs2
    nlinarith
  -- `T_s T_o < 1`
  have hprod : Ts * To * (D + s * (x + V)) = D - s * (x + V) := by
    rw [mul_assoc, hTo, haux]
  have hlt : Ts * To < 1 := by
    by_contra hcon
    push_neg at hcon
    have := mul_le_mul_of_nonneg_right hcon hG.le
    linarith
  have h1 := Real.arctan_add hlt
  have hxV' : s * x * (s * V) < 1 := by nlinarith
  have h2 := Real.arctan_add hxV'
  have hy : 0 < (1 - s ^ 2 * x * V) / (s * (x + V)) := div_pos (by linarith) hsp
  have e1 : (Ts + To) / (1 - Ts * To) = (1 - s ^ 2 * x * V) / (s * (x + V)) := by
    rw [div_eq_div_iff (sub_pos.mpr hlt).ne' hsp.ne']
    apply mul_left_cancel₀ hG.ne'
    linear_combination ((D * To + To * V * s + To * s * x - z + 1) / 2) * haux +
      ((D - Ts * z + Ts + V * s + s * x) / 2) * hTo + (s * (V + x)) * hTs
  have e2 : (s * x + s * V) / (1 - s * x * (s * V)) = ((1 - s ^ 2 * x * V) / (s * (x + V)))⁻¹ := by
    rw [inv_div]
    congr 1 <;> ring
  rw [add_assoc, h1, h2, e1, e2, Real.arctan_inv_of_pos hy]
  ring

end Base

end FiveZones.Lens
