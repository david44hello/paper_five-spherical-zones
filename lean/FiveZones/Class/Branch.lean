/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Class.Tenth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! # The two branches of (2.2)

Pure real algebra. From the section equation `4κ + 4δ²(1-t) + (1+2α)²t = 1` and the tenth-contact
relation with `δ ≥ 0`: in the interior branch (`δ ≤ e/2`, `e = 1 - 2α`) `κ = α²` and `t_j ≤ t ≤ t_m`; in
the clipped branch (`δ > e/2`) `t < t_j`, `δ = 1/2 - α(1+2α)t/(e(1-t))` and
`κ = α² t (C - 4t)/(e²(1-t))`. At `t = t_j` both formulas agree, so `κ` and `δ` are the family's
`invH0sq` and `δ` (which use the clipped formula for `t ≤ t_j`). -/

@[expose] public section
noncomputable section
namespace FiveZones.Class

open Real FiveZones

/-- The tenth-contact data only see `|δ|`. -/
theorem TenthData.abs {α t δ κ : ℝ} (hd : TenthData α t δ κ) : TenthData α t |δ| κ :=
  ⟨hd.α_pos, hd.α_lt, hd.κ_pos, by rw [sq_abs]; exact hd.sec, by rw [abs_abs]; exact hd.branch⟩

/-- **The branches of (2.2).** -/
theorem branch_params {α t δ κ : ℝ} (A : Fin 3 → ℝ) (ht0 : 0 < t) (ht1 : t < 1) (hδ : 0 ≤ δ)
    (hd : TenthData α t δ κ) :
    t ≤ (Params.mk α t A).tm ∧ κ = (Params.mk α t A).invH0sq ∧ δ = (Params.mk α t A).δ := by
  obtain ⟨hα0, hα1, hκ, hS, hbr⟩ := hd
  rw [abs_of_nonneg hδ] at hbr
  -- the family formulas on each side of `t_j`
  have iL (h : t ≤ (1 - 2 * α) / 2) : (Params.mk α t A).invH0sq =
      α ^ 2 * t * ((1 - 2 * α) * (4 - (1 - 2 * α)) - 4 * t) / ((1 - 2 * α) ^ 2 * (1 - t)) := by
    rw [Params.invH0sq, ite_eq_left_of_eq_true _ _
      (eq_true (show (Params.mk α t A).t ≤ (Params.mk α t A).tj from h))]
    rfl
  have iR (h : ¬ t ≤ (1 - 2 * α) / 2) : (Params.mk α t A).invH0sq = α ^ 2 := by
    rw [Params.invH0sq, ite_eq_right_of_eq_false _ _
      (eq_false (show ¬ (Params.mk α t A).t ≤ (Params.mk α t A).tj from h))]
  have dL (h : t ≤ (1 - 2 * α) / 2) : (Params.mk α t A).δ =
      1 / 2 - α * (1 + 2 * α) * t / ((1 - 2 * α) * (1 - t)) := by
    rw [Params.δ, ite_eq_left_of_eq_true _ _
      (eq_true (show (Params.mk α t A).t ≤ (Params.mk α t A).tj from h))]
    rfl
  have dR (h : ¬ t ≤ (1 - 2 * α) / 2) : (Params.mk α t A).δ =
      1 / 2 * √((1 - 4 * α ^ 2 - (1 + 2 * α) ^ 2 * t) / (1 - t)) := by
    rw [Params.δ, ite_eq_right_of_eq_false _ _
      (eq_false (show ¬ (Params.mk α t A).t ≤ (Params.mk α t A).tj from h))]
  have htmE : (Params.mk α t A).tm = (1 - 2 * α) / (1 + 2 * α) := rfl
  rw [htmE]
  have he : 0 < 1 - 2 * α := by linarith
  have h1t : 0 < 1 - t := by linarith
  have h12 : 0 < 1 + 2 * α := by linarith
  rcases hbr with ⟨hle, hk⟩ | ⟨hlt, hk⟩
  · -- interior: `κ = α²`
    subst hk
    have h4 : 4 * δ ^ 2 * (1 - t) = 1 - 4 * α ^ 2 - (1 + 2 * α) ^ 2 * t := by linarith
    have htm : t ≤ (1 - 2 * α) / (1 + 2 * α) := by
      rw [le_div_iff₀ h12]
      nlinarith [mul_nonneg (sq_nonneg δ) h1t.le]
    have hδ2 : δ ^ 2 ≤ (1 / 2 - α) ^ 2 := by
      nlinarith [mul_nonneg (show 0 ≤ 1 / 2 - α - δ by linarith) (show 0 ≤ 1 / 2 - α + δ by linarith)]
    have htj : (1 - 2 * α) / 2 ≤ t := by
      nlinarith [mul_le_mul_of_nonneg_right hδ2 h1t.le]
    by_cases hj : t ≤ (1 - 2 * α) / 2
    · -- `t = t_j`: the clipped formulas give the same values
      rw [iL hj, dL hj]
      have hteq : t = (1 - 2 * α) / 2 := le_antisymm hj htj
      have hsq : (δ - (1 - 2 * α) / 2) * (δ + (1 - 2 * α) / 2) * (1 + 2 * α) = 0 := by
        rw [hteq] at h4; linear_combination (1 / 2 : ℝ) * h4
      have hδe : δ = (1 - 2 * α) / 2 := by
        rcases mul_eq_zero.mp hsq with h | h
        · rcases mul_eq_zero.mp h with h' | h'
          · linarith
          · linarith
        · linarith
      have hfr : α * (1 + 2 * α) * t / ((1 - 2 * α) * (1 - t)) = α := by
        rw [div_eq_iff (mul_ne_zero he.ne' h1t.ne'), hteq]; ring
      refine ⟨htm, ?_, by rw [hfr, hδe]; ring⟩
      rw [eq_div_iff (mul_ne_zero (pow_ne_zero 2 he.ne') h1t.ne'), hteq]; ring
    · -- `t > t_j`: the interior formulas
      rw [iR hj, dR hj]
      refine ⟨htm, rfl, ?_⟩
      rw [← h4, mul_div_assoc, div_self h1t.ne', mul_one,
        show 4 * δ ^ 2 = (2 * δ) ^ 2 by ring, Real.sqrt_sq (by linarith)]
      ring
  · -- clipped: `δ > e/2`
    have hlin : 4 * (1 - 2 * α) * δ * (1 - t) =
        2 * (1 - 2 * α) - 4 * t + 4 * (1 - 2 * α) * t - 2 * (1 - 2 * α) ^ 2 * t := by
      linear_combination hS + 4 * hk
    have hu : (1 - 2 * α) * (1 - t) * (δ - (1 - 2 * α) / 2) = α * ((1 - 2 * α) - 2 * t) := by
      linear_combination (1 / 4 : ℝ) * hlin
    have hpos : 0 < (1 - 2 * α) * (1 - t) * (δ - (1 - 2 * α) / 2) :=
      mul_pos (mul_pos he h1t) (by linarith)
    rw [hu] at hpos
    have htj : t < (1 - 2 * α) / 2 := by nlinarith
    have htm : t ≤ (1 - 2 * α) / (1 + 2 * α) := by
      rw [le_div_iff₀ h12]
      nlinarith [mul_nonneg ht0.le he.le]
    rw [iL htj.le, dL htj.le]
    refine ⟨htm, ?_, ?_⟩
    · rw [eq_div_iff (mul_ne_zero (pow_ne_zero 2 he.ne') h1t.ne')]
      linear_combination (-(1 - 2 * α) ^ 2 * (1 - t)) * hk -
        ((1 - 2 * α) * (1 - t) * (δ - (1 - 2 * α) / 2) + α * ((1 - 2 * α) - 2 * t)) * hu
    · have hfr : α * (1 + 2 * α) * t / ((1 - 2 * α) * (1 - t)) = 1 / 2 - δ := by
        rw [div_eq_iff (mul_ne_zero he.ne' h1t.ne')]
        linear_combination (1 / 4 : ℝ) * hlin
      rw [hfr]; ring

end FiveZones.Class
