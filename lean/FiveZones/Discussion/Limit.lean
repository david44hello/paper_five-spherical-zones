/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Discussion.Common

/-! # Section 2.3: as `t → 1` the distinguished poles coalesce and their half-widths vanish

For `t > 1/2` the interior branch applies. Both distinguished scaled poles have second coordinate
`± H` with `H = 1 / √(1 - t)`, so `sin β_i = 1 / |v_i| ≤ √(1 - t)`. Their `e₀` coefficients are at
least `E = t / (1 - t)`, so each unit pole lies within `H / E = √(1 - t) / t` of `e₀`. -/

@[expose] public section
noncomputable section
namespace FiveZones
namespace Discussion

open Real SphericalZones
open scoped RealInnerProductSpace BigOperators

theorem distinguished_limit_proved (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ p : Params, p.Admissible → 1 - δ < p.t →
      p.width 0 < ε ∧ p.width 1 < ε ∧ ‖p.pole 0 - p.pole 1‖ < ε := by
  set ε' := min ε 1 with hε'
  have hε'0 : 0 < ε' := lt_min hε one_pos
  have hε'1 : ε' ≤ 1 := min_le_right _ _
  have hε'ε : ε' ≤ ε := min_le_left _ _
  have hsin : 0 < sin ε' := sin_pos_of_pos_of_lt_pi hε'0 (by linarith [pi_gt_three])
  set η := min (sin ε') (ε / 8) with hη
  have hη0 : 0 < η := lt_min hsin (by linarith)
  refine ⟨min (1 / 2) (η ^ 2), lt_min (by norm_num) (by positivity), ?_⟩
  intro p hp ht
  have ht2 : 1 - p.t < 1 / 2 := lt_of_lt_of_le (by linarith) (min_le_left _ _)
  have htη : 1 - p.t < η ^ 2 := lt_of_lt_of_le (by linarith) (min_le_right _ _)
  have h1t : 0 < 1 - p.t := by linarith [Params.t_lt_one hp]
  have hsqrt : √(1 - p.t) < η := (Real.sqrt_lt' hη0).mpr htη
  have hgt : p.tj < p.t := by linarith [Params.tj_lt_half hp]
  have hH := Params.H_pos hp
  have hHinv : 1 / p.H = √(1 - p.t) := by unfold Params.H; rw [one_div_one_div]
  have hE : 0 < p.t / (1 - p.t) := div_pos hp.t_pos h1t
  have hb := Params.coef_one_ge hp hgt
  have hδ := Params.δ_nonneg hgt
  have hH0 : 0 < p.H0 := by rw [Params.H0_of_gt hp hgt]; exact one_div_pos.mpr hp.α_pos
  have ha : (1 / 2 - p.δ) * p.H0 ≤ (1 / 2 + p.δ) * p.H0 := by nlinarith
  -- the half-widths
  have hw : ∀ c h : ℝ, h ^ 2 = p.H ^ 2 → arcsin (1 / ‖(!₂[c, h, 0, 0] : Vec 4)‖) < ε := by
    intro c h hh
    have hle : p.H ≤ ‖(!₂[c, h, 0, 0] : Vec 4)‖ := by
      rw [norm_vec4]
      apply Real.le_sqrt_of_sq_le
      nlinarith [sq_nonneg c]
    have h1 : 1 / ‖(!₂[c, h, 0, 0] : Vec 4)‖ ≤ √(1 - p.t) := by
      rw [← hHinv]; exact one_div_le_one_div_of_le hH hle
    have h2 : 1 / ‖(!₂[c, h, 0, 0] : Vec 4)‖ < sin ε' :=
      lt_of_le_of_lt h1 (lt_of_lt_of_le hsqrt (min_le_left _ _))
    have := (Real.arcsin_lt_iff_lt_sin' ⟨by linarith [pi_pos], by linarith [pi_gt_three]⟩).mpr h2
    linarith
  refine ⟨hw _ _ rfl, hw _ _ (by ring), ?_⟩
  -- the distance between the poles
  have hd0 := norm_unit_sub_e0 (h := p.H) (lt_of_lt_of_le hE (hb.trans ha))
  have hd1 := norm_unit_sub_e0 (h := -p.H) (lt_of_lt_of_le hE hb)
  rw [abs_of_pos hH] at hd0
  rw [abs_neg, abs_of_pos hH] at hd1
  have htri := norm_sub_le_norm_sub_add_norm_sub (p.pole 0) e0 (p.pole 1)
  rw [norm_sub_rev e0 (p.pole 1)] at htri
  have hp0 : p.pole 0 = ‖(!₂[(1 / 2 + p.δ) * p.H0, p.H, 0, 0] : Vec 4)‖⁻¹ •
      (!₂[(1 / 2 + p.δ) * p.H0, p.H, 0, 0] : Vec 4) := rfl
  have hp1 : p.pole 1 = ‖(!₂[(1 / 2 - p.δ) * p.H0, -p.H, 0, 0] : Vec 4)‖⁻¹ •
      (!₂[(1 / 2 - p.δ) * p.H0, -p.H, 0, 0] : Vec 4) := rfl
  rw [← hp0] at hd0
  rw [← hp1] at hd1
  have hq0 : p.H / ((1 / 2 + p.δ) * p.H0) ≤ p.H / (p.t / (1 - p.t)) :=
    div_le_div_of_nonneg_left hH.le hE (hb.trans ha)
  have hq1 : p.H / ((1 / 2 - p.δ) * p.H0) ≤ p.H / (p.t / (1 - p.t)) :=
    div_le_div_of_nonneg_left hH.le hE hb
  have hHw : p.H * (1 - p.t) = √(1 - p.t) := by
    unfold Params.H
    rw [div_mul_eq_mul_div, one_mul, div_eq_iff (Real.sqrt_ne_zero'.mpr h1t),
      Real.mul_self_sqrt h1t.le]
  have hHE : p.H / (p.t / (1 - p.t)) = √(1 - p.t) / p.t := by
    rw [div_div_eq_mul_div, hHw]
  have hfin : √(1 - p.t) / p.t ≤ 2 * √(1 - p.t) := by
    rw [div_le_iff₀ hp.t_pos]
    nlinarith [Real.sqrt_nonneg (1 - p.t)]
  have hη8 : η ≤ ε / 8 := min_le_right _ _
  linarith

end Discussion
end FiveZones
