/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Discussion.Common

/-! # Section 6, why a uniform positive surplus is impossible

As `t → 1` both distinguished unit poles tend to `e₀`, uniformly over the family. For `t > 1/2`
the interior branch applies; the distinguished scaled poles are `(c, ± H, 0, 0)` with `e₀`
coefficient `c ≥ E = t / (1 - t)` and `H = 1 / √(1 - t)`, so each unit pole lies within
`H / E = √(1 - t) / t ≤ 2 √(1 - t)` of `e₀` (the same estimate as `distinguished_limit_proved`). -/

@[expose] public section
noncomputable section
namespace FiveZones.Coverage.Disc

open Real SphericalZones FiveZones FiveZones.Discussion
open scoped RealInnerProductSpace BigOperators

theorem single_zero_eq_e0 : (EuclideanSpace.single 0 1 : Vec 4) = e0 := by
  ext i
  fin_cases i <;> simp [e0]

theorem cov_lim1_proved (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ p : Params, p.Admissible → 1 - δ < p.t →
      ‖p.pole 0 - EuclideanSpace.single 0 1‖ < ε ∧ ‖p.pole 1 - EuclideanSpace.single 0 1‖ < ε := by
  obtain ⟨η, hη0, hη⟩ : ∃ η : ℝ, 0 < η ∧ 4 * η = ε := ⟨ε / 4, by positivity, by ring⟩
  refine ⟨min (1 / 2) (η ^ 2), lt_min (by norm_num) (by positivity), ?_⟩
  intro p hp ht
  rw [single_zero_eq_e0]
  have ht2 : 1 - p.t < 1 / 2 := lt_of_lt_of_le (sub_lt_comm.mp ht) (min_le_left _ _)
  have htη : 1 - p.t < η ^ 2 := lt_of_lt_of_le (sub_lt_comm.mp ht) (min_le_right _ _)
  have h1t : 0 < 1 - p.t := by linarith only [Params.t_lt_one hp]
  have hsqrt : √(1 - p.t) < η := (Real.sqrt_lt' hη0).mpr htη
  have hgt : p.tj < p.t := by linarith only [Params.tj_lt_half hp, ht2]
  have hH := Params.H_pos hp
  have hE : 0 < p.t / (1 - p.t) := div_pos hp.t_pos h1t
  have hb := Params.coef_one_ge hp hgt
  have hδ := Params.δ_nonneg hgt
  have hH0 : 0 < p.H0 := by rw [Params.H0_of_gt hp hgt]; exact one_div_pos.mpr hp.α_pos
  have ha : (1 / 2 - p.δ) * p.H0 ≤ (1 / 2 + p.δ) * p.H0 :=
    mul_le_mul_of_nonneg_right (by linarith only [hδ]) hH0.le
  have hd0 := norm_unit_sub_e0 (h := p.H) (lt_of_lt_of_le hE (hb.trans ha))
  have hd1 := norm_unit_sub_e0 (h := -p.H) (lt_of_lt_of_le hE hb)
  rw [abs_of_pos hH] at hd0
  rw [abs_neg, abs_of_pos hH] at hd1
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
    calc √(1 - p.t) = √(1 - p.t) * 1 := (mul_one _).symm
      _ ≤ √(1 - p.t) * (2 * p.t) :=
          mul_le_mul_of_nonneg_left (by linarith only [ht2]) (Real.sqrt_nonneg _)
      _ = 2 * √(1 - p.t) * p.t := by ring
  have hfin' : 2 * √(1 - p.t) < ε := by linarith only [hsqrt, hη, hε]
  have hkey : p.H / (p.t / (1 - p.t)) < ε := by rw [hHE]; exact lt_of_le_of_lt hfin hfin'
  exact ⟨lt_of_le_of_lt (hd0.trans hq0) hkey, lt_of_le_of_lt (hd1.trans hq1) hkey⟩

end FiveZones.Coverage.Disc
