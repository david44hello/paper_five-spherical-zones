/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.Definitions
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! # Coverage, Section 2 opening

Projecting a unit vector `x` to a subspace `K` that contains `w` keeps the scalar product with `w`
(the projection is self-adjoint and fixes `w`), and shortens `x`; normalizing can only increase a
positive scalar product. -/

@[expose] public section
noncomputable section
namespace FiveZones.Coverage.Intro

open Real SphericalZones
open scoped RealInnerProductSpace

variable {d : ℕ}

/-- **Section 2, opening** (exact statement of `FiveZones.cov_proj`). -/
theorem cov_proj_proved (K : Submodule ℝ (Vec d)) [K.HasOrthogonalProjection] (w x : Vec d)
    (hw : w ∈ K) (hx : ‖x‖ = 1) (hpos : 0 < ⟪w, x⟫) :
    K.starProjection x ≠ 0 ∧
      ⟪w, x⟫ ≤ ⟪w, ‖K.starProjection x‖⁻¹ • K.starProjection x⟫ := by
  have hfix : ⟪w, K.starProjection x⟫ = ⟪w, x⟫ := by
    rw [← Submodule.inner_starProjection_left_eq_right, (K.starProjection_eq_self_iff).mpr hw]
  have hne : K.starProjection x ≠ 0 := by
    intro h0
    rw [h0, inner_zero_right] at hfix
    linarith
  refine ⟨hne, ?_⟩
  have hn0 : 0 < ‖K.starProjection x‖ := norm_pos_iff.mpr hne
  have hn1 : ‖K.starProjection x‖ ≤ 1 := hx ▸ K.norm_starProjection_apply_le x
  rw [real_inner_smul_right, hfix]
  exact le_mul_of_one_le_left hpos.le (one_le_inv₀ hn0 |>.mpr hn1)

end FiveZones.Coverage.Intro
