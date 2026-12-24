/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! # Section 4: the ball test in scaled affine form

For a pole `v` of norm `w > 1` the unit pole is `v / w` and the half-width is `β = arcsin (1 / w)`,
so `cot β = √(w² - 1)`. A ball of radius `r = arctan ρ` about `ξ / |ξ|` fits on the side `ε` of the
zone as soon as `|ξ|² ≤ 1 + ρ²` and the scaled reading satisfies `ε v · ξ ≥ 1 + ρ cot β`, together
with `ρ ≤ cot β` (which is `β + r ≤ π / 2`). -/

@[expose] public section
noncomputable section
namespace FiveZones
namespace Equal

open Real SphericalZones InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

/-- `√(1 - (1/w)²) = √(w² - 1) / w` for `w > 1`. -/
theorem sqrt_one_sub_inv_sq {w : ℝ} (hw : 1 < w) : √(1 - (1 / w) ^ 2) = √(w ^ 2 - 1) / w := by
  have hw0 : 0 < w := by linarith
  rw [show 1 - (1 / w) ^ 2 = (w ^ 2 - 1) / w ^ 2 by field_simp, Real.sqrt_div' _ (by positivity),
    Real.sqrt_sq hw0.le]

/-- The half-width `arcsin (1 / w)` is the complement of `arctan √(w² - 1)`. -/
theorem arcsin_inv_eq {w : ℝ} (hw : 1 < w) : arcsin (1 / w) = π / 2 - arctan √(w ^ 2 - 1) := by
  have hw0 : 0 < w := by linarith
  rw [arcsin_eq_pi_div_two_sub_arccos, arccos_eq_arctan (by positivity), sqrt_one_sub_inv_sq hw]
  congr 2
  field_simp

/-- `sin (arcsin (1/w) + arctan ρ) = (1 + ρ √(w² - 1)) / (w √(1 + ρ²))`. -/
theorem sin_arcsin_inv_add_arctan {w : ℝ} (hw : 1 < w) (ρ : ℝ) :
    sin (arcsin (1 / w) + arctan ρ) = (1 + ρ * √(w ^ 2 - 1)) / (w * √(1 + ρ ^ 2)) := by
  have hw0 : 0 < w := by linarith
  have h1 : 1 / w ≤ 1 := by rw [div_le_one hw0]; exact hw.le
  have h0 : -1 ≤ 1 / w := by
    have : 0 < 1 / w := by positivity
    linarith
  rw [sin_add, sin_arcsin h0 h1, cos_arcsin, sqrt_one_sub_inv_sq hw, sin_arctan, cos_arctan]
  have hs : 0 < √(1 + ρ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  field_simp

/-- `arcsin (1/w) + arctan ρ ≤ π / 2` when `ρ ≤ √(w² - 1)`. -/
theorem arcsin_inv_add_arctan_le {w ρ : ℝ} (hw : 1 < w) (hρ : ρ ≤ √(w ^ 2 - 1)) :
    arcsin (1 / w) + arctan ρ ≤ π / 2 := by
  rw [arcsin_inv_eq hw]
  have := arctan_le_arctan_iff.mpr hρ
  linarith

theorem arcsin_inv_nonneg {w : ℝ} (hw : 1 < w) : 0 ≤ arcsin (1 / w) := by
  have hw0 : 0 < w := by linarith
  exact Real.arcsin_nonneg.mpr (by positivity)

/-- One wall of the scaled ball test. -/
theorem wall_of_scaled {d : ℕ} {v ξ : Vec d} (hv : 1 < ‖v‖) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hρc : ρ ≤ √(‖v‖ ^ 2 - 1)) (hξ0 : ξ ≠ 0) (hξ : ‖ξ‖ ^ 2 ≤ 1 + ρ ^ 2)
    (hread : 1 + ρ * √(‖v‖ ^ 2 - 1) ≤ ⟪v, ξ⟫) :
    angle (‖ξ‖⁻¹ • ξ) (‖v‖⁻¹ • v) + arcsin (1 / ‖v‖) + arctan ρ ≤ π / 2 := by
  have hv0 : 0 < ‖v‖ := by linarith
  have hξn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
  have hx : ‖‖ξ‖⁻¹ • ξ‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hξn.ne']
  have hu : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv0.ne']
  have hr : 0 ≤ arctan ρ := by
    rw [← arctan_zero]; exact arctan_le_arctan_iff.mpr hρ
  rw [angle_add_le_iff hx hu (arcsin_inv_nonneg hv) hr]
  refine ⟨?_, arcsin_inv_add_arctan_le hv hρc⟩
  rw [sin_arcsin_inv_add_arctan hv, real_inner_smul_left, real_inner_smul_right]
  have hc : 0 ≤ √(‖v‖ ^ 2 - 1) := Real.sqrt_nonneg _
  have hpos : 0 < 1 + ρ * √(‖v‖ ^ 2 - 1) := by positivity
  have hs : ‖ξ‖ ≤ √(1 + ρ ^ 2) := Real.le_sqrt_of_sq_le hξ
  have key : (1 + ρ * √(‖v‖ ^ 2 - 1)) / √(1 + ρ ^ 2) ≤ ⟪v, ξ⟫ / ‖ξ‖ :=
    div_le_div₀ (hpos.le.trans hread) hread hξn hs
  calc (1 + ρ * √(‖v‖ ^ 2 - 1)) / (‖v‖ * √(1 + ρ ^ 2))
      = ‖v‖⁻¹ * ((1 + ρ * √(‖v‖ ^ 2 - 1)) / √(1 + ρ ^ 2)) := by field_simp
    _ ≤ ‖v‖⁻¹ * (⟪v, ξ⟫ / ‖ξ‖) := by gcongr
    _ = ‖v‖⁻¹ * (‖ξ‖⁻¹ * ⟪v, ξ⟫) := by rw [div_eq_inv_mul]

theorem oriented_smul_inv {d n : ℕ} (v : Fin n → Vec d) (e : Signs n) (i : Fin n) :
    oriented (fun i => ‖v i‖⁻¹ • v i) e i = ‖oriented v e i‖⁻¹ • oriented v e i := by
  unfold oriented
  split_ifs <;> simp [smul_neg]

theorem norm_oriented {d n : ℕ} (v : Fin n → Vec d) (e : Signs n) (i : Fin n) :
    ‖oriented v e i‖ = ‖v i‖ := by
  unfold oriented
  split_ifs <;> simp

/-- **The scaled ball test.** If every scaled pole has norm above one, `0 ≤ ρ ≤ cot β_i`,
`|ξ|² ≤ 1 + ρ²` and every signed scaled reading is at least `1 + ρ cot β_i`, then the ball of
radius `arctan ρ` about `ξ / |ξ|` fits. -/
theorem fits_of_scaled {d n : ℕ} (v : Fin n → Vec d) (e : Signs n) (ρ : ℝ) (ξ : Vec d)
    (hv : ∀ i, 1 < ‖v i‖) (hρ : 0 ≤ ρ) (hρc : ∀ i, ρ ≤ √(‖v i‖ ^ 2 - 1)) (hξ0 : ξ ≠ 0)
    (hξ : ‖ξ‖ ^ 2 ≤ 1 + ρ ^ 2)
    (hread : ∀ i, 1 + ρ * √(‖v i‖ ^ 2 - 1) ≤ ⟪oriented v e i, ξ⟫) :
    Fits (fun i => ‖v i‖⁻¹ • v i) (fun i => arcsin (1 / ‖v i‖)) e (‖ξ‖⁻¹ • ξ) (arctan ρ) := by
  have hξn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
  refine ⟨by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hξn.ne'], fun i => ?_⟩
  have hvi : 1 < ‖oriented v e i‖ := by rw [norm_oriented]; exact hv i
  have hρi : ρ ≤ √(‖oriented v e i‖ ^ 2 - 1) := by rw [norm_oriented]; exact hρc i
  have hri : 1 + ρ * √(‖oriented v e i‖ ^ 2 - 1) ≤ ⟪oriented v e i, ξ⟫ := by
    rw [norm_oriented]; exact hread i
  have := wall_of_scaled hvi hρ hρi hξ0 hξ hri
  rw [oriented_smul_inv]
  simp only [norm_oriented] at this ⊢
  simpa [SphericalZones.L] using this

end Equal
end FiveZones
