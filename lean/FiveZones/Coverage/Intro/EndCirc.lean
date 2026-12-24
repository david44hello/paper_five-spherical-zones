/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.Definitions
public import Mathlib.Geometry.Euclidean.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Coverage, proof of Lemma 2.1, last paragraph

If the three distinct points `X h` lie on the circle `(o, ρ)` and their images under the homothety
`c + r (· - c)` lie on it too, then the points `X h` also lie on the circle with centre
`o' = c + r⁻¹ (o - c)` and radius `ρ / |r|`. Two distinct circles of the plane meet in at most two
points, so the circles agree; then `ρ = ρ / |r|` with `|r| ≠ 1` forces `ρ = 0`, and the three points
coincide with `o`. -/

@[expose] public section
noncomputable section
namespace FiveZones.Coverage.Intro

open Real SphericalZones

/-- The homothety `c + r (X - c)` measured from `o` is `r` times `X` measured from `o'`. -/
theorem homothety_sub (o c X : Vec 2) {r : ℝ} (hr0 : r ≠ 0) :
    (c + r • (X - c)) - o = r • (X - (c + r⁻¹ • (o - c))) := by
  simp only [smul_sub, smul_add, smul_smul, mul_inv_cancel₀ hr0, one_smul]
  abel

/-- **Proof of Lemma 2.1, last paragraph** (exact statement of `FiveZones.cov_endcirc`). -/
theorem cov_endcirc_proved (o c : Vec 2) (ρ r : ℝ) (X : Fin 3 → Vec 2)
    (hX : Function.Injective X) (hr0 : r ≠ 0) (hr1 : |r| ≠ 1)
    (hXo : ∀ h, ‖X h - o‖ = ρ) (hYo : ∀ h, ‖(c + r • (X h - c)) - o‖ = ρ) : False := by
  set o' : Vec 2 := c + r⁻¹ • (o - c) with ho'
  have hr : 0 < |r| := abs_pos.mpr hr0
  have key : ∀ h, ‖X h - o'‖ = ρ / |r| := by
    intro h
    have h1 := hYo h
    rw [homothety_sub o c (X h) hr0, norm_smul, Real.norm_eq_abs] at h1
    rw [eq_div_iff hr.ne', mul_comm]
    exact h1
  by_cases ho : o = o'
  · have h0 := key 0
    rw [← ho, hXo 0] at h0
    have hρ : ρ = 0 := by
      rw [eq_div_iff hr.ne'] at h0
      have : ρ * (|r| - 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · exact absurd (by linarith : |r| = 1) hr1
    have hx0 : X 0 = o := by
      have := hXo 0; rw [hρ, norm_eq_zero, sub_eq_zero] at this; exact this
    have hx1 : X 1 = o := by
      have := hXo 1; rw [hρ, norm_eq_zero, sub_eq_zero] at this; exact this
    exact absurd (hX (hx0.trans hx1.symm)) (by decide)
  · have hd : Module.finrank ℝ (Vec 2) = 2 := finrank_euclideanSpace_fin
    have hdist : ∀ h, dist (X h) o = ρ := fun h => by rw [dist_eq_norm]; exact hXo h
    have hdist' : ∀ h, dist (X h) o' = ρ / |r| := fun h => by rw [dist_eq_norm]; exact key h
    rcases EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two hd ho
        (hX.ne (show (0 : Fin 3) ≠ 1 by decide)) (hdist 0) (hdist 1) (hdist 2)
        (hdist' 0) (hdist' 1) (hdist' 2) with h | h
    · exact absurd (hX h) (by decide)
    · exact absurd (hX h) (by decide)

end FiveZones.Coverage.Intro
