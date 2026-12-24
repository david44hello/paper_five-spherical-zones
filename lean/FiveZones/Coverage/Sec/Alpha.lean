/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Class.Converse
public import FiveZones.Class.Tenth
import Mathlib.Tactic.Linarith

/-! # The tenth contact, first step (Section 2.2)

A point `x` with `|x| < 1`, distinguished scaled readings `1, 1` and horizontal scaled readings
`-2α ≤ -1` meets every signed scaled pole of `C₁₂ = minusOn {2, 3, 4}` with product at least one,
so `x / |x|` is a strict solution (`live_of_short`). -/

@[expose] public section
noncomputable section
namespace FiveZones.Coverage.Sec

open Real SphericalZones FiveZones FiveZones.Class
open scoped RealInnerProductSpace

variable {d : ℕ}

/-- **Section 2.2, the tenth contact, first step** (exact statement of `FiveZones.cov_tenth_alpha`). -/
theorem cov_tenth_alpha_proved (u : Fin 5 → Vec d) (β : Fin 5 → ℝ) (hpos : ∀ i, 0 < β i)
    (hlt : ∀ i, β i < π / 2) (x : Vec d) (α : ℝ) (hα : 1 / 2 ≤ α)
    (h0 : ⟪(sin (β 0))⁻¹ • u 0, x⟫ = 1) (h1 : ⟪(sin (β 1))⁻¹ • u 1, x⟫ = 1)
    (hh : ∀ h : Fin 3, ⟪(sin (β (hw h)))⁻¹ • u (hw h), x⟫ = -2 * α) (hx : ‖x‖ < 1) :
    Live u β (minusOn {2, 3, 4}) := by
  have hs : ∀ i, 0 < sin (β i) := fun i =>
    sin_pos_of_pos_of_lt_pi (hpos i) (by linarith [hlt i, pi_pos])
  have r0 : rd u β 0 x = 1 := h0
  have r1 : rd u β 1 x = 1 := h1
  have r2 : rd u β 2 x = -2 * α := hh 0
  have r3 : rd u β 3 x = -2 * α := hh 1
  have r4 : rd u β 4 x = -2 * α := hh 2
  refine live_of_short hs (by norm_num) x ?_ ?_
  · rw [real_inner_self_eq_norm_sq]
    nlinarith [norm_nonneg x]
  · refine fin5_cases ?_ ?_ ?_ ?_ ?_ <;> rw [inner_sw_rd]
    · rw [ite_eq_left (by decide), r0]
    · rw [ite_eq_left (by decide), r1]
    · rw [ite_eq_right (by decide), r2]; linarith
    · rw [ite_eq_right (by decide), r3]; linarith
    · rw [ite_eq_right (by decide), r4]; linarith

end FiveZones.Coverage.Sec
