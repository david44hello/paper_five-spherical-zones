/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Checks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Section 5.1: the coordinates `(u, v)` of the ordered triangle

The formulas `y₂ = u(π/4 - vπ/12)`, `y₃ = uvπ/6`, `y₁ = π/2 - y₂ - y₃` keep `y₁ ≥ y₂ ≥ y₃ ≥ 0` and
the sum `π/2` on the unit square; `v = 0` gives `y₃ = 0` (a right angle) and `u = 0` gives
`y₂ = y₃ = 0` (two right angles). -/

@[expose] public section
noncomputable section
namespace FiveZones.Coverage.Sec5

open Real

theorem cov_uv_proved (u v : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    0 ≤ Checks.yAngle u v 2 ∧ Checks.yAngle u v 2 ≤ Checks.yAngle u v 1 ∧
    Checks.yAngle u v 1 ≤ Checks.yAngle u v 0 ∧ ∑ c, Checks.yAngle u v c = π / 2 ∧
    (v = 0 → Checks.yAngle u v 2 = 0) ∧
    (u = 0 → Checks.yAngle u v 1 = 0 ∧ Checks.yAngle u v 2 = 0) := by
  have e0 : Checks.yAngle u v 0 = π / 2 - u * (π / 4 + v * (π / 12)) := rfl
  have e1 : Checks.yAngle u v 1 = u * (π / 4 - v * (π / 12)) := rfl
  have e2 : Checks.yAngle u v 2 = u * v * (π / 6) := rfl
  rw [Fin.sum_univ_three, e0, e1, e2]
  have hpi := pi_pos
  have k1 : 0 ≤ u * (1 - v) * π := mul_nonneg (mul_nonneg hu (by linarith)) hpi.le
  have k2 : 0 ≤ (1 - u) * π := mul_nonneg (by linarith) hpi.le
  refine ⟨mul_nonneg (mul_nonneg hu hv) (by positivity), by nlinarith, by nlinarith, by ring,
    fun h => by rw [h]; ring, fun h => by rw [h]; constructor <;> ring⟩

end FiveZones.Coverage.Sec5
