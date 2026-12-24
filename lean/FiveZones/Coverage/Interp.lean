/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module

public import Mathlib.Analysis.Normed.Module.Basic

/-!
# The convexity step behind the printed endpoint comparisons (Sections 4.2 and 4.4)

The printed comparisons check a strict bound at the nodes; between two nodes the quantity is the norm of an affine
pair plus an affine last term, which is convex along the segment, so the strict bound persists.
-/

@[expose] public section

namespace FiveZones.Coverage.Interp

/-- A strict bound on `‖v‖ + a`, holding at two endpoints, holds at every convex combination. -/
theorem cov_interp_norm_proved {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (p q : E)
    (a b c μ : ℝ) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hp : ‖p‖ + a < c) (hq : ‖q‖ + b < c) :
    ‖(1 - μ) • p + μ • q‖ + ((1 - μ) * a + μ * b) < c := by
  have h1 : 0 ≤ 1 - μ := by linarith
  have hn : ‖(1 - μ) • p + μ • q‖ ≤ (1 - μ) * ‖p‖ + μ * ‖q‖ := by
    calc ‖(1 - μ) • p + μ • q‖ ≤ ‖(1 - μ) • p‖ + ‖μ • q‖ := norm_add_le _ _
      _ = (1 - μ) * ‖p‖ + μ * ‖q‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg h1, Real.norm_of_nonneg hμ0]
  rcases eq_or_lt_of_le hμ0 with h0 | hpos
  · subst h0
    simp only [sub_zero, one_mul, zero_mul, add_zero, one_smul, zero_smul] at hn ⊢
    linarith
  · nlinarith [mul_lt_mul_of_pos_left hq hpos, mul_le_mul_of_nonneg_left hp.le h1]

end FiveZones.Coverage.Interp
