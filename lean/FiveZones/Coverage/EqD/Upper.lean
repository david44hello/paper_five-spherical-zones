/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Coverage EqD: the upper interval `π/4 ≤ θ ≤ π/3` (Section 4.4)

On `[π/4, π/3]`, `0 ≤ cos θ ≤ cos (π/4) = 1/√2`, so the norm is largest at `θ = π/4`; there,
with `1/√2 = √2/2` and `√2 ≤ 1.4143`, the radicand is below `(1.154 - .578 · .033)²`. -/

@[expose] public section
noncomputable section
namespace FiveZones
namespace Coverage
namespace EqD

open Real Set

theorem inv_sqrt_two : 1 / √(2 : ℝ) = √2 / 2 := by
  have r2 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have r0 : 0 < √(2 : ℝ) := by positivity
  rw [div_eq_div_iff r0.ne' (by norm_num)]
  linear_combination (-1 : ℝ) * r2

theorem upper_pt :
    √((668 / 1000 / √2 + 33 / 1000) ^ 2 +
      ((4 / 3 + 477 / 1000 * (33 / 1000)) / √2 + √2 * (33 / 1000)) ^ 2) +
      578 / 1000 * (33 / 1000) < (1154 / 1000 : ℝ) := by
  have r2 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have r0 : 0 < √(2 : ℝ) := by positivity
  have r1 : √(2 : ℝ) ≤ 14143 / 10000 := by nlinarith
  have hA : (668 / 1000 : ℝ) / √2 = 334 / 1000 * √2 := by
    rw [div_eq_mul_one_div (668 / 1000 : ℝ) (√2), inv_sqrt_two]; ring
  have hB : (4 / 3 + 477 / 1000 * (33 / 1000) : ℝ) / √2 =
      (4 / 3 + 477 / 1000 * (33 / 1000)) * √2 / 2 := by
    rw [div_eq_mul_one_div (4 / 3 + 477 / 1000 * (33 / 1000) : ℝ) (√2), inv_sqrt_two]; ring
  rw [hA, hB]
  have hy : (0 : ℝ) < 1154 / 1000 - 578 / 1000 * (33 / 1000) := by norm_num
  have hX : (334 / 1000 * √2 + 33 / 1000) ^ 2 +
      ((4 / 3 + 477 / 1000 * (33 / 1000)) * √2 / 2 + √2 * (33 / 1000)) ^ 2 <
      (1154 / 1000 - 578 / 1000 * (33 / 1000)) ^ 2 := by
    nlinarith
  have := (Real.sqrt_lt' hy).mpr hX
  linarith

/-- **Section 4.4, the upper interval.** -/
theorem cov_eq44_upper_proved :
    (∀ θ ∈ Icc (π / 4) (π / 3),
      √((668 / 1000 * cos θ + 33 / 1000) ^ 2 +
        ((4 / 3 + 477 / 1000 * (33 / 1000)) / √2 + √2 * (33 / 1000)) ^ 2) +
        578 / 1000 * (33 / 1000) < (1154 / 1000 : ℝ)) ∧
    √((668 / 1000 / √2 + 33 / 1000) ^ 2 +
      ((4 / 3 + 477 / 1000 * (33 / 1000)) / √2 + √2 * (33 / 1000)) ^ 2) +
      578 / 1000 * (33 / 1000) < (1154 / 1000 : ℝ) := by
  refine ⟨?_, upper_pt⟩
  intro θ hθ
  have hπ := pi_pos
  have hc0 : 0 ≤ cos θ :=
    cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [hθ.1]) (by linarith [hθ.2])
  have hc1 : cos θ ≤ cos (π / 4) :=
    cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [hθ.2]) hθ.1
  have hc2 : 668 / 1000 * cos θ ≤ 668 / 1000 / √2 := by
    rw [cos_pi_div_four] at hc1
    rw [div_eq_mul_one_div (668 / 1000 : ℝ) (√2), inv_sqrt_two]
    linarith
  have hsq : (668 / 1000 * cos θ + 33 / 1000) ^ 2 ≤ (668 / 1000 / √2 + 33 / 1000) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hmono : √((668 / 1000 * cos θ + 33 / 1000) ^ 2 +
      ((4 / 3 + 477 / 1000 * (33 / 1000)) / √2 + √2 * (33 / 1000)) ^ 2) ≤
      √((668 / 1000 / √2 + 33 / 1000) ^ 2 +
      ((4 / 3 + 477 / 1000 * (33 / 1000)) / √2 + √2 * (33 / 1000)) ^ 2) :=
    Real.sqrt_le_sqrt (by linarith)
  linarith [upper_pt]

end EqD
end Coverage
end FiveZones
