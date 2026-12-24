/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Coverage.EqB.Comparisons
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! # Section 4.2, (S2) above `π/4`

`cov_eq42_S2_upper_proved`. On `[π/4, π/3]` we have `0 ≤ cos θ ≤ cos (π/4) < 0.70711`; with
`√2 ≥ 1.41421`, `2/√3 ≥ 1.15469` and the square roots `√(1 + K)`, `√(2 + K)` rounded up to
multiples of `.001`, each row is one rational inequality. -/

@[expose] public section
noncomputable section
namespace FiveZones.Coverage.EqB

open Real Set

/-- One row of (S2) above `π/4`, reduced to a rational inequality. -/
theorem s2_upper_row {K c y q1 q2 : ℝ} (hK : 0 ≤ K) (hy : 0 ≤ y) (hc : 0 ≤ c)
    (h1 : 1 + K ≤ q1 ^ 2) (hq1 : 0 ≤ q1) (h2 : 2 + K ≤ q2 ^ 2) (hq2 : 0 ≤ q2)
    (hpos : 0 < 115469 / 100000 - c * y)
    (hmain : (2 / 3 * (70711 / 100000) + q1 * y) ^ 2 +
        ((4 + y) / (3 * (141421 / 100000)) + y * q2) ^ 2 < (115469 / 100000 - c * y) ^ 2) :
    ∀ θ ∈ Icc (π / 4) (π / 3),
      √((2 / 3 * cos θ + √(1 + K) * y) ^ 2 + ((4 + y) / (3 * √2) + y * √(2 + K)) ^ 2) +
        c * y < 2 / √3 := by
  intro θ hθ
  have hpi := pi_pos
  have hcos0 : 0 ≤ cos θ :=
    cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hr2 : √2 ≤ 141422 / 100000 := sqrt_le_of (by norm_num) (by norm_num)
  have hcos1 : cos θ ≤ 70711 / 100000 := by
    have := cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [hθ.2]) hθ.1
    rw [cos_pi_div_four] at this
    linarith
  have s1 : √(1 + K) ≤ q1 := sqrt_le_of hq1 h1
  have s2 : √(2 + K) ≤ q2 := sqrt_le_of hq2 h2
  have r2 : (141421 / 100000 : ℝ) ≤ √2 := le_sqrt_of (by norm_num) (by norm_num)
  have hs1 := Real.sqrt_nonneg (1 + K)
  have hs2 := Real.sqrt_nonneg (2 + K)
  have hA : 2 / 3 * cos θ + √(1 + K) * y ≤ 2 / 3 * (70711 / 100000) + q1 * y := by
    nlinarith
  have hA0 : 0 ≤ 2 / 3 * cos θ + √(1 + K) * y := by positivity
  have hB : (4 + y) / (3 * √2) + y * √(2 + K) ≤
      (4 + y) / (3 * (141421 / 100000)) + y * q2 := by
    have : (4 + y) / (3 * √2) ≤ (4 + y) / (3 * (141421 / 100000)) :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
    nlinarith
  have hB0 : 0 ≤ (4 + y) / (3 * √2) + y * √(2 + K) := by positivity
  have hsq := add_le_add (pow_le_pow_left₀ hA0 hA 2) (pow_le_pow_left₀ hB0 hB 2)
  have hlt := sqrt_lt_of hpos (lt_of_le_of_lt hsq hmain)
  have h3 : (115469 / 100000 : ℝ) ≤ 2 / √3 := by
    have h3u : √3 ≤ 173206 / 100000 := sqrt_le_of (by norm_num) (by norm_num)
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  linarith

/-- Section 4.2, (S2) above `π/4`: in each row of Table 2, with `y₄₅` for `y`,
`√(P₀² + T²) + c y₄₅ < 2/√3` for every `θ ∈ [π/4, π/3]`. -/
theorem cov_eq42_S2_upper_proved :
    let row : ℝ → ℝ → ℝ → Prop := fun K c y₄₅ =>
      ∀ θ ∈ Icc (π / 4) (π / 3),
        √((2 / 3 * cos θ + √(1 + K) * y₄₅) ^ 2 +
          ((4 + y₄₅) / (3 * √2) + y₄₅ * √(2 + K)) ^ 2) + c * y₄₅ < 2 / √3
    row (1 / 3) 1 0 ∧ row (125 / 1000) (817 / 1000) (3 / 1000) ∧
    row (30 / 1000) (684 / 1000) (27 / 1000) := by
  intro row
  refine ⟨?_, ?_, ?_⟩
  · exact s2_upper_row (q1 := 1155 / 1000) (q2 := 1528 / 1000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  · exact s2_upper_row (q1 := 1061 / 1000) (q2 := 1458 / 1000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  · exact s2_upper_row (q1 := 1015 / 1000) (q2 := 1425 / 1000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)

end FiveZones.Coverage.EqB
