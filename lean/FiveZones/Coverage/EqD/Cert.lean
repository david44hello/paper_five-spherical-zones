/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Real.Basic

/-! # Coverage EqD: one-variable polynomial certificates on `0.7071 ≤ s ≤ 0.72112`

Each inequality is a nonnegative combination of the Bernstein products `(s - lo)^i (hi - s)^(n-i)`
(coefficients found in exact rational arithmetic by a script; `linarith` recomputes
them). The interval contains `[√(1/2), √(13/25)]`.
* `cert_R`: the reduced difference `22s(1 - s² - s³) - (1 + s)(1 + (1 - s²)²)` exceeds `1.64 - 2.153`.
* `cert_Q`: `s cos₈(1.366 s) < (1 - s²) sin₇(1.366 s)` with the Taylor polynomials of degrees 8, 7.
* `cert_C3`: `1 - s² - s³ > 0`. -/

@[expose] public section
noncomputable section
namespace FiveZones
namespace Coverage
namespace EqD

set_option maxHeartbeats 4000000 in
theorem cert_R (s : ℝ) (g0 : 0 ≤ s - 7071 / 10000) (g1 : 0 ≤ 4507 / 6250 - s) :
    164 / 100 - 2153 / 1000 + 1 / 100 ≤
      22 * s * (1 - s ^ 2 - s ^ 3) - (1 + s) * (1 + (1 - s ^ 2) ^ 2) := by
  linarith [(pow_nonneg g1 5), mul_nonneg g0 (pow_nonneg g1 4),
    mul_nonneg (pow_nonneg g0 2) (pow_nonneg g1 3), mul_nonneg (pow_nonneg g0 3) (pow_nonneg g1 2),
    mul_nonneg (pow_nonneg g0 4) g1, (pow_nonneg g0 5)]

set_option maxHeartbeats 4000000 in
theorem cert_Q (s : ℝ) (g0 : 0 ≤ s - 7071 / 10000) (g1 : 0 ≤ 4507 / 6250 - s) :
    s * (1 - (683 / 500 * s) ^ 2 / 2 + (683 / 500 * s) ^ 4 / 24 - (683 / 500 * s) ^ 6 / 720 +
        (683 / 500 * s) ^ 8 / 40320) + 1 / 10000 ≤
      (1 - s ^ 2) * (683 / 500 * s - (683 / 500 * s) ^ 3 / 6 + (683 / 500 * s) ^ 5 / 120 -
        (683 / 500 * s) ^ 7 / 5040) := by
  linarith [(pow_nonneg g1 9), mul_nonneg g0 (pow_nonneg g1 8),
    mul_nonneg (pow_nonneg g0 2) (pow_nonneg g1 7), mul_nonneg (pow_nonneg g0 3) (pow_nonneg g1 6),
    mul_nonneg (pow_nonneg g0 4) (pow_nonneg g1 5), mul_nonneg (pow_nonneg g0 5) (pow_nonneg g1 4),
    mul_nonneg (pow_nonneg g0 6) (pow_nonneg g1 3), mul_nonneg (pow_nonneg g0 7) (pow_nonneg g1 2),
    mul_nonneg (pow_nonneg g0 8) g1, (pow_nonneg g0 9)]

set_option maxHeartbeats 4000000 in
theorem cert_C3 (s : ℝ) (g0 : 0 ≤ s - 7071 / 10000) (g1 : 0 ≤ 4507 / 6250 - s) :
    1 / 100 ≤ 1 - s ^ 2 - s ^ 3 := by
  linarith [(pow_nonneg g1 3), mul_nonneg g0 (pow_nonneg g1 2), mul_nonneg (pow_nonneg g0 2) g1,
    (pow_nonneg g0 3)]

end EqD
end Coverage
end FiveZones
