/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Coverage.Disc.Lim6Conv

/-! # Section 6, when two equal radii fail

Assembly of the printed claims about the limit arrangement at `α = 0`, `t = 3/5`, `A₂ = π/2`,
`A₀ = A₁ = π/4`: convergence (`conv6`), the deficit and its tangent (`L6_eq`, `L6_gt`, `L6_lt`,
`tan_L6`), the Cauchy–Schwarz numbers (`den6`, `cs6`, `u6_small`, `excl6`), the two empty cells
(`empty6_zero`, `empty6_one`) and the third cell (`x6_norm`, `x6_in*`, `clear6`). -/

@[expose] public section
noncomputable section
namespace FiveZones.Coverage.Disc

open Real Set SphericalZones FiveZones
open scoped RealInnerProductSpace BigOperators

theorem cov_lim6_proved :
    let f := √(3 / 10)
    let b : ℝ := 3 / 2
    let H := √(5 / 2)
    let u : ℝ := 9 / 200
    let U : Fin 5 → Vec 4 := ![!₂[1, 0, 0, 0], (√(b ^ 2 + H ^ 2))⁻¹ • !₂[b, -H, 0, 0],
      (√(1 + f ^ 2))⁻¹ • !₂[-f, 0, -1, 0], (√(1 + f ^ 2))⁻¹ • !₂[-f, 0, 0, 1],
      !₂[0, 0, 1 / √2, -1 / √2]]
    let βl : Fin 5 → ℝ := ![0, arcsin (1 / √(b ^ 2 + H ^ 2)), arctan f, arctan f, 0]
    let L := π / 2 - ∑ i, βl i
    let x₀ : Vec 4 := !₂[1 / 2, -1 / 2, 1 / 2, -1 / 2]
    (∀ ε > 0, ∃ η > 0, ∀ p : Params, p.Admissible → p.t = 3 / 5 → p.α < η →
      |p.A 2 - π / 2| < η → |p.A 0 - π / 4| < η → |p.A 1 - π / 4| < η →
      ∀ i, ‖p.pole i - U i‖ < ε ∧ |p.width i - βl i| < ε) ∧
    L = arctan (√15 / 2) - 2 * arctan f ∧
    2 * arctan (9 / 200) < L ∧ L < arctan (1 / 8) ∧ 91 / 1000 < tan L ∧ tan L < 94 / 1000 ∧
    H ^ 2 + b ^ 2 / (1 + 2 * f ^ 2) = 125 / 32 ∧
    1004 / 1000 < 2 * (f + u) ^ 2 + (1 + √15 * u / 2) ^ 2 / (H ^ 2 + b ^ 2 / (1 + 2 * f ^ 2)) ∧
    1 + u ^ 2 < 1004 / 1000 ∧
    (∀ X Y Zj Zk : ℝ, X ^ 2 + Y ^ 2 + Zj ^ 2 + Zk ^ 2 = 1 + u ^ 2 →
      ¬ (f * (1 + X) + u ≤ Zj ∧ f * (1 - X) + u ≤ -Zk ∧ 1 + √15 * u / 2 ≤ b * X - H * Y)) ∧
    (∀ x : Vec 4, ¬ Fits U βl (onlyPos 0) x (arctan u)) ∧
    (∀ x : Vec 4, ¬ Fits U βl (onlyPos 1) x (arctan u)) ∧
    ‖x₀‖ = 1 ∧
    ⟪oriented U (onlyPos 2) 0, x₀⟫ = 1 / 2 ∧
    ⟪oriented U (onlyPos 2) 1, x₀⟫ = (b + H) / (2 * √(b ^ 2 + H ^ 2)) ∧
    ⟪oriented U (onlyPos 2) 4, x₀⟫ = 1 / √2 ∧
    ⟪oriented U (onlyPos 2) 2, x₀⟫ = (1 + f) / (2 * √(1 + f ^ 2)) ∧
    ⟪oriented U (onlyPos 2) 3, x₀⟫ = (1 + f) / (2 * √(1 + f ^ 2)) ∧
    ∀ i, arctan (1 / 8) < arcsin ⟪oriented U (onlyPos 2) i, x₀⟫ - βl i := by
  intro f b H u U βl L x₀
  exact ⟨conv6, L6_eq, L6_gt, L6_lt, lt_of_lt_of_eq T6_lo tan_L6.symm,
    lt_of_eq_of_lt tan_L6 T6_hi, den6, cs6, u6_small, excl6, empty6_zero, empty6_one, x6_norm,
    x6_in0, x6_in1, x6_in4, x6_in2, x6_in3, clear6⟩

end FiveZones.Coverage.Disc
