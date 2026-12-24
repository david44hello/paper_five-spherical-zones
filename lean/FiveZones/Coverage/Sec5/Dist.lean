/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Collar.Poles
public import FiveZones.Lens.Setup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Sections 5.4-5.5: the two distinguished half-widths for `t ≥ 63/64`

With `E = t/(1 - t)` and the longitudinal coefficients `a = (1/2 + δ)H₀ ≥ b = (1/2 - δ)H₀ ≥ E`
(and `H² = 1 + E`), each distinguished half-width is `arctan (1/√(A² + E))`, `A ∈ {a, b}`, and
`s/A ≤ tan β ≤ 1/A`. Also three real-variable facts on `arctan` used by the coverage files of
Section 5. -/

@[expose] public section
noncomputable section
namespace FiveZones.Coverage.Sec5

open Real Set SphericalZones

/-- `P ≤ Q` from `P² ≤ Q²` and `0 ≤ Q`. -/
theorem le_of_sq_le {P Q : ℝ} (hQ : 0 ≤ Q) (h : P ^ 2 ≤ Q ^ 2) : P ≤ Q := by
  rcases le_or_gt P Q with hPQ | hPQ
  · exact hPQ
  · nlinarith

/-- `x + y ≤ tan (arctan x + arctan y)` for `x, y ≥ 0` with `x y < 1`. -/
theorem add_le_tan_arctan_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x * y < 1) :
    x + y ≤ tan (arctan x + arctan y) := by
  rw [arctan_add hxy, tan_arctan, le_div_iff₀ (by linarith)]
  nlinarith [mul_nonneg (add_nonneg hx hy) (mul_nonneg hx hy)]

/-- `y / (1 + y²) ≤ arctan y` for `y ≥ 0`, through `sin (arctan y) = y/√(1 + y²) ≤ arctan y`. -/
theorem div_one_add_sq_le_arctan {y : ℝ} (hy : 0 ≤ y) : y / (1 + y ^ 2) ≤ arctan y := by
  have hX : (0 : ℝ) ≤ 1 + y ^ 2 := by positivity
  have hsq := Real.sq_sqrt hX
  have h1 : 0 < √(1 + y ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hge : 1 ≤ √(1 + y ^ 2) := le_of_sq_le (Real.sqrt_nonneg _) (by rw [hsq]; nlinarith)
  have h2 : √(1 + y ^ 2) ≤ 1 + y ^ 2 := by
    nlinarith [mul_nonneg (Real.sqrt_nonneg (1 + y ^ 2)) (sub_nonneg.2 hge)]
  calc y / (1 + y ^ 2) ≤ y / √(1 + y ^ 2) := div_le_div_of_nonneg_left hy h1 h2
    _ = sin (arctan y) := (sin_arctan y).symm
    _ ≤ arctan y := sin_le (arctan_nonneg.mpr hy)

/-- `s/A + s/B = s / (A B/(A + B))`. -/
theorem div_add_div_harm {s A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    s / A + s / B = s / (A * B / (A + B)) := by
  rw [div_div_eq_mul_div, div_add_div _ _ hA.ne' hB.ne']
  ring

section Family

variable {p : Params} (hp : p.Admissible) (ht : 63 / 64 ≤ p.t)
include hp ht

theorem w_pos : 0 < 1 - p.t := by linarith [Lens.t_lt_one hp ht]

theorem E_pos : 0 < p.t / (1 - p.t) := div_pos hp.t_pos (w_pos hp ht)

/-- `b ≥ E` (Section 5.2). -/
theorem E_le_b : p.t / (1 - p.t) ≤ (1 / 2 - p.δ) * p.H0 := by
  rw [Collar.H0_eq p hp ht, mul_one_div, le_div_iff₀ hp.α_pos]
  have := Collar.half_sub_δ_ge p hp ht
  linarith

theorem b_ge : 63 ≤ (1 / 2 - p.δ) * p.H0 := (Collar.dist_bounds p hp ht).2.1

theorem b_le_a : (1 / 2 - p.δ) * p.H0 ≤ (1 / 2 + p.δ) * p.H0 := (Collar.dist_bounds p hp ht).2.2.1

theorem a_pos : 0 < (1 / 2 + p.δ) * p.H0 := by linarith [b_ge hp ht, b_le_a hp ht]

/-- A distinguished half-width in arctangent form: `H² = 1 + E`. -/
theorem arcsin_dist {A : ℝ} (hA : 0 < A) :
    arcsin (1 / √(A ^ 2 + p.H ^ 2)) = arctan (1 / √(A ^ 2 + p.t / (1 - p.t))) := by
  have hw := w_pos hp ht
  have hw' := hw.ne'
  have hE := E_pos hp ht
  have hA2 : 0 < A ^ 2 := pow_pos hA 2
  have hX : 0 < A ^ 2 + p.t / (1 - p.t) := by linarith
  have hY : 0 < A ^ 2 + p.H ^ 2 := by nlinarith [sq_nonneg p.H]
  apply Lens.arcsin_inv_eq_arctan (Real.sqrt_pos.mpr hY) (Real.sqrt_pos.mpr hX)
  rw [Real.sq_sqrt hY.le, Real.sq_sqrt hX.le, Lens.H_sq hp ht]
  field_simp
  ring

theorem tan_width0 :
    tan (p.width 0) = 1 / √(((1 / 2 + p.δ) * p.H0) ^ 2 + p.t / (1 - p.t)) := by
  rw [Collar.width_zero p, arcsin_dist hp ht (a_pos hp ht), tan_arctan]

theorem tan_width1 :
    tan (p.width 1) = 1 / √(((1 / 2 - p.δ) * p.H0) ^ 2 + p.t / (1 - p.t)) := by
  rw [Collar.width_one p, arcsin_dist hp ht (by linarith [b_ge hp ht]), tan_arctan]

theorem arctan_tan_width0 : arctan (tan (p.width 0)) = p.width 0 := by
  rw [tan_width0 hp ht, Collar.width_zero p, arcsin_dist hp ht (a_pos hp ht)]

theorem arctan_tan_width1 : arctan (tan (p.width 1)) = p.width 1 := by
  rw [tan_width1 hp ht, Collar.width_one p, arcsin_dist hp ht (by linarith [b_ge hp ht])]

/-- `s/A ≤ 1/√(A² + E) ≤ 1/A` when `E ≤ A` (Sections 5.4 and 5.5). -/
theorem tan_dist_bounds {A : ℝ} (hEA : p.t / (1 - p.t) ≤ A) :
    p.s / A ≤ 1 / √(A ^ 2 + p.t / (1 - p.t)) ∧ 1 / √(A ^ 2 + p.t / (1 - p.t)) ≤ 1 / A := by
  have hw := w_pos hp ht
  have hE := E_pos hp ht
  have hA : 0 < A := lt_of_lt_of_le hE hEA
  have hA2 : 0 < A ^ 2 := pow_pos hA 2
  have hX : 0 < A ^ 2 + p.t / (1 - p.t) := by linarith
  have hsq := Real.sq_sqrt hX.le
  have hc := Real.sqrt_pos.mpr hX
  have hs2 := Lens.s_sq hp ht
  have hEw : p.t / (1 - p.t) * (1 - p.t) = p.t := div_mul_cancel₀ _ hw.ne'
  constructor
  · rw [div_le_div_iff₀ hA hc, one_mul]
    apply le_of_sq_le hA.le
    rw [mul_pow, hsq, hs2]
    have f1 := mul_le_mul_of_nonneg_left hEA (le_of_lt (mul_pos hw hA))
    have f2 : (1 - p.t) * A * (p.t / (1 - p.t)) = A * p.t := by linear_combination A * hEw
    have f3 := mul_le_mul_of_nonneg_left hEA hp.t_pos.le
    nlinarith
  · apply one_div_le_one_div_of_le hA
    apply le_of_sq_le hc.le
    rw [hsq]
    linarith

end Family

end FiveZones.Coverage.Sec5
