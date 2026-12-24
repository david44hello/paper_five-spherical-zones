/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Discussion.EqualNear

/-! # Section 6, when two equal radii fail: the limit arrangement and its arithmetic

The limit arrangement at `α = 0`, `t = 3/5`, `A₂ = π/2`, `A₀ = A₁ = π/4` has `f = √(3/10)`,
`b = 3/2`, `H = √(5/2)`. This file proves every printed number of the paragraph: the deficit
`L = arctan (√15/2) - 2 arctan f` and its bounds, the denominator `125/32`, the Cauchy–Schwarz
exclusion with `u = 9/200`, the two empty cells and the clearance of `(1/2, -1/2, 1/2, -1/2)`
in the third cell. -/

@[expose] public section
noncomputable section
namespace FiveZones.Coverage.Disc

open Real Set SphericalZones FiveZones FiveZones.Discussion InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

/-! ## The constants of the limit arrangement -/

def f6 : ℝ := √(3 / 10)
def b6 : ℝ := 3 / 2
def H6 : ℝ := √(5 / 2)
def u6 : ℝ := 9 / 200

/-- The limit poles (along `e₀, e₁, V₁, V₂`). -/
def U6 : Fin 5 → Vec 4 := ![!₂[1, 0, 0, 0], (√(b6 ^ 2 + H6 ^ 2))⁻¹ • !₂[b6, -H6, 0, 0],
  (√(1 + f6 ^ 2))⁻¹ • !₂[-f6, 0, -1, 0], (√(1 + f6 ^ 2))⁻¹ • !₂[-f6, 0, 0, 1],
  !₂[0, 0, 1 / √2, -1 / √2]]

/-- The limit half-widths. -/
def β6 : Fin 5 → ℝ := ![0, arcsin (1 / √(b6 ^ 2 + H6 ^ 2)), arctan f6, arctan f6, 0]

/-- The test point of the third cell. -/
def x6 : Vec 4 := !₂[1 / 2, -1 / 2, 1 / 2, -1 / 2]

theorem f6_sq : f6 ^ 2 = 3 / 10 := Real.sq_sqrt (by norm_num)
theorem f6_pos : 0 < f6 := Real.sqrt_pos.mpr (by norm_num)
theorem f6_lo : 5477 / 10000 < f6 := by nlinarith [f6_sq, f6_pos]
theorem f6_hi : f6 < 5478 / 10000 := by nlinarith [f6_sq, f6_pos]

theorem H6_sq : H6 ^ 2 = 5 / 2 := Real.sq_sqrt (by norm_num)
theorem H6_pos : 0 < H6 := Real.sqrt_pos.mpr (by norm_num)
theorem H6_lo : 15811 / 10000 < H6 := by nlinarith [H6_sq, H6_pos]

theorem W6_sq_arg : b6 ^ 2 + H6 ^ 2 = 19 / 4 := by rw [H6_sq, b6]; norm_num

theorem W6_sq : √(b6 ^ 2 + H6 ^ 2) ^ 2 = 19 / 4 := by
  rw [Real.sq_sqrt (by positivity), W6_sq_arg]

theorem W6_pos : 0 < √(b6 ^ 2 + H6 ^ 2) := Real.sqrt_pos.mpr (by rw [W6_sq_arg]; norm_num)

theorem W6_gt_one : 1 < √(b6 ^ 2 + H6 ^ 2) := by nlinarith [W6_sq, W6_pos]

theorem W6_hi : √(b6 ^ 2 + H6 ^ 2) < 218 / 100 := by nlinarith [W6_sq, W6_pos]

theorem N6_sq : √(1 + f6 ^ 2) ^ 2 = 13 / 10 := by
  rw [Real.sq_sqrt (by positivity), f6_sq]; norm_num

theorem N6_pos : 0 < √(1 + f6 ^ 2) := Real.sqrt_pos.mpr (by positivity)

theorem N6_hi : √(1 + f6 ^ 2) < 1141 / 1000 := by nlinarith [N6_sq, N6_pos]

theorem s15_sq : √15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
theorem s15_pos : 0 < √15 := Real.sqrt_pos.mpr (by norm_num)
theorem s15_lo : 38729 / 10000 < √15 := by nlinarith [s15_sq, s15_pos]
theorem s15_hi : √15 < 38730 / 10000 := by nlinarith [s15_sq, s15_pos]

theorem R6_pos : 0 < √(1 + u6 ^ 2) := Real.sqrt_pos.mpr (by positivity)
theorem R6_sq : √(1 + u6 ^ 2) ^ 2 = 1 + u6 ^ 2 := Real.sq_sqrt (by positivity)

/-- `√(W² - 1) = √15 / 2` for `W = √(b² + H²)`. -/
theorem W6_cot : √(√(b6 ^ 2 + H6 ^ 2) ^ 2 - 1) = √15 / 2 := by
  rw [W6_sq, show (19 / 4 : ℝ) - 1 = (√15 / 2) ^ 2 by rw [div_pow, s15_sq]; norm_num]
  exact Real.sqrt_sq (by positivity)

/-- The half-width of the second distinguished wall: `β = π/2 - arctan (√15/2)`. -/
theorem β6_one : arcsin (1 / √(b6 ^ 2 + H6 ^ 2)) = π / 2 - arctan (√15 / 2) := by
  rw [arcsin_inv_eq' W6_gt_one, W6_cot]

/-! ## The deficit -/

theorem sum_β6 : ∑ i, β6 i = arcsin (1 / √(b6 ^ 2 + H6 ^ 2)) + 2 * arctan f6 := by
  rw [Fin.sum_univ_five]
  show 0 + arcsin (1 / √(b6 ^ 2 + H6 ^ 2)) + arctan f6 + arctan f6 + 0 = _
  ring

theorem L6_eq : π / 2 - ∑ i, β6 i = arctan (√15 / 2) - 2 * arctan f6 := by
  rw [sum_β6, β6_one]; ring

/-- `2 arctan f = arctan (20 f / 7)`. -/
theorem two_arctan_f6 : 2 * arctan f6 = arctan (20 * f6 / 7) := by
  have h := Real.arctan_add (x := f6) (y := f6) (by nlinarith [f6_sq])
  rw [← two_mul] at h
  rw [h]
  congr 1
  have : 1 - f6 * f6 = 7 / 10 := by nlinarith [f6_sq]
  rw [this]; ring

/-- The tangent of the deficit. -/
def T6 : ℝ := (√15 / 2 - 20 * f6 / 7) / (1 + √15 / 2 * (20 * f6 / 7))

theorem T6_den_pos : 0 < 1 + √15 / 2 * (20 * f6 / 7) := by
  have := s15_pos; have := f6_pos; positivity

theorem T6_lo : 91 / 1000 < T6 := by
  unfold T6
  rw [lt_div_iff₀ T6_den_pos]
  nlinarith [s15_lo, s15_hi, f6_lo, f6_hi, mul_pos s15_pos f6_pos,
    mul_nonneg (sub_nonneg.mpr s15_hi.le) f6_pos.le,
    mul_nonneg (sub_nonneg.mpr f6_hi.le) (by norm_num : (0 : ℝ) ≤ 38730 / 10000)]

theorem T6_hi : T6 < 94 / 1000 := by
  unfold T6
  rw [div_lt_iff₀ T6_den_pos]
  nlinarith [s15_lo, s15_hi, f6_lo, f6_hi, mul_pos s15_pos f6_pos,
    mul_nonneg (sub_nonneg.mpr s15_lo.le) f6_pos.le,
    mul_nonneg (sub_nonneg.mpr f6_lo.le) (by norm_num : (0 : ℝ) ≤ 38729 / 10000)]

/-- `arctan a - arctan c = arctan ((a - c) / (1 + a c))` when `1 + a c > 0` and the sum formula
applies to `c` and the quotient. -/
theorem arctan_sub_eq' {a c : ℝ} (hac : 0 < 1 + a * c)
    (hcT : c * ((a - c) / (1 + a * c)) < 1) :
    arctan a - arctan c = arctan ((a - c) / (1 + a * c)) := by
  have hD : 1 + a * c ≠ 0 := hac.ne'
  have hD' : 1 + c * a ≠ 0 := by rwa [mul_comm]
  have hc2 : 0 < 1 + c ^ 2 := by positivity
  have h1 : c + (a - c) / (1 + a * c) = a * ((1 + c ^ 2) / (1 + a * c)) := by
    field_simp; ring
  have h2 : 1 - c * ((a - c) / (1 + a * c)) = (1 + c ^ 2) / (1 + a * c) := by
    field_simp; ring
  have hq : 0 < (1 + c ^ 2) / (1 + a * c) := div_pos hc2 hac
  have hadd := Real.arctan_add hcT
  rw [h1, h2, mul_div_assoc, div_self hq.ne', mul_one] at hadd
  linarith

theorem L6_arctan : π / 2 - ∑ i, β6 i = arctan T6 := by
  rw [L6_eq, two_arctan_f6]
  have hcT : 20 * f6 / 7 * T6 < 1 := by
    have : 20 * f6 / 7 < 2 := by linarith [f6_hi]
    nlinarith [T6_hi, T6_lo]
  exact arctan_sub_eq' T6_den_pos hcT

theorem tan_L6 : tan (π / 2 - ∑ i, β6 i) = T6 := by rw [L6_arctan, Real.tan_arctan]

theorem two_arctan_u6 : 2 * arctan (9 / 200) = arctan (3600 / 39919) := by
  have h := Real.arctan_add (x := 9 / 200) (y := 9 / 200) (by norm_num)
  rw [← two_mul] at h
  rw [h]; norm_num

theorem L6_gt : 2 * arctan (9 / 200) < π / 2 - ∑ i, β6 i := by
  rw [two_arctan_u6, L6_arctan, Real.arctan_lt_arctan_iff]
  linarith [T6_lo]

theorem L6_lt : π / 2 - ∑ i, β6 i < arctan (1 / 8) := by
  rw [L6_arctan, Real.arctan_lt_arctan_iff]
  linarith [T6_hi]

/-! ## The Cauchy–Schwarz exclusion -/

theorem den6 : H6 ^ 2 + b6 ^ 2 / (1 + 2 * f6 ^ 2) = 125 / 32 := by
  rw [H6_sq, f6_sq, b6]; norm_num

theorem cs6_num : 1004 / 1000 < 2 * (f6 + u6) ^ 2 + (32 / 125) * (1 + √15 * u6 / 2) ^ 2 := by
  have hg : 1 + 38729 / 10000 * (9 / 200) / 2 ≤ 1 + √15 * u6 / 2 := by
    rw [u6]; linarith [s15_lo]
  have hg2 := pow_le_pow_left₀ (by norm_num) hg 2
  have hf : 2 * (5477 / 10000 + 9 / 200) ^ 2 ≤ 2 * (f6 + u6) ^ 2 := by
    rw [u6]; nlinarith [f6_lo]
  nlinarith [hg2, hf]

theorem cs6 : 1004 / 1000 <
    2 * (f6 + u6) ^ 2 + (1 + √15 * u6 / 2) ^ 2 / (H6 ^ 2 + b6 ^ 2 / (1 + 2 * f6 ^ 2)) := by
  rw [den6]
  have := cs6_num
  linarith

theorem u6_small : 1 + u6 ^ 2 < 1004 / 1000 := by rw [u6]; norm_num

theorem excl6 (X Y Zj Zk : ℝ) (hs : X ^ 2 + Y ^ 2 + Zj ^ 2 + Zk ^ 2 = 1 + u6 ^ 2) :
    ¬ (f6 * (1 + X) + u6 ≤ Zj ∧ f6 * (1 - X) + u6 ≤ -Zk ∧
      1 + √15 * u6 / 2 ≤ b6 * X - H6 * Y) := by
  rintro ⟨h1, h2, h3⟩
  have hu : u6 = 9 / 200 := rfl
  have hb : b6 = 3 / 2 := rfl
  have hX : X ^ 2 ≤ 1 + u6 ^ 2 := by nlinarith [sq_nonneg Y, sq_nonneg Zj, sq_nonneg Zk]
  have hX2 : X ^ 2 < (1002 / 1000) ^ 2 := by rw [hu] at hX; linarith
  have hXlo : -(1002 / 1000) < X := by nlinarith
  have hXhi : X < 1002 / 1000 := by nlinarith
  have hf0 := f6_pos
  have hf1 := f6_hi
  have hp1 : 0 ≤ f6 * (1 + X) + u6 := by rw [hu]; nlinarith
  have hp2 : 0 ≤ f6 * (1 - X) + u6 := by rw [hu]; nlinarith
  have hZj : (f6 * (1 + X) + u6) ^ 2 ≤ Zj ^ 2 := pow_le_pow_left₀ hp1 h1 2
  have hZk : (f6 * (1 - X) + u6) ^ 2 ≤ Zk ^ 2 := by
    have := pow_le_pow_left₀ hp2 h2 2
    rwa [neg_sq] at this
  have hsum : (f6 * (1 + X) + u6) ^ 2 + (f6 * (1 - X) + u6) ^ 2 =
      2 * (f6 + u6) ^ 2 + 3 / 5 * X ^ 2 := by
    linear_combination (2 * X ^ 2) * f6_sq
  have hg0 : 0 ≤ 1 + √15 * u6 / 2 := by rw [hu]; have := s15_pos; positivity
  have hbH : (1 + √15 * u6 / 2) ^ 2 ≤ (b6 * X - H6 * Y) ^ 2 := pow_le_pow_left₀ hg0 h3 2
  have hCS : 8 / 5 * (b6 * X - H6 * Y) ^ 2 ≤ 25 / 4 * (8 / 5 * X ^ 2 + Y ^ 2) := by
    rw [hb]
    nlinarith [sq_nonneg (8 / 5 * H6 * X + 3 / 2 * Y), H6_sq]
  have hnum := cs6_num
  have hsmall := u6_small
  nlinarith [hs, hZj, hZk, hsum, hCS, hbH, hnum, hsmall]

end FiveZones.Coverage.Disc
