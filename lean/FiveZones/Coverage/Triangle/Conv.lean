/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Class.Converse
public import FiveZones.Coverage.Triangle.Common
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-! # Coverage, group Triangle: the converse of Proposition 2.2, sections and live corner

The horizontal witness `s T_h = (s / sin A_h)(sin A_k n_j + sin A_j n_k)` has coordinates
`(0, 0, Y₁, Y₂)` with `(Y₁, Y₂)` the `cY1, cY2` of `Class.Converse`. With `q_h` the barycentric
weight `z_h sin A_h / Σ z_l sin A_l` of the circumcentre, the horizontal reading of `s T_h` on wall
`h` is `1 - 1/q_h` (`cvr_q`), and `Class.Yh` (that reading is below `-1`) gives `q_h < 1/2`.

* `cov_conv_sections_proved`: at each section `(σ, τ)` the point `x_στ + ρ s T_h` has the readings
  of the paper and norm one (`sec_point`).
* `cov_conv_corner_proved`: `x₁₁ - (1 + 2α) s T_h` (`corner_point`). -/

@[expose] public section
noncomputable section
namespace FiveZones.Coverage.Triangle

open Real Set SphericalZones FiveZones FiveZones.Class
open scoped RealInnerProductSpace BigOperators

/-! ## Corners -/

/-- `Corner` is symmetric in its last two indices. -/
theorem corner_swap {p : Params} {h j k : Fin 3} (c : Corner p h j k) : Corner p h k j :=
  ⟨c.hk, c.hj, c.jk.symm, c.T2, c.T1, by linear_combination c.T3, by linear_combination c.T4,
    by linear_combination c.gjk, c.ghk, c.ghj⟩

/-- Every ordering of three distinct indices is a corner of the reference triangle. -/
theorem corner_any {p : Params} (hs : p.A 0 + p.A 1 + p.A 2 = π) {h j k : Fin 3} (hhj : h ≠ j)
    (hhk : h ≠ k) (hjk : j ≠ k) : Corner p h j k := by
  rcases perm3 h j k hhj hhk hjk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact corner0 hs
  · exact corner_swap (corner0 hs)
  · exact corner1 hs
  · exact corner_swap (corner1 hs)
  · exact corner2 hs
  · exact corner_swap (corner2 hs)

/-! ## The horizontal witness and the weights `q_h` -/

/-- The barycentric weight of the circumcentre at vertex `m`. -/
def qw (p : Params) (m : Fin 3) : ℝ := p.z m * sin (p.A m) / ∑ l, p.z l * sin (p.A l)

theorem sub4 (a0 a1 a2 a3 b0 b1 b2 b3 : ℝ) :
    (!₂[a0, a1, a2, a3] : Vec 4) - !₂[b0, b1, b2, b3] = !₂[a0 - b0, a1 - b1, a2 - b2, a3 - b3] := by
  ext i; fin_cases i <;> simp

/-- `s T_h` in coordinates. -/
theorem sT_eq (p : Params) (h j k : Fin 3) :
    (p.s / sin (p.A h)) • (sin (p.A k) • (!₂[0, 0, p.n₁ j, p.n₂ j] : Vec 4) +
      sin (p.A j) • !₂[0, 0, p.n₁ k, p.n₂ k]) = !₂[0, 0, cY1 p h j k, cY2 p h j k] := by
  rw [smul4, smul4, add4, smul4]
  unfold cY1 cY2
  refine vec4_eq ?_ ?_ ?_ ?_ <;> ring

/-- The horizontal reading `w_m · X` of a horizontal vector `X = (0, 0, Y₁, Y₂)`. -/
theorem w_inner (p : Params) (m : Fin 3) (Y1 Y2 : ℝ) :
    ⟪(p.s * p.z m)⁻¹ • (!₂[0, 0, p.n₁ m, p.n₂ m] : Vec 4), !₂[0, 0, Y1, Y2]⟫ = cvr p m Y1 Y2 := by
  rw [real_inner_smul_left, inner4]
  unfold cvr
  ring

theorem qw_pos {p : Params} (F : FamFacts p) (m : Fin 3) : 0 < qw p m := by
  have hw : ∀ l, 0 < p.z l * sin (p.A l) := fun l => mul_pos (F.z_pos l) (F.sin_pos l)
  unfold qw
  rw [Fin.sum_univ_three]
  exact div_pos (hw m) (by linarith [hw 0, hw 1, hw 2])

/-- **The reading of `s T_h` on wall `h`** is `1 - 1/q_h`. -/
theorem cvr_q {p : Params} (F : FamFacts p) {h j k : Fin 3} (c : Corner p h j k) :
    cvr p h (cY1 p h j k) (cY2 p h j k) = 1 - 1 / qw p h := by
  have hzh := (F.z_pos h).ne'
  have hsh := (F.sin_pos h).ne'
  rw [cvr_Y F, c.ghj, c.ghk]
  unfold qw
  rw [sum_fin3 (fun l => p.z l * sin (p.A l)) c.hj c.hk c.jk, one_div_div]
  field_simp
  ring

/-- `q_h < 1/2`: the circumcentre is strictly inside. -/
theorem qw_lt {p : Params} (F : FamFacts p) {h j k : Fin 3} (c : Corner p h j k) :
    qw p h < 1 / 2 := by
  have h1 := Yh F c
  rw [cvr_q F c] at h1
  have hq := qw_pos F h
  have h2 : 2 < 1 / qw p h := by linarith
  rw [lt_div_iff₀ hq] at h2
  linarith

theorem inv_H0 {p : Params} (F : FamFacts p) : p.H0⁻¹ = p.invH0sq * p.H0 :=
  (eq_inv_of_mul_eq_one_left (by linear_combination F.hP)).symm

theorem inv_H {p : Params} (F : FamFacts p) : p.H⁻¹ = (1 - p.t) * p.H :=
  (eq_inv_of_mul_eq_one_left (by linear_combination F.hH)).symm

/-! ## The section witnesses -/

/-- **One section witness** `x_στ + ρ s T_h`. -/
theorem sec_point {p : Params} (hp : p.Admissible) {h j k : Fin 3} (c : Corner p h j k) (σ τ : ℝ)
    (hN : (σ + τ) ^ 2 * p.invH0sq + (1 - p.t) * ((σ - τ) / 2 - p.δ * (σ + τ)) ^ 2 +
      (1 + p.α * (σ + τ)) ^ 2 * p.t = 1) (hst : 0 ≤ σ + τ) (X : Vec 4)
    (hX : X = !₂[(σ + τ) / p.H0, ((σ - τ) / 2 - p.δ * (σ + τ)) / p.H, 0, 0] +
      (1 + p.α * (σ + τ)) • !₂[0, 0, cY1 p h j k, cY2 p h j k]) :
    ‖X‖ = 1 ∧ ⟪p.scaledPole 0, X⟫ = σ ∧ ⟪p.scaledPole 1, X⟫ = τ ∧
      ⟪p.scaledPole (hw j), X⟫ = 1 ∧ ⟪p.scaledPole (hw k), X⟫ = 1 ∧
      ⟪p.scaledPole (hw h), X⟫ = 1 - (1 + p.α * (σ + τ)) / qw p h ∧
      1 - (1 + p.α * (σ + τ)) / qw p h < -1 := by
  have F := famFacts hp
  have hP := F.hP
  have hH := F.hH
  have hYn := Y_norm F c
  have hq := qw_pos F h
  have hq2 := qw_lt F c
  have hX' : X = !₂[(σ + τ) * (p.invH0sq * p.H0),
      ((σ - τ) / 2 - p.δ * (σ + τ)) * ((1 - p.t) * p.H),
      (1 + p.α * (σ + τ)) * cY1 p h j k, (1 + p.α * (σ + τ)) * cY2 p h j k] := by
    rw [hX, smul4, add4, div_eq_mul_inv, div_eq_mul_inv, inv_H0 F, inv_H F]
    refine vec4_eq ?_ ?_ ?_ ?_ <;> ring
  rw [hX']
  refine ⟨norm_one_of_inner ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [inner4]
    linear_combination hN + ((σ + τ) ^ 2 * p.invH0sq) * hP +
      (((σ - τ) / 2 - p.δ * (σ + τ)) ^ 2 * (1 - p.t)) * hH + (1 + p.α * (σ + τ)) ^ 2 * hYn
  · rw [rd0]
    linear_combination ((1 / 2 + p.δ) * (σ + τ)) * hP + ((σ - τ) / 2 - p.δ * (σ + τ)) * hH
  · rw [rd1]
    linear_combination ((1 / 2 - p.δ) * (σ + τ)) * hP - ((σ - τ) / 2 - p.δ * (σ + τ)) * hH
  · rw [rdh, cvr_smul, Yj F c]
    linear_combination (-(p.α * (σ + τ))) * hP
  · rw [rdh, cvr_smul, Yk F c]
    linear_combination (-(p.α * (σ + τ))) * hP
  · rw [rdh, cvr_smul, cvr_q F c]
    linear_combination (-(p.α * (σ + τ))) * hP
  · have hρ : 1 ≤ 1 + p.α * (σ + τ) := by nlinarith [F.S.α_pos]
    have h2 : 2 < (1 + p.α * (σ + τ)) / qw p h := by
      rw [lt_div_iff₀ hq]; linarith
    linarith

theorem cov_conv_sections_proved (p : Params) (hp : p.Admissible) (h j k : Fin 3)
    (hhj : h ≠ j) (hhk : h ≠ k) (hjk : j ≠ k) :
    let q : Fin 3 → ℝ := fun m => p.z m * sin (p.A m) / ∑ l, p.z l * sin (p.A l)
    let n : Fin 3 → Vec 4 := fun m => !₂[0, 0, p.n₁ m, p.n₂ m]
    let w : Fin 3 → Vec 4 := fun m => (p.s * p.z m)⁻¹ • n m
    let sT : Vec 4 := (p.s / sin (p.A h)) • (sin (p.A k) • n j + sin (p.A j) • n k)
    let x : ℝ → ℝ → Vec 4 := fun σ τ =>
      !₂[(σ + τ) / p.H0, ((σ - τ) / 2 - p.δ * (σ + τ)) / p.H, 0, 0]
    0 < q h ∧ q h < 1 / 2 ∧ ⟪w h, sT⟫ = 1 - 1 / q h ∧ ⟪w j, sT⟫ = 1 ∧ ⟪w k, sT⟫ = 1 ∧
    ∀ στ ∈ ({(1, 1), (-1, 1), (1, -1)} : Set (ℝ × ℝ)),
      ‖x στ.1 στ.2 + (1 + p.α * (στ.1 + στ.2)) • sT‖ = 1 ∧
      ⟪p.scaledPole 0, x στ.1 στ.2 + (1 + p.α * (στ.1 + στ.2)) • sT⟫ = στ.1 ∧
      ⟪p.scaledPole 1, x στ.1 στ.2 + (1 + p.α * (στ.1 + στ.2)) • sT⟫ = στ.2 ∧
      ⟪p.scaledPole (hw j), x στ.1 στ.2 + (1 + p.α * (στ.1 + στ.2)) • sT⟫ = 1 ∧
      ⟪p.scaledPole (hw k), x στ.1 στ.2 + (1 + p.α * (στ.1 + στ.2)) • sT⟫ = 1 ∧
      ⟪p.scaledPole (hw h), x στ.1 στ.2 + (1 + p.α * (στ.1 + στ.2)) • sT⟫ =
        1 - (1 + p.α * (στ.1 + στ.2)) / q h ∧
      1 - (1 + p.α * (στ.1 + στ.2)) / q h < -1 := by
  intro q n w sT x
  have F := famFacts hp
  have c := corner_any hp.A_sum hhj hhk hjk
  have hsT : sT = !₂[0, 0, cY1 p h j k, cY2 p h j k] := sT_eq p h j k
  rw [hsT]
  refine ⟨qw_pos F h, qw_lt F c, ?_, ?_, ?_, ?_⟩
  · exact (w_inner p h _ _).trans (cvr_q F c)
  · exact (w_inner p j _ _).trans (Yj F c)
  · exact (w_inner p k _ _).trans (Yk F c)
  · intro στ hστ
    obtain ⟨σ, τ⟩ := στ
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hστ
    have S := F.S
    have hN : (σ + τ) ^ 2 * p.invH0sq + (1 - p.t) * ((σ - τ) / 2 - p.δ * (σ + τ)) ^ 2 +
        (1 + p.α * (σ + τ)) ^ 2 * p.t = 1 := by
      rcases hστ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · linear_combination S.sec
      · ring
      · ring
    have hst : 0 ≤ σ + τ := by
      rcases hστ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
    exact sec_point hp c σ τ hN hst _ rfl

/-! ## The live corner -/

/-- **The live corner** `x₁₁ - (1 + 2α) s T_h`. -/
theorem corner_point {p : Params} (hp : p.Admissible) {h j k : Fin 3} (c : Corner p h j k)
    (y : Vec 4) (hy : y = !₂[2 / p.H0, -2 * p.δ / p.H, 0, 0] -
      (1 + 2 * p.α) • !₂[0, 0, cY1 p h j k, cY2 p h j k]) :
    ‖y‖ = 1 ∧ ⟪p.scaledPole 0, y⟫ = 1 ∧ ⟪p.scaledPole 1, y⟫ = 1 ∧
      ⟪p.scaledPole (hw j), y⟫ = -1 - 4 * p.α ∧ ⟪p.scaledPole (hw k), y⟫ = -1 - 4 * p.α ∧
      ⟪p.scaledPole (hw h), y⟫ = -2 * p.α + (1 + 2 * p.α) * (1 / qw p h - 1) ∧
      1 < -2 * p.α + (1 + 2 * p.α) * (1 / qw p h - 1) := by
  have F := famFacts hp
  have hP := F.hP
  have hH := F.hH
  have hYn := Y_norm F c
  have hq := qw_pos F h
  have hq2 := qw_lt F c
  have hα := F.S.α_pos
  have hy' : y = !₂[2 * (p.invH0sq * p.H0), -(2 * p.δ) * ((1 - p.t) * p.H),
      -(1 + 2 * p.α) * cY1 p h j k, -(1 + 2 * p.α) * cY2 p h j k] := by
    rw [hy, smul4, sub4, div_eq_mul_inv, div_eq_mul_inv, inv_H0 F, inv_H F]
    refine vec4_eq ?_ ?_ ?_ ?_ <;> ring
  rw [hy']
  refine ⟨norm_one_of_inner ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [inner4]
    linear_combination (4 * p.invH0sq) * hP + (4 * p.δ ^ 2 * (1 - p.t)) * hH +
      (1 + 2 * p.α) ^ 2 * hYn + F.S.sec
  · rw [rd0]
    linear_combination (2 * (1 / 2 + p.δ)) * hP - (2 * p.δ) * hH
  · rw [rd1]
    linear_combination (2 * (1 / 2 - p.δ)) * hP + (2 * p.δ) * hH
  · rw [rdh, cvr_smul, Yj F c]
    linear_combination (-(2 * p.α)) * hP
  · rw [rdh, cvr_smul, Yk F c]
    linear_combination (-(2 * p.α)) * hP
  · rw [rdh, cvr_smul, cvr_q F c]
    linear_combination (-(2 * p.α)) * hP
  · have h2 : 2 < 1 / qw p h := by
      rw [lt_div_iff₀ hq]; linarith
    have h3 : 1 + 2 * p.α < (1 + 2 * p.α) * (1 / qw p h - 1) := by
      have := mul_lt_mul_of_pos_left (show (1 : ℝ) < 1 / qw p h - 1 by linarith)
        (show (0 : ℝ) < 1 + 2 * p.α by linarith)
      linarith
    linarith

theorem cov_conv_corner_proved (p : Params) (hp : p.Admissible) (h j k : Fin 3)
    (hhj : h ≠ j) (hhk : h ≠ k) (hjk : j ≠ k) :
    let q : Fin 3 → ℝ := fun m => p.z m * sin (p.A m) / ∑ l, p.z l * sin (p.A l)
    let n : Fin 3 → Vec 4 := fun m => !₂[0, 0, p.n₁ m, p.n₂ m]
    let sT : Vec 4 := (p.s / sin (p.A h)) • (sin (p.A k) • n j + sin (p.A j) • n k)
    let y : Vec 4 := !₂[2 / p.H0, -2 * p.δ / p.H, 0, 0] - (1 + 2 * p.α) • sT
    ‖y‖ = 1 ∧ ⟪p.scaledPole 0, y⟫ = 1 ∧ ⟪p.scaledPole 1, y⟫ = 1 ∧
      ⟪p.scaledPole (hw j), y⟫ = -1 - 4 * p.α ∧ ⟪p.scaledPole (hw k), y⟫ = -1 - 4 * p.α ∧
      ⟪p.scaledPole (hw h), y⟫ = -2 * p.α + (1 + 2 * p.α) * (1 / q h - 1) ∧
      1 < -2 * p.α + (1 + 2 * p.α) * (1 / q h - 1) := by
  intro q n sT y
  have c := corner_any hp.A_sum hhj hhk hjk
  have hsT : sT = !₂[0, 0, cY1 p h j k, cY2 p h j k] := sT_eq p h j k
  have hy : y = !₂[2 / p.H0, -2 * p.δ / p.H, 0, 0] -
      (1 + 2 * p.α) • !₂[0, 0, cY1 p h j k, cY2 p h j k] := by
    rw [← hsT]
  exact corner_point hp c y hy

end FiveZones.Coverage.Triangle
