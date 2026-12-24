/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Coverage.EqC.Base

/-! # Coverage EqC: the rows, (S3) and (S5) of Section 4.3

On `t_j ≤ t ≤ 1/2`: the row data `2/3 ≤ E ≤ 1`, `1 ≤ b < 1.536`, `cos U = 1/√N`, `I = b/N`,
`m = s`, `K = 0`, `c < 0.613`, `s tan U < 1.30`; inequality (S3); and the wall-1 test (S5), which
after dividing by `cos r/(α|v₁|)` is `α + ρ α c₁ < M₁ (1 + ρ c₂)` with `ρ = tan r` and
`α c₁ = √((1 - αb)² + α² E)`. -/

@[expose] public section
noncomputable section
namespace FiveZones
namespace Coverage
namespace EqC

open Real Set SphericalZones FiveZones.Equal
open scoped RealInnerProductSpace

theorem lt_iff_of_sub_eq {A B C D k : ℝ} (hk : 0 < k) (h : B - A = k * (D - C)) :
    A < B ↔ C < D := by
  constructor
  · intro h1
    by_contra h2
    have : k * (D - C) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hk.le (by linarith [not_lt.mp h2])
    linarith
  · intro h1
    have : 0 < k * (D - C) := mul_pos hk (by linarith)
    linarith

theorem pole10 (p : Params) : p.pole 1 0 = ‖p.scaledPole 1‖⁻¹ * cb p := by
  unfold Params.pole
  rw [PiLp.smul_apply, smul_eq_mul]
  congr 1

theorem inner01 (p : Params) : ⟪p.scaledPole 0, p.scaledPole 1⟫ = ca p * cb p - p.H ^ 2 := by
  rw [scaledPole_zero, scaledPole_one, inner_vec4]; ring

theorem bilinear43 : ∀ α ∈ Icc (0 : ℝ) (1 / 10), ∀ y ∈ Icc (0 : ℝ) (1 / 4),
    α + 708 / 1000 * y < (1 + α) * (1 + 81 / 100 * y) / (456 / 100) := by
  intro α hα y hy
  rw [lt_div_iff₀ (by norm_num)]
  nlinarith [mul_nonneg hα.1 hy.1, hα.2, hy.2]

namespace InterW

variable {p : Params} (A : InterW p)
include A

theorem root_formula :
    cb p = (1 - √(1 - 4 * p.α * (fE p + p.α * (1 + 2 * fE p)))) / (2 * p.α) := by
  have h := b_id A
  have hab := αb_le A
  have ha := A.α0
  have hD : 1 - 4 * p.α * (fE p + p.α * (1 + 2 * fE p)) = (1 - 2 * p.α * cb p) ^ 2 := by
    linear_combination (-4 * p.α) * h
  rw [hD, Real.sqrt_sq (by linarith), eq_div_iff (by positivity)]
  ring

theorem sH : p.s * p.α * p.H0 = p.s := by
  rw [H0_eq A, mul_assoc, mul_one_div_cancel A.α0.ne', mul_one]

theorem rows_all : 2 / 3 ≤ fE p ∧ fE p ≤ 1 ∧ 1 ≤ cb p ∧ cb p < 1536 / 1000 ∧
    cb p = fE p + p.α * (1 + 2 * fE p + cb p ^ 2) ∧
    cb p = (1 - √(1 - 4 * p.α * (fE p + p.α * (1 + 2 * fE p)))) / (2 * p.α) ∧
    cos (π / 2 - p.width 1) = 1 / √(cb p ^ 2 + 1 + fE p) ∧
    (p.s * p.α * p.H0) * (p.pole 1 0 / p.s) * cos (π / 2 - p.width 1) =
      cb p / (cb p ^ 2 + 1 + fE p) ∧
    p.s * p.α * p.H0 = p.s ∧ p.t * (p.α * p.H0) ^ 2 - p.t = 0 ∧
    cos (π / 2 - p.width 1) < 613 / 1000 ∧ p.s * tan (π / 2 - p.width 1) < 130 / 100 := by
  have hN := N_pos A
  have hsN : 0 < √(cb p ^ 2 + 1 + fE p) := Real.sqrt_pos.2 hN
  have hs := s_pos p (t0 A)
  refine ⟨E_lo A, E_hi A, b_ge_one A, b_lt A, by linear_combination (-1 : ℝ) * b_id A,
    root_formula A, cosU A, ?_, sH A, ?_, ?_, ?_⟩
  · rw [sH A, pole10, norm1_eq A, cosU A]
    have hw : √(cb p ^ 2 + 1 + fE p) * √(cb p ^ 2 + 1 + fE p) = cb p ^ 2 + 1 + fE p :=
      Real.mul_self_sqrt hN.le
    calc p.s * ((√(cb p ^ 2 + 1 + fE p))⁻¹ * cb p / p.s) * (1 / √(cb p ^ 2 + 1 + fE p))
        = cb p / (√(cb p ^ 2 + 1 + fE p) * √(cb p ^ 2 + 1 + fE p)) := by field_simp
      _ = cb p / (cb p ^ 2 + 1 + fE p) := by rw [hw]
  · rw [H0_eq A, mul_one_div_cancel A.α0.ne']; ring
  · rw [cosU A, div_lt_iff₀ hsN]
    have h83 : 8 / 3 ≤ cb p ^ 2 + 1 + fE p := by nlinarith [b_ge_one A, E_lo A]
    have : (16316 / 10000 : ℝ) ≤ √(cb p ^ 2 + 1 + fE p) := Real.le_sqrt_of_sq_le (by nlinarith)
    nlinarith
  · apply lt_of_pow_lt_pow_left₀ 2 (by norm_num)
    rw [s_tanU_sq A]
    have hb := b_lt A
    have hb1 := b_ge_one A
    have hE := E_hi A
    have hE0 := (E_pos A).le
    have ht := A.th
    have ht0 := t0 A
    have hb2 : cb p ^ 2 < (1536 / 1000) ^ 2 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.2 ht) (show 0 ≤ cb p ^ 2 + fE p by positivity)]

theorem sq_eq : √((1 - p.α * cb p) ^ 2 + p.α ^ 2 * fE p) = p.α * fc1 p := by
  have h1 : 1 - p.α * cb p = p.α * ca p := by linear_combination (-1 : ℝ) * hsum A
  rw [h1, show (p.α * ca p) ^ 2 + p.α ^ 2 * fE p = p.α ^ 2 * (ca p ^ 2 + fE p) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq A.α0.le]
  rfl

theorem g_eq : ⟪p.pole 0, p.pole 1⟫ =
    (fE p * (1 + p.α) / p.α) / (‖p.scaledPole 0‖ * ‖p.scaledPole 1‖) := by
  unfold Params.pole
  rw [real_inner_smul_left, real_inner_smul_right, inner01, cacb A]
  ring

theorem wall1_iff (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < π / 2) :
    sin (p.width 0 + r) < ⟪p.pole 0, p.pole 1⟫ * cos (π / 2 - p.width 1 - r) ↔
      p.α + tan r / p.s * p.s * √((1 - p.α * cb p) ^ 2 + p.α ^ 2 * fE p) <
        (1 + p.α) * fE p / (cb p ^ 2 + 1 + fE p) *
          (1 + tan r / p.s * p.s * tan (π / 2 - p.width 1)) := by
  have hw1g := norm0_gt A
  have hw2g := norm1_gt A
  have hw1 : 0 < ‖p.scaledPole 0‖ := by linarith
  have hw2 : 0 < ‖p.scaledPole 1‖ := by linarith
  have hcr : 0 < cos r := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hr1⟩
  have hs := s_pos p (t0 A)
  have ha := A.α0
  have hN : cb p ^ 2 + 1 + fE p = ‖p.scaledPole 1‖ ^ 2 := (norm1_sq A).symm
  have hsin0 : sin (p.width 0) = 1 / ‖p.scaledPole 0‖ := by
    show sin (arcsin (1 / ‖p.scaledPole 0‖)) = 1 / ‖p.scaledPole 0‖
    have : 0 < 1 / ‖p.scaledPole 0‖ := by positivity
    exact sin_arcsin (by linarith) ((div_le_one hw1).2 hw1g.le)
  have hcos0 : cos (p.width 0) = fc1 p / ‖p.scaledPole 0‖ := by
    show cos (arcsin (1 / ‖p.scaledPole 0‖)) = fc1 p / ‖p.scaledPole 0‖
    rw [cos_arcsin, sqrt_one_sub_inv_sq hw1g, normsq0 p (tlt A)]
    rfl
  have hcosU : cos (π / 2 - p.width 1) = 1 / ‖p.scaledPole 1‖ := by rw [cosU A, norm1_eq A]
  have hsinU : sin (π / 2 - p.width 1) = fc2 p / ‖p.scaledPole 1‖ := by
    rw [sinU A, norm1_eq A]
  rw [sin_add, cos_sub, hsin0, hcos0, hcosU, hsinU, g_eq A, sq_eq A, tanU A,
    tan_eq_sin_div_cos, hN]
  apply lt_iff_of_sub_eq (k := cos r / (p.α * ‖p.scaledPole 0‖)) (by positivity)
  field_simp

theorem b_frac : cb p = (fE p + p.α * (1 + 2 * fE p)) / (1 - p.α * cb p) := by
  have hab := αb_le A
  rw [eq_div_iff (by linarith)]
  linear_combination (-1 : ℝ) * b_id A

theorem bE_lt : cb p / fE p < 135 / 100 / (846 / 1000) := by
  have hE := E_pos A
  have hElo := E_lo A
  have hb1 := b_ge_one A
  have hαb := αb_lt A
  have ha1 := A.α1
  have ha := A.α0
  rw [div_lt_div_iff₀ hE (by norm_num)]
  have hb1E : cb p * (1 - p.α * cb p) = fE p + p.α * (1 + 2 * fE p) := by
    linear_combination (-1 : ℝ) * b_id A
  have h1 : fE p + p.α * (1 + 2 * fE p) ≤ 135 / 100 * fE p := by
    nlinarith [mul_le_mul_of_nonneg_right ha1 hE.le]
  have h2 : cb p * (846 / 1000) < cb p * (1 - p.α * cb p) := by
    nlinarith [mul_pos (show (0 : ℝ) < 154 / 1000 - p.α * cb p by linarith)
      (show (0 : ℝ) < cb p by linarith)]
  linarith

theorem b_le_16E : cb p ≤ 160 / 100 * fE p := by
  have h := bE_lt A
  have hE := E_pos A
  rw [div_lt_iff₀ hE] at h
  have : (135 / 100 / (846 / 1000) : ℝ) ≤ 160 / 100 := by norm_num
  nlinarith

theorem NE_le : (cb p ^ 2 + 1 + fE p) / fE p ≤ 256 / 100 * fE p + 1 + 1 / fE p := by
  have hE := E_pos A
  have hb := b_le_16E A
  have hb1 := b_ge_one A
  rw [div_le_iff₀ hE]
  have e : (256 / 100 * fE p + 1 + 1 / fE p) * fE p = 256 / 100 * fE p ^ 2 + fE p + 1 := by
    field_simp
  rw [e]
  have : cb p ^ 2 ≤ 256 / 100 * fE p ^ 2 := by nlinarith
  linarith

theorem NE_456 : 256 / 100 * fE p + 1 + 1 / fE p ≤ 456 / 100 := by
  have hE := E_pos A
  have hE1 := E_hi A
  have hElo := E_lo A
  have : 1 / fE p ≤ 356 / 100 - 256 / 100 * fE p := by
    rw [div_le_iff₀ hE]
    nlinarith [mul_nonneg (sub_nonneg.2 hE1) (show (0 : ℝ) ≤ 256 / 100 * fE p - 1 by linarith)]
  linarith

theorem stanU_gt : 81 / 100 < p.s * tan (π / 2 - p.width 1) := by
  apply lt_of_pow_lt_pow_left₀ 2 (s_tanU_nonneg A)
  rw [s_tanU_sq A]
  have hb1 := b_ge_one A
  have hElo := E_lo A
  have ht := t_lo A
  have h53 : 5 / 3 ≤ cb p ^ 2 + fE p := by nlinarith
  nlinarith [mul_le_mul ht h53 (by norm_num) (t0 A).le]

theorem sq_le_one : √((1 - p.α * cb p) ^ 2 + p.α ^ 2 * fE p) ≤ 1 := by
  have hab := αb_le A
  have hb1 := b_ge_one A
  have hEb := E_le_b A
  have ha := A.α0
  have ha1 := A.α1
  have hab0 : 0 ≤ p.α * cb p := by positivity
  apply (Real.sqrt_le_left zero_le_one).2
  nlinarith [mul_le_mul_of_nonneg_left hab hab0, mul_le_mul_of_nonneg_left hEb (sq_nonneg p.α),
    mul_le_mul_of_nonneg_right ha1 hab0]

theorem S5_final : ∀ y ∈ Icc (0 : ℝ) (1 / 4),
    p.α + y * p.s * √((1 - p.α * cb p) ^ 2 + p.α ^ 2 * fE p) <
      (1 + p.α) * fE p / (cb p ^ 2 + 1 + fE p) * (1 + y * p.s * tan (π / 2 - p.width 1)) := by
  intro y hy
  have hy0 := hy.1
  have hE := E_pos A
  have hN := N_pos A
  have ha := A.α0
  have hsq1 := sq_le_one A
  have hsq0 : 0 ≤ √((1 - p.α * cb p) ^ 2 + p.α ^ 2 * fE p) := Real.sqrt_nonneg _
  have hs0 : 0 ≤ p.s := Real.sqrt_nonneg _
  have hs708 : p.s < 708 / 1000 := (Real.sqrt_lt' (by norm_num)).2 (by nlinarith [A.th])
  have hg := stanU_gt A
  have hNE : cb p ^ 2 + 1 + fE p ≤ 456 / 100 * fE p := by
    have := (NE_le A).trans (NE_456 A)
    rwa [div_le_iff₀ hE] at this
  have hM : (1 + p.α) / (456 / 100) ≤ (1 + p.α) * fE p / (cb p ^ 2 + 1 + fE p) := by
    rw [div_le_div_iff₀ (by norm_num) hN]
    nlinarith
  have hL : p.α + y * p.s * √((1 - p.α * cb p) ^ 2 + p.α ^ 2 * fE p) ≤ p.α + 708 / 1000 * y := by
    have : p.s * √((1 - p.α * cb p) ^ 2 + p.α ^ 2 * fE p) ≤ 708 / 1000 := by
      nlinarith [mul_le_mul_of_nonneg_left hsq1 hs0]
    nlinarith [mul_le_mul_of_nonneg_left this hy0]
  have hR : (1 + p.α) / (456 / 100) * (1 + 81 / 100 * y) ≤
      (1 + p.α) * fE p / (cb p ^ 2 + 1 + fE p) * (1 + y * p.s * tan (π / 2 - p.width 1)) := by
    apply mul_le_mul hM _ (by positivity) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hg.le hy0]
  have hB := bilinear43 p.α ⟨ha.le, A.α1⟩ y hy
  have e : (1 + p.α) * (1 + 81 / 100 * y) / (456 / 100) =
      (1 + p.α) / (456 / 100) * (1 + 81 / 100 * y) := by ring
  linarith

end InterW

/-- Section 4.3, interior branch through `t = 1/2`: the rows. -/
theorem cov_eq43_rows_proved (p : Params) (hp : p.Admissible) (hα : p.α ≤ 1 / 10)
    (h1 : p.tj ≤ p.t) (h2 : p.t ≤ 1 / 2) :
    let b := (1 / 2 - p.δ) * p.H0
    let E := p.t / (1 - p.t)
    let N := b ^ 2 + 1 + E
    let U := π / 2 - p.width 1
    2 / 3 ≤ E ∧ E ≤ 1 ∧ 1 ≤ b ∧ b < 1536 / 1000 ∧
    b = E + p.α * (1 + 2 * E + b ^ 2) ∧
    b = (1 - √(1 - 4 * p.α * (E + p.α * (1 + 2 * E)))) / (2 * p.α) ∧
    cos U = 1 / √N ∧ (p.s * p.α * p.H0) * (p.pole 1 0 / p.s) * cos U = b / N ∧
    p.s * p.α * p.H0 = p.s ∧ p.t * (p.α * p.H0) ^ 2 - p.t = 0 ∧
    cos U < 613 / 1000 ∧ p.s * tan U < 130 / 100 :=
  (interW_of p hp hα h1 h2).rows_all

/-- Section 4.3, (S3). -/
theorem cov_eq43_S3_proved (p : Params) (hp : p.Admissible) (hα : p.α ≤ 1 / 10)
    (h1 : p.tj ≤ p.t) (h2 : p.t ≤ 1 / 2) :
    π / 2 - p.width 1 - p.width 0 ≤ arctan (p.s / (1 - p.t)) :=
  (interW_of p hp hα h1 h2).S3

/-- Section 4.3, (S5). -/
theorem cov_eq43_S5_proved (p : Params) (hp : p.Admissible) (hα : p.α ≤ 1 / 10)
    (h1 : p.tj ≤ p.t) (h2 : p.t ≤ 1 / 2) :
    let b := (1 / 2 - p.δ) * p.H0
    let E := p.t / (1 - p.t)
    let N := b ^ 2 + 1 + E
    let U := π / 2 - p.width 1
    let M₁ := (1 + p.α) * E / N
    let g := ⟪p.pole 0, p.pole 1⟫
    let sq := √((1 - p.α * b) ^ 2 + p.α ^ 2 * E)
    ⟪p.scaledPole 0, p.scaledPole 1⟫ = E * (1 + p.α) / p.α ∧
    (∀ r, 0 ≤ r → r < π / 2 →
      (sin (p.width 0 + r) < g * cos (U - r) ↔
        p.α + tan r / p.s * p.s * sq < M₁ * (1 + tan r / p.s * p.s * tan U))) ∧
    b = (E + p.α * (1 + 2 * E)) / (1 - p.α * b) ∧
    b / E < 135 / 100 / (846 / 1000) ∧ (135 / 100 : ℝ) / (846 / 1000) < 160 / 100 ∧
    N / E ≤ 256 / 100 * E + 1 + 1 / E ∧ 256 / 100 * E + 1 + 1 / E ≤ 456 / 100 ∧
    81 / 100 < p.s * tan U ∧ sq ≤ 1 ∧
    (∀ α ∈ Icc (0 : ℝ) (1 / 10), ∀ y ∈ Icc (0 : ℝ) (1 / 4),
      α + 708 / 1000 * y < (1 + α) * (1 + 81 / 100 * y) / (456 / 100)) ∧
    ∀ y ∈ Icc (0 : ℝ) (1 / 4), p.α + y * p.s * sq < M₁ * (1 + y * p.s * tan U) := by
  have A := interW_of p hp hα h1 h2
  intro b E N U M₁ g sq
  exact ⟨by rw [inner01, A.cacb]; rfl, fun r hr0 hr1 => A.wall1_iff r hr0 hr1, A.b_frac, A.bE_lt,
    by norm_num, A.NE_le, A.NE_456, A.stanU_gt, A.sq_le_one, bilinear43, A.S5_final⟩

end EqC
end Coverage
end FiveZones
