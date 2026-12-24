/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Widths.Horizontal
public import FiveZones.Widths.Clipped

/-! # Section 3.1: for `α ≥ 7/20` the half-widths alone exceed `π / 2`

With `k_i = cot β_i = √(|v_i|² - 1)` for the two distinguished walls and `F = b(1)`, it suffices
that `k₁ k₂ - 1 ≤ tan F (k₁ + k₂)` (`half_pi_le_arctan_add`), i.e. `D ≤ F`, since then
`β₁ + β₂ + F ≥ π/2` and the horizontal sum exceeds `F`. The clipped branch is `clipped_tan`; the
interior branch is `interior_core` with `x_i = (1/2 ± δ) H₀`, `x₁ + x₂ = 1/α`, `w = t/(1 - t)`. -/

@[expose] public section
noncomputable section
namespace FiveZones

open Real SphericalZones Widths

namespace Params

variable {p : Params}

theorem wd_scaledPole0_norm_sq : ‖p.scaledPole 0‖ ^ 2 = ((1 / 2 + p.δ) * p.H0) ^ 2 + p.H ^ 2 := by
  have c0 : p.scaledPole 0 0 = (1 / 2 + p.δ) * p.H0 := rfl
  have c1 : p.scaledPole 0 1 = p.H := rfl
  have c2 : p.scaledPole 0 2 = 0 := rfl
  have c3 : p.scaledPole 0 3 = 0 := rfl
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, c0, c1, c2, c3]
  ring

theorem wd_scaledPole1_norm_sq : ‖p.scaledPole 1‖ ^ 2 = ((1 / 2 - p.δ) * p.H0) ^ 2 + p.H ^ 2 := by
  have c0 : p.scaledPole 1 0 = (1 / 2 - p.δ) * p.H0 := rfl
  have c1 : p.scaledPole 1 1 = -p.H := rfl
  have c2 : p.scaledPole 1 2 = 0 := rfl
  have c3 : p.scaledPole 1 3 = 0 := rfl
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, c0, c1, c2, c3]
  ring

theorem Admissible.wd_one_lt_H_sq (hp : p.Admissible) : 1 < p.H ^ 2 := by
  have ht := hp.t_pos
  have ht1 := hp.wd_t_lt_one
  rw [hp.wd_H_sq, lt_div_iff₀ (by linarith)]
  linarith

theorem Admissible.wd_H_sq_sub_one (hp : p.Admissible) : p.H ^ 2 - 1 = p.t / (1 - p.t) := by
  have ht1 := hp.wd_t_lt_one
  rw [hp.wd_H_sq, div_sub_one (sub_pos.mpr ht1).ne']
  ring

/-- Clipped branch of `D ≤ F` (Section 3.1). -/
theorem Admissible.wd_tan_bound_clipped (hp : p.Admissible) (hα : 7 / 20 ≤ p.α) (hb : p.t ≤ p.tj) :
    √(‖p.scaledPole 0‖ ^ 2 - 1) * √(‖p.scaledPole 1‖ ^ 2 - 1) - 1
      ≤ p.s / √(1 + (p.t * (p.α * p.H0) ^ 2 - p.t))
        * (√(‖p.scaledPole 0‖ ^ 2 - 1) + √(‖p.scaledPole 1‖ ^ 2 - 1)) := by
  have hα0 := hp.α_pos
  have ht := hp.t_pos
  have ht1 := hp.wd_t_lt_one
  have he := hp.wd_e_pos
  have hCt := hp.wd_C_sub_pos hb
  have hinv : p.invH0sq = p.α ^ 2 * p.t * (p.C - 4 * p.t) / (p.e ^ 2 * (1 - p.t)) := by
    rw [Params.invH0sq, ite_eq_left hb]
  have hδ : p.δ = 1 / 2 - p.α * (1 + 2 * p.α) * p.t / (p.e * (1 - p.t)) := by
    rw [Params.δ, ite_eq_left hb]
  have hX1 : ‖p.scaledPole 0‖ ^ 2 - 1
      = (p.e - p.t) * (p.e - 4 * p.α ^ 2 * p.t) / (p.α ^ 2 * p.t * (p.C - 4 * p.t)) := by
    rw [wd_scaledPole0_norm_sq, mul_pow, hp.wd_H0_sq, hp.wd_H_sq, hinv, hδ]
    exact clip_X1 (a := p.α) (t := p.t) (e := p.e) (D := p.C - 4 * p.t) rfl rfl hα0.ne' ht.ne' he.ne' (sub_pos.mpr ht1).ne' hCt.ne'
  have hX2 : ‖p.scaledPole 1‖ ^ 2 - 1 = 4 * p.t / (p.C - 4 * p.t) := by
    rw [wd_scaledPole1_norm_sq, mul_pow, hp.wd_H0_sq, hp.wd_H_sq, hinv, hδ]
    exact clip_X2 (a := p.α) (t := p.t) (e := p.e) (D := p.C - 4 * p.t) rfl rfl hα0.ne' ht.ne' he.ne' (sub_pos.mpr ht1).ne' hCt.ne'
  have hK : 1 + (p.t * (p.α * p.H0) ^ 2 - p.t)
      = 4 * (1 - p.t) * (p.e - p.t) / (p.C - 4 * p.t) := by
    rw [mul_pow, hp.wd_H0_sq, hinv]
    exact clip_K (a := p.α) (t := p.t) (e := p.e) (D := p.C - 4 * p.t) rfl rfl hα0.ne' ht.ne' he.ne' (sub_pos.mpr ht1).ne' hCt.ne'
  rw [hX1, hX2, hK, show p.s = √p.t from rfl]
  exact clipped_tan (a := p.α) (t := p.t) (e := p.e) (D := p.C - 4 * p.t) rfl rfl hα hp.α_lt ht hb

/-- Interior branch of `D ≤ F` (Section 3.1). -/
theorem Admissible.wd_tan_bound_interior (hp : p.Admissible) (hα : 7 / 20 ≤ p.α)
    (hb : ¬ p.t ≤ p.tj) :
    √(‖p.scaledPole 0‖ ^ 2 - 1) * √(‖p.scaledPole 1‖ ^ 2 - 1) - 1
      ≤ p.s / √(1 + (p.t * (p.α * p.H0) ^ 2 - p.t))
        * (√(‖p.scaledPole 0‖ ^ 2 - 1) + √(‖p.scaledPole 1‖ ^ 2 - 1)) := by
  have hα0 := hp.α_pos
  have hα1 := hp.α_lt
  have ht := hp.t_pos
  have ht1 := hp.wd_t_lt_one
  have h1t : 0 < 1 - p.t := by linarith
  have htm : p.t * (1 + 2 * p.α) ≤ 1 - 2 * p.α := by
    have := hp.t_le
    unfold Params.tm at this
    rwa [le_div_iff₀ (by linarith)] at this
  have hinv : p.invH0sq = p.α ^ 2 := by rw [Params.invH0sq, ite_eq_right hb]
  have hH0 : p.H0 = 1 / p.α := by rw [Params.H0, hinv, Real.sqrt_sq hα0.le]
  have hDd : 0 ≤ (1 - 4 * p.α ^ 2 - (1 + 2 * p.α) ^ 2 * p.t) / (1 - p.t) := by
    apply div_nonneg _ h1t.le
    nlinarith [mul_le_mul_of_nonneg_right htm (by linarith : (0 : ℝ) ≤ 1 + 2 * p.α)]
  have hδsq : p.δ ^ 2 = (1 - 4 * p.α ^ 2 - (1 + 2 * p.α) ^ 2 * p.t) / (1 - p.t) / 4 := by
    rw [Params.δ, ite_eq_right hb, mul_pow, Real.sq_sqrt hDd]
    ring
  have hR : p.s / √(1 + (p.t * (p.α * p.H0) ^ 2 - p.t)) = p.s := by
    rw [hH0, mul_one_div_cancel hα0.ne', one_pow, mul_one, sub_self, add_zero, Real.sqrt_one,
      div_one]
  have hX1 : ‖p.scaledPole 0‖ ^ 2 - 1 = ((1 / 2 + p.δ) * p.H0) ^ 2 + p.t / (1 - p.t) := by
    rw [wd_scaledPole0_norm_sq, ← hp.wd_H_sq_sub_one]
    ring
  have hX2 : ‖p.scaledPole 1‖ ^ 2 - 1 = ((1 / 2 - p.δ) * p.H0) ^ 2 + p.t / (1 - p.t) := by
    rw [wd_scaledPole1_norm_sq, ← hp.wd_H_sq_sub_one]
    ring
  have hS : (1 / 2 + p.δ) * p.H0 + (1 / 2 - p.δ) * p.H0 = 1 / p.α := by
    rw [hH0]
    ring
  have hPP : (1 / 2 + p.δ) * p.H0 * ((1 / 2 - p.δ) * p.H0)
      = (p.α + p.t + p.α * p.t) / (p.α * (1 - p.t)) := by
    have e : (1 / 2 + p.δ) * p.H0 * ((1 / 2 - p.δ) * p.H0) = (1 / 4 - p.δ ^ 2) * p.H0 ^ 2 := by
      ring
    have hα0' : p.α ≠ 0 := hα0.ne'
    have h1t' : 1 - p.t ≠ 0 := h1t.ne'
    rw [e, hδsq, hH0]
    field_simp
    ring
  have Hgen : ∀ x₁ x₂ : ℝ, x₁ + x₂ = 1 / p.α
      → x₁ * x₂ = (p.α + p.t + p.α * p.t) / (p.α * (1 - p.t))
      → ((x₁ ^ 2 + p.t / (1 - p.t)) * (x₂ ^ 2 + p.t / (1 - p.t)) - 1) ^ 2
        ≤ p.s ^ 2 * ((x₁ + x₂) ^ 2 + 4 * (p.t / (1 - p.t)))
          * (x₁ * x₂ + p.t / (1 - p.t) + 1) ^ 2 := by
    intro x₁ x₂ hx hy
    have e1 : (x₁ ^ 2 + p.t / (1 - p.t)) * (x₂ ^ 2 + p.t / (1 - p.t))
        = (x₁ * x₂ - p.t / (1 - p.t)) ^ 2 + p.t / (1 - p.t) * (x₁ + x₂) ^ 2 := by ring
    rw [e1, hx, hy, hp.wd_s_sq]
    exact interior_ineq hα hα1 ht hp.t_le
  rw [hX1, hX2, hR]
  refine interior_core (div_nonneg ht.le h1t.le) wd_s_nonneg ?_ (Hgen _ _ hS hPP)
  rw [hPP]
  positivity

/-- `D ≤ F` in tangent form for `α ≥ 7/20`, both branches. -/
theorem Admissible.wd_tan_bound (hp : p.Admissible) (hα : 7 / 20 ≤ p.α) :
    √(‖p.scaledPole 0‖ ^ 2 - 1) * √(‖p.scaledPole 1‖ ^ 2 - 1) - 1
      ≤ p.s / √(1 + (p.t * (p.α * p.H0) ^ 2 - p.t))
        * (√(‖p.scaledPole 0‖ ^ 2 - 1) + √(‖p.scaledPole 1‖ ^ 2 - 1)) := by
  by_cases hb : p.t ≤ p.tj
  · exact hp.wd_tan_bound_clipped hα hb
  · exact hp.wd_tan_bound_interior hα hb

end Params

open Params in
/-- Section 3.1: for `α ≥ 7/20` the half-widths alone exceed `π / 2`. -/
theorem widths_suffice_proved (p : Params) (hp : p.Admissible) (hα : 7 / 20 ≤ p.α) :
    π / 2 < ∑ i, p.width i := by
  have hS := horizontal_sum_gt_proved p hp
  have hH := hp.wd_one_lt_H_sq
  have hN0 : 1 < ‖p.scaledPole 0‖ ^ 2 := by
    rw [wd_scaledPole0_norm_sq]
    nlinarith [sq_nonneg ((1 / 2 + p.δ) * p.H0)]
  have hN1 : 1 < ‖p.scaledPole 1‖ ^ 2 := by
    rw [wd_scaledPole1_norm_sq]
    nlinarith [sq_nonneg ((1 / 2 - p.δ) * p.H0)]
  have hk1 : 0 < √(‖p.scaledPole 0‖ ^ 2 - 1) := Real.sqrt_pos.mpr (by linarith)
  have hk2 : 0 < √(‖p.scaledPole 1‖ ^ 2 - 1) := Real.sqrt_pos.mpr (by linarith)
  have hR0 : 0 ≤ p.s / √(1 + (p.t * (p.α * p.H0) ^ 2 - p.t)) :=
    div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have key := half_pi_le_arctan_add hk1 hk2 hR0 (hp.wd_tan_bound hα)
  have hsum : ∑ i, p.width i = p.width 0 + p.width 1 + ∑ h, p.width (hw h) := by
    rw [Fin.sum_univ_five, Fin.sum_univ_three]
    show _ = p.width 0 + p.width 1 + (p.width 2 + p.width 3 + p.width 4)
    ring
  rw [hsum, wd_width_eq_arctan 0 hN0, wd_width_eq_arctan 1 hN1]
  linarith

end FiveZones
