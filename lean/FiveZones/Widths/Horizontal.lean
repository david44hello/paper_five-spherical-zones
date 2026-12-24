/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Family
public import FiveZones.Widths.Trig

/-! # Section 3 opening: the horizontal half-width sum exceeds `F = b(1)`

With `c = α H₀` and `M = t c²`, the horizontal half-width of cosine `z` is
`b(z) = arcsin (s z / √(1 + M z²)) = arctan (1 / √(c² + 1/(t z²) - 1))`, and `F = b(1)`.
The tenth-contact equation gives `c² ≥ 1` (`Params.Admissible.wd_one_le_cH_sq`). With `x_h = π/2 - A_h` and
`λ_h = 2 x_h / π` (so `∑ λ_h = 1`), Jordan's inequality gives `z_h = sin x_h > λ_h`, and the chord
bound of the concave `arctan` gives `b(λ) ≥ λ F`. Hence `b(z_h) > λ_h F` and the sum exceeds `F`. -/

@[expose] public section
noncomputable section
namespace FiveZones

open Real SphericalZones Widths

namespace Params

variable {p : Params}

theorem Admissible.wd_e_pos (hp : p.Admissible) : 0 < p.e := by
  have := hp.α_lt
  unfold Params.e
  linarith

theorem Admissible.wd_t_lt_one (hp : p.Admissible) : p.t < 1 := by
  have h1 := hp.α_pos
  have h2 := hp.t_le
  have : p.tm < 1 := by
    unfold Params.tm
    rw [div_lt_one (by linarith)]
    linarith
  linarith

theorem Admissible.wd_s_sq (hp : p.Admissible) : p.s ^ 2 = p.t := Real.sq_sqrt hp.t_pos.le

theorem wd_s_nonneg : 0 ≤ p.s := Real.sqrt_nonneg _

theorem Admissible.wd_H_sq (hp : p.Admissible) : p.H ^ 2 = 1 / (1 - p.t) := by
  have := hp.wd_t_lt_one
  unfold Params.H
  rw [div_pow, one_pow, Real.sq_sqrt (by linarith)]

/-- On the clipped branch `C - 4 t ≥ e (2 - e) > 0`. -/
theorem Admissible.wd_C_sub_pos (hp : p.Admissible) (hb : p.t ≤ p.tj) : 0 < p.C - 4 * p.t := by
  have he := hp.wd_e_pos
  have he1 : p.e < 1 := by unfold Params.e; linarith [hp.α_pos]
  unfold Params.tj at hb
  unfold Params.C
  nlinarith

theorem Admissible.wd_invH0sq_pos (hp : p.Admissible) : 0 < p.invH0sq := by
  unfold Params.invH0sq
  split_ifs with hb
  · have hC := hp.wd_C_sub_pos hb
    have he := hp.wd_e_pos
    have ht1 := hp.wd_t_lt_one
    have ht := hp.t_pos
    have hα := hp.α_pos
    exact div_pos (mul_pos (mul_pos (pow_pos hα 2) ht) hC) (mul_pos (pow_pos he 2) (by linarith))
  · exact pow_pos hp.α_pos 2

/-- `H₀⁻² ≤ α²`: on the clipped branch the difference is `α² (e - 2t)² / (e² (1 - t))`. -/
theorem Admissible.wd_invH0sq_le (hp : p.Admissible) : p.invH0sq ≤ p.α ^ 2 := by
  unfold Params.invH0sq
  split_ifs with hb
  · have he := hp.wd_e_pos
    have ht1 := hp.wd_t_lt_one
    rw [div_le_iff₀ (mul_pos (pow_pos he 2) (by linarith))]
    unfold Params.C
    nlinarith [mul_nonneg (sq_nonneg p.α) (sq_nonneg (p.e - 2 * p.t))]
  · exact le_rfl

theorem Admissible.wd_H0_sq (hp : p.Admissible) : p.H0 ^ 2 = 1 / p.invH0sq := by
  unfold Params.H0
  rw [div_pow, one_pow, Real.sq_sqrt hp.wd_invH0sq_pos.le]

/-- The tenth-contact consequence `c² = (α H₀)² ≥ 1`, i.e. `κ = t c² - t ≥ 0` (Section 3). -/
theorem Admissible.wd_one_le_cH_sq (hp : p.Admissible) : 1 ≤ (p.α * p.H0) ^ 2 := by
  rw [mul_pow, hp.wd_H0_sq, mul_one_div, le_div_iff₀ hp.wd_invH0sq_pos, one_mul]
  exact hp.wd_invH0sq_le

theorem Admissible.wd_z_pos (hp : p.Admissible) (h : Fin 3) : 0 < p.z h :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [hp.A_pos h, Real.pi_pos], hp.A_lt h⟩

theorem wd_n_sq (h : Fin 3) : p.n₁ h ^ 2 + p.n₂ h ^ 2 = 1 := by
  fin_cases h <;> simp [Params.n₁, Params.n₂, Real.cos_sq_add_sin_sq]

theorem Admissible.wd_horizPole_norm_sq (hp : p.Admissible) (h : Fin 3) :
    ‖p.horizPole h‖ ^ 2 = (p.α * p.H0) ^ 2 + 1 / (p.t * p.z h ^ 2) := by
  have c0 : p.horizPole h 0 = -(p.α * p.H0) := rfl
  have c1 : p.horizPole h 1 = 0 := rfl
  have c2 : p.horizPole h 2 = p.n₁ h / (p.s * p.z h) := rfl
  have c3 : p.horizPole h 3 = p.n₂ h / (p.s * p.z h) := rfl
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, c0, c1, c2, c3]
  have key : (p.n₁ h / (p.s * p.z h)) ^ 2 + (p.n₂ h / (p.s * p.z h)) ^ 2
      = 1 / (p.t * p.z h ^ 2) := by
    rw [div_pow, div_pow, ← add_div, wd_n_sq, mul_pow, hp.wd_s_sq]
  linear_combination key

theorem wd_scaledPole_hw (h : Fin 3) : p.scaledPole (hw h) = p.horizPole h := by
  fin_cases h <;> rfl

/-- A half-width in arctangent form: `β = arcsin (1/|v|) = arctan (1/√(|v|² - 1))`. -/
theorem wd_width_eq_arctan (i : Fin 5) (h1 : 1 < ‖p.scaledPole i‖ ^ 2) :
    p.width i = arctan (1 / √(‖p.scaledPole i‖ ^ 2 - 1)) := by
  have e : (1 : ℝ) / ‖p.scaledPole i‖ = 1 / √(‖p.scaledPole i‖ ^ 2) := by
    rw [Real.sqrt_sq (norm_nonneg _)]
  rw [Params.width, e, arcsin_inv_sqrt h1]

/-- The horizontal half-width `b(z_h) = arctan (1 / √(c² + 1/(t z_h²) - 1))`. -/
theorem Admissible.wd_width_hw (hp : p.Admissible) (h : Fin 3) :
    p.width (hw h) = arctan (1 / √((p.α * p.H0) ^ 2 + 1 / (p.t * p.z h ^ 2) - 1)) := by
  have hN : ‖p.scaledPole (hw h)‖ ^ 2 = (p.α * p.H0) ^ 2 + 1 / (p.t * p.z h ^ 2) := by
    rw [wd_scaledPole_hw, hp.wd_horizPole_norm_sq]
  have hc := hp.wd_one_le_cH_sq
  have hpos : 0 < 1 / (p.t * p.z h ^ 2) :=
    div_pos one_pos (mul_pos hp.t_pos (pow_pos (hp.wd_z_pos h) 2))
  rw [wd_width_eq_arctan (hw h) (by rw [hN]; linarith), hN]

end Params

namespace Widths

/-- `z ↦ 1/√(c² + 1/(t z²) - 1)` is strictly increasing on `z > 0` when `c² ≥ 1`. -/
theorem W_lt {c2 t z₁ z₂ : ℝ} (hc : 1 ≤ c2) (ht : 0 < t) (hz1 : 0 < z₁) (hz : z₁ < z₂) :
    1 / √(c2 + 1 / (t * z₁ ^ 2) - 1) < 1 / √(c2 + 1 / (t * z₂ ^ 2) - 1) := by
  have hz2 : 0 < z₂ := by linarith
  have hsq : t * z₁ ^ 2 < t * z₂ ^ 2 := by
    nlinarith [mul_pos (mul_pos ht (add_pos hz1 hz2)) (sub_pos.mpr hz)]
  have hlt : 1 / (t * z₂ ^ 2) < 1 / (t * z₁ ^ 2) :=
    one_div_lt_one_div_of_lt (mul_pos ht (pow_pos hz1 2)) hsq
  have hp2 : 0 < 1 / (t * z₂ ^ 2) := div_pos one_pos (mul_pos ht (pow_pos hz2 2))
  have hpos : 0 < c2 + 1 / (t * z₂ ^ 2) - 1 := by linarith
  apply one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr hpos)
  exact Real.sqrt_lt_sqrt hpos.le (by linarith)

/-- `λ F ≤ b(λ)` before taking `arctan`: `λ s / √(1 + κ) ≤ 1/√(c² + 1/(t λ²) - 1)` for
`0 < λ ≤ 1`, where `κ = t c² - t ≥ 0`. -/
theorem mul_le_W {c2 t lam : ℝ} (hc : 1 ≤ c2) (ht : 0 < t) (hl0 : 0 < lam) (hl1 : lam ≤ 1) :
    lam * (√t / √(1 + (t * c2 - t))) ≤ 1 / √(c2 + 1 / (t * lam ^ 2) - 1) := by
  have hK : 0 < 1 + (t * c2 - t) := by nlinarith
  have hq : 0 < 1 / (t * lam ^ 2) := div_pos one_pos (mul_pos ht (pow_pos hl0 2))
  have hY : 0 < c2 + 1 / (t * lam ^ 2) - 1 := by linarith
  have hL0 : 0 ≤ lam * (√t / √(1 + (t * c2 - t))) :=
    mul_nonneg hl0.le (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  apply (sq_le_sq₀ hL0 (div_nonneg zero_le_one (Real.sqrt_nonneg _))).mp
  rw [mul_pow, div_pow, div_pow, Real.sq_sqrt ht.le, Real.sq_sqrt hK.le, Real.sq_sqrt hY.le,
    one_pow]
  have e1 : lam ^ 2 * (t / (1 + (t * c2 - t))) = lam ^ 2 * t / (1 + (t * c2 - t)) := by ring
  rw [e1, div_le_div_iff₀ hK hY]
  have e2 : lam ^ 2 * t * (c2 + 1 / (t * lam ^ 2) - 1) = lam ^ 2 * t * (c2 - 1) + 1 := by
    field_simp
    ring
  rw [e2]
  have hl2 : lam ^ 2 ≤ 1 := by nlinarith
  nlinarith [mul_nonneg (mul_nonneg ht.le (sub_nonneg.mpr hc)) (sub_nonneg.mpr hl2)]

end Widths

open Params in
/-- Section 3, opening: the horizontal half-width sum is strictly greater than `F = b(1)`. -/
theorem horizontal_sum_gt_proved (p : Params) (hp : p.Admissible) :
    arctan (p.s / √(1 + (p.t * (p.α * p.H0) ^ 2 - p.t))) < ∑ h, p.width (hw h) := by
  have hc := hp.wd_one_le_cH_sq
  have ht := hp.t_pos
  have hR0 : 0 ≤ p.s / √(1 + (p.t * (p.α * p.H0) ^ 2 - p.t)) :=
    div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hwall : ∀ h : Fin 3, 2 / π * (π / 2 - p.A h) * arctan (p.s / √(1 + (p.t * (p.α * p.H0) ^ 2 - p.t)))
      < p.width (hw h) := by
    intro h
    have hA0 := hp.A_pos h
    have hA1 := hp.A_lt h
    have hl0 : 0 < 2 / π * (π / 2 - p.A h) :=
      mul_pos (div_pos two_pos Real.pi_pos) (by linarith)
    have hl1 : 2 / π * (π / 2 - p.A h) < 1 := by
      rw [div_mul_eq_mul_div, div_lt_one Real.pi_pos]
      linarith
    have hz : 2 / π * (π / 2 - p.A h) < p.z h := by
      have := Real.mul_lt_sin (x := π / 2 - p.A h) (by linarith) (by linarith)
      rwa [Real.sin_pi_div_two_sub] at this
    rw [hp.wd_width_hw h]
    calc 2 / π * (π / 2 - p.A h) * arctan (p.s / √(1 + (p.t * (p.α * p.H0) ^ 2 - p.t)))
        ≤ arctan (2 / π * (π / 2 - p.A h) * (p.s / √(1 + (p.t * (p.α * p.H0) ^ 2 - p.t)))) :=
          mul_arctan_le hl0.le hl1.le hR0
      _ ≤ arctan (1 / √((p.α * p.H0) ^ 2 + 1 / (p.t * (2 / π * (π / 2 - p.A h)) ^ 2) - 1)) :=
          arctan_strictMono.monotone (mul_le_W hc ht hl0 hl1.le)
      _ < arctan (1 / √((p.α * p.H0) ^ 2 + 1 / (p.t * p.z h ^ 2) - 1)) :=
          arctan_strictMono (W_lt hc ht hl0 hz)
  have hsum : 2 / π * (π / 2 - p.A 0) + 2 / π * (π / 2 - p.A 1) + 2 / π * (π / 2 - p.A 2) = 1 := by
    have e : 2 / π * (π / 2 - p.A 0) + 2 / π * (π / 2 - p.A 1) + 2 / π * (π / 2 - p.A 2)
        = 2 / π * (3 * π / 2 - (p.A 0 + p.A 1 + p.A 2)) := by ring
    rw [e, hp.A_sum]
    have hπ : π ≠ 0 := Real.pi_pos.ne'
    field_simp
    ring
  rw [Fin.sum_univ_three]
  have h0 := hwall 0
  have h1 := hwall 1
  have h2 := hwall 2
  calc arctan (p.s / √(1 + (p.t * (p.α * p.H0) ^ 2 - p.t)))
      = (2 / π * (π / 2 - p.A 0) + 2 / π * (π / 2 - p.A 1) + 2 / π * (π / 2 - p.A 2))
        * arctan (p.s / √(1 + (p.t * (p.α * p.H0) ^ 2 - p.t))) := by rw [hsum, one_mul]
    _ < p.width (hw 0) + p.width (hw 1) + p.width (hw 2) := by linarith

end FiveZones
