/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Equal.Main

/-! # Coverage EqA: the clipped branch for every `0 < α < 1/2`

`Equal.ClipA` assumes `α ≤ 1/10`; the monotonicity claims of Section 4.2 run over the whole clipped
branch `0 < α < 1/2`, `0 < t ≤ t_j`. The closed forms are the same:
`m² = t (α H₀)² = (1-2α)²(1-t)/(C-4t)`, `K = m² - t = (1-2α-2t)²/(C-4t)`, and with
`U = π/2 - β₂ = arctan c₂`, `c₂² = 4t/(C-4t)`, so `s tan U = 2t/√(C-4t)`. -/

@[expose] public section
noncomputable section
namespace FiveZones
namespace Coverage
namespace EqA

open Real Set SphericalZones Equal

/-- The clipped branch with the full range `0 < α < 1/2`. -/
structure CW (p : Params) : Prop where
  α0 : 0 < p.α
  α1 : p.α < 1 / 2
  t0 : 0 < p.t
  tj : p.t ≤ p.tj

namespace CW

variable {p : Params} (W : CW p)
include W

theorem two_t : 2 * p.t ≤ 1 - 2 * p.α := by
  have := W.tj
  simp only [Params.tj, Params.e] at this
  linarith
theorem t1 : 0 < 1 - p.t := by linarith [two_t W, W.α0]
theorem t_lt_one : p.t < 1 := by linarith [t1 W]
theorem e_pos : 0 < p.e := by
  show 0 < 1 - 2 * p.α
  linarith [W.α1]
omit W in
theorem C_eq : p.C = (1 - 2 * p.α) * (3 + 2 * p.α) := by
  show p.e * (4 - p.e) = _
  simp only [Params.e]
  ring
theorem om_pos : 0 < p.C - 4 * p.t := by
  rw [C_eq]
  nlinarith [mul_pos (show 0 < 1 - 2 * p.α by linarith [W.α1])
    (show 0 < 1 + 2 * p.α by linarith [W.α0]), two_t W]
theorem C_pos : 0 < p.C := by linarith [om_pos W, W.t0]
theorem t_ne : p.t ≠ 0 := W.t0.ne'
theorem α_ne : p.α ≠ 0 := W.α0.ne'
theorem t1_ne : 1 - p.t ≠ 0 := (t1 W).ne'
theorem e_ne : p.e ≠ 0 := (e_pos W).ne'
theorem om_ne : p.C - 4 * p.t ≠ 0 := (om_pos W).ne'

theorem inv_eq : p.invH0sq = p.α ^ 2 * p.t * (p.C - 4 * p.t) / (p.e ^ 2 * (1 - p.t)) := by
  unfold Params.invH0sq
  simp only [W.tj, ↓reduceIte]

theorem inv_pos : 0 < p.invH0sq := by
  rw [inv_eq W]
  have := W.α0; have := W.t0; have := om_pos W; have := e_pos W; have := t1 W
  positivity

theorem H0_sq : p.H0 ^ 2 = p.e ^ 2 * (1 - p.t) / (p.α ^ 2 * p.t * (p.C - 4 * p.t)) := by
  unfold Params.H0
  rw [div_pow, one_pow, Real.sq_sqrt (inv_pos W).le, inv_eq W]
  have := W.α0; have := W.t0; have := om_pos W; have := e_pos W; have := t1 W
  field_simp

/-- `m² = t (α H₀)² = (1-2α)²(1-t)/(C-4t)`. -/
theorem m2_eq : p.t * (p.α * p.H0) ^ 2 = (1 - 2 * p.α) ^ 2 * (1 - p.t) / (p.C - 4 * p.t) := by
  rw [mul_pow, H0_sq W]
  have h1 := α_ne W; have h2 := t_ne W; have h3 := om_ne W; have h4 := e_ne W
  have he : p.e = 1 - 2 * p.α := rfl
  field_simp
  rw [he]
  ring

/-- `K = m² - t = (1-2α-2t)²/(C-4t)`. -/
theorem K_eq : p.t * (p.α * p.H0) ^ 2 - p.t = (1 - 2 * p.α - 2 * p.t) ^ 2 / (p.C - 4 * p.t) := by
  rw [m2_eq W]
  have h3 := om_ne W
  rw [div_sub' h3, C_eq]
  congr 1
  ring

theorem K_nonneg : 0 ≤ p.t * (p.α * p.H0) ^ 2 - p.t := by
  rw [K_eq W]
  have := om_pos W
  positivity

theorem δ_eq : p.δ = 1 / 2 - ClipA.ν p := by
  unfold Params.δ
  simp only [W.tj, ↓reduceIte]
  rfl

theorem cb_eq : cb p = ClipA.ν p * p.H0 := by
  unfold cb; rw [δ_eq W]; ring

theorem ca_eq : ca p = (1 - ClipA.ν p) * p.H0 := by
  unfold ca; rw [δ_eq W]; ring

theorem ν_nonneg : 0 ≤ ClipA.ν p := by
  unfold ClipA.ν
  have := W.α0; have := W.t0; have := e_pos W; have := t1 W
  positivity

theorem H_sq : p.H ^ 2 = 1 / (1 - p.t) := by
  unfold Params.H
  rw [div_pow, one_pow, Real.sq_sqrt (t1 W).le]

theorem cb_sq : cb p ^ 2 = (1 + 2 * p.α) ^ 2 * p.t / ((1 - p.t) * (p.C - 4 * p.t)) := by
  rw [cb_eq W, mul_pow, H0_sq W]
  unfold ClipA.ν
  have := W.α0; have := W.t0; have := om_pos W; have := e_pos W; have := t1 W
  field_simp

theorem cb2E : cb p ^ 2 + fE p = 4 * p.t / (p.C - 4 * p.t) := by
  rw [cb_sq W]
  unfold fE
  rw [div_add_div _ _ (mul_ne_zero (t1_ne W) (om_ne W)) (t1_ne W),
    div_eq_div_iff (mul_ne_zero (mul_ne_zero (t1_ne W) (om_ne W)) (t1_ne W)) (om_ne W), C_eq]
  ring

theorem c2_eq : fc2 p = √(4 * p.t / (p.C - 4 * p.t)) := by
  unfold fc2
  rw [cb2E W]

theorem normsq1_pos : 0 < ‖p.scaledPole 1‖ ^ 2 - 1 := by
  rw [normsq1 p (t_lt_one W)]
  have := sq_nonneg (cb p); have := fE_pos p W.t0 (t_lt_one W)
  positivity

theorem one_lt_norm1 : 1 < ‖p.scaledPole 1‖ :=
  one_lt_of_sq (norm_nonneg _) (normsq1_pos W)

/-- `U = π/2 - β₂ = arctan c₂`. -/
theorem U_eq : π / 2 - p.width 1 = arctan (fc2 p) := by
  rw [show p.width 1 = arcsin (1 / ‖p.scaledPole 1‖) from rfl, arcsin_inv_eq (one_lt_norm1 W),
    normsq1 p (t_lt_one W)]
  unfold fc2
  ring

/-- `s tan U = 2t/√(C - 4t)`. -/
theorem sTanU : p.s * tan (π / 2 - p.width 1) = 2 * p.t / √(p.C - 4 * p.t) := by
  rw [U_eq W, tan_arctan, c2_eq W]
  unfold Params.s
  have h0 := W.t0
  rw [← Real.sqrt_mul h0.le, show p.t * (4 * p.t / (p.C - 4 * p.t)) =
    (2 * p.t) ^ 2 / (p.C - 4 * p.t) by ring, Real.sqrt_div (sq_nonneg _),
    Real.sqrt_sq (by linarith)]

end CW

end EqA
end Coverage
end FiveZones
