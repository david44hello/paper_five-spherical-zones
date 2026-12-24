/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Section 5.5: the real-variable estimates of the uniform estimate near `t = 1`

* `arctan_loss`: a horizontal half-width loses at most `(1 - s) / (1 + s)` between `t` and `t = 1`
  (Section 5.5).
* `meridian`: moving a pole along its meridian by an angle `Δ` lowers the signed latitude of a fixed
  point by at most `Δ` (Section 5.5).
* `coef_ge`, `arcsin_le_arctan`, `arcsin_ge`: the two distinguished poles (Section 5.5). -/

@[expose] public section
noncomputable section
namespace FiveZones.Collar

open Real Set

/-- The horizontal half-width loss: `arctan z - arctan (s z) ≤ (1 - s) / (1 + s)` for
`0 ≤ z ≤ 1` and `0 < s ≤ 1`. By tangent addition the difference is `arctan q` with
`q = (1 - s) z / (1 + s z²)`. -/
theorem arctan_loss {s z : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    arctan z - arctan (s * z) ≤ (1 - s) / (1 + s) := by
  have hden : 0 < 1 + s * z ^ 2 := by positivity
  have hq0 : 0 ≤ (1 - s) * z / (1 + s * z ^ 2) :=
    div_nonneg (mul_nonneg (by linarith) hz) hden.le
  have hprod : s * z * ((1 - s) * z / (1 + s * z ^ 2)) < 1 := by
    rw [show s * z * ((1 - s) * z / (1 + s * z ^ 2)) = (s * z ^ 2 - s ^ 2 * z ^ 2) /
      (1 + s * z ^ 2) by ring, div_lt_one hden]
    nlinarith [mul_nonneg (sq_nonneg s) (sq_nonneg z)]
  have hne : 1 - s * z * ((1 - s) * z / (1 + s * z ^ 2)) ≠ 0 := by linarith
  have hval : (s * z + (1 - s) * z / (1 + s * z ^ 2)) /
      (1 - s * z * ((1 - s) * z / (1 + s * z ^ 2))) = z := by
    rw [div_eq_iff hne]
    field_simp
    ring
  have hadd := arctan_add hprod
  rw [hval] at hadd
  have hle := arctan_le_self hq0
  have hsz : s * z ≤ 1 := by nlinarith
  have hq : (1 - s) * z / (1 + s * z ^ 2) ≤ (1 - s) / (1 + s) := by
    rw [div_le_div_iff₀ hden (by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.2 hs1) (mul_nonneg (sub_nonneg.2 hz1) (sub_nonneg.2 hsz))]
  linarith

/-- The core of the meridian estimate, in terms of `y₁ = sin ψ`, the complementary coordinate `q`
and the shift `Δ`: if `yₜ = y₁ cos Δ + q sin Δ` with `y₁² + q² ≤ 1`, then
`arcsin yₜ ≥ arcsin y₁ - Δ`. -/
theorem meridian_core {y1 q yt Δ r θ1 θ : ℝ} (hyq : y1 ^ 2 + q ^ 2 ≤ 1)
    (hyt : yt = y1 * cos Δ + q * sin Δ) (hΔ : Δ = θ1 - θ) (hΔ0 : 0 ≤ Δ) (hΔπ : Δ ≤ π)
    (hr0 : 0 ≤ r + θ) (h : r + θ1 ≤ arcsin y1) : r + θ ≤ arcsin yt := by
  have hy1 : y1 ^ 2 ≤ 1 ^ 2 := by nlinarith [sq_nonneg q]
  obtain ⟨hy1l, hy1u⟩ := abs_le.mp (abs_le_of_sq_le_sq hy1 zero_le_one)
  have hq' : -√(1 - y1 ^ 2) ≤ q := by
    have hq2 : q ^ 2 ≤ √(1 - y1 ^ 2) ^ 2 := by
      rw [sq_sqrt (by linarith)]
      linarith
    exact (abs_le_of_sq_le_sq' hq2 (sqrt_nonneg _)).1
  have hsinΔ : 0 ≤ sin Δ := sin_nonneg_of_nonneg_of_le_pi hΔ0 hΔπ
  have hψle : arcsin y1 ≤ π / 2 := arcsin_le_pi_div_two _
  have key : arcsin y1 - Δ ≤ arcsin yt := by
    rw [le_arcsin_iff_sin_le' ⟨by linarith [pi_pos], by linarith⟩, hyt, sin_sub,
      sin_arcsin hy1l hy1u, cos_arcsin]
    have := mul_le_mul_of_nonneg_right hq' hsinΔ
    nlinarith
  linarith

/-- **The meridian estimate** (Section 5.5). A pole `cos θ · n - sin θ · e₀` moves along its meridian
when `θ` changes. For a point with coordinates `Y₀` along `e₀` and `N` along `n`, of norm at least
`√(Y₀² + N²)`, a signed clearance `r + θ₁ ≤ arcsin (σ ⟪P_{θ₁}, Y⟫ / R)` at `θ₁` gives
`r + θ ≤ arcsin (σ ⟪P_θ, Y⟫ / R)` for every `0 ≤ θ ≤ θ₁`. -/
theorem meridian {Y0 N R σ θ1 θ r : ℝ} (hR : 0 < R) (hnorm : Y0 ^ 2 + N ^ 2 ≤ R ^ 2)
    (hσ : σ ^ 2 = 1) (hθ : 0 ≤ θ) (hθθ : θ ≤ θ1) (hθ1 : θ1 ≤ π / 2) (hr : 0 ≤ r)
    (h : r + θ1 ≤ arcsin (σ * (N * cos θ1 - Y0 * sin θ1) / R)) :
    r + θ ≤ arcsin (σ * (N * cos θ - Y0 * sin θ) / R) := by
  have hsq : (N * cos θ1 - Y0 * sin θ1) ^ 2 + (N * sin θ1 + Y0 * cos θ1) ^ 2 = N ^ 2 + Y0 ^ 2 := by
    linear_combination (N ^ 2 + Y0 ^ 2) * sin_sq_add_cos_sq θ1
  have hR2 : 0 < R ^ 2 := by positivity
  refine meridian_core (q := σ * (N * sin θ1 + Y0 * cos θ1) / R) (Δ := θ1 - θ) (θ1 := θ1) ?_ ?_
    rfl (by linarith) (by linarith [pi_pos]) (by linarith) h
  · rw [div_pow, div_pow, mul_pow, mul_pow, hσ, one_mul, one_mul, ← add_div, hsq,
      div_le_one hR2]
    linarith
  · have key : ∀ Δ : ℝ, σ * (N * cos (θ1 - Δ) - Y0 * sin (θ1 - Δ)) / R =
        σ * (N * cos θ1 - Y0 * sin θ1) / R * cos Δ +
          σ * (N * sin θ1 + Y0 * cos θ1) / R * sin Δ := by
      intro Δ
      rw [cos_sub, sin_sub]
      ring
    have := key (θ1 - θ)
    rwa [sub_sub_cancel] at this

/-- The `e₀` coefficient of a distinguished unit pole with scaled pole `(A, ±H)`:
`63 / √4033 ≤ A / √(A² + H²)` when `63 H ≤ 8 A` (Section 5.5). -/
theorem coef_ge {A H : ℝ} (hA : 0 ≤ A) (hH : 0 < H) (hK : 63 * H ≤ 8 * A) :
    63 / √4033 ≤ A / √(A ^ 2 + H ^ 2) := by
  have hpos : 0 < A ^ 2 + H ^ 2 := by positivity
  rw [← sq_le_sq₀ (by positivity) (by positivity), div_pow, div_pow, sq_sqrt (by norm_num),
    sq_sqrt hpos.le, div_le_div_iff₀ (by norm_num) hpos]
  have := mul_self_le_mul_self (by positivity : (0 : ℝ) ≤ 63 * H) hK
  nlinarith

/-- A distinguished half-width is at most `arctan (1/63)` (Section 5.5). -/
theorem arcsin_le_arctan {A H : ℝ} (hA : 63 ≤ A) (hH : 1 ≤ H ^ 2) :
    arcsin (1 / √(A ^ 2 + H ^ 2)) ≤ arctan (1 / 63) := by
  have hpos : 0 < A ^ 2 + H ^ 2 := by nlinarith
  rw [arctan_eq_arcsin]
  apply arcsin_le_arcsin
  rw [← sq_le_sq₀ (by positivity) (by positivity), div_pow, div_pow, sq_sqrt hpos.le,
    sq_sqrt (by positivity), show ((1 : ℝ) / 63) ^ 2 / (1 + (1 / 63) ^ 2) = 1 / 3970 by norm_num,
    one_pow]
  apply one_div_le_one_div_of_le (by norm_num)
  nlinarith

/-- A distinguished half-width is at least `(63/71) / A` when `63 H ≤ 8 A` (Section 5.5). -/
theorem arcsin_ge {A H : ℝ} (hA : 0 < A) (hH : 1 ≤ H) (hK : 63 * H ≤ 8 * A) :
    63 / 71 / A ≤ arcsin (1 / √(A ^ 2 + H ^ 2)) := by
  have hpos : 0 < A ^ 2 + H ^ 2 := by positivity
  have hsq : √(A ^ 2 + H ^ 2) ≤ A + H := by
    rw [show A + H = √((A + H) ^ 2) from (sqrt_sq (by linarith)).symm]
    exact sqrt_le_sqrt (by nlinarith)
  have hone : 1 ≤ √(A ^ 2 + H ^ 2) := by
    rw [show (1 : ℝ) = √1 from sqrt_one.symm]
    exact sqrt_le_sqrt (by nlinarith)
  have hy0 : 0 ≤ 1 / √(A ^ 2 + H ^ 2) := by positivity
  have hy1 : 1 / √(A ^ 2 + H ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact hone
  have hself : 1 / √(A ^ 2 + H ^ 2) ≤ arcsin (1 / √(A ^ 2 + H ^ 2)) := by
    have := sin_le (arcsin_nonneg.mpr hy0)
    rwa [sin_arcsin (by linarith) hy1] at this
  have h1 : 1 / (A + H) ≤ 1 / √(A ^ 2 + H ^ 2) :=
    one_div_le_one_div_of_le (by positivity) hsq
  have h2 : 63 / 71 / A ≤ 1 / (A + H) := by
    rw [div_le_div_iff₀ hA (by linarith)]
    linarith
  linarith

end FiveZones.Collar
