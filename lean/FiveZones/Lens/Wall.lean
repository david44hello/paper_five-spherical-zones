/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # One wall of a ball in scaled form (Section 5.2)

A wall with scaled pole `v` (unit pole `v / |v|`, half-width `β = arcsin (1/|v|)`) and the
cotangent `c = √(|v|² - 1)` of its half-width. A ball of radius `r = arctan T` centered at
`Y / |Y|`, where `|Y| ≤ K √(1 + T²)`, clears the wall as soon as `(1 + c T) K ≤ v · Y`: this is the
expansion of `sin (β + r) ≤ u · x` after multiplying by `|v| / cos r`. -/

@[expose] public section
noncomputable section
namespace FiveZones.Lens

open Real Set SphericalZones InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

variable {d : ℕ}

/-- `arcsin (1 / N) = arctan (1 / c)` when `N² = 1 + c²` with `N, c > 0`. -/
theorem arcsin_inv_eq_arctan {N c : ℝ} (hN : 0 < N) (hc : 0 < c) (hNc : N ^ 2 = 1 + c ^ 2) :
    arcsin (1 / N) = arctan (1 / c) := by
  rw [arctan_eq_arcsin]
  congr 1
  have h1 : 1 + (1 / c) ^ 2 = (N / c) ^ 2 := by
    rw [div_pow, div_pow, hNc]
    field_simp
    ring
  have hN' := hN.ne'
  have hc' := hc.ne'
  rw [h1, Real.sqrt_sq (by positivity)]
  field_simp

/-- The half-width and the radius add up to at most `π / 2` when `T ≤ c`. -/
theorem arcsin_add_arctan_le {N c T : ℝ} (hN : 0 < N) (hc : 0 < c) (hNc : N ^ 2 = 1 + c ^ 2)
    (hTc : T ≤ c) : arcsin (1 / N) + arctan T ≤ π / 2 := by
  rw [arcsin_inv_eq_arctan hN hc hNc, one_div, Real.arctan_inv_of_pos hc]
  have := Real.arctan_mono hTc
  linarith

theorem sin_arcsin_inv {N : ℝ} (hN : 1 ≤ N) : sin (arcsin (1 / N)) = 1 / N := by
  have h0 : 0 < N := by linarith
  apply Real.sin_arcsin
  · have : 0 ≤ 1 / N := by positivity
    linarith
  · rw [div_le_one h0]; exact hN

theorem cos_arcsin_inv {N c : ℝ} (hN : 0 < N) (hc : 0 < c) (hNc : N ^ 2 = 1 + c ^ 2) :
    cos (arcsin (1 / N)) = c / N := by
  rw [Real.cos_arcsin]
  have h1 : 1 - (1 / N) ^ 2 = (c / N) ^ 2 := by
    rw [div_pow, div_pow, one_pow]
    field_simp
    linarith
  rw [h1, Real.sqrt_sq (by positivity)]

/-- `|Y| ≤ K √(1 + T²)` from the squared bound. -/
theorem norm_le_of_sq {Y : Vec d} {K T : ℝ} (hK : 0 < K) (hY : ‖Y‖ ^ 2 ≤ K ^ 2 * (1 + T ^ 2)) :
    ‖Y‖ ≤ K * √(1 + T ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg Y), ← Real.sqrt_sq hK.le, ← Real.sqrt_mul (sq_nonneg _)]
  exact Real.sqrt_le_sqrt hY

theorem unit_of_ne {Y : Vec d} (hY : Y ≠ 0) : ‖‖Y‖⁻¹ • Y‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hY)]

/-- **One wall, full radius.** -/
theorem wall_full {v Y : Vec d} {N c K T : ℝ} (hN : ‖v‖ = N) (hc : 0 < c)
    (hNc : N ^ 2 = 1 + c ^ 2) (hK : 0 < K) (hT : 0 ≤ T) (hTc : T ≤ c)
    (hY : ‖Y‖ ^ 2 ≤ K ^ 2 * (1 + T ^ 2)) (h : (1 + c * T) * K ≤ ⟪v, Y⟫) :
    angle (‖Y‖⁻¹ • Y) (‖v‖⁻¹ • v) + arcsin (1 / N) + arctan T ≤ π / 2 := by
  have hN0 : 0 ≤ N := hN ▸ norm_nonneg v
  have hN1 : 1 ≤ N := by nlinarith [sq_nonneg c]
  have hNpos : 0 < N := by linarith
  have hS : 0 < √(1 + T ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hcT : 0 < 1 + c * T := by have := mul_nonneg hc.le hT; linarith
  have hin : 0 < ⟪v, Y⟫ := lt_of_lt_of_le (by positivity) h
  have hYne : Y ≠ 0 := by rintro rfl; simp at hin
  have hYn : 0 < ‖Y‖ := norm_pos_iff.mpr hYne
  have hvne : v ≠ 0 := by
    rintro rfl; rw [norm_zero] at hN; linarith
  have hx := unit_of_ne hYne
  have hu := unit_of_ne hvne
  have hb : 0 ≤ arcsin (1 / N) := Real.arcsin_nonneg.mpr (by positivity)
  have hr : 0 ≤ arctan T := Real.arctan_nonneg.mpr hT
  rw [angle_add_le_iff hx hu hb hr]
  refine ⟨?_, arcsin_add_arctan_le hNpos hc hNc hTc⟩
  rw [Real.sin_add, sin_arcsin_inv hN1, cos_arcsin_inv hNpos hc hNc, Real.sin_arctan,
    Real.cos_arctan, real_inner_smul_left, real_inner_smul_right, hN]
  have hYK := norm_le_of_sq hK hY
  have hNne := hNpos.ne'
  have hSne := hS.ne'
  have hYne' := hYn.ne'
  have key : (1 + c * T) * ‖Y‖ ≤ ⟪v, Y⟫ * √(1 + T ^ 2) := by
    calc (1 + c * T) * ‖Y‖ ≤ (1 + c * T) * (K * √(1 + T ^ 2)) :=
          mul_le_mul_of_nonneg_left hYK hcT.le
      _ = ((1 + c * T) * K) * √(1 + T ^ 2) := by ring
      _ ≤ ⟪v, Y⟫ * √(1 + T ^ 2) := mul_le_mul_of_nonneg_right h hS.le
  have e1 : 1 / N * (1 / √(1 + T ^ 2)) + c / N * (T / √(1 + T ^ 2)) =
      (1 + c * T) / (N * √(1 + T ^ 2)) := by
    field_simp
  have e2 : N⁻¹ * (‖Y‖⁻¹ * ⟪v, Y⟫) = ⟪v, Y⟫ / (N * ‖Y‖) := by
    field_simp
  rw [e1, e2, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left key hNpos.le]

/-- **One wall, radius shrunk by half the half-width.** The ball of radius
`arctan T - β / 2` clears the wall as soon as `(1 / (2 c) + T) N K ≤ v · Y`. -/
theorem wall_half {v Y : Vec d} {N c K T : ℝ} (hN : ‖v‖ = N) (hc : 0 < c)
    (hNc : N ^ 2 = 1 + c ^ 2) (hK : 0 < K) (hT : 0 ≤ T) (hTc : T ≤ c)
    (hY : ‖Y‖ ^ 2 ≤ K ^ 2 * (1 + T ^ 2)) (h : (1 / (2 * c) + T) * N * K ≤ ⟪v, Y⟫) :
    angle (‖Y‖⁻¹ • Y) (‖v‖⁻¹ • v) + arcsin (1 / N) + (arctan T - arcsin (1 / N) / 2)
      ≤ π / 2 := by
  have hN0 : 0 ≤ N := hN ▸ norm_nonneg v
  have hN1 : 1 ≤ N := by nlinarith [sq_nonneg c]
  have hNpos : 0 < N := by linarith
  have hS : 0 < √(1 + T ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hcT : 0 < 1 / (2 * c) + T := by
    have : 0 < 1 / (2 * c) := by positivity
    linarith
  have hin : 0 < ⟪v, Y⟫ := lt_of_lt_of_le (by positivity) h
  have hYne : Y ≠ 0 := by rintro rfl; simp at hin
  have hYn : 0 < ‖Y‖ := norm_pos_iff.mpr hYne
  have hvne : v ≠ 0 := by
    rintro rfl; rw [norm_zero] at hN; linarith
  have hx := unit_of_ne hYne
  have hu := unit_of_ne hvne
  set β := arcsin (1 / N) with hβ
  have hb : 0 ≤ β := Real.arcsin_nonneg.mpr (by positivity)
  have hb2 : 0 ≤ β / 2 := by linarith
  have hr : 0 ≤ arctan T := Real.arctan_nonneg.mpr hT
  have hsum := arcsin_add_arctan_le hNpos hc hNc hTc
  rw [← hβ] at hsum
  have hβc : β ≤ 1 / c := by
    rw [hβ, arcsin_inv_eq_arctan hNpos hc hNc]
    exact Real.arctan_le_self (by positivity)
  have hre : angle (‖Y‖⁻¹ • Y) (‖v‖⁻¹ • v) + β + (arctan T - β / 2) =
      angle (‖Y‖⁻¹ • Y) (‖v‖⁻¹ • v) + β / 2 + arctan T := by ring
  rw [hre, angle_add_le_iff hx hu hb2 hr]
  refine ⟨?_, by linarith⟩
  rw [Real.sin_add, Real.sin_arctan, Real.cos_arctan, real_inner_smul_left,
    real_inner_smul_right, hN]
  have s1 : sin (β / 2) ≤ 1 / (2 * c) := by
    have := Real.sin_le hb2
    have e : (1 / c) / 2 = 1 / (2 * c) := by rw [div_div, mul_comm]
    have : β / 2 ≤ 1 / (2 * c) := by
      calc β / 2 ≤ (1 / c) / 2 := by linarith
        _ = 1 / (2 * c) := e
    linarith
  have s2 : cos (β / 2) ≤ 1 := Real.cos_le_one _
  have hTS : 0 ≤ T / √(1 + T ^ 2) := by positivity
  have hS1 : 0 ≤ 1 / √(1 + T ^ 2) := by positivity
  have step1 : sin (β / 2) * (1 / √(1 + T ^ 2)) + cos (β / 2) * (T / √(1 + T ^ 2)) ≤
      (1 / (2 * c) + T) / √(1 + T ^ 2) := by
    have a1 := mul_le_mul_of_nonneg_right s1 hS1
    have a2 := mul_le_mul_of_nonneg_right s2 hTS
    have e : (1 / (2 * c) + T) / √(1 + T ^ 2) =
        1 / (2 * c) * (1 / √(1 + T ^ 2)) + 1 * (T / √(1 + T ^ 2)) := by ring
    rw [e]; linarith
  refine step1.trans ?_
  have hYK := norm_le_of_sq hK hY
  have hNne := hNpos.ne'
  have hYne' := hYn.ne'
  have e2 : N⁻¹ * (‖Y‖⁻¹ * ⟪v, Y⟫) = ⟪v, Y⟫ / (N * ‖Y‖) := by
    field_simp
  rw [e2, div_le_div_iff₀ hS (by positivity)]
  calc (1 / (2 * c) + T) * (N * ‖Y‖) ≤ (1 / (2 * c) + T) * (N * (K * √(1 + T ^ 2))) := by
        apply mul_le_mul_of_nonneg_left _ hcT.le
        exact mul_le_mul_of_nonneg_left hYK hNpos.le
    _ = ((1 / (2 * c) + T) * N * K) * √(1 + T ^ 2) := by ring
    _ ≤ ⟪v, Y⟫ * √(1 + T ^ 2) := mul_le_mul_of_nonneg_right h hS.le

end FiveZones.Lens
