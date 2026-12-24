/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.Definitions
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Section 3.4: three real lemmas behind `cov_cap`

* `abs_arcsin_inner_le`: for scaled poles `v, w` (`|v|, |w| ≥ 1`, half-widths `arcsin (1/|v|)`),
  `|v · w| ≤ 1 + R` with `0 ≤ R ≤ √((|v|² - 1)(|w|² - 1))` gives
  `|arcsin (û · ŵ)| ≤ π/2 - β_w + β_v`, since `sin (π/2 - β_w + β_v) = cos β_w cos β_v +
  sin β_w sin β_v ≥ (R + 1)/(|v||w|)` (Section 3.4, signed latitude).
* `plank_excess`: if `|g| ≤ sin 2U` then `ℓ = √(1 - g²) ≥ cos 2U` and the plank half-width exceeds
  `β` by at most `β (sec 2U - 1) + tan 2U (1 - cos U)/2` (Section 3.4).
* `cubic_budget`: `U³/6 + U (sec 2U - 1) + 2 tan 2U (1 - cos U) < 5U³` for `0 < U ≤ 1/20`
  (Section 3.4). -/

@[expose] public section
noncomputable section
namespace FiveZones.Coverage.Cap

open Real SphericalZones
open scoped RealInnerProductSpace

/-- Signed latitude bound for two scaled poles. -/
theorem abs_arcsin_inner_le {d : ℕ} {v w : Vec d} (hv : 1 ≤ ‖v‖) (hw : 1 ≤ ‖w‖) {R : ℝ}
    (hR : 0 ≤ R) (hR2 : R ^ 2 ≤ (‖v‖ ^ 2 - 1) * (‖w‖ ^ 2 - 1)) (hvw : |⟪v, w⟫| ≤ 1 + R) :
    |arcsin ⟪‖v‖⁻¹ • v, ‖w‖⁻¹ • w⟫| ≤ π / 2 - arcsin (1 / ‖w‖) + arcsin (1 / ‖v‖) := by
  have hNv0 : 0 < ‖v‖ := by linarith
  have hNw0 : 0 < ‖w‖ := by linarith
  have hsv : sin (arcsin (1 / ‖v‖)) = 1 / ‖v‖ :=
    sin_arcsin (by have : 0 < 1 / ‖v‖ := by positivity
                   linarith) ((div_le_one hNv0).mpr hv)
  have hsw : sin (arcsin (1 / ‖w‖)) = 1 / ‖w‖ :=
    sin_arcsin (by have : 0 < 1 / ‖w‖ := by positivity
                   linarith) ((div_le_one hNw0).mpr hw)
  have hbv0 : 0 ≤ arcsin (1 / ‖v‖) := arcsin_nonneg.mpr (by positivity)
  have hbv1 : arcsin (1 / ‖v‖) ≤ π / 2 := arcsin_le_pi_div_two _
  have hbw1 : arcsin (1 / ‖w‖) ≤ π / 2 := arcsin_le_pi_div_two _
  have hbw0 : 0 ≤ arcsin (1 / ‖w‖) := arcsin_nonneg.mpr (by positivity)
  have hcv : 0 ≤ cos (arcsin (1 / ‖v‖)) := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], hbv1⟩
  have hcw : 0 ≤ cos (arcsin (1 / ‖w‖)) := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], hbw1⟩
  have hcc : R / (‖v‖ * ‖w‖) ≤ cos (arcsin (1 / ‖w‖)) * cos (arcsin (1 / ‖v‖)) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (mul_nonneg hcw hcv) two_ne_zero).mp
    rw [mul_pow, cos_sq', cos_sq', hsv, hsw, div_pow]
    have hid : (1 - (1 / ‖w‖) ^ 2) * (1 - (1 / ‖v‖) ^ 2) =
        (‖v‖ ^ 2 - 1) * (‖w‖ ^ 2 - 1) / (‖v‖ * ‖w‖) ^ 2 := by
      field_simp
    rw [hid]
    exact div_le_div_of_nonneg_right hR2 (by positivity)
  have hinner : ⟪‖v‖⁻¹ • v, ‖w‖⁻¹ • w⟫ = ⟪v, w⟫ / (‖v‖ * ‖w‖) := by
    rw [real_inner_smul_left, real_inner_smul_right]
    field_simp
  have hss : sin (arcsin (1 / ‖w‖)) * sin (arcsin (1 / ‖v‖)) = 1 / (‖v‖ * ‖w‖) := by
    rw [hsv, hsw]; field_simp
  have hg : |⟪‖v‖⁻¹ • v, ‖w‖⁻¹ • w⟫| ≤
      sin (π / 2 - arcsin (1 / ‖w‖) + arcsin (1 / ‖v‖)) := by
    rw [show π / 2 - arcsin (1 / ‖w‖) + arcsin (1 / ‖v‖) =
      π / 2 - (arcsin (1 / ‖w‖) - arcsin (1 / ‖v‖)) by ring, sin_pi_div_two_sub, cos_sub, hss,
      hinner, abs_div, abs_of_pos (mul_pos hNv0 hNw0)]
    calc |⟪v, w⟫| / (‖v‖ * ‖w‖) ≤ (1 + R) / (‖v‖ * ‖w‖) :=
          div_le_div_of_nonneg_right hvw (by positivity)
      _ = R / (‖v‖ * ‖w‖) + 1 / (‖v‖ * ‖w‖) := by ring
      _ ≤ _ := by linarith
  set g := ⟪‖v‖⁻¹ • v, ‖w‖⁻¹ • w⟫ with hg_def
  set x := π / 2 - arcsin (1 / ‖w‖) + arcsin (1 / ‖v‖) with hx
  have hx0 : 0 ≤ x := by rw [hx]; linarith
  rw [abs_le]
  rcases le_or_gt x (π / 2) with hxle | hxgt
  · have hasx : arcsin (sin x) = x := arcsin_sin (by linarith [pi_pos]) hxle
    constructor
    · have := arcsin_le_arcsin (show -sin x ≤ g by linarith [neg_abs_le g])
      rw [arcsin_neg, hasx] at this
      linarith
    · have := arcsin_le_arcsin (show g ≤ sin x by linarith [le_abs_self g])
      rwa [hasx] at this
  · exact ⟨by linarith [neg_pi_div_two_le_arcsin g], by linarith [arcsin_le_pi_div_two g]⟩

/-- From `|arcsin g| ≤ y ≤ π/2` to `|g| ≤ sin y`. -/
theorem abs_le_sin_of_abs_arcsin_le {g y : ℝ} (hg1 : |g| ≤ 1) (hy : y ≤ π / 2)
    (h : |arcsin g| ≤ y) : |g| ≤ sin y := by
  have hgs : sin (arcsin g) = g :=
    sin_arcsin (by linarith [neg_abs_le g]) (by linarith [le_abs_self g])
  rw [abs_le] at h ⊢
  constructor
  · have := sin_le_sin_of_le_of_le_pi_div_two (x := -y) (y := arcsin g) (by linarith)
      (arcsin_le_pi_div_two g) h.1
    rw [sin_neg, hgs] at this
    linarith
  · have := sin_le_sin_of_le_of_le_pi_div_two (x := arcsin g) (y := y)
      (neg_pi_div_two_le_arcsin g) hy h.2
    rwa [hgs] at this

/-- The excess of one plank half-width over the zone half-width (Section 3.4). -/
theorem plank_excess {S b g ℓ U : ℝ} (hS0 : 0 ≤ S) (hSb : S ≤ b) (hg : |g| ≤ sin (2 * U))
    (hℓ0 : 0 ≤ ℓ) (hℓ : ℓ ^ 2 = 1 - g ^ 2) (hc : 0 < cos (2 * U)) :
    (S + |g| * (1 - cos U) / 2) / ℓ - b ≤
      b * (1 / cos (2 * U) - 1) + tan (2 * U) * (1 - cos U) / 2 := by
  have hcU0 : 0 ≤ 1 - cos U := by linarith [cos_le_one U]
  have hℓc : cos (2 * U) ≤ ℓ := by
    apply (pow_le_pow_iff_left₀ hc.le hℓ0 two_ne_zero).mp
    rw [hℓ, cos_sq']
    have : g ^ 2 ≤ sin (2 * U) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg g) hg 2
    linarith
  have hnum0 : 0 ≤ S + |g| * (1 - cos U) / 2 := by
    have := mul_nonneg (abs_nonneg g) hcU0
    linarith
  have h1 : (S + |g| * (1 - cos U) / 2) / ℓ ≤ (S + |g| * (1 - cos U) / 2) / cos (2 * U) :=
    div_le_div_of_nonneg_left hnum0 hc hℓc
  have h2 : (S + |g| * (1 - cos U) / 2) / cos (2 * U) ≤
      (b + sin (2 * U) * (1 - cos U) / 2) / cos (2 * U) := by
    apply div_le_div_of_nonneg_right _ hc.le
    have := mul_le_mul_of_nonneg_right hg hcU0
    linarith
  have h3 : (b + sin (2 * U) * (1 - cos U) / 2) / cos (2 * U) - b =
      b * (1 / cos (2 * U) - 1) + tan (2 * U) * (1 - cos U) / 2 := by
    rw [tan_eq_sin_div_cos]
    field_simp
    ring
  linarith

/-- The cubic budget (Section 3.4). -/
theorem cubic_budget {U : ℝ} (hU0 : 0 < U) (hU : U ≤ 1 / 20) :
    U ^ 3 / 6 + U * (1 / cos (2 * U) - 1) + 2 * tan (2 * U) * (1 - cos U) < 5 * U ^ 3 := by
  have hc := one_sub_sq_div_two_le_cos (x := 2 * U)
  have hcU := one_sub_sq_div_two_le_cos (x := U)
  have hcU0 : 0 ≤ 1 - cos U := by linarith [cos_le_one U]
  have hs := sin_le (by linarith : (0 : ℝ) ≤ 2 * U)
  have hU2 : U ^ 2 ≤ 1 / 400 := by nlinarith
  have hsq : (2 * U) ^ 2 / 2 = 2 * U ^ 2 := by ring
  rw [hsq] at hc
  rw [tan_eq_sin_div_cos]
  set c := cos (2 * U) with hc_def
  have hc0 : 199 / 200 ≤ c := by linarith
  have hcpos : 0 < c := by linarith
  have hA1 : 1 / c ≤ 200 / 199 := by rw [div_le_iff₀ hcpos]; linarith
  have hA0 : 0 < 1 / c := by positivity
  have hAc : 1 / c - 1 = (1 - c) * (1 / c) := by field_simp
  have ht : sin (2 * U) / c = sin (2 * U) * (1 / c) := by ring
  rw [ht, hAc]
  have e1 : U * ((1 - c) * (1 / c)) ≤ 400 / 199 * U ^ 3 := by
    have h1 : (1 - c) * (1 / c) ≤ 2 * U ^ 2 * (200 / 199) :=
      mul_le_mul (by linarith) hA1 hA0.le (by positivity)
    calc U * ((1 - c) * (1 / c)) ≤ U * (2 * U ^ 2 * (200 / 199)) :=
          mul_le_mul_of_nonneg_left h1 hU0.le
      _ = 400 / 199 * U ^ 3 := by ring
  have e2 : 2 * (sin (2 * U) * (1 / c)) * (1 - cos U) ≤ 400 / 199 * U ^ 3 := by
    have h1 : sin (2 * U) * (1 / c) * (1 - cos U) ≤ 2 * U * (200 / 199) * (U ^ 2 / 2) :=
      mul_le_mul (mul_le_mul hs hA1 hA0.le (by positivity)) (by linarith) hcU0 (by positivity)
    have h2 : 2 * U * (200 / 199) * (U ^ 2 / 2) = 200 / 199 * U ^ 3 := by ring
    linarith
  have hU3 : 0 < U ^ 3 := by positivity
  linarith

end FiveZones.Coverage.Cap
