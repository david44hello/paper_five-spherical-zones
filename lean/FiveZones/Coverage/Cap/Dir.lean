/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Family
public import FiveZones.SmallCap.Family
public import FiveZones.Lift.Lemma32
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! # Coverage `cov_dir`: the allocation `p = β₂ + (7/20) β₁` and the thresholds (Section 3.5)

`δ ≥ 0` on both branches, so `|v₁| ≥ |v₂|` and `β₁ ≤ β₂`. With `W < π/2` every angle below lies
in `[0, π/2)`: `W - p = (13/20) β₁ + F ≤ β_j + F`, and `0 ≤ p ≤ β₁ + β₂`, so the three thresholds
are quotients of cosines in `[0, 1]`. -/

@[expose] public section
noncomputable section
namespace FiveZones.Coverage.Cap

open Real SphericalZones
open scoped RealInnerProductSpace

/-- `δ ≥ 0` for every admissible parameter (both branches of (2.2)). -/
theorem δ_nonneg (p : Params) (hp : p.Admissible) : 0 ≤ p.δ := by
  unfold Params.δ
  split_ifs with h
  · have hα := hp.α_pos
    have hα' := hp.α_lt
    have ht := hp.t_pos
    have htj : p.t ≤ p.e / 2 := h
    have he : p.e = 1 - 2 * p.α := rfl
    have he0 : 0 < p.e := by rw [he]; linarith
    have ht1 : p.t < 1 := by linarith
    rw [sub_nonneg, div_le_iff₀ (mul_pos he0 (by linarith))]
    have h4 : 4 * p.α ^ 2 ≤ 1 := by nlinarith
    have hk := mul_le_mul_of_nonneg_right htj (by positivity : (0 : ℝ) ≤ 1 + 4 * p.α ^ 2)
    rw [he] at hk ⊢
    nlinarith
  · positivity

/-- `β₁ ≤ β₂`: the first distinguished scaled pole is the longer one. -/
theorem width_zero_le_one (p : Params) (hp : p.Admissible) : p.width 0 ≤ p.width 1 := by
  have hδ := δ_nonneg p hp
  have h0 := SmallCap.nsq0 p
  have h1 := SmallCap.nsq1 p
  have hN1 : 0 < ‖p.scaledPole 1‖ := norm_pos_iff.mpr (Params.scaledPole_ne_zero hp 1)
  have hle : ‖p.scaledPole 1‖ ≤ ‖p.scaledPole 0‖ := by
    apply (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
    rw [h0, h1]
    nlinarith [mul_nonneg hδ (sq_nonneg p.H0)]
  unfold Params.width
  exact arcsin_le_arcsin (one_div_le_one_div_of_le hN1 hle)

/-- **`cov_dir`** (Section 3.5). -/
theorem cov_dir_proved (p : Params) (hp : p.Admissible) :
    let M := p.t * (p.α * p.H0) ^ 2
    let F := arctan (p.s / √(1 + (M - p.t)))
    let W := p.width 0 + p.width 1 + F
    let q := p.width 1 + 7 / 20 * p.width 0
    let d₁ := cos (p.width 1 + F) / cos (W - q)
    let d₂ := cos (p.width 0 + F) / cos (W - q)
    let d₀ := √(max 0 (((1 + M) * (cos (p.width 0 + p.width 1) / cos q) ^ 2 - 1) / M))
    p.width 0 ≤ p.width 1 ∧ p.width 1 ≤ q ∧ q ≤ p.width 0 + p.width 1 ∧
    (W < π / 2 → 0 ≤ d₀ ∧ d₀ ≤ 1 ∧ 0 ≤ d₁ ∧ d₁ ≤ 1 ∧ 0 ≤ d₂ ∧ d₂ ≤ 1) := by
  intro M F W q d₁ d₂ d₀
  have hb0 : 0 ≤ p.width 0 := (Params.width_pos hp 0).le
  have hb1 : 0 ≤ p.width 1 := (Params.width_pos hp 1).le
  have h01 := width_zero_le_one p hp
  have hq : q = p.width 1 + 7 / 20 * p.width 0 := rfl
  have hM : 0 ≤ M := mul_nonneg hp.t_pos.le (sq_nonneg _)
  have hF : 0 ≤ F := by
    show 0 ≤ arctan (p.s / √(1 + (M - p.t)))
    exact arctan_nonneg.mpr (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  refine ⟨h01, by rw [hq]; linarith, by rw [hq]; linarith, ?_⟩
  intro hW
  have hW' : p.width 0 + p.width 1 + F < π / 2 := hW
  have hWq : W - q = 13 / 20 * p.width 0 + F := by
    show p.width 0 + p.width 1 + F - (p.width 1 + 7 / 20 * p.width 0) = _
    ring
  -- `d₀`
  have hq0 : 0 ≤ q := by rw [hq]; linarith
  have hqle : q ≤ p.width 0 + p.width 1 := by rw [hq]; linarith
  have hcpos : 0 < cos (p.width 0 + p.width 1) :=
    cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  have hcq : cos (p.width 0 + p.width 1) ≤ cos q :=
    cos_le_cos_of_nonneg_of_le_pi hq0 (by linarith [pi_pos]) hqle
  have hqpos : 0 < cos q := lt_of_lt_of_le hcpos hcq
  have hratio : (cos (p.width 0 + p.width 1) / cos q) ^ 2 ≤ 1 := by
    rw [div_pow, div_le_one (pow_pos hqpos 2)]
    exact pow_le_pow_left₀ hcpos.le hcq 2
  have hd0 : d₀ ≤ 1 := by
    show √(max 0 (((1 + M) * (cos (p.width 0 + p.width 1) / cos q) ^ 2 - 1) / M)) ≤ 1
    rw [Real.sqrt_le_one]
    apply max_le zero_le_one
    rcases hM.eq_or_lt with h | h
    · rw [← h, div_zero]; norm_num
    · rw [div_le_one h]; nlinarith
  -- `d₁, d₂`
  have hden : 0 < cos (W - q) := by
    rw [hWq]; exact cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  have hc1 : 0 ≤ cos (p.width 1 + F) := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith⟩
  have hc2 : 0 ≤ cos (p.width 0 + F) := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith⟩
  have hc1le : cos (p.width 1 + F) ≤ cos (W - q) := by
    rw [hWq]
    exact cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos]) (by linarith)
  have hc2le : cos (p.width 0 + F) ≤ cos (W - q) := by
    rw [hWq]
    exact cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos]) (by linarith)
  exact ⟨Real.sqrt_nonneg _, hd0, div_nonneg hc1 hden.le, (div_le_one hden).mpr hc1le,
    div_nonneg hc2 hden.le, (div_le_one hden).mpr hc2le⟩

end FiveZones.Coverage.Cap
