/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Equal.Check

/-! # Section 4: bundled numerical hypotheses of the subinterval checks

`HiOK` and `LoOK` collect the rational comparisons of `good_hi` and `good_lo`; on a concrete row
and subinterval each is a single `norm_num` goal. -/

@[expose] public section
noncomputable section
namespace FiveZones
namespace Equal

open Real

/-- The rational comparisons of `good_hi`. -/
def HiOK (c : RowC) (za zb Y qP qT sau z0 s0 qa sbl qb v1 v2 v3 : ℝ) : Prop :=
  0 ≤ Y ∧ Y ≤ c.Ym ∧ Y ≤ 1 ∧ 0 < za ∧
  1 + c.K * zb ^ 2 ≤ qP ^ 2 ∧ 0 ≤ qP ∧
  1 - za ^ 2 ≤ sau ^ 2 ∧ 0 ≤ sau ∧
  1 + c.K * sau ^ 2 ≤ qT ^ 2 ∧ 0 ≤ qT ∧
  z0 ^ 2 + s0 ^ 2 ≤ 1 ∧ 0 < s0 ∧
  0 ≤ c.Vs - c.cr * Y ∧
  ((1 - c.Ilo) * za + Y * qP) ^ 2 +
    ((4 / 3 + c.κ * Y / 3) * (1 - za * z0) / s0 + Y * qT / za) ^ 2 ≤ (c.Vs - c.cr * Y) ^ 2 ∧
  ((1 - c.Ilo) * zb + Y * qP) ^ 2 +
    ((4 / 3 + c.κ * Y / 3) * (1 - zb * z0) / s0 + Y * qT / za) ^ 2 ≤ (c.Vs - c.cr * Y) ^ 2 ∧
  Y * qP ≤ c.Ilo * za ∧
  1 + c.K * za ^ 2 ≤ qa ^ 2 ∧ 0 < qa ∧
  sbl ^ 2 ≤ 1 - zb ^ 2 ∧ 0 ≤ sbl ∧
  1 + c.K * sbl ^ 2 ≤ qb ^ 2 ∧ 0 < qb ∧
  0 ≤ v1 ∧ v1 * qa ≤ c.sh * za ∧ 0 ≤ v2 ∧ v2 * qb ≤ c.sh * sbl ∧ 0 ≤ v3 ∧ v3 ≤ c.sh * Y ∧
  c.sh * c.D0 < AL v1 + AL v2 + 2 * AL v3

/-- The rational comparisons of `good_lo`. -/
def LoOK (c : RowC) (za zb Y qP sau T1 qa sbl qb v1 v2 v3 : ℝ) : Prop :=
  0 ≤ Y ∧ Y ≤ c.Ym ∧ Y ≤ 1 ∧ 0 < za ∧
  1 + c.K * zb ^ 2 ≤ qP ^ 2 ∧ 0 ≤ qP ∧
  1 - za ^ 2 ≤ sau ^ 2 ∧ 0 ≤ sau ∧
  0 ≤ c.Vs - c.cr * Y ∧
  (4 / 3 + c.κ * Y / 3) / (2 * sbl) + Y * qP / sbl ≤ T1 ∧
  sau + Y * qP / sbl ≤ T1 ∧
  ((1 - c.Ilo) * zb + Y * qP) ^ 2 + T1 ^ 2 ≤ (c.Vs - c.cr * Y) ^ 2 ∧
  Y * qP ≤ c.Ilo * za ∧
  1 + c.K * za ^ 2 ≤ qa ^ 2 ∧ 0 < qa ∧
  sbl ^ 2 ≤ 1 - zb ^ 2 ∧ 0 < sbl ∧
  1 + c.K * sbl ^ 2 ≤ qb ^ 2 ∧ 0 < qb ∧
  0 ≤ v1 ∧ v1 * qa ≤ c.sh * za ∧ 0 ≤ v2 ∧ v2 * qb ≤ c.sh * sbl ∧ 0 ≤ v3 ∧ v3 ≤ c.sh * Y ∧
  c.sh * c.D0 < AL v1 + AL v2 + 2 * AL v3

theorem good_hi' (p : Params) (c : RowC) (B : RowB p c)
    (za zb Y qP qT sau z0 s0 qa sbl qb v1 v2 v3 : ℝ)
    (h : HiOK c za zb Y qP qT sau z0 s0 qa sbl qb v1 v2 v3)
    {z σ : ℝ} (hz1 : za ≤ z) (hz2 : z ≤ zb) (hσ0 : 0 ≤ σ) (hσz : σ ≤ z)
    (hzσ : z ^ 2 + σ ^ 2 = 1) : Good p z σ Y := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22, h23, h24, h25, h26, h27, h28, h29⟩ := h
  exact good_hi p c B h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
    h21 h22 h23 h24 h25 h26 h27 h28 h29 hz1 hz2 hσ0 hσz hzσ

theorem good_lo' (p : Params) (c : RowC) (B : RowB p c)
    (za zb Y qP sau T1 qa sbl qb v1 v2 v3 : ℝ)
    (h : LoOK c za zb Y qP sau T1 qa sbl qb v1 v2 v3)
    {z σ : ℝ} (hz1 : za ≤ z) (hz2 : z ≤ zb) (hσ0 : 0 ≤ σ) (hzσ' : z ≤ σ)
    (hzσ : z ^ 2 + σ ^ 2 = 1) : Good p z σ Y := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22, h23, h24, h25, h26⟩ := h
  exact good_lo p c B h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
    h21 h22 h23 h24 h25 h26 hz1 hz2 hσ0 hzσ' hzσ

/-- On the branch `σ ≤ z` of the unit circle, `z ≥ 0.7071`. -/
theorem hi_start {z σ : ℝ} (hz : 0 ≤ z) (hσz : σ ≤ z) (hσ0 : 0 ≤ σ) (hzσ : z ^ 2 + σ ^ 2 = 1) :
    (7071 / 10000 : ℝ) ≤ z := by
  have h1 : σ ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ hσ0 hσz 2
  nlinarith

/-- On the branch `z ≤ σ` of the unit circle, `z ≤ 0.70711`. -/
theorem lo_end {z σ : ℝ} (hz : 0 ≤ z) (hzσ' : z ≤ σ) (hzσ : z ^ 2 + σ ^ 2 = 1) :
    z ≤ (70711 / 100000 : ℝ) := by
  have h1 : z ^ 2 ≤ σ ^ 2 := pow_le_pow_left₀ hz hzσ' 2
  nlinarith

end Equal
end FiveZones
