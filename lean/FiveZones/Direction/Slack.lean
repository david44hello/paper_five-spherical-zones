/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Checks
public import FiveZones.Direction.Interval
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! # Appendix A.2: from the three positive slacks to the angular tests (3.1)

With `d₁ = N₁ / C_b`, `d₂ = N₂ / C_b`, `d₀ = N₀ / (√M C_p)` and `T₁ = √(C_b² - N₁²)`,
`T₂ = √(C_b² - N₂²)`, `T₀ = √(M C_p² - N₀²)` (Appendix A.2), the slacks `m₁₂, m₀₁, m₀₂` are
the tests (3.1) with their positive denominators cleared. -/

@[expose] public section
noncomputable section
namespace FiveZones.Direction

open Real Set

theorem le_of_sq_le_sq_of_nonneg' {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) :
    a ≤ b := by
  have := sqrt_le_sqrt h
  rwa [sqrt_sq ha, sqrt_sq hb] at this

/-- `sin (b - a) sin (b + a) = cos² a - cos² b`. -/
theorem sin_mul_sin_eq (a b : ℝ) : sin (b - a) * sin (b + a) = cos a ^ 2 - cos b ^ 2 := by
  rw [sin_sub, sin_add]
  linear_combination cos a ^ 2 * sin_sq_add_cos_sq b - cos b ^ 2 * sin_sq_add_cos_sq a

/-- `√(1 - (N / C)²) = √(C² - N²) / C`. -/
theorem sqrt_one_sub_div_sq {N C : ℝ} (hC : 0 < C) :
    √(1 - (N / C) ^ 2) = √(C ^ 2 - N ^ 2) / C := by
  have e : 1 - (N / C) ^ 2 = (C ^ 2 - N ^ 2) / C ^ 2 := by
    have := hC.ne'
    field_simp
    try ring
  rw [e, sqrt_div' _ (sq_nonneg C), sqrt_sq hC.le]

/-- A positive slack with denominators `A, B > 0` cleared is the test (3.1). -/
theorem test_of_slack {u A B NA NB TA TB X : ℝ} (hA : 0 < A) (hB : 0 < B) (h : 0 < X)
    (hX : X = u * A * B + TA * TB - NA * NB) :
    NA / A * (NB / B) ≤ u + TA / A * (TB / B) := by
  have hAB := mul_pos hA hB
  have e : X / (A * B) = u + TA / A * (TB / B) - NA / A * (NB / B) := by
    rw [hX]
    field_simp
    try ring
  have := div_pos h hAB
  linarith

open Checks

/-- **Appendix A.2.** What the slack test certifies. -/
theorem slice_dirs (D : SliceData) (hdom : D.domain) (h12 : 0 < D.m12) (h01 : 0 < D.m01)
    (h02 : 0 < D.m02) (hF : 0 ≤ D.F) (hb1 : 0 ≤ D.b1) (hb2 : 0 ≤ D.b2) (hM : 0 < D.M) :
    ∃ d0 d1 d2 : ℝ, (0 ≤ d0 ∧ d0 ≤ 1) ∧ (0 < d1 ∧ d1 ≤ 1) ∧ (0 < d2 ∧ d2 ≤ 1) ∧
      d1 * d2 ≤ D.u12 + √(1 - d1 ^ 2) * √(1 - d2 ^ 2) ∧
      d0 * d1 ≤ D.u1e0 + √(1 - d0 ^ 2) * √(1 - d1 ^ 2) ∧
      d0 * d2 ≤ D.u2e0 + √(1 - d0 ^ 2) * √(1 - d2 ^ 2) ∧
      (∀ x, d1 ≤ x → D.N1 ≤ x * D.Cb) ∧ (∀ x, d2 ≤ x → D.N2 ≤ x * D.Cb) ∧
      (∀ c, d0 ≤ c → (1 + D.M) * cos (D.b1 + D.b2) ^ 2 ≤ (1 + c ^ 2 * D.M) * D.Cp ^ 2) ∧
      0 < D.Cb ∧ D.Cb ≤ 1 ∧ 0 < D.Cp ∧ D.Cp ≤ 1 := by
  obtain ⟨hd1, hd2, hd3, hd4, hd5, hd6, -, hd8, -, hd10, -, -⟩ := hdom
  have hlam : SliceData.lam = 7 / 20 := rfl
  have hη : D.η = (1 - 7 / 20) * D.b1 := by show (1 - SliceData.lam) * D.b1 = _; rw [hlam]
  have hp : D.p = D.b2 + 7 / 20 * D.b1 := by show D.b2 + SliceData.lam * D.b1 = _; rw [hlam]
  have hη0 : 0 ≤ D.η := hd10
  have hp0 : 0 ≤ D.p := by rw [hp]; linarith
  -- the cosines
  have hCb : 0 < D.Cb := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hd2⟩
  have hN1 : 0 < D.N1 := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hd3⟩
  have hN2 : 0 < D.N2 := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hd4⟩
  have hCp : 0 < D.Cp := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hd1⟩
  have hc12 : 0 < cos (D.b1 + D.b2) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hd5⟩
  have hN1C : D.N1 ≤ D.Cb :=
    cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos]) (by linarith)
  have hN2C : D.N2 ≤ D.Cb :=
    cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos]) (by rw [hη]; linarith)
  have hc12p : cos (D.b1 + D.b2) ≤ D.Cp :=
    cos_le_cos_of_nonneg_of_le_pi hp0 (by linarith [pi_pos]) (by rw [hp]; linarith)
  have hCb1 : D.Cb ≤ 1 := cos_le_one _
  have hCp1 : D.Cp ≤ 1 := cos_le_one _
  -- `T₁, T₂, G`
  have hT1 : D.T1 = √(D.Cb ^ 2 - D.N1 ^ 2) := by
    show √(max 0 (sin (D.b2 - D.η) * sin (2 * D.F + D.b2 + D.η))) = _
    rw [show D.b2 - D.η = (D.F + D.b2) - (D.F + D.η) by ring,
      show 2 * D.F + D.b2 + D.η = (D.F + D.b2) + (D.F + D.η) by ring, sin_mul_sin_eq,
      max_eq_right]
    · rfl
    · show 0 ≤ D.Cb ^ 2 - D.N1 ^ 2
      nlinarith
  have hT2 : D.T2 = √(D.Cb ^ 2 - D.N2 ^ 2) := by
    show √(max 0 (sin (D.b1 - D.η) * sin (2 * D.F + D.b1 + D.η))) = _
    rw [show D.b1 - D.η = (D.F + D.b1) - (D.F + D.η) by ring,
      show 2 * D.F + D.b1 + D.η = (D.F + D.b1) + (D.F + D.η) by ring, sin_mul_sin_eq,
      max_eq_right]
    · rfl
    · show 0 ≤ D.Cb ^ 2 - D.N2 ^ 2
      nlinarith
  have hG : D.G = D.Cp ^ 2 - cos (D.b1 + D.b2) ^ 2 := by
    show sin D.η * sin (2 * D.U - (1 + SliceData.lam) * D.b1) = _
    have e1 : 2 * D.U - (1 + SliceData.lam) * D.b1 = π - ((D.b1 + D.b2) + D.p) := by
      show 2 * (π / 2 - D.b2) - (1 + SliceData.lam) * D.b1 = _
      rw [hp, hlam]
      ring
    have e2 : D.η = (D.b1 + D.b2) - D.p := by rw [hη, hp]; ring
    rw [e1, sin_pi_sub, e2, sin_mul_sin_eq]
    rfl
  have hG0 : 0 ≤ D.G := by rw [hG]; nlinarith
  -- `N₀, T₀`
  have hsM := sqrt_pos.mpr hM
  have hK : 0 < √D.M * D.Cp := mul_pos hsM hCp
  have hK2 : (√D.M * D.Cp) ^ 2 = D.M * D.Cp ^ 2 := by rw [mul_pow, sq_sqrt hM.le]
  have hN0sq : D.N0 ^ 2 = max 0 (D.M * cos (D.b1 + D.b2) ^ 2 - D.G) :=
    sq_sqrt (le_max_left _ _)
  have hN00 : 0 ≤ D.N0 := sqrt_nonneg _
  have hsum : D.N0 ^ 2 + max 0 (min (D.M * D.Cp ^ 2) ((1 + D.M) * D.G)) = D.M * D.Cp ^ 2 := by
    rw [hN0sq]
    rcases le_or_gt 0 (D.M * cos (D.b1 + D.b2) ^ 2 - D.G) with h | h
    · rw [max_eq_right h, min_eq_right (by rw [hG] at h ⊢; nlinarith),
        max_eq_right (mul_nonneg (by linarith) hG0)]
      rw [hG]
      ring
    · rw [max_eq_left h.le, min_eq_left (by rw [hG] at h ⊢; nlinarith),
        max_eq_right (mul_nonneg hM.le (sq_nonneg _))]
      ring
  have hT0 : D.T0 = √(D.M * D.Cp ^ 2 - D.N0 ^ 2) := by
    show √(max 0 (min (D.M * D.Cp ^ 2) ((1 + D.M) * D.G))) = _
    congr 1
    linarith
  have hN0K : D.N0 ≤ √D.M * D.Cp := by
    apply le_of_sq_le_sq_of_nonneg' hN00 hK.le
    rw [hK2]
    have := le_max_left 0 (min (D.M * D.Cp ^ 2) ((1 + D.M) * D.G))
    linarith
  refine ⟨D.N0 / (√D.M * D.Cp), D.N1 / D.Cb, D.N2 / D.Cb,
    ⟨div_nonneg hN00 hK.le, (div_le_one hK).mpr hN0K⟩,
    ⟨div_pos hN1 hCb, (div_le_one hCb).mpr hN1C⟩,
    ⟨div_pos hN2 hCb, (div_le_one hCb).mpr hN2C⟩, ?_, ?_, ?_, ?_, ?_, ?_, hCb, hCb1, hCp, hCp1⟩
  · rw [sqrt_one_sub_div_sq hCb, sqrt_one_sub_div_sq hCb, ← hT1, ← hT2]
    exact test_of_slack hCb hCb h12 (by unfold SliceData.m12; ring)
  · rw [sqrt_one_sub_div_sq hK, sqrt_one_sub_div_sq hCb, hK2, ← hT0, ← hT1]
    exact test_of_slack hK hCb h01 (by unfold SliceData.m01; ring)
  · rw [sqrt_one_sub_div_sq hK, sqrt_one_sub_div_sq hCb, hK2, ← hT0, ← hT2]
    exact test_of_slack hK hCb h02 (by unfold SliceData.m02; ring)
  · intro x hx
    rw [div_le_iff₀ hCb] at hx
    exact hx
  · intro x hx
    rw [div_le_iff₀ hCb] at hx
    exact hx
  · intro c hc
    have hc0 : 0 ≤ c := le_trans (div_nonneg hN00 hK.le) hc
    rw [div_le_iff₀ hK] at hc
    have h1 : D.N0 ^ 2 ≤ (c * (√D.M * D.Cp)) ^ 2 := pow_le_pow_left₀ hN00 hc 2
    rw [mul_pow, hK2] at h1
    have h2 : D.M * cos (D.b1 + D.b2) ^ 2 - D.G ≤ D.N0 ^ 2 := by
      rw [hN0sq]
      exact le_max_right _ _
    rw [hG] at h2
    linarith

end FiveZones.Direction
