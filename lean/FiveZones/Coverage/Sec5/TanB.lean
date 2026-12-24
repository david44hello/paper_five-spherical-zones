/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Coverage.Sec5.Dist
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Sections 5.4 and 5.5: the distinguished sum for `t ≥ 63/64`

`tan β_i = 1/√(a_i² + E) ≥ s/a_i`, `ab/(a + b) = E + α(1 + 2E) ≤ E + 1/2`, hence
`tan B_s ≥ tan β₁ + tan β₂ ≥ s/(E + 1/2) = 2sw/(1 + t) > 0.99 w`; `B_s < π/2`;
`tan (B_s + β_h) ≥ tan B_s + s z_h ≥ 0.984 w + 0.988 z_h`; and
`B_s ≥ arctan (2sw/(1 + t)) ≥ sw/(1 + w²) > 0.99 w` through `arctan y ≥ y/(1 + y²)`. -/

@[expose] public section
noncomputable section
namespace FiveZones.Coverage.Sec5

open Real Set SphericalZones

theorem cov_tanb_proved (p : Params) (hp : p.Admissible) (ht : 63 / 64 ≤ p.t) :
    let E := p.t / (1 - p.t)
    let w := 1 - p.t
    let a := (1 / 2 + p.δ) * p.H0
    let b := (1 / 2 - p.δ) * p.H0
    tan (p.width 0) = 1 / √(a ^ 2 + E) ∧ tan (p.width 1) = 1 / √(b ^ 2 + E) ∧
    E ≤ b ∧ b ≤ a ∧ p.s / a ≤ tan (p.width 0) ∧ p.s / b ≤ tan (p.width 1) ∧
    a * b / (a + b) = E + p.α * (1 + 2 * E) ∧ E + p.α * (1 + 2 * E) ≤ E + 1 / 2 ∧
    p.s / (E + 1 / 2) = 2 * p.s * w / (1 + p.t) ∧
    2 * p.s * w / (1 + p.t) ≤ tan (p.width 0 + p.width 1) ∧
    99 / 100 * w < 2 * p.s * w / (1 + p.t) ∧
    63 ≤ b ∧ p.width 0 + p.width 1 < π / 2 ∧
    (∀ h, 984 / 1000 * w + 988 / 1000 * p.z h ≤ tan (p.width 0 + p.width 1 + p.width (hw h))) ∧
    arctan (2 * p.s * w / (1 + p.t)) ≤ p.width 0 + p.width 1 ∧ 2 * p.s / (1 + p.t) ≤ 1 ∧
    p.s * w / (1 + w ^ 2) ≤ p.width 0 + p.width 1 ∧ 99 / 100 * w < p.s * w / (1 + w ^ 2) := by
  dsimp only
  have hwp := w_pos hp ht
  have hwp' := hwp.ne'
  have ht1 := Lens.t_lt_one hp ht
  have hs := Lens.s_pos hp ht
  have hs1 := Lens.s_lt hp ht
  have hsge := Lens.s_ge hp ht
  have hs2 := Lens.s_sq hp ht
  have hα := hp.α_pos
  have hE := E_pos hp ht
  have hEb := E_le_b hp ht
  have hba := b_le_a hp ht
  have hb63 := b_ge hp ht
  have hapos : 0 < (1 / 2 + p.δ) * p.H0 := by linarith
  have hbpos : 0 < (1 / 2 - p.δ) * p.H0 := by linarith
  -- the two tangents
  have hT0 := tan_width0 hp ht
  have hT1 := tan_width1 hp ht
  obtain ⟨hsa, hT0a⟩ := tan_dist_bounds hp ht (A := (1 / 2 + p.δ) * p.H0) (by linarith)
  obtain ⟨hsb, hT1b⟩ := tan_dist_bounds hp ht (A := (1 / 2 - p.δ) * p.H0) hEb
  rw [← hT0] at hsa hT0a
  rw [← hT1] at hsb hT1b
  have hX0 : 0 ≤ tan (p.width 0) := le_trans (div_nonneg hs.le hapos.le) hsa
  have hX1 : 0 ≤ tan (p.width 1) := le_trans (div_nonneg hs.le hbpos.le) hsb
  have hX0' : tan (p.width 0) ≤ 1 / 63 :=
    hT0a.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have hX1' : tan (p.width 1) ≤ 1 / 63 := hT1b.trans (one_div_le_one_div_of_le (by norm_num) hb63)
  have hXXle : tan (p.width 0) * tan (p.width 1) ≤ 1 / 63 * (1 / 63) :=
    mul_le_mul hX0' hX1' hX1 (by norm_num)
  have hXX : tan (p.width 0) * tan (p.width 1) < 1 := by linarith
  -- the distinguished sum `B_s = arctan TB`
  obtain ⟨TB, hTB⟩ : ∃ T, T = (tan (p.width 0) + tan (p.width 1)) /
      (1 - tan (p.width 0) * tan (p.width 1)) := ⟨_, rfl⟩
  have hB : p.width 0 + p.width 1 = arctan TB := by
    rw [hTB, ← arctan_add hXX, arctan_tan_width0 hp ht, arctan_tan_width1 hp ht]
  have hTBge : tan (p.width 0) + tan (p.width 1) ≤ TB := by
    rw [hTB, le_div_iff₀ (by linarith)]
    linarith [mul_nonneg (add_nonneg hX0 hX1) (mul_nonneg hX0 hX1)]
  have hTBlt : TB < 1 := by
    rw [hTB, div_lt_one (by linarith)]
    linarith
  -- `ab/(a + b) = E + α(1 + 2E)`
  have hH0 := Collar.H0_eq p hp ht
  have hδ2 := Collar.δ_sq p hp ht
  have key : 1 / 4 - p.δ ^ 2 = p.α * (p.α + p.t + p.α * p.t) / (1 - p.t) := by
    rw [hδ2]
    field_simp
    ring
  have hH0ne : p.H0 ≠ 0 := by rw [hH0]; exact one_div_ne_zero hα.ne'
  have hprod : (1 / 2 + p.δ) * p.H0 * ((1 / 2 - p.δ) * p.H0) /
      ((1 / 2 + p.δ) * p.H0 + (1 / 2 - p.δ) * p.H0) =
        p.t / (1 - p.t) + p.α * (1 + 2 * (p.t / (1 - p.t))) := by
    rw [show (1 / 2 + p.δ) * p.H0 * ((1 / 2 - p.δ) * p.H0) = (1 / 4 - p.δ ^ 2) * p.H0 * p.H0 by
        ring,
      show (1 / 2 + p.δ) * p.H0 + (1 / 2 - p.δ) * p.H0 = p.H0 by ring, mul_div_assoc,
      div_self hH0ne, mul_one, key, hH0]
    field_simp
    ring
  -- `E + α(1 + 2E) ≤ E + 1/2`
  have hhalf : p.t / (1 - p.t) + p.α * (1 + 2 * (p.t / (1 - p.t))) ≤ p.t / (1 - p.t) + 1 / 2 := by
    have e1 : p.α * (1 + 2 * (p.t / (1 - p.t))) = p.α * (1 + p.t) / (1 - p.t) := by
      field_simp
      ring
    have := Lens.two_alpha hp ht
    rw [e1, add_le_add_iff_left, div_le_iff₀ hwp]
    linarith
  -- `s/(E + 1/2) = 2sw/(1 + t)`
  have hsE : p.s / (p.t / (1 - p.t) + 1 / 2) = 2 * p.s * (1 - p.t) / (1 + p.t) := by
    have e2 : p.t / (1 - p.t) + 1 / 2 = (1 + p.t) / (2 * (1 - p.t)) := by
      field_simp
      ring
    rw [e2, div_div_eq_mul_div]
    ring
  -- `2sw/(1 + t) ≤ tan β₁ + tan β₂`
  have hden : 0 < p.t / (1 - p.t) + p.α * (1 + 2 * (p.t / (1 - p.t))) := by
    have : 0 ≤ p.α * (1 + 2 * (p.t / (1 - p.t))) := mul_nonneg hα.le (by linarith)
    linarith
  have hsum : 2 * p.s * (1 - p.t) / (1 + p.t) ≤ tan (p.width 0) + tan (p.width 1) := by
    calc 2 * p.s * (1 - p.t) / (1 + p.t) = p.s / (p.t / (1 - p.t) + 1 / 2) := hsE.symm
      _ ≤ p.s / (p.t / (1 - p.t) + p.α * (1 + 2 * (p.t / (1 - p.t)))) :=
        div_le_div_of_nonneg_left hs.le hden hhalf
      _ = p.s / ((1 / 2 + p.δ) * p.H0) + p.s / ((1 / 2 - p.δ) * p.H0) := by
        rw [div_add_div_harm hapos hbpos, hprod]
      _ ≤ tan (p.width 0) + tan (p.width 1) := add_le_add hsa hsb
  -- `0.99 w < 2sw/(1 + t)`
  have k99 : 99 / 100 * (1 + p.t) < 2 * p.s := by
    rw [← hs2]
    linarith [mul_nonneg (sub_nonneg.2 hsge) (sub_nonneg.2 hs1.le)]
  have h11 : 99 / 100 * (1 - p.t) < 2 * p.s * (1 - p.t) / (1 + p.t) := by
    rw [lt_div_iff₀ (by linarith)]
    linarith [mul_lt_mul_of_pos_right k99 hwp]
  -- `2s/(1 + t) ≤ 1`
  have k16 : 2 * p.s ≤ 1 + p.t := by rw [← hs2]; linarith [sq_nonneg (1 - p.s)]
  have h16 : 2 * p.s / (1 + p.t) ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact k16
  -- `0.984 w + 0.988 z_h ≤ tan (B_s + β_h)`
  have h14 : ∀ h, 984 / 1000 * (1 - p.t) + 988 / 1000 * p.z h ≤
      tan (p.width 0 + p.width 1 + p.width (hw h)) := by
    intro h
    have hz := Lens.z_pos hp ht h
    have hsz := Lens.sz_lt hp ht h
    have hsz0 := Lens.sz_pos hp ht h
    have hTB0 : 0 ≤ TB := by linarith
    have hprod' : TB * (p.s * p.z h) < 1 := by
      linarith [mul_nonneg hTB0 (sub_nonneg.2 hsz.le)]
    rw [hB, Lens.width_hw hp ht h]
    have := add_le_tan_arctan_add hTB0 hsz0.le hprod'
    have hszge : 124 / 125 * p.z h ≤ p.s * p.z h := mul_le_mul_of_nonneg_right hsge hz.le
    linarith
  -- `s w/(1 + w²) ≤ B_s`
  have h17 : p.s * (1 - p.t) / (1 + (1 - p.t) ^ 2) ≤ p.width 0 + p.width 1 := by
    obtain ⟨y, hy⟩ : ∃ y, y = 2 * p.s * (1 - p.t) / (1 + p.t) := ⟨_, rfl⟩
    have hy0 : 0 ≤ y := by rw [hy]; exact div_nonneg (mul_pos (mul_pos two_pos hs) hwp).le (by linarith)
    have hyw : y ≤ 1 - p.t := by
      rw [hy, div_le_iff₀ (by linarith)]
      linarith [mul_le_mul_of_nonneg_left k16 hwp.le]
    have hsy : p.s * (1 - p.t) ≤ y := by
      rw [hy, le_div_iff₀ (by linarith)]
      linarith [mul_nonneg (mul_pos hs hwp).le hwp.le]
    have hy2 : y ^ 2 ≤ (1 - p.t) ^ 2 := by linarith [mul_le_mul hyw hyw hy0 hwp.le]
    have hfrac : p.s * (1 - p.t) / (1 + (1 - p.t) ^ 2) ≤ y / (1 + y ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [mul_le_mul_of_nonneg_left hy2 (mul_pos hs hwp).le,
        mul_le_mul_of_nonneg_right hsy (by positivity : (0 : ℝ) ≤ 1 + (1 - p.t) ^ 2)]
    calc p.s * (1 - p.t) / (1 + (1 - p.t) ^ 2) ≤ y / (1 + y ^ 2) := hfrac
      _ ≤ arctan y := div_one_add_sq_le_arctan hy0
      _ ≤ p.width 0 + p.width 1 := by
        rw [hB]
        rw [hy]
        exact arctan_mono (hsum.trans hTBge)
  -- `0.99 w < s w/(1 + w²)`
  have h18 : 99 / 100 * (1 - p.t) < p.s * (1 - p.t) / (1 + (1 - p.t) ^ 2) := by
    rw [lt_div_iff₀ (by positivity)]
    have hw64 : 1 - p.t ≤ 1 / 64 := by linarith
    have hw2 : (1 - p.t) ^ 2 ≤ 1 / 4096 := by
      linarith [mul_le_mul hw64 hw64 hwp.le (by norm_num : (0 : ℝ) ≤ 1 / 64)]
    have k : 99 / 100 * (1 + (1 - p.t) ^ 2) < p.s := by linarith
    linarith [mul_lt_mul_of_pos_left k hwp]
  refine ⟨hT0, hT1, hEb, hba, hsa, hsb, hprod, hhalf, hsE, ?_, h11, hb63, ?_, h14, ?_, h16, h17,
    h18⟩
  · rw [hB, tan_arctan]
    exact hsum.trans hTBge
  · rw [hB]
    exact arctan_lt_pi_div_two _
  · rw [hB]
    exact arctan_mono (hsum.trans hTBge)

end FiveZones.Coverage.Sec5
