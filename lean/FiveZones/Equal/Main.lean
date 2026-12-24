/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Equal.Inst

/-! # Proposition 4.1: two balls of equal radius

For `0 < α ≤ 1/10`, `0 < t ≤ 13/25`, positive deficit `L = π/2 - ∑ β` and a widest horizontal
wall `h`, each of the two cells `onlyPos j` (`j ≠ h`) contains a ball of radius `> L/2`.

The widest horizontal wall has the smallest reference angle `A_h` (half-widths increase with
`z = cos A`), so `A_h ≤ π/3` and `z_h = cos A_h ∈ [1/2, 1]`. The parameters fall in one of five
rows (`Inst.lean`); on each row `z_h` lies in one of the subintervals of `Rows.lean`, which provides
the parameter `y` of `prop41_of_scalar`. -/

@[expose] public section
noncomputable section
namespace FiveZones

open Real Set SphericalZones
open scoped RealInnerProductSpace BigOperators

namespace Equal

/-- `φ(z) = z/√(1 + K z²)` increases strictly for `K ≥ 0`. -/
theorem phi_strict {K a b : ℝ} (hK : 0 ≤ K) (ha : 0 ≤ a) (hab : a < b) :
    a / √(1 + K * a ^ 2) < b / √(1 + K * b ^ 2) := by
  have hb : 0 ≤ b := ha.trans hab.le
  have hpa : 0 < √(1 + K * a ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hpb : 0 < √(1 + K * b ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [div_lt_div_iff₀ hpa hpb]
  have e1 : a * √(1 + K * b ^ 2) = √(a ^ 2 * (1 + K * b ^ 2)) := by
    rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]
  have e2 : b * √(1 + K * a ^ 2) = √(b ^ 2 * (1 + K * a ^ 2)) := by
    rw [Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq hb]
  rw [e1, e2]
  apply Real.sqrt_lt_sqrt (by positivity)
  have : a ^ 2 < b ^ 2 := by nlinarith
  nlinarith

/-- A horizontal half-width is `arctan (s φ(z))`. -/
theorem width_hw (p : Params) (hp : p.Admissible) (ht1 : p.t < 1) (i : Fin 3) :
    p.width (hw i) = arctan (p.s * fφ p (p.z i)) := by
  have ht0 := hp.t_pos
  have hzpos : ∀ i, 0 < p.z i := fun i =>
    cos_pos_of_mem_Ioo ⟨by linarith [hp.A_pos i, pi_pos], hp.A_lt i⟩
  have hv := one_lt_norm p ht0 ht1 hzpos
  rw [show p.width (hw i) = arcsin (1 / ‖p.scaledPole (hw i)‖) from rfl, arcsin_inv_eq (hv _),
    sqrt_normsqh p ht0 ht1 i (hzpos i) (z_le_one p i)]
  have hs := s_pos p ht0
  have h1 := one_add_K_pos p ht0 ht1 (hzpos i).le (z_le_one p i)
  have h2 := hzpos i
  have hpos : 0 < √(1 + fK p * p.z i ^ 2) / (p.s * p.z i) := by positivity
  rw [← arctan_inv_of_pos hpos, inv_div]
  unfold fφ
  congr 1
  ring

/-- The widest horizontal wall has the smallest reference angle. -/
theorem A_le_of_wide (p : Params) (hp : p.Admissible) (ht1 : p.t < 1) (hK : 0 ≤ fK p)
    {h j : Fin 3} (hwj : p.width (hw j) ≤ p.width (hw h)) : p.A h ≤ p.A j := by
  by_contra hlt
  push_neg at hlt
  have hz : p.z h < p.z j :=
    cos_lt_cos_of_nonneg_of_le_pi (hp.A_pos j).le (by linarith [hp.A_lt h, pi_pos]) hlt
  have hzh : 0 ≤ p.z h := (cos_pos_of_mem_Ioo ⟨by linarith [hp.A_pos h, pi_pos], hp.A_lt h⟩).le
  have hφ : fφ p (p.z h) < fφ p (p.z j) := phi_strict hK hzh hz
  have hs := s_pos p hp.t_pos
  have : p.width (hw h) < p.width (hw j) := by
    rw [width_hw p hp ht1, width_hw p hp ht1]
    exact arctan_strictMono (mul_lt_mul_of_pos_left hφ hs)
  linarith

theorem third_index : ∀ h j : Fin 3, j ≠ h → ∃ k : Fin 3, k ≠ h ∧ k ≠ j := by decide

end Equal

open Equal in
/-- **Proposition 4.1.** -/
theorem prop_4_1_proved (p : Params) (hp : p.Admissible) (hα : p.α ≤ 1 / 10) (ht : p.t ≤ 13 / 25)
    (hL : ∑ i, p.width i < π / 2) (h : Fin 3) (hwide : ∀ j, p.width (hw j) ≤ p.width (hw h)) :
    ∀ j, j ≠ h → ∃ x : Vec 4, ∃ r : ℝ, (π / 2 - ∑ i, p.width i) / 2 < r ∧
      Fits p.pole p.width (onlyPos j) x r := by
  intro j hj
  obtain ⟨k, hkh, hkj⟩ := third_index h j hj
  have ht1 : p.t < 1 := by linarith
  -- `K ≥ 0` on both branches
  have hK : 0 ≤ fK p := by
    by_cases hcl : p.t ≤ p.tj
    · have A : ClipA p := ⟨hp.α_pos, hα, hp.t_pos, hcl⟩
      rw [A.K_eq]; have := A.om_pos; positivity
    · have A : InterA p := ⟨hp.α_pos, hα, not_le.mp hcl, hp.t_le, ht⟩
      rw [A.K_eq]
  have hAj : p.A h ≤ p.A j := A_le_of_wide p hp ht1 hK (hwide j)
  have hAk : p.A h ≤ p.A k := A_le_of_wide p hp ht1 hK (hwide k)
  have R : Tri p h j k := tri_of p hp (Ne.symm hj) (Ne.symm hkh) (Ne.symm hkj) hAj hAk
  -- the point `(z_h, σ_h)`
  have hsum := A_sum_perm p hp.A_sum h j k (Ne.symm hj) (Ne.symm hkh) (Ne.symm hkj)
  have hA3 : p.A h ≤ π / 3 := by linarith
  have hA0 := hp.A_pos h
  have hz12 : 1 / 2 ≤ p.z h := by
    have := cos_le_cos_of_nonneg_of_le_pi hA0.le (by linarith [pi_pos]) hA3
    rw [cos_pi_div_three] at this
    exact this
  have hz1 : p.z h ≤ 1 := cos_le_one _
  have hσ0 : 0 ≤ sin (p.A h) := sin_nonneg_of_nonneg_of_le_pi hA0.le (by linarith [pi_pos])
  have hzσ : p.z h ^ 2 + sin (p.A h) ^ 2 = 1 := cos_sq_add_sin_sq (p.A h)
  -- the rows
  obtain ⟨y, hy⟩ : ∃ y, Good p (p.z h) (sin (p.A h)) y := by
    by_cases hcl : p.t ≤ p.tj
    · have A : ClipA p := ⟨hp.α_pos, hα, hp.t_pos, hcl⟩
      by_cases h1 : p.t ≤ 1 / 4
      · exact cover_rC1 p (rowB_rC1 A h1) hz12 hz1 hσ0 hzσ
      by_cases h2 : p.t ≤ 2 / 5
      · exact cover_rC2 p (rowB_rC2 A (by linarith) h2) hz12 hz1 hσ0 hzσ
      · exact cover_rC3 p (rowB_rC3 A (by linarith)) hz12 hz1 hσ0 hzσ
    · have A : InterA p := ⟨hp.α_pos, hα, not_le.mp hcl, hp.t_le, ht⟩
      by_cases h1 : p.t ≤ 1 / 2
      · exact cover_rI1 p (rowB_rI1 A h1) hz12 hz1 hσ0 hzσ
      · exact cover_rI2 p (rowB_rI2 A (by linarith)) hz12 hz1 hσ0 hzσ
  exact prop41_of_good p hp ht1 R hK y hy

end FiveZones
