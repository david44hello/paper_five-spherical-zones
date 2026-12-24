/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Coverage.EqB.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Section 4.2, angular interpolation: the row lower bounds on `F`

`cov_eq42_rowF_proved`. With `w = s z/√(1 + K z²)` (`z = sin x`) and `M = m² = K + t`,
`sin (arctan w) = s z/√(1 + M z²)`. Then `sin θ ≤ θ` gives `F ≥ z/√(1 + m² z²)` (first row),
`θ ≥ sin θ + sin³ θ/6` gives `F ≥ g + t g³/6` with `g = z/√(1 + m² z²)` (second row), and the
monotonicity of `arctan v / v` gives the third row. For the equilateral triangle the horizontal
half-widths `3 arctan (s φ(1/2))` exceed the deficit bound `s D₀` of each row of `Equal/Inst.lean`
(both branches, `t ≤ 13/25`), so the five half-widths cover `π/2`. -/

@[expose] public section
noncomputable section
namespace FiveZones.Coverage.EqB

open Real Set SphericalZones Equal
open scoped BigOperators

/-- `sin θ + sin³ θ / 6 ≤ θ` for `θ ≥ 0` (the derivative is `(1 - cos θ)²(2 + cos θ)/2 ≥ 0`). -/
theorem sin_add_cube_le {θ : ℝ} (hθ : 0 ≤ θ) : sin θ + sin θ ^ 3 / 6 ≤ θ := by
  have hd : ∀ u : ℝ, HasDerivAt (fun u => u - (sin u + sin u ^ 3 / 6))
      (1 - (cos u + 3 * sin u ^ 2 * cos u / 6)) u := by
    intro u
    have h1 := (hasDerivAt_sin u).pow 3
    exact ((hasDerivAt_id' u).sub ((hasDerivAt_sin u).add (h1.div_const 6))).congr_deriv
      (by norm_num <;> ring)
  have := mono_from_zero hd (fun u _ => by
    have hc := neg_one_le_cos u
    have e : sin u ^ 2 = 1 - cos u ^ 2 := by linarith [sin_sq_add_cos_sq u]
    have hp : 0 ≤ (1 - cos u) ^ 2 * (2 + cos u) := mul_nonneg (sq_nonneg _) (by linarith)
    show 0 ≤ 1 - (cos u + 3 * sin u ^ 2 * cos u / 6)
    rw [e]
    nlinarith) hθ
  norm_num at this
  linarith

/-- With `w = s z/√(1 + K z²)` and `M = K + t`, `sin (arctan w) = s z/√(1 + M z²)`. -/
theorem sin_arctan_ratio {s t z K M : ℝ} (hs2 : s ^ 2 = t) (hM : M = K + t)
    (hD : 0 < 1 + K * z ^ 2) :
    sin (arctan (s * z / √(1 + K * z ^ 2))) = s * z / √(1 + M * z ^ 2) := by
  rw [sin_arctan]
  have hDs : 0 < √(1 + K * z ^ 2) := Real.sqrt_pos.mpr hD
  have e : 1 + (s * z / √(1 + K * z ^ 2)) ^ 2 = (1 + M * z ^ 2) / (1 + K * z ^ 2) := by
    rw [div_pow, mul_pow, hs2, Real.sq_sqrt hD.le, one_add_div hD.ne', hM]
    ring
  rw [e, Real.sqrt_div' _ hD.le, div_div_div_cancel_right₀ hDs.ne']

/-- `F ≥ g + t g³/6` with `g = z/√(1 + M z²)`. -/
theorem F_lower {s t z K M : ℝ} (hs : 0 < s) (hs2 : s ^ 2 = t) (hM : M = K + t) (hz : 0 ≤ z)
    (hD : 0 < 1 + K * z ^ 2) :
    z / √(1 + M * z ^ 2) + t * (z / √(1 + M * z ^ 2)) ^ 3 / 6 ≤
      arctan (s * z / √(1 + K * z ^ 2)) / s := by
  have hw : 0 ≤ s * z / √(1 + K * z ^ 2) := by positivity
  have h := sin_add_cube_le (arctan_nonneg.mpr hw)
  rw [sin_arctan_ratio hs2 hM hD] at h
  rw [le_div_iff₀ hs]
  have e1 : s * z / √(1 + M * z ^ 2) = s * (z / √(1 + M * z ^ 2)) := by ring
  rw [e1] at h
  have e2 : (z / √(1 + M * z ^ 2) + t * (z / √(1 + M * z ^ 2)) ^ 3 / 6) * s =
      s * (z / √(1 + M * z ^ 2)) + (s * (z / √(1 + M * z ^ 2))) ^ 3 / 6 := by
    rw [← hs2]; ring
  linarith

/-- `z / √(1 + B z²) ≤ z / √(1 + A z²)` for `A ≤ B` (and `1 + A z² > 0`). -/
theorem div_sqrt_anti {A B z : ℝ} (hz : 0 ≤ z) (hA : 0 < 1 + A * z ^ 2) (hAB : A ≤ B) :
    z / √(1 + B * z ^ 2) ≤ z / √(1 + A * z ^ 2) := by
  apply div_le_div_of_nonneg_left hz (Real.sqrt_pos.mpr hA)
  apply Real.sqrt_le_sqrt
  nlinarith [mul_le_mul_of_nonneg_right hAB (sq_nonneg z)]

/-! ### The row bounds on `m²` -/

theorem m2_row1 {p : Params} (A : ClipA p) (ht : p.t ≤ 1 / 4) :
    p.t * (p.α * p.H0) ^ 2 ≤ 375 / 1000 := by
  rw [m2_eq A, div_le_iff₀ A.om_pos]
  have hC : p.C = p.e * (4 - p.e) := rfl
  have he : p.e = 1 - 2 * p.α := rfl
  have hα0 := A.α0
  have hα1 := A.α1
  have ht0 := A.t0
  have h1 : 0 ≤ (12 - 8 * (1 - 2 * p.α) ^ 2) * (1 / 4 - p.t) :=
    mul_nonneg (by nlinarith) (by linarith)
  have h2 : 0 ≤ (3 * (1 - 2 * p.α) - 1) * (2 * p.α) := mul_nonneg (by linarith) (by linarith)
  rw [hC, he]
  nlinarith

theorem m2_row2 {p : Params} (A : ClipA p) (ht : p.t ≤ 2 / 5) :
    p.t * (p.α * p.H0) ^ 2 ≤ 3 / 7 := by
  rw [m2_eq A, div_le_iff₀ A.om_pos]
  have hC : p.C = p.e * (4 - p.e) := rfl
  have he : p.e = 1 - 2 * p.α := rfl
  have hα0 := A.α0
  have hα1 := A.α1
  have ht0 := A.t0
  have h1 : 0 ≤ (12 - 7 * (1 - 2 * p.α) ^ 2) * (2 / 5 - p.t) :=
    mul_nonneg (by nlinarith) (by linarith)
  have h2 : 0 ≤ (3 * (1 - 2 * p.α) - 2) * (2 * p.α) := mul_nonneg (by linarith) (by linarith)
  rw [hC, he]
  nlinarith

/-! ### The equilateral triangle -/

/-- On a row, if `3 AL (s_h/(2q)) ≥ s_h D₀` with `q ≥ √(1 + K/4)`, the five half-widths of the
equilateral triangle cover `π/2`. -/
theorem cover_equi (p : Params) (hp : p.Admissible) (c : RowC) (B : RowB p c) (q : ℝ)
    (hq0 : 0 < q) (hq : 1 + c.K / 4 ≤ q ^ 2)
    (hnum : c.sh * c.D0 ≤ 3 * AL (c.sh * (1 / (2 * q))))
    (heq : ∀ h, p.A h = π / 3) : π / 2 ≤ ∑ i, p.width i := by
  have ht1 := B.t1
  have hs := B.s0
  have hsh := B.sh
  have hK0 := B.K0
  have hz : ∀ i, p.z i = 1 / 2 := fun i => by
    unfold Params.z; rw [heq i, cos_pi_div_three]
  -- the horizontal half-widths
  have hφ : 1 / (2 * q) ≤ fφ p (1 / 2) := by
    unfold fφ
    have h1 : √(1 + fK p * (1 / 2) ^ 2) ≤ q :=
      sqrt_le_of hq0.le (by nlinarith [B.K])
    have h2 : 0 < √(1 + fK p * (1 / 2) ^ 2) := Real.sqrt_pos.mpr (by positivity)
    rw [div_le_div_iff₀ (by positivity) h2]
    linarith
  have hx0 : 0 ≤ 1 / (2 * q) := by positivity
  have hhw : ∀ i : Fin 3, arctan (p.s * (1 / (2 * q))) ≤ p.width (hw i) := by
    intro i
    rw [width_hw p hp ht1 i, hz i]
    exact arctan_le_arctan_iff.mpr (mul_le_mul_of_nonneg_left hφ hs.le)
  have hsc := arctan_scale hs hsh hx0
  have hsh0 : 0 < c.sh := hs.trans_le hsh
  have hAL := AL_le_arctan (mul_nonneg hsh0.le hx0)
  have h3 : p.s * c.D0 ≤ 3 * arctan (p.s * (1 / (2 * q))) := by
    have k1 : c.sh * (p.s * c.D0) ≤ c.sh * (3 * arctan (p.s * (1 / (2 * q)))) := by
      have := mul_le_mul_of_nonneg_left (hnum.trans (by linarith : 3 * AL (c.sh * (1 / (2 * q)))
        ≤ 3 * arctan (c.sh * (1 / (2 * q))))) hs.le
      nlinarith
    exact le_of_mul_le_mul_left k1 hsh0
  -- the two distinguished half-widths
  have hv := one_lt_v hp
  have hE := fE_pos p hp.t_pos ht1
  have hc1 : 0 < fc1 p := Real.sqrt_pos.mpr (by positivity)
  have hw0 : p.width 0 = π / 2 - arctan (fc1 p) := by
    show arcsin (1 / ‖p.scaledPole 0‖) = _
    rw [arcsin_inv_eq (hv 0), normsq0 p ht1]
    rfl
  have hw1 : p.width 1 = π / 2 - arctan (fc2 p) := by
    show arcsin (1 / ‖p.scaledPole 1‖) = _
    rw [arcsin_inv_eq (hv 1), normsq1 p ht1]
    rfl
  have hinv : arctan (1 / fc1 p) = π / 2 - arctan (fc1 p) := by
    rw [one_div, arctan_inv_of_pos hc1]
  have hG := B.G
  rw [Fin.sum_univ_five]
  have e2 : (2 : Fin 5) = hw 0 := rfl
  have e3 : (3 : Fin 5) = hw 1 := rfl
  have e4 : (4 : Fin 5) = hw 2 := rfl
  rw [e2, e3, e4, hw0, hw1]
  have := hhw 0; have := hhw 1; have := hhw 2
  linarith

set_option maxHeartbeats 4000000 in
theorem equi_cover (p : Params) (hp : p.Admissible) (hα : p.α ≤ 1 / 10) (ht : p.t ≤ 13 / 25)
    (heq : ∀ h, p.A h = π / 3) : π / 2 ≤ ∑ i, p.width i := by
  by_cases hcl : p.t ≤ p.tj
  · have A : ClipA p := ⟨hp.α_pos, hα, hp.t_pos, hcl⟩
    by_cases h1 : p.t ≤ 1 / 4
    · exact cover_equi p hp rC1 (rowB_rC1 A h1) (10413 / 10000) (by norm_num)
        (by norm_num [rC1]) (by norm_num [rC1, AL]) heq
    by_cases h2 : p.t ≤ 2 / 5
    · exact cover_equi p hp rC2 (rowB_rC2 A (by linarith) h2) (10157 / 10000) (by norm_num)
        (by norm_num [rC2]) (by norm_num [rC2, AL]) heq
    · exact cover_equi p hp rC3 (rowB_rC3 A (by linarith)) (10036 / 10000) (by norm_num)
        (by norm_num [rC3]) (by norm_num [rC3, AL]) heq
  · have A : InterA p := ⟨hp.α_pos, hα, not_le.mp hcl, hp.t_le, ht⟩
    by_cases h1 : p.t ≤ 1 / 2
    · exact cover_equi p hp rI1 (rowB_rI1 A h1) 1 (by norm_num)
        (by norm_num [rI1]) (by norm_num [rI1, AL]) heq
    · exact cover_equi p hp rI2 (rowB_rI2 A (by linarith)) 1 (by norm_num)
        (by norm_num [rI2]) (by norm_num [rI2, AL]) heq

/-- Section 4.2, angular interpolation, the row lower bounds on `F`: first row
`m² ≤ 0.375` and `F ≥ z/√(1 + 0.375 z²)`; second row `m² ≤ 3/7 < 0.43` and `F ≥ f + 0.25 f³/6`
with `f = z/√(1 + 0.43 z²)`; third row `F ≥ arctan (z/√(2(1 + 0.030 z²)))/√0.5` (here `z = sin x`);
and for the equilateral triangle the half-widths alone cover `π/2`. -/
theorem cov_eq42_rowF_proved (p : Params) (hp : p.Admissible) (hα : p.α ≤ 1 / 10) :
    let K := p.t * (p.α * p.H0) ^ 2 - p.t
    let F : ℝ → ℝ := fun x => arctan (p.s * sin x / √(1 + K * sin x ^ 2)) / p.s
    (p.t ≤ 1 / 4 → p.t * (p.α * p.H0) ^ 2 ≤ 375 / 1000 ∧
      ∀ x ∈ Icc 0 (π / 2), sin x / √(1 + 375 / 1000 * sin x ^ 2) ≤ F x) ∧
    (1 / 4 ≤ p.t → p.t ≤ 2 / 5 → p.t * (p.α * p.H0) ^ 2 ≤ 3 / 7 ∧ (3 / 7 : ℝ) < 43 / 100 ∧
      ∀ x ∈ Icc 0 (π / 2),
        sin x / √(1 + 43 / 100 * sin x ^ 2) +
          25 / 100 * (sin x / √(1 + 43 / 100 * sin x ^ 2)) ^ 3 / 6 ≤ F x) ∧
    (2 / 5 ≤ p.t → p.t ≤ 1 / 2 → ∀ x ∈ Icc 0 (π / 2),
      arctan (sin x / √(2 * (1 + 30 / 1000 * sin x ^ 2))) / √(1 / 2) ≤ F x) ∧
    (p.t ≤ 13 / 25 → (∀ h, p.A h = π / 3) → π / 2 ≤ ∑ i, p.width i) := by
  intro K F
  have ht0 := hp.t_pos
  have hs := s_pos p ht0
  have hs2 := s_sq p ht0.le
  have hM : p.t * (p.α * p.H0) ^ 2 = K + p.t := by
    show _ = (p.t * (p.α * p.H0) ^ 2 - p.t) + p.t; ring
  have htj : 2 / 5 ≤ p.tj := by
    show 2 / 5 ≤ (1 - 2 * p.α) / 2
    linarith
  -- `z = sin x ∈ [0, 1]` on `[0, π/2]`
  have hzx : ∀ x ∈ Icc (0 : ℝ) (π / 2), 0 ≤ sin x ∧ sin x ≤ 1 := fun x hx =>
    ⟨sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [hx.2, pi_pos]), sin_le_one x⟩
  refine ⟨?_, ?_, ?_, fun ht heq => equi_cover p hp hα ht heq⟩
  · -- first row
    intro ht
    have A : ClipA p := ⟨hp.α_pos, hα, ht0, by linarith⟩
    have hm := m2_row1 A ht
    refine ⟨hm, fun x hx => ?_⟩
    obtain ⟨hz0, _⟩ := hzx x hx
    have hK : 0 ≤ K := K_nonneg A
    have hD : 0 < 1 + K * sin x ^ 2 := by positivity
    have hF := F_lower hs hs2 hM hz0 hD
    have hg : 0 ≤ p.t * (sin x / √(1 + p.t * (p.α * p.H0) ^ 2 * sin x ^ 2)) ^ 3 / 6 := by
      positivity
    have hM0 : 0 < 1 + p.t * (p.α * p.H0) ^ 2 * sin x ^ 2 := by positivity
    have := div_sqrt_anti hz0 hM0 hm
    show _ ≤ arctan (p.s * sin x / √(1 + K * sin x ^ 2)) / p.s
    linarith
  · -- second row
    intro ht1 ht2
    have A : ClipA p := ⟨hp.α_pos, hα, ht0, by linarith⟩
    have hm := m2_row2 A ht2
    refine ⟨hm, by norm_num, fun x hx => ?_⟩
    obtain ⟨hz0, _⟩ := hzx x hx
    have hK : 0 ≤ K := K_nonneg A
    have hD : 0 < 1 + K * sin x ^ 2 := by positivity
    have hF := F_lower hs hs2 hM hz0 hD
    have hM0 : 0 < 1 + p.t * (p.α * p.H0) ^ 2 * sin x ^ 2 := by positivity
    have hfg := div_sqrt_anti hz0 hM0 (show p.t * (p.α * p.H0) ^ 2 ≤ 43 / 100 by linarith)
    set f := sin x / √(1 + 43 / 100 * sin x ^ 2) with hf
    set g := sin x / √(1 + p.t * (p.α * p.H0) ^ 2 * sin x ^ 2) with hg
    have hf0 : 0 ≤ f := by positivity
    have hf3 : f ^ 3 ≤ g ^ 3 := pow_le_pow_left₀ hf0 hfg 3
    have hf30 : 0 ≤ f ^ 3 := by positivity
    have hg30 : 0 ≤ g ^ 3 := le_trans hf30 hf3
    have h14 := mul_le_mul_of_nonneg_right ht1 hg30
    have : 25 / 100 * f ^ 3 ≤ p.t * g ^ 3 := by linarith
    show _ ≤ arctan (p.s * sin x / √(1 + K * sin x ^ 2)) / p.s
    linarith
  · -- third row
    intro ht1 ht2 x hx
    obtain ⟨hz0, _⟩ := hzx x hx
    -- `0 ≤ K ≤ 0.03` on both branches
    have hKb : 0 ≤ K ∧ K ≤ 30 / 1000 := by
      by_cases hcl : p.t ≤ p.tj
      · have A : ClipA p := ⟨hp.α_pos, hα, ht0, hcl⟩
        have B := rowB_rC3 A ht1
        have hk : rC3.K = 287 / 10000 := rfl
        have := B.K
        rw [hk] at this
        exact ⟨B.K0, by show fK p ≤ _; linarith⟩
      · have A : InterA p := ⟨hp.α_pos, hα, not_le.mp hcl, hp.t_le, by linarith⟩
        have := A.K_eq
        exact ⟨by show 0 ≤ fK p; linarith, by show fK p ≤ _; linarith⟩
    have hD : 0 < 1 + K * sin x ^ 2 := by nlinarith [hKb.1, sq_nonneg (sin x)]
    have hD3 : 0 < 1 + 30 / 1000 * sin x ^ 2 := by positivity
    -- `a = z/√(1 + K z²) ≥ b = z/√(1 + 0.03 z²)`
    have hab := div_sqrt_anti hz0 hD hKb.2
    set b := sin x / √(1 + 30 / 1000 * sin x ^ 2) with hb
    have hb0 : 0 ≤ b := by positivity
    have hsh : p.s ≤ √(1 / 2) := Real.sqrt_le_sqrt ht2
    have hsc := arctan_scale hs hsh hb0
    have h12 : 0 < √(1 / 2 : ℝ) := by positivity
    -- `√(1/2) b = z/√(2(1 + 0.03 z²))`
    have e : sin x / √(2 * (1 + 30 / 1000 * sin x ^ 2)) = √(1 / 2) * b := by
      rw [hb, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), show (1 / 2 : ℝ) = 2⁻¹ by norm_num,
        Real.sqrt_inv]
      have : 0 < √(1 + 30 / 1000 * sin x ^ 2) := Real.sqrt_pos.mpr hD3
      have : 0 < √(2 : ℝ) := by positivity
      field_simp
    rw [e]
    have hmono : arctan (p.s * b) ≤ arctan (p.s * (sin x / √(1 + K * sin x ^ 2))) :=
      arctan_le_arctan_iff.mpr (mul_le_mul_of_nonneg_left hab hs.le)
    show _ ≤ arctan (p.s * sin x / √(1 + K * sin x ^ 2)) / p.s
    rw [show p.s * sin x / √(1 + K * sin x ^ 2) = p.s * (sin x / √(1 + K * sin x ^ 2)) by ring,
      div_le_div_iff₀ h12 hs]
    have := mul_le_mul_of_nonneg_left hmono h12.le
    linarith

end FiveZones.Coverage.EqB
