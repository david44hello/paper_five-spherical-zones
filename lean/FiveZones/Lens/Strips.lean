/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Lens.Setup
public import FiveZones.Lens.Ident
public import FiveZones.Assembly
public import FiveZones.Bridge

/-! # Sections 5.2-5.4: the two spherical lenses

With `h, j, k` the horizontal walls of increasing cosine (indices `2, 1, 0` of the triangle) the
two lenses of the walls `j, k` have centers `Y_s / |Y_s|`, `Y_o / |Y_o|` and radii `arctan T_s`,
`arctan T_o` adding up to `π/2 - β_j - β_k`. The equal-sign lens lies in the cell `onlyPos 2`
(signs `+ + - - +`), the opposite-sign lens in `onlyPos 1` (signs `+ + - + -`).

* Two small cosines (`x + z ≤ 0.14`): both balls fit after shrinking each radius by `β_h / 2`.
* One small cosine (`z ≤ 0.02 < 0.14 < x + z`): the equal-sign ball fits; either the opposite-sign
  radius is at most `β₁ + β₂ + β_h`, or the opposite-sign ball fits as well. -/

@[expose] public section
noncomputable section
namespace FiveZones.Lens

open Real Set SphericalZones InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

/-- `D = √((1 + t)(1 - z²))` for the smallest cosine `z = z₂`. -/
def lD (p : Params) : ℝ := √((1 + p.s ^ 2) * (1 - p.z 2 ^ 2))

/-- `G = D + s (x + V)`. -/
def lG (p : Params) : ℝ := lD p + p.s * (p.z 1 + p.z 0)

/-- The equal-sign lens radius `T_s = tan r_s`. -/
def TS (p : Params) : ℝ := (1 - p.z 2) / lG p

/-- The opposite-sign lens radius `T_o = tan r_o`. -/
def TO (p : Params) : ℝ := (1 + p.z 2 - 2 * p.s ^ 2 * p.z 1 * p.z 0) / lG p

theorem fin5_five (i : Fin 5) : i = 0 ∨ i = 1 ∨ i = hw 0 ∨ i = hw 1 ∨ i = hw 2 := by
  fin_cases i <;> decide

theorem lensVec_ne (p : Params) {Y0 lj lk : ℝ} (hY0 : Y0 ≠ 0) : lensVec p Y0 lj lk ≠ 0 := by
  intro h
  have h0 : (lensVec p Y0 lj lk) 0 = Y0 := rfl
  rw [h] at h0
  exact hY0 (by rw [← h0]; rfl)

/-- One ball from at least one cell. -/
theorem one_fit {u : Fin 5 → Vec 4} {β : Fin 5 → ℝ} {e : Signs 5} (he : e ∈ pairReps)
    {x : Vec 4} {r : ℝ} (hf : Fits u β e x r) : ∑ i, β i + r ≤ total u β := by
  classical
  have := total_ge_of_fits u β {e} (by simpa using he) (fun _ => x) (fun _ => r)
    (by intro e' he'; rw [Finset.mem_singleton] at he'; subst he'; exact hf)
  simpa using this

/-- Two balls from two distinct cells. -/
theorem two_fits {u : Fin 5 → Vec 4} {β : Fin 5 → ℝ} {e₁ e₂ : Signs 5} (hne : e₁ ≠ e₂)
    (h₁ : e₁ ∈ pairReps) (h₂ : e₂ ∈ pairReps) {x₁ x₂ : Vec 4} {r₁ r₂ : ℝ}
    (f₁ : Fits u β e₁ x₁ r₁) (f₂ : Fits u β e₂ x₂ r₂) : ∑ i, β i + (r₁ + r₂) ≤ total u β := by
  classical
  let S : Finset (Signs 5) := {e₁, e₂}
  have hS : S ⊆ pairReps := by
    intro e he
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact h₁
    · exact h₂
  let x : Signs 5 → Vec 4 := fun e => if e = e₁ then x₁ else x₂
  let r : Signs 5 → ℝ := fun e => if e = e₁ then r₁ else r₂
  have hfit : ∀ e ∈ S, Fits u β e (x e) (r e) := by
    intro e he
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · simpa [x, r] using f₁
    · simpa [x, r, Ne.symm hne] using f₂
  have h := total_ge_of_fits u β S hS x r hfit
  have hsum : ∑ e ∈ S, r e = r₁ + r₂ := by
    rw [Finset.sum_pair hne]
    simp [r, Ne.symm hne]
  linarith

/-- The equal-sign lens: signs `+ + - - +`, the cell `onlyPos 2`. -/
theorem sgn_S : onlyPos 2 0 = true ∧ onlyPos 2 1 = true ∧
    (if onlyPos 2 (hw 0) then (1 : ℝ) else -1) = -1 ∧
    (if onlyPos 2 (hw 1) then (1 : ℝ) else -1) = -1 ∧
    (if onlyPos 2 (hw 2) then (1 : ℝ) else -1) = 1 := by
  have a : onlyPos 2 (hw 0) = false := by decide
  have b : onlyPos 2 (hw 1) = false := by decide
  have c : onlyPos 2 (hw 2) = true := by decide
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩ <;> simp [a, b, c]

/-- The opposite-sign lens: signs `+ + - + -`, the cell `onlyPos 1`. -/
theorem sgn_O : onlyPos 1 0 = true ∧ onlyPos 1 1 = true ∧
    (if onlyPos 1 (hw 0) then (1 : ℝ) else -1) = -1 ∧
    (if onlyPos 1 (hw 1) then (1 : ℝ) else -1) = 1 ∧
    (if onlyPos 1 (hw 2) then (1 : ℝ) else -1) = -1 := by
  have a : onlyPos 1 (hw 0) = false := by decide
  have b : onlyPos 1 (hw 1) = true := by decide
  have c : onlyPos 1 (hw 2) = false := by decide
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩ <;> simp [a, b, c]

section Lens

variable {p : Params} (hp : p.Admissible) (ht : 63 / 64 ≤ p.t)
include hp ht

/-- A ball at a lens center with all five walls checked at full radius. -/
theorem lens_fits_full (e : Signs 5) (he0 : e 0 = true) (he1 : e 1 = true) (σk σj σh : ℝ)
    (hσk : (if e (hw 0) then (1 : ℝ) else -1) = σk) (hσj : (if e (hw 1) then (1 : ℝ) else -1) = σj)
    (hσh : (if e (hw 2) then (1 : ℝ) else -1) = σh) (Y0 lj lk : ℝ) {D T : ℝ} (hD : 0 < D)
    (hT0 : 0 ≤ T) (hT1 : T ≤ 1) (hY : ‖lensVec p Y0 lj lk‖ ^ 2 ≤ D ^ 2 * (1 + T ^ 2))
    (hdist : D * (1 - p.s ^ 2 + p.s * T) ≤ p.s ^ 2 * Y0)
    (hk : (p.s * p.z 0 + T) * D ≤ σk * (lj * nd p 0 1 + lk * nd p 0 0 - p.s * p.z 0 * Y0))
    (hj : (p.s * p.z 1 + T) * D ≤ σj * (lj * nd p 1 1 + lk * nd p 1 0 - p.s * p.z 1 * Y0))
    (hh : (p.s * p.z 2 + T) * D ≤ σh * (lj * nd p 2 1 + lk * nd p 2 0 - p.s * p.z 2 * Y0)) :
    Fits p.pole p.width e (‖lensVec p Y0 lj lk‖⁻¹ • lensVec p Y0 lj lk) (arctan T) := by
  have hs := s_pos hp ht
  have hs2 := s_sq hp ht
  have h1 := t_lt_one hp ht
  have hY0 : 0 < Y0 := by
    have a : 0 < D * (1 - p.s ^ 2 + p.s * T) := by
      apply mul_pos hD; rw [hs2]; nlinarith
    have b : 0 < p.s ^ 2 * Y0 := lt_of_lt_of_le a hdist
    exact pos_of_mul_pos_right b (by positivity)
  refine ⟨unit_of_ne (lensVec_ne p hY0.ne'), fun i => ?_⟩
  rcases fin5_five i with rfl | rfl | rfl | rfl | rfl
  · exact dist_wall hp ht 0 (la p) (normsq_v0 p) (la_ge hp ht) e he0 _ Y0 (inner_v0 p Y0 lj lk)
      hD hT0 hT1 hY hdist
  · exact dist_wall hp ht 1 (lb p) (normsq_v1 p) (lb_ge hp ht) e he1 _ Y0 (inner_v1 p Y0 lj lk)
      hD hT0 hT1 hY hdist
  · exact horiz_wall hp ht e 0 σk hσk Y0 lj lk hD hT0 hT1 hY hk
  · exact horiz_wall hp ht e 1 σj hσj Y0 lj lk hD hT0 hT1 hY hj
  · exact horiz_wall hp ht e 2 σh hσh Y0 lj lk hD hT0 hT1 hY hh

/-- A ball at a lens center with radius shrunk by `β_h / 2` (wall `h` = `hw 2` checked in the
shrunk form, the four other walls at full radius). -/
theorem lens_fits_half (e : Signs 5) (he0 : e 0 = true) (he1 : e 1 = true) (σk σj σh : ℝ)
    (hσk : (if e (hw 0) then (1 : ℝ) else -1) = σk) (hσj : (if e (hw 1) then (1 : ℝ) else -1) = σj)
    (hσh : (if e (hw 2) then (1 : ℝ) else -1) = σh) (Y0 lj lk : ℝ) {D T : ℝ} (hD : 0 < D)
    (hT0 : 0 ≤ T) (hT1 : T ≤ 1) (hY : ‖lensVec p Y0 lj lk‖ ^ 2 ≤ D ^ 2 * (1 + T ^ 2))
    (hdist : D * (1 - p.s ^ 2 + p.s * T) ≤ p.s ^ 2 * Y0)
    (hk : (p.s * p.z 0 + T) * D ≤ σk * (lj * nd p 0 1 + lk * nd p 0 0 - p.s * p.z 0 * Y0))
    (hj : (p.s * p.z 1 + T) * D ≤ σj * (lj * nd p 1 1 + lk * nd p 1 0 - p.s * p.z 1 * Y0))
    (hh : (p.s * p.z 2 / 2 + T) * √(1 + p.s ^ 2 * p.z 2 ^ 2) * D ≤
      σh * (lj * nd p 2 1 + lk * nd p 2 0 - p.s * p.z 2 * Y0)) :
    Fits p.pole p.width e (‖lensVec p Y0 lj lk‖⁻¹ • lensVec p Y0 lj lk)
      (arctan T - p.width (hw 2) / 2) := by
  have hs := s_pos hp ht
  have hs2 := s_sq hp ht
  have h1 := t_lt_one hp ht
  have hβ := width_nonneg hp ht (hw 2)
  have hY0 : 0 < Y0 := by
    have a : 0 < D * (1 - p.s ^ 2 + p.s * T) := by
      apply mul_pos hD; rw [hs2]; nlinarith
    have b : 0 < p.s ^ 2 * Y0 := lt_of_lt_of_le a hdist
    exact pos_of_mul_pos_right b (by positivity)
  refine ⟨unit_of_ne (lensVec_ne p hY0.ne'), fun i => ?_⟩
  rcases fin5_five i with rfl | rfl | rfl | rfl | rfl
  · have := dist_wall hp ht 0 (la p) (normsq_v0 p) (la_ge hp ht) e he0 _ Y0
      (inner_v0 p Y0 lj lk) hD hT0 hT1 hY hdist
    linarith
  · have := dist_wall hp ht 1 (lb p) (normsq_v1 p) (lb_ge hp ht) e he1 _ Y0
      (inner_v1 p Y0 lj lk) hD hT0 hT1 hY hdist
    linarith
  · have := horiz_wall hp ht e 0 σk hσk Y0 lj lk hD hT0 hT1 hY hk
    linarith
  · have := horiz_wall hp ht e 1 σj hσj Y0 lj lk hD hT0 hT1 hY hj
    linarith
  · exact horiz_wall_half hp ht e 2 σh hσh Y0 lj lk hD hT0 hT1 hY hh

/-- The standing hypotheses of `Numeric` for the family. -/
theorem base (h01 : p.z 1 ≤ p.z 0) (h12 : p.z 2 ≤ p.z 1) :
    Base p.s (p.z 1) (p.z 0) (p.z 2) (lD p) := by
  have hz2 := z_pos hp ht 2
  have hz1 := z_pos hp ht 1
  have hz0 := z_pos hp ht 0
  have htri := z_tri p hp.A_sum
  have hs := s_pos hp ht
  have hzz : p.z 2 ^ 2 < 1 := by
    nlinarith [mul_pos (mul_pos hz1 hz0) hz2, sq_nonneg (p.z 0), sq_nonneg (p.z 1)]
  have hpos : 0 < (1 + p.s ^ 2) * (1 - p.z 2 ^ 2) := by
    apply mul_pos (by positivity); linarith
  exact
    { s_ge := s_ge hp ht
      s_lt := s_lt hp ht
      t_ge := by rw [s_sq hp ht]; exact ht
      z_pos := hz2
      z_le := h12
      x_le := h01
      V_le := z_le_one hp ht 0
      tri := htri
      D_pos := Real.sqrt_pos.mpr hpos
      D_sq := Real.sq_sqrt hpos.le }

theorem lG_pos (h01 : p.z 1 ≤ p.z 0) (h12 : p.z 2 ≤ p.z 1) : 0 < lG p := by
  have hb := base hp ht h01 h12
  have := hb.D_pos; have := hb.s_pos; have := hb.x_pos; have := hb.V_pos
  unfold lG; positivity

theorem TS_eq (h01 : p.z 1 ≤ p.z 0) (h12 : p.z 2 ≤ p.z 1) :
    TS p * (lD p + p.s * (p.z 1 + p.z 0)) = 1 - p.z 2 := by
  unfold TS
  exact div_mul_cancel₀ _ (lG_pos hp ht h01 h12).ne'

theorem TO_eq (h01 : p.z 1 ≤ p.z 0) (h12 : p.z 2 ≤ p.z 1) :
    TO p * (lD p + p.s * (p.z 1 + p.z 0)) = 1 + p.z 2 - 2 * p.s ^ 2 * p.z 1 * p.z 0 := by
  unfold TO
  exact div_mul_cancel₀ _ (lG_pos hp ht h01 h12).ne'

theorem TS_nonneg (h01 : p.z 1 ≤ p.z 0) (h12 : p.z 2 ≤ p.z 1) : 0 ≤ TS p := by
  have hb := base hp ht h01 h12
  have hz : p.z 2 ≤ 1 := z_le_one hp ht 2
  unfold TS
  exact div_nonneg (by linarith) (lG_pos hp ht h01 h12).le

theorem TO_nonneg (h01 : p.z 1 ≤ p.z 0) (h12 : p.z 2 ≤ p.z 1) : 0 ≤ TO p := by
  have hb := base hp ht h01 h12
  have hxV := hb.xV_le
  have hs2 := hb.s_sq_le
  have hz := hb.z_pos
  have : p.s ^ 2 * (2 * p.z 1 * p.z 0) ≤ 2 * p.z 1 * p.z 0 :=
    mul_le_of_le_one_left (by have := hb.x_pos; have := hb.V_pos; positivity) hs2
  unfold TO
  exact div_nonneg (by nlinarith) (lG_pos hp ht h01 h12).le

/-- The distinguished half-widths sum to at least `(124/125) w` (Section 5.4). -/
theorem width_ge (i : Fin 5) (a : ℝ) (hv : ‖p.scaledPole i‖ ^ 2 = a ^ 2 + p.H ^ 2)
    (ha : p.t ≤ a * (1 - p.t)) : (124 / 125) / a ≤ p.width i := by
  have h1 := t_lt_one hp ht
  have ht0 := hp.t_pos
  have hw0 : 0 < 1 - p.t := by linarith
  have ha0 : 0 < a := by nlinarith
  have hH := H_sq hp ht
  set N := ‖p.scaledPole i‖ with hN
  have hN0 : 0 ≤ N := norm_nonneg _
  have hN2 : N ^ 2 = a ^ 2 + 1 / (1 - p.t) := by rw [hv, hH]
  have hHa : 1 / (1 - p.t) ≤ (249 / 15376) * a ^ 2 := by
    rw [div_le_iff₀ hw0]
    have k1 : p.t * p.t ≤ a * (1 - p.t) * p.t := mul_le_mul_of_nonneg_right ha ht0.le
    have k2 : a * p.t ≤ a * (a * (1 - p.t)) := mul_le_mul_of_nonneg_left ha ha0.le
    -- `a² (1 - t) ≥ a t ≥ t² / (1 - t) ≥ 62`
    have k3 : 62 ≤ p.t * p.t / (1 - p.t) := by
      rw [le_div_iff₀ hw0]; nlinarith
    have k4 : p.t * p.t / (1 - p.t) ≤ a * p.t := by
      rw [div_le_iff₀ hw0]; nlinarith
    nlinarith
  have ha1 : 1 ≤ a := by nlinarith
  have hNpos : 0 < N := by
    have : 0 < N ^ 2 := by rw [hN2]; have := one_div_pos.mpr hw0; nlinarith
    nlinarith
  have hNa : (124 / 125) * N ≤ a := by
    have : ((124 / 125) * N) ^ 2 ≤ a ^ 2 := by rw [mul_pow, hN2]; nlinarith
    nlinarith
  have hN1 : 1 ≤ N := by
    have : 1 ≤ N ^ 2 := by rw [hN2]; have := one_div_pos.mpr hw0; nlinarith
    nlinarith
  have hsin : 1 / N ≤ p.width i := by
    unfold Params.width
    rw [← hN]
    have hb : 0 ≤ arcsin (1 / N) := Real.arcsin_nonneg.mpr (by positivity)
    have := Real.sin_le hb
    rwa [sin_arcsin_inv hN1] at this
  calc (124 / 125) / a ≤ 1 / N := by
        rw [div_le_div_iff₀ ha0 hNpos]; linarith
    _ ≤ p.width i := hsin

theorem dist_widths : (124 / 125) * (1 - p.t) ≤ p.width 0 + p.width 1 := by
  have h1 := t_lt_one hp ht
  have ha := la_ge hp ht
  have hb := lb_ge hp ht
  have hr := recip_sum hp ht
  have ht0 := hp.t_pos
  have ha0 : 0 < la p := by nlinarith
  have hb0 : 0 < lb p := by nlinarith
  have w0 := width_ge hp ht 0 (la p) (normsq_v0 p) ha
  have w1 := width_ge hp ht 1 (lb p) (normsq_v1 p) hb
  have key : 1 - p.t ≤ 1 / la p + 1 / lb p := by
    rw [div_add_div _ _ ha0.ne' hb0.ne', le_div_iff₀ (mul_pos ha0 hb0)]
    linarith
  have e : (124 / 125) / la p + (124 / 125) / lb p = (124 / 125) * (1 / la p + 1 / lb p) := by ring
  nlinarith

end Lens

/-- The five half-widths, written out. -/
theorem sum_five (β : Fin 5 → ℝ) : ∑ i, β i = β 0 + β 1 + β (hw 0) + β (hw 1) + β (hw 2) := by
  rw [Fin.sum_univ_five]; rfl

theorem onlyPos_two_ne_one : onlyPos 2 ≠ onlyPos 1 := fun h => by
  have := onlyPos_injective h; exact absurd this (by decide)

/-! ### The two lens centers

`Y_s = (sY, 0, sJ n_j + sK n_k)` (equal signs), `Y_o = (oY, 0, oJ n_j + oK n_k)` (opposite signs),
with `j = 1`, `k = 0` (Section 5.2). -/

/-- Longitudinal coordinate of the equal-sign center. -/
def sY (p : Params) : ℝ := p.s * (p.z 1 + p.z 0) - 2 * p.s ^ 2 * p.z 1 * p.z 0 * TS p
/-- Coefficient of `n_j` in the equal-sign center. -/
def sJ (p : Params) : ℝ := -(1 - p.s * p.z 0 * TS p)
/-- Coefficient of `n_k` in the equal-sign center. -/
def sK (p : Params) : ℝ := -(1 - p.s * p.z 1 * TS p)
/-- Longitudinal coordinate of the opposite-sign center. -/
def oY (p : Params) : ℝ := p.s * (p.z 0 - p.z 1)
/-- Coefficient of `n_j` in the opposite-sign center. -/
def oJ (p : Params) : ℝ := 1 - p.s * p.z 0 * TO p
/-- Coefficient of `n_k` in the opposite-sign center. -/
def oK (p : Params) : ℝ := -(1 - p.s * p.z 1 * TO p)

section Cases

variable {p : Params} (hp : p.Admissible) (ht : 63 / 64 ≤ p.t) (h01 : p.z 1 ≤ p.z 0)
  (h12 : p.z 2 ≤ p.z 1)
include hp ht h01 h12

/-- The two lens radii fill the right angle, with the half-widths of `j`, `k` (Section 5.2). -/
theorem lens_sum_w : arctan (TS p) + arctan (TO p) + p.width (hw 1) + p.width (hw 0) = π / 2 := by
  have h := (base hp ht h01 h12).lens_sum (TS_nonneg hp ht h01 h12) (TO_nonneg hp ht h01 h12)
    (TS_eq hp ht h01 h12) (TO_eq hp ht h01 h12)
  rw [width_hw hp ht 1, width_hw hp ht 0]
  exact h

theorem nS : ‖lensVec p (sY p) (sJ p) (sK p)‖ ^ 2 ≤ lD p ^ 2 * (1 + TS p ^ 2) := by
  rw [lensVec_normsq]
  exact le_of_eq ((base hp ht h01 h12).S_norm (TS_eq hp ht h01 h12))

theorem nO : ‖lensVec p (oY p) (oJ p) (oK p)‖ ^ 2 ≤ lD p ^ 2 * (1 + TO p ^ 2) := by
  rw [lensVec_normsq]
  exact le_of_eq ((base hp ht h01 h12).O_norm (TO_eq hp ht h01 h12))

/-- The equal-sign center is tight on the wall `k`. -/
theorem kS : (p.s * p.z 0 + TS p) * lD p ≤
    -1 * (sJ p * nd p 0 1 + sK p * nd p 0 0 - p.s * p.z 0 * sY p) := by
  rw [nd_01, nd_self]
  exact le_of_eq ((base hp ht h01 h12).S_k (TS_eq hp ht h01 h12))

/-- The equal-sign center is tight on the wall `j`. -/
theorem jS : (p.s * p.z 1 + TS p) * lD p ≤
    -1 * (sJ p * nd p 1 1 + sK p * nd p 1 0 - p.s * p.z 1 * sY p) := by
  rw [nd_10, nd_self]
  exact le_of_eq ((base hp ht h01 h12).S_j (TS_eq hp ht h01 h12))

/-- The opposite-sign center is tight on the wall `k`. -/
theorem kO : (p.s * p.z 0 + TO p) * lD p ≤
    -1 * (oJ p * nd p 0 1 + oK p * nd p 0 0 - p.s * p.z 0 * oY p) := by
  rw [nd_01, nd_self]
  exact le_of_eq ((base hp ht h01 h12).O_k (TO_eq hp ht h01 h12))

/-- The opposite-sign center is tight on the wall `j`. -/
theorem jO : (p.s * p.z 1 + TO p) * lD p ≤
    1 * (oJ p * nd p 1 1 + oK p * nd p 1 0 - p.s * p.z 1 * oY p) := by
  rw [nd_10, nd_self]
  exact le_of_eq ((base hp ht h01 h12).O_j (TO_eq hp ht h01 h12))

/-- Wall `h`, equal-sign lens, two small cosines (shrunk radius). -/
theorem hS_half (hc1 : p.z 1 + p.z 2 ≤ 7 / 50) :
    (p.s * p.z 2 / 2 + TS p) * √(1 + p.s ^ 2 * p.z 2 ^ 2) * lD p ≤
      1 * (sJ p * nd p 2 1 + sK p * nd p 2 0 - p.s * p.z 2 * sY p) := by
  have h := (base hp ht h01 h12).c1_h_S hc1 (TS p) (√(1 + p.s ^ 2 * p.z 2 ^ 2))
    (TS_nonneg hp ht h01 h12) (TS_eq hp ht h01 h12) (Real.sqrt_nonneg _)
    (Real.sq_sqrt (by positivity))
  rw [nd_21 p hp.A_sum, nd_20 p]
  unfold sY sJ sK
  exact h.trans_eq (by ring)

/-- Wall `h`, opposite-sign lens, two small cosines (shrunk radius). -/
theorem hO_half (hc1 : p.z 1 + p.z 2 ≤ 7 / 50) :
    (p.s * p.z 2 / 2 + TO p) * √(1 + p.s ^ 2 * p.z 2 ^ 2) * lD p ≤
      -1 * (oJ p * nd p 2 1 + oK p * nd p 2 0 - p.s * p.z 2 * oY p) := by
  have h := (base hp ht h01 h12).c1_h_O hc1 (TO p) (√(1 + p.s ^ 2 * p.z 2 ^ 2))
    (TO_nonneg hp ht h01 h12) (TO_eq hp ht h01 h12) (Real.sqrt_nonneg _)
    (Real.sq_sqrt (by positivity))
  rw [nd_21 p hp.A_sum, nd_20 p]
  unfold oY oJ oK
  exact h.trans_eq (by ring)

/-- Wall `h`, equal-sign lens, one small cosine (full radius). -/
theorem hS_full (hz2 : p.z 2 ≤ 1 / 50) (hc2 : 7 / 50 < p.z 1 + p.z 2) :
    (p.s * p.z 2 + TS p) * lD p ≤
      1 * (sJ p * nd p 2 1 + sK p * nd p 2 0 - p.s * p.z 2 * sY p) := by
  have h := (base hp ht h01 h12).c2_h_S hz2 hc2 (TS p) (TS_nonneg hp ht h01 h12)
    (TS_eq hp ht h01 h12)
  rw [nd_21 p hp.A_sum, nd_20 p]
  unfold sY sJ sK
  exact h.trans_eq (by ring)

/-- Wall `h`, opposite-sign lens, one small cosine (full radius). -/
theorem hO_full (hz2 : p.z 2 ≤ 1 / 50) (hc2 : 7 / 50 < p.z 1 + p.z 2)
    (hsplit : (29 / 50) * (1 - p.s ^ 2) + (9 / 50) * p.z 2 < (101 / 250) * (p.z 0 - p.z 1) ^ 2) :
    (p.s * p.z 2 + TO p) * lD p ≤
      -1 * (oJ p * nd p 2 1 + oK p * nd p 2 0 - p.s * p.z 2 * oY p) := by
  have h := (base hp ht h01 h12).c2_h_O hz2 hc2 (TO p) (TO_nonneg hp ht h01 h12)
    (TO_eq hp ht h01 h12) hsplit
  rw [nd_21 p hp.A_sum, nd_20 p]
  unfold oY oJ oK
  exact h.trans_eq (by ring)

/-- Two small cosines: the equal-sign ball, radius `arctan T_s - β_h / 2`, fits. -/
theorem fitS_half (hc1 : p.z 1 + p.z 2 ≤ 7 / 50) :
    Fits p.pole p.width (onlyPos 2)
      (‖lensVec p (sY p) (sJ p) (sK p)‖⁻¹ • lensVec p (sY p) (sJ p) (sK p))
      (arctan (TS p) - p.width (hw 2) / 2) := by
  obtain ⟨s0, s1, sk, sj, sh⟩ := sgn_S
  have hb := base hp ht h01 h12
  have hT := TS_eq hp ht h01 h12
  have hT0 := TS_nonneg hp ht h01 h12
  have tS := hb.c1_TS hc1 (TS p) hT0 hT
  have hT1 : TS p ≤ 1 := by linarith [tS.2]
  exact lens_fits_half hp ht (onlyPos 2) s0 s1 (-1) (-1) 1 sk sj sh (sY p) (sJ p) (sK p)
    hb.D_pos hT0 hT1 (nS hp ht h01 h12) (hb.c1_dist_S hc1 (TS p) hT0 hT)
    (kS hp ht h01 h12) (jS hp ht h01 h12) (hS_half hp ht h01 h12 hc1)

/-- Two small cosines: the opposite-sign ball, radius `arctan T_o - β_h / 2`, fits. -/
theorem fitO_half (hc1 : p.z 1 + p.z 2 ≤ 7 / 50) :
    Fits p.pole p.width (onlyPos 1)
      (‖lensVec p (oY p) (oJ p) (oK p)‖⁻¹ • lensVec p (oY p) (oJ p) (oK p))
      (arctan (TO p) - p.width (hw 2) / 2) := by
  obtain ⟨o0, o1, ok, oj, oh⟩ := sgn_O
  have hb := base hp ht h01 h12
  have hT := TO_eq hp ht h01 h12
  have hT0 := TO_nonneg hp ht h01 h12
  have tO := hb.c1_TO hc1 (TO p) hT0 hT
  have hT1 : TO p ≤ 1 := by linarith [tO.2]
  exact lens_fits_half hp ht (onlyPos 1) o0 o1 (-1) 1 (-1) ok oj oh (oY p) (oJ p) (oK p)
    hb.D_pos hT0 hT1 (nO hp ht h01 h12) (hb.c1_dist_O hc1 (TO p) hT0 hT)
    (kO hp ht h01 h12) (jO hp ht h01 h12) (hO_half hp ht h01 h12 hc1)

/-- One small cosine: the equal-sign ball, radius `arctan T_s`, fits. -/
theorem fitS_full (hz2 : p.z 2 ≤ 1 / 50) (hc2 : 7 / 50 < p.z 1 + p.z 2) :
    Fits p.pole p.width (onlyPos 2)
      (‖lensVec p (sY p) (sJ p) (sK p)‖⁻¹ • lensVec p (sY p) (sJ p) (sK p)) (arctan (TS p)) := by
  obtain ⟨s0, s1, sk, sj, sh⟩ := sgn_S
  have hb := base hp ht h01 h12
  have hT := TS_eq hp ht h01 h12
  have hT0 := TS_nonneg hp ht h01 h12
  have tS := hb.c2_TS hz2 hc2 (TS p) hT0 hT
  have hT1 : TS p ≤ 1 := by linarith
  exact lens_fits_full hp ht (onlyPos 2) s0 s1 (-1) (-1) 1 sk sj sh (sY p) (sJ p) (sK p)
    hb.D_pos hT0 hT1 (nS hp ht h01 h12) (hb.c2_dist_S hz2 hc2 (TS p) hT0 hT)
    (kS hp ht h01 h12) (jS hp ht h01 h12) (hS_full hp ht h01 h12 hz2 hc2)

/-- One small cosine, `q` large: the opposite-sign ball, radius `arctan T_o`, fits. -/
theorem fitO_full (hz2 : p.z 2 ≤ 1 / 50) (hc2 : 7 / 50 < p.z 1 + p.z 2)
    (hsplit : (29 / 50) * (1 - p.s ^ 2) + (9 / 50) * p.z 2 < (101 / 250) * (p.z 0 - p.z 1) ^ 2) :
    Fits p.pole p.width (onlyPos 1)
      (‖lensVec p (oY p) (oJ p) (oK p)‖⁻¹ • lensVec p (oY p) (oJ p) (oK p)) (arctan (TO p)) := by
  obtain ⟨o0, o1, ok, oj, oh⟩ := sgn_O
  have hb := base hp ht h01 h12
  have hT := TO_eq hp ht h01 h12
  have hT0 := TO_nonneg hp ht h01 h12
  have tO := hb.c2_TO_le hz2 hc2 (TO p) hT0 hT
  have hT1 : TO p ≤ 1 := by linarith
  exact lens_fits_full hp ht (onlyPos 1) o0 o1 (-1) 1 (-1) ok oj oh (oY p) (oJ p) (oK p)
    hb.D_pos hT0 hT1 (nO hp ht h01 h12) (hb.c2_dist_O hz2 hc2 (TO p) hT0 hT hsplit)
    (kO hp ht h01 h12) (jO hp ht h01 h12) (hO_full hp ht h01 h12 hz2 hc2 hsplit)

/-- **Two small cosines** (Section 5.3): both balls fit after shrinking each by `β_h / 2`. -/
theorem case_two_small (hc1 : p.z 1 + p.z 2 ≤ 7 / 50) : π / 2 ≤ total p.pole p.width := by
  have f := two_fits onlyPos_two_ne_one (onlyPos_mem_pairReps 2) (onlyPos_mem_pairReps 1)
    (fitS_half hp ht h01 h12 hc1) (fitO_half hp ht h01 h12 hc1)
  rw [sum_five] at f
  have hl := lens_sum_w hp ht h01 h12
  have w0 := width_nonneg hp ht 0
  have w1 := width_nonneg hp ht 1
  linarith

/-- **One small cosine, both balls** (Section 5.4). -/
theorem case_two_balls (hz2 : p.z 2 ≤ 1 / 50) (hc2 : 7 / 50 < p.z 1 + p.z 2)
    (hsplit : (29 / 50) * (1 - p.s ^ 2) + (9 / 50) * p.z 2 < (101 / 250) * (p.z 0 - p.z 1) ^ 2) :
    π / 2 ≤ total p.pole p.width := by
  have f := two_fits onlyPos_two_ne_one (onlyPos_mem_pairReps 2) (onlyPos_mem_pairReps 1)
    (fitS_full hp ht h01 h12 hz2 hc2) (fitO_full hp ht h01 h12 hz2 hc2 hsplit)
  rw [sum_five] at f
  have hl := lens_sum_w hp ht h01 h12
  have w0 := width_nonneg hp ht 0
  have w1 := width_nonneg hp ht 1
  have wh := width_nonneg hp ht (hw 2)
  linarith

end Cases

/-- `sin β_h ≤ β_h` for the wall `h`: `s z / √(1 + t z²) ≤ β_h`. -/
theorem width_h_ge {p : Params} (hp : p.Admissible) (ht : 63 / 64 ≤ p.t) :
    p.s * p.z 2 / √(1 + p.s ^ 2 * p.z 2 ^ 2) ≤ p.width (hw 2) := by
  have hsz := sz_pos hp ht 2
  have hsz1 := sz_lt hp ht 2
  have hdh0 : 0 ≤ √(1 + p.s ^ 2 * p.z 2 ^ 2) := Real.sqrt_nonneg _
  have hdh1 : 1 ≤ √(1 + p.s ^ 2 * p.z 2 ^ 2) := by
    have h0 : 0 ≤ p.s ^ 2 * p.z 2 ^ 2 := by positivity
    exact Real.le_sqrt_of_sq_le (by linarith)
  have hy0 : 0 ≤ p.s * p.z 2 / √(1 + p.s ^ 2 * p.z 2 ^ 2) := div_nonneg hsz.le hdh0
  have hy1 : p.s * p.z 2 / √(1 + p.s ^ 2 * p.z 2 ^ 2) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  have hb' : 0 ≤ arcsin (p.s * p.z 2 / √(1 + p.s ^ 2 * p.z 2 ^ 2)) := Real.arcsin_nonneg.mpr hy0
  have hsin := Real.sin_le hb'
  rw [Real.sin_arcsin (by linarith) hy1] at hsin
  rw [width_hw hp ht 2, arctan_eq_arcsin, mul_pow]
  exact hsin

/-- **One small cosine, one ball** (Section 5.4): the opposite-sign radius is at most
`β₁ + β₂ + β_h`, so the equal-sign ball alone suffices. -/
theorem case_one_ball {p : Params} (hp : p.Admissible) (ht : 63 / 64 ≤ p.t) (h01 : p.z 1 ≤ p.z 0)
    (h12 : p.z 2 ≤ p.z 1) (hz2 : p.z 2 ≤ 1 / 50) (hc2 : 7 / 50 < p.z 1 + p.z 2)
    (hsplit : (101 / 250) * (p.z 0 - p.z 1) ^ 2 ≤ (29 / 50) * (1 - p.s ^ 2) + (9 / 50) * p.z 2) :
    π / 2 ≤ total p.pole p.width := by
  have hT0 := TO_nonneg hp ht h01 h12
  have hTOle := (base hp ht h01 h12).c2_single hz2 hc2 (TO p) (√(1 + p.s ^ 2 * p.z 2 ^ 2)) hT0
    (TO_eq hp ht h01 h12) (Real.sqrt_nonneg _) (Real.sq_sqrt (by positivity)) hsplit
  have hat : arctan (TO p) ≤ TO p := Real.arctan_le_self hT0
  have hβh := width_h_ge hp ht
  have hdw : (124 / 125) * (1 - p.s ^ 2) ≤ p.width 0 + p.width 1 := by
    rw [s_sq hp ht]; exact dist_widths hp ht
  have f := one_fit (onlyPos_mem_pairReps 2) (fitS_full hp ht h01 h12 hz2 hc2)
  rw [sum_five] at f
  have hl := lens_sum_w hp ht h01 h12
  linarith

/-- **Sections 5.2-5.4**. -/
theorem lens_strips_aux (p : Params) (hp : p.Admissible) (ht : 63 / 64 ≤ p.t) (h01 : p.z 1 ≤ p.z 0)
    (h12 : p.z 2 ≤ p.z 1) (hs : p.z 1 + p.z 2 ≤ 7 / 50 ∨ p.z 2 ≤ 1 / 50) :
    π / 2 ≤ ∑ i, p.width i + ∑ e ∈ livePairs p.pole p.width, inradius (cell p.pole p.width e) := by
  rw [width_add_live_eq_total (by norm_num) p.pole p.width (pole_unit hp ht) (width_nonneg hp ht)
    (width_le hp ht)]
  by_cases hc1 : p.z 1 + p.z 2 ≤ 7 / 50
  · exact case_two_small hp ht h01 h12 hc1
  · have hz2 : p.z 2 ≤ 1 / 50 := hs.resolve_left hc1
    have hc2 : 7 / 50 < p.z 1 + p.z 2 := lt_of_not_ge hc1
    by_cases hsplit : (101 / 250) * (p.z 0 - p.z 1) ^ 2 ≤
        (29 / 50) * (1 - p.s ^ 2) + (9 / 50) * p.z 2
    · exact case_one_ball hp ht h01 h12 hz2 hc2 hsplit
    · exact case_two_balls hp ht h01 h12 hz2 hc2 (lt_of_not_ge hsplit)

end FiveZones.Lens

namespace FiveZones

open Real SphericalZones

/-- **Sections 5.2-5.4**, the two spherical lenses: for `t ≥ 63/64`, with the
horizontal cosines ordered `z₀ ≥ z₁ ≥ z₂`, if `z₁ + z₂ ≤ 0.14` or `z₂ ≤ 0.02` then (1.1) holds. -/
theorem lens_strips_proved (p : Params) (hp : p.Admissible) (ht : 63 / 64 ≤ p.t) (h01 : p.z 1 ≤ p.z 0)
    (h12 : p.z 2 ≤ p.z 1) (hs : p.z 1 + p.z 2 ≤ 7 / 50 ∨ p.z 2 ≤ 1 / 50) :
    π / 2 ≤ ∑ i, p.width i + ∑ e ∈ livePairs p.pole p.width, inradius (cell p.pole p.width e) :=
  Lens.lens_strips_aux p hp ht h01 h12 hs

end FiveZones
