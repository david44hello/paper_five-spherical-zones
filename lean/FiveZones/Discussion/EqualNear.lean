/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Discussion.Common
public import SphericalZones.Bridge

/-! # Section 6, when two equal radii fail: the parameters near the limit

At `t = 3/5`, for `α < 10⁻⁴` and `|A₂ - π/2|, |A₀ - π/4|, |A₁ - π/4| < 10⁻⁴` (here the narrowest
wall is the horizontal wall of `A₂`, index 4, and `onlyPos j` is the cell positive on the walls
`0, 1, hw j`): the scaled ball test, the arctangent chains, the scaled poles and their norms, and
the deficit bounds `2 arctan (9/200) < L < arctan (1/8)` for `L = π/2 - ∑ β` (writing every
half-width as an arctangent, a chain of exact arctangent additions with rational roundings).
The radius bounds and the statement itself are in `FiveZones.Discussion.EqualFail`. -/

@[expose] public section
noncomputable section
namespace FiveZones
namespace Discussion

open Real Set SphericalZones InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

/-! ## The scaled ball test -/

theorem sqrt_one_sub_inv_sq' {w : ℝ} (hw : 1 < w) : √(1 - (1 / w) ^ 2) = √(w ^ 2 - 1) / w := by
  have hw0 : 0 < w := by linarith
  rw [show 1 - (1 / w) ^ 2 = (w ^ 2 - 1) / w ^ 2 by field_simp, Real.sqrt_div' _ (by positivity),
    Real.sqrt_sq hw0.le]

theorem arcsin_inv_eq' {w : ℝ} (hw : 1 < w) : arcsin (1 / w) = π / 2 - arctan √(w ^ 2 - 1) := by
  have hw0 : 0 < w := by linarith
  rw [arcsin_eq_pi_div_two_sub_arccos, arccos_eq_arctan (by positivity), sqrt_one_sub_inv_sq' hw]
  congr 2
  field_simp

/-- A half-width `arcsin (1 / w)` is the arctangent of `1 / √(w² - 1)`. -/
theorem arcsin_inv_eq_arctan {w : ℝ} (hw : 1 < w) :
    arcsin (1 / w) = arctan (1 / √(w ^ 2 - 1)) := by
  have hpos : 0 < √(w ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith)
  rw [arcsin_inv_eq' hw, one_div (√(w ^ 2 - 1)), Real.arctan_inv_of_pos hpos]

theorem sin_arcsin_inv_add_arctan' {w : ℝ} (hw : 1 < w) (ρ : ℝ) :
    sin (arcsin (1 / w) + arctan ρ) = (1 + ρ * √(w ^ 2 - 1)) / (w * √(1 + ρ ^ 2)) := by
  have hw0 : 0 < w := by linarith
  have h1 : 1 / w ≤ 1 := by rw [div_le_one hw0]; exact hw.le
  have h0 : -1 ≤ 1 / w := by
    have : 0 < 1 / w := by positivity
    linarith
  rw [sin_add, sin_arcsin h0 h1, cos_arcsin, sqrt_one_sub_inv_sq' hw, sin_arctan, cos_arctan]
  have hs : 0 < √(1 + ρ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  field_simp

theorem arcsin_inv_add_arctan_le' {w ρ : ℝ} (hw : 1 < w) (hρ : ρ ≤ √(w ^ 2 - 1)) :
    arcsin (1 / w) + arctan ρ ≤ π / 2 := by
  rw [arcsin_inv_eq' hw]
  have := arctan_le_arctan_iff.mpr hρ
  linarith

theorem wall_of_scaled' {v ξ : Vec 4} (hv : 1 < ‖v‖) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hρc : ρ ≤ √(‖v‖ ^ 2 - 1)) (hξ0 : ξ ≠ 0) (hξ : ‖ξ‖ ^ 2 ≤ 1 + ρ ^ 2)
    (hread : 1 + ρ * √(‖v‖ ^ 2 - 1) ≤ ⟪v, ξ⟫) :
    angle (‖ξ‖⁻¹ • ξ) (‖v‖⁻¹ • v) + arcsin (1 / ‖v‖) + arctan ρ ≤ π / 2 := by
  have hv0 : 0 < ‖v‖ := by linarith
  have hξn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
  have hx : ‖‖ξ‖⁻¹ • ξ‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hξn.ne']
  have hu : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv0.ne']
  have hb : 0 ≤ arcsin (1 / ‖v‖) := Real.arcsin_nonneg.mpr (by positivity)
  have hr : 0 ≤ arctan ρ := Real.arctan_nonneg.mpr hρ
  rw [angle_add_le_iff hx hu hb hr]
  refine ⟨?_, arcsin_inv_add_arctan_le' hv hρc⟩
  rw [sin_arcsin_inv_add_arctan' hv, real_inner_smul_left, real_inner_smul_right]
  have hc : 0 ≤ √(‖v‖ ^ 2 - 1) := Real.sqrt_nonneg _
  have hpos : 0 < 1 + ρ * √(‖v‖ ^ 2 - 1) := by positivity
  have hs : ‖ξ‖ ≤ √(1 + ρ ^ 2) := Real.le_sqrt_of_sq_le hξ
  have key : (1 + ρ * √(‖v‖ ^ 2 - 1)) / √(1 + ρ ^ 2) ≤ ⟪v, ξ⟫ / ‖ξ‖ :=
    div_le_div₀ (hpos.le.trans hread) hread hξn hs
  calc (1 + ρ * √(‖v‖ ^ 2 - 1)) / (‖v‖ * √(1 + ρ ^ 2))
      = ‖v‖⁻¹ * ((1 + ρ * √(‖v‖ ^ 2 - 1)) / √(1 + ρ ^ 2)) := by field_simp
    _ ≤ ‖v‖⁻¹ * (⟪v, ξ⟫ / ‖ξ‖) := by gcongr
    _ = ‖v‖⁻¹ * (‖ξ‖⁻¹ * ⟪v, ξ⟫) := by rw [div_eq_inv_mul]

/-- The scaled ball test (lower bound on a radius). -/
theorem fits_of_scaled' (v : Fin 5 → Vec 4) (e : Signs 5) (ρ : ℝ) (ξ : Vec 4)
    (hv : ∀ i, 1 < ‖v i‖) (hρ : 0 ≤ ρ) (hρc : ∀ i, ρ ≤ √(‖v i‖ ^ 2 - 1)) (hξ0 : ξ ≠ 0)
    (hξ : ‖ξ‖ ^ 2 ≤ 1 + ρ ^ 2)
    (hread : ∀ i, 1 + ρ * √(‖v i‖ ^ 2 - 1) ≤ ⟪oriented v e i, ξ⟫) :
    Fits (fun i => ‖v i‖⁻¹ • v i) (fun i => arcsin (1 / ‖v i‖)) e (‖ξ‖⁻¹ • ξ) (arctan ρ) := by
  have hξn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
  refine ⟨by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hξn.ne'], fun i => ?_⟩
  have hvi : 1 < ‖oriented v e i‖ := by rw [norm_oriented']; exact hv i
  have hρi : ρ ≤ √(‖oriented v e i‖ ^ 2 - 1) := by rw [norm_oriented']; exact hρc i
  have hri : 1 + ρ * √(‖oriented v e i‖ ^ 2 - 1) ≤ ⟪oriented v e i, ξ⟫ := by
    rw [norm_oriented']; exact hread i
  have := wall_of_scaled' hvi hρ hρi hξ0 hξ hri
  rw [oriented_normalize]
  simp only [norm_oriented'] at this ⊢
  simpa [SphericalZones.L] using this

/-- The scaled reading of a fitted ball of radius `arctan ρ` (upper bounds on a radius). -/
theorem wall_scaled_arctan {v : Fin 5 → Vec 4} {e : Signs 5} {X : Vec 4} {ρ : ℝ}
    (hv : ∀ i, 1 < ‖v i‖) (hρ : 0 ≤ ρ)
    (hfit : Fits (fun i => ‖v i‖⁻¹ • v i) (fun i => arcsin (1 / ‖v i‖)) e X (arctan ρ))
    (i : Fin 5) :
    1 + ρ * √(‖v i‖ ^ 2 - 1) ≤ √(1 + ρ ^ 2) * ⟪oriented v e i, X⟫ := by
  have hv0 : ∀ i, v i ≠ 0 := fun i h => by have := hv i; rw [h, norm_zero] at this; linarith
  have h := (fits_wall hv0 hfit (Real.arctan_nonneg.mpr hρ) i).1
  rw [sin_arcsin_inv_add_arctan' (hv i)] at h
  have hn : 0 < ‖v i‖ := by linarith [hv i]
  have hW : 0 < √(1 + ρ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have e1 : ‖v i‖ * ((1 + ρ * √(‖v i‖ ^ 2 - 1)) / (‖v i‖ * √(1 + ρ ^ 2)))
      = (1 + ρ * √(‖v i‖ ^ 2 - 1)) / √(1 + ρ ^ 2) := by
    rw [mul_div_assoc', mul_div_mul_left _ _ hn.ne']
  rw [e1, div_le_iff₀ hW] at h
  linarith

/-! ## Arctangent chains -/

theorem arctan_add_le' {x y R : ℝ} (h : x * y < 1) (hR : (x + y) / (1 - x * y) ≤ R) :
    arctan x + arctan y ≤ arctan R := by
  rw [Real.arctan_add h]
  exact arctan_le_arctan_iff.mpr hR

theorem arctan_add_ge' {x y R : ℝ} (h : x * y < 1) (hR : R ≤ (x + y) / (1 - x * y)) :
    arctan R ≤ arctan x + arctan y := by
  rw [Real.arctan_add h]
  exact arctan_le_arctan_iff.mpr hR

/-- Upper chain: `β₀ + β₁ + β₂ + β₃ + β₄ + 2 arctan (9/200) < π/2`. -/
theorem upper_chain {b0 b1 b2 b3 b4 : ℝ} (h0 : b0 ≤ arctan (1 / 5000))
    (h1 : b1 ≤ arctan (516399 / 1000000)) (h2 : b2 ≤ arctan (54781 / 100000))
    (h3 : b3 ≤ arctan (54781 / 100000)) (h4 : b4 ≤ arctan (1 / 10000)) :
    b0 + b1 + b2 + b3 + b4 + 2 * arctan (9 / 200) < π / 2 := by
  have c1 := arctan_add_le' (x := 1 / 5000) (y := 516399 / 1000000) (R := 5167 / 10000)
    (by norm_num) (by norm_num)
  have c2 := arctan_add_le' (x := 5167 / 10000) (y := 54781 / 100000) (R := 928 / 625)
    (by norm_num) (by norm_num)
  have c3 := arctan_add_le' (x := 928 / 625) (y := 54781 / 100000) (R := 54461 / 5000)
    (by norm_num) (by norm_num)
  have c4 := arctan_add_le' (x := 54461 / 5000) (y := 1 / 10000) (R := 54521 / 5000)
    (by norm_num) (by norm_num)
  have c5 := arctan_add_le' (x := 54521 / 5000) (y := 9 / 200) (R := 214981 / 10000)
    (by norm_num) (by norm_num)
  have c6 := arctan_add_le' (x := 214981 / 10000) (y := 9 / 200) (R := 3305627 / 5000)
    (by norm_num) (by norm_num)
  have c7 := Real.arctan_lt_pi_div_two (3305627 / 5000)
  linarith

/-- Lower chain: `β₁ + β₂ + β₃ + arctan (1/8) > π/2`. -/
theorem lower_chain {b1 b2 b3 : ℝ} (h1 : arctan (5161 / 10000) ≤ b1)
    (h2 : arctan (54764 / 100000) ≤ b2) (h3 : arctan (54764 / 100000) ≤ b3) :
    π / 2 < b1 + b2 + b3 + arctan (1 / 8) := by
  have c1 := arctan_add_ge' (x := 5161 / 10000) (y := 54764 / 100000) (R := 3707 / 2500)
    (by norm_num) (by norm_num)
  have c2 := arctan_add_ge' (x := 3707 / 2500) (y := 54764 / 100000) (R := 5401 / 500)
    (by norm_num) (by norm_num)
  have c3 : arctan 8 < arctan (5401 / 500) := arctan_lt_arctan_iff.mpr (by norm_num)
  have c4 : arctan (1 / 8) = π / 2 - arctan 8 := by
    rw [one_div]; exact Real.arctan_inv_of_pos (by norm_num)
  linarith

/-! ## Numerical constants -/

theorem sqrt2_bounds : (141421356 / 100000000 : ℝ) ≤ √2 ∧ √2 ≤ 141421357 / 100000000 := by
  constructor
  · exact Real.le_sqrt_of_sq_le (by norm_num)
  · rw [Real.sqrt_le_left (by norm_num)]; norm_num

theorem inv_sqrt_le {X c : ℝ} (hX : 0 < X) (hc : 0 < c) (h : 1 ≤ c ^ 2 * X) : 1 / √X ≤ c := by
  have hs : 0 < √X := Real.sqrt_pos.mpr hX
  have hsq := Real.sq_sqrt hX.le
  have h2 : 1 ≤ (c * √X) ^ 2 := by rw [mul_pow, hsq]; exact h
  have h3 : 0 < c * √X := mul_pos hc hs
  rw [div_le_iff₀ hs]
  nlinarith

theorem le_inv_sqrt {X c : ℝ} (hX : 0 < X) (hc : 0 ≤ c) (h : c ^ 2 * X ≤ 1) : c ≤ 1 / √X := by
  have hs : 0 < √X := Real.sqrt_pos.mpr hX
  have hsq := Real.sq_sqrt hX.le
  have h2 : (c * √X) ^ 2 ≤ 1 := by rw [mul_pow, hsq]; exact h
  have h3 : 0 ≤ c * √X := mul_nonneg hc hs.le
  rw [le_div_iff₀ hs]
  nlinarith

/-! ## The parameters near the limit -/

/-- The hypotheses of the statement, with `ε = 10⁻⁴`. -/
structure Near (p : Params) : Prop where
  adm : p.Admissible
  t_eq : p.t = 3 / 5
  α_lt : p.α < 1 / 10000
  A2 : |p.A 2 - π / 2| < 1 / 10000
  A0 : |p.A 0 - π / 4| < 1 / 10000
  A1 : |p.A 1 - π / 4| < 1 / 10000

/-- The `e₀` coefficients of the distinguished scaled poles and the horizontal scales. -/
def aa (p : Params) : ℝ := (1 / 2 + p.δ) * p.H0
def bb (p : Params) : ℝ := (1 / 2 - p.δ) * p.H0
def cc (p : Params) (h : Fin 3) : ℝ := 1 / (p.s * p.z h)

section NearFacts

variable {p : Params}

theorem near_tj (hn : Near p) : p.tj < p.t := by
  rw [hn.t_eq]; linarith [Params.tj_lt_half hn.adm]

theorem near_αH0 (hn : Near p) : p.α * p.H0 = 1 := by
  rw [Params.H0_of_gt hn.adm (near_tj hn)]
  exact mul_one_div_cancel hn.adm.α_pos.ne'

theorem near_H_sq (hn : Near p) : p.H ^ 2 = 5 / 2 := by
  rw [Params.H_sq hn.adm, hn.t_eq]; norm_num

theorem near_H_bounds (hn : Near p) : 15811 / 10000 ≤ p.H ∧ p.H ≤ 15812 / 10000 := by
  have h := near_H_sq hn
  have h0 := Params.H_pos hn.adm
  constructor <;> nlinarith

theorem near_s_sq (hn : Near p) : p.s ^ 2 = 3 / 5 := by
  rw [Params.s_sq hn.adm, hn.t_eq]

theorem near_s_bounds (hn : Near p) :
    7745966 / 10000000 ≤ p.s ∧ p.s ≤ 7745967 / 10000000 := by
  have h := near_s_sq hn
  have h0 := Params.s_pos hn.adm
  constructor <;> nlinarith

theorem near_δ (hn : Near p) : p.δ = 1 / 2 * √(1 - 6 * p.α - 16 * p.α ^ 2) := by
  rw [Params.δ_of_gt (near_tj hn), hn.t_eq]
  congr 2
  rw [div_eq_iff (by norm_num)]
  ring

theorem near_bb_ge (hn : Near p) : 3 / 2 ≤ bb p := by
  have h := Params.coef_one_ge hn.adm (near_tj hn)
  rw [hn.t_eq, show (3 : ℝ) / 5 / (1 - 3 / 5) = 3 / 2 by norm_num] at h
  exact h

theorem near_bb_le (hn : Near p) : bb p ≤ 1501 / 1000 := by
  have hα0 := hn.adm.α_pos
  have hα := hn.α_lt
  unfold bb
  rw [near_δ hn, Params.H0_of_gt hn.adm (near_tj hn)]
  have hR : (1 - 3 * p.α - 20 * p.α ^ 2) ^ 2 ≤ 1 - 6 * p.α - 16 * p.α ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg p.α)
      (by nlinarith : (0 : ℝ) ≤ 15 - 120 * p.α - 400 * p.α ^ 2)]
  have hsq := Real.le_sqrt_of_sq_le hR
  rw [mul_one_div, div_le_iff₀ hα0]
  nlinarith

theorem near_aa_ge (hn : Near p) : 5000 ≤ aa p := by
  have hα0 := hn.adm.α_pos
  have hα := hn.α_lt
  have hδ := Params.δ_nonneg (near_tj hn)
  unfold aa
  rw [Params.H0_of_gt hn.adm (near_tj hn)]
  have h1 : 10000 ≤ 1 / p.α := by rw [le_div_iff₀ hα0]; linarith
  nlinarith

theorem near_A_mem (hn : Near p) (h : Fin 3) : 0 < p.A h ∧ p.A h < π / 2 :=
  ⟨hn.adm.A_pos h, hn.adm.A_lt h⟩

theorem near_z_pos (hn : Near p) (h : Fin 3) : 0 < p.z h :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [hn.adm.A_pos h, pi_pos], hn.adm.A_lt h⟩

theorem near_z_bounds {A : ℝ} (hA : |A - π / 4| < 1 / 10000) :
    70700678 / 100000000 ≤ cos A ∧ cos A ≤ 70720679 / 100000000 := by
  have h := Real.abs_cos_sub_cos_le A (π / 4)
  rw [Real.cos_pi_div_four] at h
  have h2 := sqrt2_bounds
  have h3 := abs_le.mp (h.trans hA.le)
  constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]

theorem near_z2 (hn : Near p) : p.z 2 ≤ 1 / 10000 := by
  show cos (p.A 2) ≤ 1 / 10000
  have hA := near_A_mem hn 2
  rw [← Real.sin_pi_div_two_sub]
  have h1 := Real.sin_le (by linarith : (0 : ℝ) ≤ π / 2 - p.A 2)
  have h2 := (abs_lt.mp hn.A2)
  linarith

theorem near_sinA2 (hn : Near p) : 9999 / 10000 ≤ sin (p.A 2) := by
  have hA := near_A_mem hn 2
  rw [← Real.cos_pi_div_two_sub]
  have h1 := Real.one_sub_sq_div_two_le_cos (x := π / 2 - p.A 2)
  have h2 := abs_lt.mp hn.A2
  nlinarith

theorem near_cos_add_sin (hn : Near p) : 1 ≤ cos (p.A 1) + sin (p.A 1) := by
  have hA := near_A_mem hn 1
  have hc : 0 ≤ cos (p.A 1) := (near_z_pos hn 1).le
  have hs : 0 ≤ sin (p.A 1) := Real.sin_nonneg_of_nonneg_of_le_pi hA.1.le (by linarith [pi_pos])
  nlinarith [Real.sin_sq_add_cos_sq (p.A 1), mul_nonneg hc hs]

/-! ### The scaled poles -/

theorem near_v0 : p.scaledPole 0 = !₂[aa p, p.H, 0, 0] := rfl
theorem near_v1 : p.scaledPole 1 = !₂[bb p, -p.H, 0, 0] := rfl

theorem near_v2 (hn : Near p) : p.scaledPole 2 = !₂[-1, 0, -cc p 0, 0] := by
  show !₂[-(p.α * p.H0), 0, p.n₁ 0 / (p.s * p.z 0), p.n₂ 0 / (p.s * p.z 0)] = _
  rw [near_αH0 hn]
  have h1 : p.n₁ 0 = -1 := rfl
  have h2 : p.n₂ 0 = 0 := rfl
  rw [h1, h2, zero_div, neg_div]
  rfl

theorem near_v3 (hn : Near p) :
    p.scaledPole 3 = !₂[-1, 0, cos (p.A 2) * cc p 1, sin (p.A 2) * cc p 1] := by
  show !₂[-(p.α * p.H0), 0, p.n₁ 1 / (p.s * p.z 1), p.n₂ 1 / (p.s * p.z 1)] = _
  rw [near_αH0 hn]
  have h1 : p.n₁ 1 = cos (p.A 2) := rfl
  have h2 : p.n₂ 1 = sin (p.A 2) := rfl
  rw [h1, h2]
  unfold cc
  rw [mul_one_div, mul_one_div]

theorem near_v4 (hn : Near p) :
    p.scaledPole 4 = !₂[-1, 0, cos (p.A 1) * cc p 2, -(sin (p.A 1) * cc p 2)] := by
  show !₂[-(p.α * p.H0), 0, p.n₁ 2 / (p.s * p.z 2), p.n₂ 2 / (p.s * p.z 2)] = _
  rw [near_αH0 hn]
  have h1 : p.n₁ 2 = cos (p.A 1) := rfl
  have h2 : p.n₂ 2 = -sin (p.A 1) := rfl
  rw [h1, h2]
  unfold cc
  rw [mul_one_div, mul_one_div, neg_div]

theorem near_cc_pos (hn : Near p) (h : Fin 3) : 0 < cc p h := by
  have := Params.s_pos hn.adm
  have := near_z_pos hn h
  unfold cc; positivity

theorem near_cc_mul (hn : Near p) (h : Fin 3) : cc p h * (p.s * p.z h) = 1 := by
  have := Params.s_pos hn.adm
  have := near_z_pos hn h
  unfold cc; exact one_div_mul_cancel (by positivity)

theorem near_inv_cc (hn : Near p) (h : Fin 3) : 1 / cc p h = p.s * p.z h := by
  unfold cc; rw [one_div_one_div]

/-- The tangent `s z_h` of a horizontal half-width, for `h = 0, 1`. -/
theorem near_f_bounds (hn : Near p) (h : Fin 3) (hA : |p.A h - π / 4| < 1 / 10000) :
    54764 / 100000 ≤ p.s * p.z h ∧ p.s * p.z h ≤ 54781 / 100000 := by
  have hz := near_z_bounds hA
  have hs := near_s_bounds hn
  have hz' : p.z h = cos (p.A h) := rfl
  rw [hz']
  constructor
  · have := mul_le_mul hs.1 hz.1 (by norm_num) (by linarith [hs.1])
    linarith
  · have := mul_le_mul hs.2 hz.2 (by linarith [hz.1]) (by norm_num)
    linarith

theorem near_cc_ge (hn : Near p) (h : Fin 3) (hA : |p.A h - π / 4| < 1 / 10000) :
    18254 / 10000 ≤ cc p h := by
  have hf := near_f_bounds hn h hA
  have hm := near_cc_mul hn h
  have hc := near_cc_pos hn h
  nlinarith [mul_le_mul_of_nonneg_left hf.2 hc.le]

theorem near_cc2_ge (hn : Near p) : 10000 ≤ cc p 2 := by
  have hz := near_z2 hn
  have hz0 := near_z_pos hn 2
  have hs := near_s_bounds hn
  have hm := near_cc_mul hn 2
  have hc := near_cc_pos hn 2
  have hsz : p.s * p.z 2 ≤ 7745967 / 10000000 * (1 / 10000) :=
    mul_le_mul hs.2 hz hz0.le (by norm_num)
  have := mul_le_mul_of_nonneg_left hsz hc.le
  linarith

/-! ### Norms -/

theorem near_N_sq (hn : Near p) :
    ‖p.scaledPole 0‖ ^ 2 - 1 = aa p ^ 2 + 3 / 2 ∧
    ‖p.scaledPole 1‖ ^ 2 - 1 = bb p ^ 2 + 3 / 2 ∧
    ‖p.scaledPole 2‖ ^ 2 - 1 = cc p 0 ^ 2 ∧
    ‖p.scaledPole 3‖ ^ 2 - 1 = cc p 1 ^ 2 ∧
    ‖p.scaledPole 4‖ ^ 2 - 1 = cc p 2 ^ 2 := by
  have hH := near_H_sq hn
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [near_v0, norm_sq_lit, hH]; ring
  · rw [near_v1, norm_sq_lit, neg_sq, hH]; ring
  · rw [near_v2 hn, norm_sq_lit]; ring
  · rw [near_v3 hn, norm_sq_lit]
    linear_combination (cc p 1 ^ 2) * Real.cos_sq_add_sin_sq (p.A 2)
  · rw [near_v4 hn, norm_sq_lit]
    linear_combination (cc p 2 ^ 2) * Real.cos_sq_add_sin_sq (p.A 1)

theorem near_sqrt (hn : Near p) :
    √(‖p.scaledPole 0‖ ^ 2 - 1) = √(aa p ^ 2 + 3 / 2) ∧
    √(‖p.scaledPole 1‖ ^ 2 - 1) = √(bb p ^ 2 + 3 / 2) ∧
    √(‖p.scaledPole 2‖ ^ 2 - 1) = cc p 0 ∧
    √(‖p.scaledPole 3‖ ^ 2 - 1) = cc p 1 ∧
    √(‖p.scaledPole 4‖ ^ 2 - 1) = cc p 2 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := near_N_sq hn
  refine ⟨by rw [h0], by rw [h1], ?_, ?_, ?_⟩
  · rw [h2, Real.sqrt_sq (near_cc_pos hn 0).le]
  · rw [h3, Real.sqrt_sq (near_cc_pos hn 1).le]
  · rw [h4, Real.sqrt_sq (near_cc_pos hn 2).le]

theorem near_N_gt (hn : Near p) (i : Fin 5) : 1 < ‖p.scaledPole i‖ := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := near_N_sq hn
  have hc := near_cc_pos hn
  have key : 0 < ‖p.scaledPole i‖ ^ 2 - 1 := by
    fin_cases i
    · show 0 < ‖p.scaledPole 0‖ ^ 2 - 1
      rw [h0]; positivity
    · show 0 < ‖p.scaledPole 1‖ ^ 2 - 1
      rw [h1]; positivity
    · show 0 < ‖p.scaledPole 2‖ ^ 2 - 1
      rw [h2]; exact pow_pos (hc 0) 2
    · show 0 < ‖p.scaledPole 3‖ ^ 2 - 1
      rw [h3]; exact pow_pos (hc 1) 2
    · show 0 < ‖p.scaledPole 4‖ ^ 2 - 1
      rw [h4]; exact pow_pos (hc 2) 2
  nlinarith [norm_nonneg (p.scaledPole i)]

theorem near_pole_unit (hn : Near p) (i : Fin 5) : ‖p.pole i‖ = 1 := by
  show ‖‖p.scaledPole i‖⁻¹ • p.scaledPole i‖ = 1
  have hn' : 0 < ‖p.scaledPole i‖ := by linarith [near_N_gt hn i]
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn'.ne']

theorem near_width_nonneg (i : Fin 5) : 0 ≤ p.width i :=
  Real.arcsin_nonneg.mpr (by positivity)

theorem near_width_le (i : Fin 5) : p.width i ≤ π / 2 := Real.arcsin_le_pi_div_two _

/-! ### The half-widths as arctangents -/

theorem near_width_eq (hn : Near p) (i : Fin 5) :
    p.width i = arctan (1 / √(‖p.scaledPole i‖ ^ 2 - 1)) :=
  arcsin_inv_eq_arctan (near_N_gt hn i)

theorem near_widths (hn : Near p) :
    p.width 0 ≤ arctan (1 / 5000) ∧
    p.width 1 ≤ arctan (516399 / 1000000) ∧ arctan (5161 / 10000) ≤ p.width 1 ∧
    p.width 2 ≤ arctan (54781 / 100000) ∧ arctan (54764 / 100000) ≤ p.width 2 ∧
    p.width 3 ≤ arctan (54781 / 100000) ∧ arctan (54764 / 100000) ≤ p.width 3 ∧
    p.width 4 ≤ arctan (1 / 10000) := by
  obtain ⟨s0, s1, s2, s3, s4⟩ := near_sqrt hn
  have w0 := near_width_eq hn 0
  have w1 := near_width_eq hn 1
  have w2 := near_width_eq hn 2
  have w3 := near_width_eq hn 3
  have w4 := near_width_eq hn 4
  rw [s0] at w0
  rw [s1] at w1
  rw [s2, near_inv_cc hn] at w2
  rw [s3, near_inv_cc hn] at w3
  rw [s4, near_inv_cc hn] at w4
  have ha := near_aa_ge hn
  have hb := near_bb_ge hn
  have hb' := near_bb_le hn
  have f0 := near_f_bounds hn 0 hn.A0
  have f1 := near_f_bounds hn 1 hn.A1
  have hz2 := near_z2 hn
  have hz20 := near_z_pos hn 2
  have hs := near_s_bounds hn
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [w0]; apply arctan_le_arctan_iff.mpr
    apply inv_sqrt_le (by positivity) (by norm_num)
    nlinarith
  · rw [w1]; apply arctan_le_arctan_iff.mpr
    apply inv_sqrt_le (by positivity) (by norm_num)
    nlinarith
  · rw [w1]; apply arctan_le_arctan_iff.mpr
    apply le_inv_sqrt (by positivity) (by norm_num)
    nlinarith
  · rw [w2]; exact arctan_le_arctan_iff.mpr f0.2
  · rw [w2]; exact arctan_le_arctan_iff.mpr f0.1
  · rw [w3]; exact arctan_le_arctan_iff.mpr f1.2
  · rw [w3]; exact arctan_le_arctan_iff.mpr f1.1
  · rw [w4]; apply arctan_le_arctan_iff.mpr
    nlinarith [mul_le_mul_of_nonneg_right hs.2 hz20.le]

theorem near_L_gt (hn : Near p) : 2 * arctan (9 / 200) < π / 2 - ∑ i, p.width i := by
  obtain ⟨h0, h1, _, h2, _, h3, _, h4⟩ := near_widths hn
  rw [Fin.sum_univ_five]
  linarith [upper_chain h0 h1 h2 h3 h4]

theorem near_L_lt (hn : Near p) : π / 2 - ∑ i, p.width i < arctan (1 / 8) := by
  obtain ⟨_, _, h1, _, h2, _, h3, _⟩ := near_widths hn
  rw [Fin.sum_univ_five]
  linarith [lower_chain h1 h2 h3, near_width_nonneg (p := p) 0, near_width_nonneg (p := p) 4]

end NearFacts

end Discussion
end FiveZones
