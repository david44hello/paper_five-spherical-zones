/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Family
public import FiveZones.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Pi.Bounds

/-! # Section 6: common computations for the family in the interior branch

Coordinates of `Vec 4`, the interior branch `t > t_j` of (2.2), and the scaled ball test. -/

@[expose] public section
noncomputable section
namespace FiveZones
namespace Discussion

open Real SphericalZones InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

theorem inner_vec4 (y z : Vec 4) : ⟪y, z⟫ = y 0 * z 0 + y 1 * z 1 + y 2 * z 2 + y 3 * z 3 := by
  simp [PiLp.inner_apply, Fin.sum_univ_four]
  ring

theorem norm_sq_vec4 (y : Vec 4) : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_vec4]
  ring

theorem norm_vec4 (a b c d : ℝ) :
    ‖(!₂[a, b, c, d] : Vec 4)‖ = √(a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_vec4]
  simp

/-- The first coordinate vector `e₀`. -/
def e0 : Vec 4 := !₂[1, 0, 0, 0]

/-- A unit vector `(c, h, 0, 0) / ‖·‖` with `c > 0` lies within `|h| / c` of `e₀`. -/
theorem norm_unit_sub_e0 {c h : ℝ} (hc : 0 < c) :
    ‖‖(!₂[c, h, 0, 0] : Vec 4)‖⁻¹ • (!₂[c, h, 0, 0] : Vec 4) - e0‖ ≤ |h| / c := by
  set N := ‖(!₂[c, h, 0, 0] : Vec 4)‖ with hNdef
  have hN2 : N ^ 2 = c ^ 2 + h ^ 2 := by rw [hNdef, norm_sq_vec4]; simp
  have hNc : c ≤ N := by
    have : c ^ 2 ≤ N ^ 2 := by rw [hN2]; nlinarith
    exact abs_le_of_sq_le_sq' this (norm_nonneg _) |>.2
  have hN0 : 0 < N := lt_of_lt_of_le hc hNc
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_vec4]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  simp only [e0, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  rw [div_pow, sq_abs]
  have key : 2 - 2 * c / N ≤ h ^ 2 / c ^ 2 := by
    have : 2 - 2 * c / N = 2 * (N - c) / N := by field_simp
    rw [this, div_le_div_iff₀ hN0 (by positivity)]
    have hp3 : 0 ≤ (N - c) * (N - c) * (N + 2 * c) :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hNc) (sub_nonneg.mpr hNc)) (by linarith)
    nlinarith [hp3, hN2]
  have hexp : (N⁻¹ * c - 1) ^ 2 + (N⁻¹ * h - 0) ^ 2 + (N⁻¹ * 0 - 0) ^ 2 + (N⁻¹ * 0 - 0) ^ 2
      = 2 - 2 * c / N := by
    field_simp
    nlinarith [hN2]
  linarith [hexp, key]


theorem inner_lit (a b c d : ℝ) (X : Vec 4) :
    ⟪(!₂[a, b, c, d] : Vec 4), X⟫ = a * X 0 + b * X 1 + c * X 2 + d * X 3 := by
  rw [inner_vec4]
  simp

theorem norm_sq_lit (a b c d : ℝ) :
    ‖(!₂[a, b, c, d] : Vec 4)‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
  rw [norm_sq_vec4]
  simp

theorem eq_of_sq_eq' {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 = b ^ 2) : a = b := by
  rw [← Real.sqrt_sq ha, ← Real.sqrt_sq hb, h]

theorem lit_ne_zero {a b c d : ℝ} (ha : a ≠ 0) : (!₂[a, b, c, d] : Vec 4) ≠ 0 := by
  intro h
  have h0 := congrArg (fun w : Vec 4 => w 0) h
  simp at h0
  exact ha h0

theorem inner_lit_lit (a b c d a' b' c' d' : ℝ) :
    ⟪(!₂[a, b, c, d] : Vec 4), (!₂[a', b', c', d'] : Vec 4)⟫ =
      a * a' + b * b' + c * c' + d * d' := by
  rw [inner_lit]
  simp

theorem unit_coords {X : Vec 4} (hX : ‖X‖ = 1) : X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 + X 3 ^ 2 = 1 := by
  rw [← norm_sq_vec4, hX, one_pow]

/-- Two-dimensional Cauchy–Schwarz against a unit vector. -/
theorem cs2 {p q X2 X3 M : ℝ} (hM : 0 ≤ M) (hpq : p ^ 2 + q ^ 2 = M ^ 2)
    (hX : X2 ^ 2 + X3 ^ 2 ≤ 1) : p * X2 + q * X3 ≤ M := by
  have h0 : 0 ≤ p ^ 2 + q ^ 2 := by positivity
  have h1 : (p * X2 + q * X3) ^ 2 ≤ M ^ 2 := by
    nlinarith [sq_nonneg (p * X3 - q * X2), mul_le_mul_of_nonneg_left hX h0]
  exact (abs_le_of_sq_le_sq' h1 hM).2

/-! ## Sine estimates for a ball of radius `r` beside a wall of half-width `b` -/

theorem sin_le_sin_add {b r : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r) (h : b + r ≤ π / 2) :
    sin b ≤ sin (b + r) :=
  Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) h (by linarith)

theorem sin_le_sin_add' {b r : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r) (h : b + r ≤ π / 2) :
    sin r ≤ sin (b + r) :=
  Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) h (by linarith)

/-- The gain `sin (b + r) - sin b ≥ 1 - cos r` when `b + r ≤ π / 2`. -/
theorem sin_add_gain {b r : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r) (h : b + r ≤ π / 2) :
    sin b + (1 - cos r) ≤ sin (b + r) := by
  have h1 : sin r ≤ cos b := by
    rw [← Real.sin_pi_div_two_sub]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith)
      (by linarith)
  have h2 : sin b ≤ cos r := by
    rw [← Real.sin_pi_div_two_sub]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith)
      (by linarith)
  have hs : 0 ≤ sin r := Real.sin_nonneg_of_nonneg_of_le_pi hr (by linarith [pi_pos])
  have hc : cos r ≤ 1 := Real.cos_le_one r
  rw [Real.sin_add]
  nlinarith [mul_le_mul_of_nonneg_right h1 hs, mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hc),
    Real.sin_sq_add_cos_sq r]

/-- Jordan's inequality in the form `r ≤ 2 σ` from `sin r ≤ σ`. -/
theorem le_two_mul_of_sin_le {r σ : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ π / 2) (h : sin r ≤ σ) :
    r ≤ 2 * σ := by
  have hj := Real.mul_le_sin hr0 hr
  have hpi := Real.pi_pos
  have hs : 0 ≤ sin r := Real.sin_nonneg_of_nonneg_of_le_pi hr0 (by linarith)
  have h4 : π ≤ 4 := Real.pi_le_four
  have hpi0 : π ≠ 0 := Real.pi_ne_zero
  have h3 : r ≤ π / 2 * sin r := by
    have h7 := mul_le_mul_of_nonneg_left hj (by positivity : (0 : ℝ) ≤ π / 2)
    calc r = π / 2 * (2 / π * r) := by field_simp
      _ ≤ π / 2 * sin r := h7
  have h5 : π / 2 * sin r ≤ π / 2 * σ := mul_le_mul_of_nonneg_left h (by positivity)
  have h6 : π / 2 * σ ≤ 2 * σ := mul_le_mul_of_nonneg_right (by linarith) (hs.trans h)
  linarith

/-- `arcsin (1 / N) ≤ 2 / N`. -/
theorem arcsin_inv_le {N : ℝ} (hN : 1 ≤ N) : arcsin (1 / N) ≤ 2 * (1 / N) := by
  have h0 : 0 ≤ 1 / N := by positivity
  have h1 : 1 / N ≤ 1 := by rw [div_le_one (by linarith)]; exact hN
  apply le_two_mul_of_sin_le (Real.arcsin_nonneg.mpr h0) (Real.arcsin_le_pi_div_two _)
  rw [Real.sin_arcsin (by linarith) h1]

/-! ## Scaled readings of a fitted ball

For poles `u_i = v_i / |v_i|` and half-widths `β_i = arcsin (1 / |v_i|)`, a fitted ball of radius
`r` about `X` gives `|v_i| sin (β_i + r) ≤ ⟪± v_i, X⟫`. -/

section Reading

variable {v : Fin 5 → Vec 4} {e : Signs 5} {X : Vec 4} {r : ℝ}

theorem norm_oriented' (v : Fin 5 → Vec 4) (e : Signs 5) (i : Fin 5) :
    ‖oriented v e i‖ = ‖v i‖ := by
  unfold oriented
  split_ifs <;> simp

theorem oriented_normalize (v : Fin 5 → Vec 4) (e : Signs 5) (i : Fin 5) :
    oriented (fun i => ‖v i‖⁻¹ • v i) e i = ‖v i‖⁻¹ • oriented v e i := by
  unfold oriented
  split_ifs <;> simp [smul_neg]

theorem oriented_true' {e : Signs 5} {i : Fin 5} (h : e i = true) (w : Fin 5 → Vec 4) :
    oriented w e i = w i := by
  simp [oriented, h]

theorem oriented_false' {e : Signs 5} {i : Fin 5} (h : e i = false) (w : Fin 5 → Vec 4) :
    oriented w e i = -w i := by
  simp [oriented, h]

theorem fits_wall (hv : ∀ i, v i ≠ 0)
    (hfit : Fits (fun i => ‖v i‖⁻¹ • v i) (fun i => arcsin (1 / ‖v i‖)) e X r) (hr : 0 ≤ r)
    (i : Fin 5) :
    ‖v i‖ * sin (arcsin (1 / ‖v i‖) + r) ≤ ⟪oriented v e i, X⟫ ∧
      arcsin (1 / ‖v i‖) + r ≤ π / 2 := by
  have hn : 0 < ‖v i‖ := norm_pos_iff.mpr (hv i)
  have hu : ‖oriented (fun i => ‖v i‖⁻¹ • v i) e i‖ = 1 := by
    rw [oriented_normalize, norm_smul, norm_inv, norm_norm, norm_oriented',
      inv_mul_cancel₀ hn.ne']
  have hb : 0 ≤ arcsin (1 / ‖v i‖) := Real.arcsin_nonneg.mpr (by positivity)
  have h := (angle_add_le_iff hfit.1 hu hb hr).mp (hfit.2 i)
  rw [oriented_normalize, real_inner_smul_left] at h
  refine ⟨?_, h.2⟩
  have h1 := mul_le_mul_of_nonneg_left h.1 hn.le
  rwa [← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul] at h1

theorem fits_r_le (hv : ∀ i, v i ≠ 0)
    (hfit : Fits (fun i => ‖v i‖⁻¹ • v i) (fun i => arcsin (1 / ‖v i‖)) e X r) (hr : 0 ≤ r) :
    r ≤ π / 2 := by
  have h := (fits_wall hv hfit hr 0).2
  have hb : 0 ≤ arcsin (1 / ‖v 0‖) := Real.arcsin_nonneg.mpr (by positivity)
  linarith

theorem wall_one (hv : ∀ i, v i ≠ 0)
    (hfit : Fits (fun i => ‖v i‖⁻¹ • v i) (fun i => arcsin (1 / ‖v i‖)) e X r) (hr : 0 ≤ r)
    (i : Fin 5) (hN : 1 ≤ ‖v i‖) : 1 ≤ ⟪oriented v e i, X⟫ := by
  obtain ⟨h1, h2⟩ := fits_wall hv hfit hr i
  have hb : 0 ≤ arcsin (1 / ‖v i‖) := Real.arcsin_nonneg.mpr (by positivity)
  have hs := sin_le_sin_add hb hr h2
  have h0 : 0 ≤ 1 / ‖v i‖ := by positivity
  have h01 : 1 / ‖v i‖ ≤ 1 := by rw [div_le_one (by linarith)]; exact hN
  rw [Real.sin_arcsin (by linarith) h01] at hs
  have hn : 0 < ‖v i‖ := by linarith
  calc (1 : ℝ) = ‖v i‖ * (1 / ‖v i‖) := by field_simp
    _ ≤ ‖v i‖ * sin (arcsin (1 / ‖v i‖) + r) := mul_le_mul_of_nonneg_left hs hn.le
    _ ≤ _ := h1

theorem wall_sin (hv : ∀ i, v i ≠ 0)
    (hfit : Fits (fun i => ‖v i‖⁻¹ • v i) (fun i => arcsin (1 / ‖v i‖)) e X r) (hr : 0 ≤ r)
    (i : Fin 5) : ‖v i‖ * sin r ≤ ⟪oriented v e i, X⟫ := by
  obtain ⟨h1, h2⟩ := fits_wall hv hfit hr i
  have hb : 0 ≤ arcsin (1 / ‖v i‖) := Real.arcsin_nonneg.mpr (by positivity)
  have hs := sin_le_sin_add' hb hr h2
  exact (mul_le_mul_of_nonneg_left hs (norm_nonneg _)).trans h1

theorem wall_gain (hv : ∀ i, v i ≠ 0)
    (hfit : Fits (fun i => ‖v i‖⁻¹ • v i) (fun i => arcsin (1 / ‖v i‖)) e X r) (hr : 0 ≤ r)
    (i : Fin 5) (hN : 1 ≤ ‖v i‖) : 1 + ‖v i‖ * (1 - cos r) ≤ ⟪oriented v e i, X⟫ := by
  obtain ⟨h1, h2⟩ := fits_wall hv hfit hr i
  have hb : 0 ≤ arcsin (1 / ‖v i‖) := Real.arcsin_nonneg.mpr (by positivity)
  have hs := sin_add_gain hb hr h2
  have h0 : 0 ≤ 1 / ‖v i‖ := by positivity
  have h01 : 1 / ‖v i‖ ≤ 1 := by rw [div_le_one (by linarith)]; exact hN
  rw [Real.sin_arcsin (by linarith) h01] at hs
  have hn : 0 < ‖v i‖ := by linarith
  calc 1 + ‖v i‖ * (1 - cos r) = ‖v i‖ * (1 / ‖v i‖ + (1 - cos r)) := by field_simp
    _ ≤ ‖v i‖ * sin (arcsin (1 / ‖v i‖) + r) := mul_le_mul_of_nonneg_left hs hn.le
    _ ≤ _ := h1

end Reading

namespace Params

variable {p : Params}

theorem tm_lt_one (hp : p.Admissible) : p.tm < 1 := by
  unfold Params.tm
  rw [div_lt_one (by linarith [hp.α_pos])]
  linarith [hp.α_pos]

theorem t_lt_one (hp : p.Admissible) : p.t < 1 := lt_of_le_of_lt hp.t_le (tm_lt_one hp)

theorem tj_lt_half (hp : p.Admissible) : p.tj < 1 / 2 := by
  unfold Params.tj Params.e
  linarith [hp.α_pos]

theorem invH0sq_of_gt (h : p.tj < p.t) : p.invH0sq = p.α ^ 2 := by
  unfold Params.invH0sq
  rw [if_neg (not_le.mpr h)]

theorem δ_of_gt (h : p.tj < p.t) :
    p.δ = (1 / 2) * √((1 - 4 * p.α ^ 2 - (1 + 2 * p.α) ^ 2 * p.t) / (1 - p.t)) := by
  unfold Params.δ
  rw [if_neg (not_le.mpr h)]

theorem H0_of_gt (hp : p.Admissible) (h : p.tj < p.t) : p.H0 = 1 / p.α := by
  unfold Params.H0
  rw [invH0sq_of_gt h, Real.sqrt_sq hp.α_pos.le]

theorem δ_nonneg (h : p.tj < p.t) : 0 ≤ p.δ := by
  rw [δ_of_gt h]
  positivity

theorem H_pos (hp : p.Admissible) : 0 < p.H := by
  unfold Params.H
  have : 0 < 1 - p.t := by linarith [t_lt_one hp]
  positivity

theorem H_sq (hp : p.Admissible) : p.H ^ 2 = 1 / (1 - p.t) := by
  unfold Params.H
  have : 0 < 1 - p.t := by linarith [t_lt_one hp]
  rw [div_pow, Real.sq_sqrt this.le, one_pow]

theorem s_pos (hp : p.Admissible) : 0 < p.s := Real.sqrt_pos.mpr hp.t_pos

theorem s_sq (hp : p.Admissible) : p.s ^ 2 = p.t := Real.sq_sqrt hp.t_pos.le

/-- The `e₀` coefficient of the second distinguished scaled pole is at least `E = t / (1 - t)`. -/
theorem coef_one_ge (hp : p.Admissible) (h : p.tj < p.t) :
    p.t / (1 - p.t) ≤ (1 / 2 - p.δ) * p.H0 := by
  have hα := hp.α_pos
  have h1t : 0 < 1 - p.t := by linarith [t_lt_one hp]
  have htm : p.t * (1 + 2 * p.α) ≤ 1 - 2 * p.α := by
    have := hp.t_le
    unfold Params.tm at this
    rwa [le_div_iff₀ (by linarith)] at this
  rw [H0_of_gt hp h, δ_of_gt h]
  set X := (1 - 4 * p.α ^ 2 - (1 + 2 * p.α) ^ 2 * p.t) / (1 - p.t) with hX
  have hR : 0 ≤ (1 - p.t - 2 * p.α * p.t) / (1 - p.t) := by
    apply div_nonneg _ h1t.le
    nlinarith
  have hXle : X ≤ ((1 - p.t - 2 * p.α * p.t) / (1 - p.t)) ^ 2 := by
    rw [hX, div_pow, div_le_div_iff₀ h1t (by positivity)]
    have hid : (1 - p.t - 2 * p.α * p.t) ^ 2 * (1 - p.t)
        - (1 - 4 * p.α ^ 2 - (1 + 2 * p.α) ^ 2 * p.t) * (1 - p.t) ^ 2
        = 4 * p.α ^ 2 * (1 - p.t) := by ring
    nlinarith [hid, mul_pos (mul_pos hα hα) h1t]
  have hsq : √X ≤ (1 - p.t - 2 * p.α * p.t) / (1 - p.t) :=
    (Real.sqrt_le_left hR).mpr hXle
  rw [div_le_iff₀ h1t]
  have : (1 / 2 - 1 / 2 * √X) * (1 / p.α) * (1 - p.t)
      = (1 - p.t - √X * (1 - p.t)) / (2 * p.α) := by field_simp
  rw [this, le_div_iff₀ (by positivity)]
  have h2 : √X * (1 - p.t) ≤ 1 - p.t - 2 * p.α * p.t := by
    rwa [le_div_iff₀ h1t] at hsq
  nlinarith

theorem scaledPole_zero : p.scaledPole 0 = !₂[(1 / 2 + p.δ) * p.H0, p.H, 0, 0] := rfl
theorem scaledPole_one : p.scaledPole 1 = !₂[(1 / 2 - p.δ) * p.H0, -p.H, 0, 0] := rfl

end Params

end Discussion
end FiveZones
