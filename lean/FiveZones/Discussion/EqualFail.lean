/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Discussion.EqualNear
public import FiveZones.Discussion.EqualArith

/-! # Section 6: when two equal radii fail

At `t = 3/5`, for `α < 10⁻⁴` and `|A₂ - π/2|, |A₀ - π/4|, |A₁ - π/4| < 10⁻⁴` (here the narrowest
wall is the horizontal wall of `A₂`, index 4, and `onlyPos j` is the cell positive on the walls
`0, 1, hw j`):

* the deficit `L = π/2 - ∑ β` satisfies `2 arctan (9/200) < L < arctan (1/8)`
  (`FiveZones.Discussion.EqualNear`);
* the ball of radius `arctan (1/8)` about `(1/2, -1/2, 1/2, -1/2)` fits in the cell positive on
  the narrowest wall (the scaled ball test);
* no ball of radius `arctan (9/200)` fits in the two other cells (the weighted Cauchy–Schwarz
  exclusion of the paper, made robust: the horizontal normals are only nearly perpendicular and the
  two cosines are only nearly equal; the arithmetic is in `FiveZones.Discussion.EqualArith`). -/

@[expose] public section
noncomputable section
namespace FiveZones
namespace Discussion

open Real Set SphericalZones InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

section NearFacts

variable {p : Params}

/-! ### The ball in the cell positive on the narrowest wall -/

/-- Each scaled pole leaves room for the radius `arctan (1/8)`. -/
theorem rad2_rho (hn : Near p) (i : Fin 5) : 1 / 8 ≤ √(‖p.scaledPole i‖ ^ 2 - 1) := by
  obtain ⟨s0, s1, s2, s3, s4⟩ := near_sqrt hn
  have c0 := near_cc_ge hn 0 hn.A0
  have c1 := near_cc_ge hn 1 hn.A1
  have c2 := near_cc2_ge hn
  have ha := near_aa_ge hn
  have hb := near_bb_ge hn
  have ga : 1 / 8 ≤ √(aa p ^ 2 + 3 / 2) :=
    Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (aa p)])
  have gb : 1 / 8 ≤ √(bb p ^ 2 + 3 / 2) :=
    Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (bb p)])
  fin_cases i
  · show 1 / 8 ≤ √(‖p.scaledPole 0‖ ^ 2 - 1)
    rw [s0]; exact ga
  · show 1 / 8 ≤ √(‖p.scaledPole 1‖ ^ 2 - 1)
    rw [s1]; exact gb
  · show 1 / 8 ≤ √(‖p.scaledPole 2‖ ^ 2 - 1)
    rw [s2]; linarith
  · show 1 / 8 ≤ √(‖p.scaledPole 3‖ ^ 2 - 1)
    rw [s3]; linarith
  · show 1 / 8 ≤ √(‖p.scaledPole 4‖ ^ 2 - 1)
    rw [s4]; linarith

theorem rad2_w0 (hn : Near p) :
    1 + 1 / 8 * √(‖p.scaledPole 0‖ ^ 2 - 1) ≤
      ⟪oriented p.scaledPole (onlyPos 2) 0, (!₂[1 / 2, -1 / 2, 1 / 2, -1 / 2] : Vec 4)⟫ := by
  have ha := near_aa_ge hn
  have hH := (near_H_bounds hn).2
  have hs : √(aa p ^ 2 + 3 / 2) ≤ aa p + 1 := Real.sqrt_le_iff.mpr ⟨by linarith, by linarith⟩
  rw [(near_sqrt hn).1, oriented_true' (e := onlyPos 2) (i := 0) (by decide), near_v0,
    inner_lit_lit]
  linarith

theorem rad2_w1 (hn : Near p) :
    1 + 1 / 8 * √(‖p.scaledPole 1‖ ^ 2 - 1) ≤
      ⟪oriented p.scaledPole (onlyPos 2) 1, (!₂[1 / 2, -1 / 2, 1 / 2, -1 / 2] : Vec 4)⟫ := by
  have hb := near_bb_ge hn
  have hH := (near_H_bounds hn).1
  have hs : √(bb p ^ 2 + 3 / 2) ≤ bb p + 1 / 2 := Real.sqrt_le_iff.mpr ⟨by linarith, by linarith⟩
  rw [(near_sqrt hn).2.1, oriented_true' (e := onlyPos 2) (i := 1) (by decide), near_v1,
    inner_lit_lit]
  linarith

theorem rad2_w2 (hn : Near p) :
    1 + 1 / 8 * √(‖p.scaledPole 2‖ ^ 2 - 1) ≤
      ⟪oriented p.scaledPole (onlyPos 2) 2, (!₂[1 / 2, -1 / 2, 1 / 2, -1 / 2] : Vec 4)⟫ := by
  have hc := near_cc_ge hn 0 hn.A0
  rw [(near_sqrt hn).2.2.1, oriented_false' (e := onlyPos 2) (i := 2) (by decide), near_v2 hn,
    inner_neg_left, inner_lit_lit]
  linarith

theorem rad2_w3 (hn : Near p) :
    1 + 1 / 8 * √(‖p.scaledPole 3‖ ^ 2 - 1) ≤
      ⟪oriented p.scaledPole (onlyPos 2) 3, (!₂[1 / 2, -1 / 2, 1 / 2, -1 / 2] : Vec 4)⟫ := by
  have hc := near_cc_ge hn 1 hn.A1
  have hcp := near_cc_pos hn 1
  have hz : cos (p.A 2) ≤ 1 / 10000 := near_z2 hn
  have h1 := mul_le_mul_of_nonneg_right hz hcp.le
  have h2 := mul_le_mul_of_nonneg_right (near_sinA2 hn) hcp.le
  rw [(near_sqrt hn).2.2.2.1, oriented_false' (e := onlyPos 2) (i := 3) (by decide), near_v3 hn,
    inner_neg_left, inner_lit_lit]
  linarith

theorem rad2_w4 (hn : Near p) :
    1 + 1 / 8 * √(‖p.scaledPole 4‖ ^ 2 - 1) ≤
      ⟪oriented p.scaledPole (onlyPos 2) 4, (!₂[1 / 2, -1 / 2, 1 / 2, -1 / 2] : Vec 4)⟫ := by
  have hc := near_cc2_ge hn
  have hcp := near_cc_pos hn 2
  have h1 := mul_le_mul_of_nonneg_right (near_cos_add_sin hn) hcp.le
  rw [(near_sqrt hn).2.2.2.2, oriented_true' (e := onlyPos 2) (i := 4) (by decide), near_v4 hn,
    inner_lit_lit]
  linarith

theorem rad2_read (hn : Near p) (i : Fin 5) :
    1 + 1 / 8 * √(‖p.scaledPole i‖ ^ 2 - 1) ≤
      ⟪oriented p.scaledPole (onlyPos 2) i, (!₂[1 / 2, -1 / 2, 1 / 2, -1 / 2] : Vec 4)⟫ := by
  fin_cases i
  exacts [rad2_w0 hn, rad2_w1 hn, rad2_w2 hn, rad2_w3 hn, rad2_w4 hn]

theorem near_rad2 (hn : Near p) : arctan (1 / 8) ≤ radius p.pole p.width (onlyPos 2) := by
  have hξ0 : (!₂[1 / 2, -1 / 2, 1 / 2, -1 / 2] : Vec 4) ≠ 0 := lit_ne_zero (by norm_num)
  have hξ : ‖(!₂[1 / 2, -1 / 2, 1 / 2, -1 / 2] : Vec 4)‖ ^ 2 ≤ 1 + (1 / 8) ^ 2 := by
    rw [norm_sq_lit]; norm_num
  have hfit := fits_of_scaled' p.scaledPole (onlyPos 2) (1 / 8) _ (near_N_gt hn) (by norm_num)
    (rad2_rho hn) hξ0 hξ (rad2_read hn)
  exact le_radius_of_fits (u := p.pole) (β := p.width) (by norm_num) hfit

/-! ### No ball of radius `arctan (9/200)` in the two other cells -/

/-- The geometric part of the exclusion: from the three walls to `x_final`. -/
theorem excl_core {P Y Q2 Q3 f1 f2 cA sA b H g σ τ : ℝ} (hσ : σ ^ 2 = 1) (hτ : τ ^ 2 = 1)
    (hf1 : 5476 / 10000 ≤ f1) (hf1' : f1 ≤ 5479 / 10000)
    (hf2 : 5476 / 10000 ≤ f2) (hf2' : f2 ≤ 5479 / 10000)
    (hcA0 : 0 ≤ cA) (hcA : cA ≤ 1 / 10000) (hcs : cA ^ 2 + sA ^ 2 = 1)
    (hb : 3 / 2 ≤ b) (hb' : b ≤ 1501 / 1000) (hH : H ^ 2 = 5 / 2) (hg : 19364 / 10000 ≤ g)
    (hN : P ^ 2 + Y ^ 2 + Q2 ^ 2 + Q3 ^ 2 = 1 + (9 / 200) ^ 2)
    (h1 : 1 + 9 / 200 * g ≤ b * P - H * Y)
    (hm1 : f1 * (1 + τ * P) + 9 / 200 ≤ σ * Q2)
    (hm2 : f2 * (1 - τ * P) + 9 / 200 ≤ σ * (cA * Q2 + sA * Q3)) : False := by
  have hP : P ^ 2 ≤ 1 + (9 / 200) ^ 2 := by linarith [sq_nonneg Y, sq_nonneg Q2, sq_nonneg Q3]
  have hq2 : (τ * P) ^ 2 = P ^ 2 := by rw [mul_pow, hτ, one_mul]
  have hq := xq_bounds (q := τ * P) (by rw [hq2]; exact hP)
  have hA1 := sq_le_of_le_mul hσ (xm_nonneg (by linarith) hf1' hq.1) hm1
  have hA2 := sq_le_of_le_mul hσ (xm_nonneg' (by linarith) hf2' hq.2) hm2
  have hrot := rot_bound (Q2 := Q2) (Q3 := Q3) (N := 1 + (9 / 200) ^ 2) hcA0 hcs
    (by linarith [sq_nonneg P, sq_nonneg Y])
  have hQ := xQ_sum hA1 hA2 hrot hN
  have hK : 1087138 / 1000000 ≤ b * P - H * Y := by linarith
  have hS := xS_bound (F := f1 ^ 2 + f2 ^ 2) hb hb' hH (xF_bound hf1 hf2) hK
  exact x_final hq2 hq hf1 hf1' hf2 hf2' hcA hS hQ

theorem near_g (hn : Near p) : 19364 / 10000 ≤ √(bb p ^ 2 + 3 / 2) :=
  Real.le_sqrt_of_sq_le (by nlinarith [near_bb_ge hn])

/-- The readings of a ball of radius `arctan (9/200)` in coordinates scaled by `√(1 + u²)`. -/
theorem near_excl (hn : Near p) {e : Signs 5} (he1 : e 1 = true)
    (σ : ℝ) (hσ : σ ^ 2 = 1) (he2 : oriented p.scaledPole e 2 = (-σ) • p.scaledPole 2)
    (he3 : oriented p.scaledPole e 3 = σ • p.scaledPole 3) :
    radius p.pole p.width e ≤ arctan (9 / 200) := by
  apply radius_le_of_forall (Real.arctan_nonneg.mpr (by norm_num))
  intro X r _ hfit
  by_contra hlt
  rw [not_le] at hlt
  have hfit' := hfit.mono hlt.le
  obtain ⟨_, s1, s2, s3, _⟩ := near_sqrt hn
  have R := wall_scaled_arctan (v := p.scaledPole) (near_N_gt hn) (by norm_num) hfit'
  have R1 := R 1
  have R2 := R 2
  have R3 := R 3
  rw [s1, oriented_true' he1, near_v1, inner_lit] at R1
  rw [s2, he2, near_v2 hn, real_inner_smul_left, inner_lit] at R2
  rw [s3, he3, near_v3 hn, real_inner_smul_left, inner_lit] at R3
  obtain ⟨W, hW⟩ : ∃ W, √(1 + (9 / 200 : ℝ) ^ 2) = W := ⟨_, rfl⟩
  rw [hW] at R1 R2 R3
  have hW2 : W ^ 2 = 1 + (9 / 200) ^ 2 := by rw [← hW]; exact Real.sq_sqrt (by norm_num)
  have hX := unit_coords hfit'.1
  obtain ⟨cA, hcAdef⟩ : ∃ c, cos (p.A 2) = c := ⟨_, rfl⟩
  obtain ⟨sA, hsAdef⟩ : ∃ c, sin (p.A 2) = c := ⟨_, rfl⟩
  rw [hcAdef, hsAdef] at R3
  have hcs : cA ^ 2 + sA ^ 2 = 1 := by rw [← hcAdef, ← hsAdef]; exact Real.cos_sq_add_sin_sq _
  have hcA0 : 0 ≤ cA := by rw [← hcAdef]; exact (near_z_pos hn 2).le
  have hcA1 : cA ≤ 1 / 10000 := by rw [← hcAdef]; exact near_z2 hn
  have hm0 : p.s * p.z 0 * cc p 0 = 1 := by rw [mul_comm]; exact near_cc_mul hn 0
  have hm1 : p.s * p.z 1 * cc p 1 = 1 := by rw [mul_comm]; exact near_cc_mul hn 1
  have hf0pos : 0 ≤ p.s * p.z 0 := (mul_pos (Params.s_pos hn.adm) (near_z_pos hn 0)).le
  have hf1pos : 0 ≤ p.s * p.z 1 := (mul_pos (Params.s_pos hn.adm) (near_z_pos hn 1)).le
  have f0 := near_f_bounds hn 0 hn.A0
  have f1 := near_f_bounds hn 1 hn.A1
  have hN : (W * X 0) ^ 2 + (W * X 1) ^ 2 + (W * X 2) ^ 2 + (W * X 3) ^ 2 =
      1 + (9 / 200) ^ 2 := by
    linear_combination W ^ 2 * hX + hW2
  have h1 : 1 + 9 / 200 * √(bb p ^ 2 + 3 / 2) ≤ bb p * (W * X 0) - p.H * (W * X 1) := by
    linarith [R1]
  have hj : p.s * p.z 0 * (1 + -σ * (W * X 0)) + 9 / 200 ≤ σ * (W * X 2) := by
    have key := mul_le_mul_of_nonneg_left R2 hf0pos
    have eqL : p.s * p.z 0 * (1 + 9 / 200 * cc p 0) = p.s * p.z 0 + 9 / 200 := by
      linear_combination (9 / 200) * hm0
    have eqR : p.s * p.z 0 * (W * (-σ * (-1 * X 0 + 0 * X 1 + -cc p 0 * X 2 + 0 * X 3)))
        = σ * (p.s * p.z 0) * (W * X 0) + σ * (W * X 2) := by
      linear_combination (σ * W * X 2) * hm0
    linarith [key, eqL, eqR]
  have hk : p.s * p.z 1 * (1 - -σ * (W * X 0)) + 9 / 200 ≤
      σ * (cA * (W * X 2) + sA * (W * X 3)) := by
    have key := mul_le_mul_of_nonneg_left R3 hf1pos
    have eqL : p.s * p.z 1 * (1 + 9 / 200 * cc p 1) = p.s * p.z 1 + 9 / 200 := by
      linear_combination (9 / 200) * hm1
    have eqR : p.s * p.z 1 * (W * (σ * (-1 * X 0 + 0 * X 1 + cA * cc p 1 * X 2 +
        sA * cc p 1 * X 3))) = -(σ * (p.s * p.z 1) * (W * X 0)) +
        σ * (cA * (W * X 2) + sA * (W * X 3)) := by
      linear_combination (σ * W * (cA * X 2 + sA * X 3)) * hm1
    linarith [key, eqL, eqR]
  have hτ : (-σ) ^ 2 = 1 := by rw [neg_sq, hσ]
  exact excl_core (P := W * X 0) (Y := W * X 1) (Q2 := W * X 2) (Q3 := W * X 3) hσ hτ
    (by linarith [f0.1]) (by linarith [f0.2]) (by linarith [f1.1]) (by linarith [f1.2])
    hcA0 hcA1 hcs (near_bb_ge hn) (near_bb_le hn) (near_H_sq hn) (near_g hn) hN h1 hj hk

theorem near_rad0 (hn : Near p) : radius p.pole p.width (onlyPos 0) ≤ arctan (9 / 200) :=
  near_excl hn (e := onlyPos 0) (by decide) (-1) (by norm_num)
    (by rw [oriented_true' (e := onlyPos 0) (i := 2) (by decide), neg_neg, one_smul])
    (by rw [oriented_false' (e := onlyPos 0) (i := 3) (by decide), neg_one_smul])

theorem near_rad1 (hn : Near p) : radius p.pole p.width (onlyPos 1) ≤ arctan (9 / 200) :=
  near_excl hn (e := onlyPos 1) (by decide) 1 (by norm_num)
    (by rw [oriented_false' (e := onlyPos 1) (i := 2) (by decide), neg_one_smul])
    (by rw [oriented_true' (e := onlyPos 1) (i := 3) (by decide), one_smul])

end NearFacts

theorem equal_radii_fail_proved :
    ∃ ε > 0, ∀ p : Params, p.Admissible → p.t = 3 / 5 → p.α < ε → |p.A 2 - π / 2| < ε →
      |p.A 0 - π / 4| < ε → |p.A 1 - π / 4| < ε →
      0 < π / 2 - ∑ i, p.width i ∧
      π / 2 - ∑ i, p.width i ≤ inradius (cell p.pole p.width (onlyPos 2)) ∧
      inradius (cell p.pole p.width (onlyPos 0)) < (π / 2 - ∑ i, p.width i) / 2 ∧
      inradius (cell p.pole p.width (onlyPos 1)) < (π / 2 - ∑ i, p.width i) / 2 := by
  refine ⟨1 / 10000, by norm_num, ?_⟩
  intro p hp ht hα hA2 hA0 hA1
  have hn : Near p := ⟨hp, ht, hα, hA2, hA0, hA1⟩
  have hL1 := near_L_gt hn
  have hL2 := near_L_lt hn
  have hR2 := near_rad2 hn
  have hR0 := near_rad0 hn
  have hR1 := near_rad1 hn
  have hI : ∀ e, inradius (cell p.pole p.width e) = radius p.pole p.width e := fun e =>
    inradius_eq_radius (by norm_num) (near_pole_unit hn) near_width_nonneg near_width_le e
  have hpos : 0 < arctan (9 / 200) := Real.arctan_pos.mpr (by norm_num)
  rw [hI, hI, hI]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

end Discussion
end FiveZones
