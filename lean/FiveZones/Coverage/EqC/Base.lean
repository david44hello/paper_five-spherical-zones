/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Equal.Inter
public import FiveZones.Coverage.EqC.S4

/-! # Coverage EqC: the interior branch `t_j ≤ t ≤ 1/2` (Section 4.3)

The statements of Section 4.3 include the junction `t = t_j`, where the clipped formulas of (2.2)
apply but agree with the interior ones: `H₀ = 1/α`, `δ = 1/2 - α`. `InterW` is the weak form of
`Equal.InterA` (which assumes `t_j < t`); its algebra is the same. We add the angle
`U = π/2 - β₂ = arctan c₂` and inequality (S3). -/

@[expose] public section
noncomputable section
namespace FiveZones
namespace Coverage
namespace EqC

open Real Set SphericalZones FiveZones.Equal
open scoped RealInnerProductSpace

/-- Standing assumptions of Section 4.3: `0 < α ≤ 1/10`, `t_j ≤ t ≤ min (t_m, 1/2)`. -/
structure InterW (p : Params) : Prop where
  α0 : 0 < p.α
  α1 : p.α ≤ 1 / 10
  tj : p.tj ≤ p.t
  tm : p.t ≤ p.tm
  th : p.t ≤ 1 / 2

theorem interW_of (p : Params) (hp : p.Admissible) (hα : p.α ≤ 1 / 10) (h1 : p.tj ≤ p.t)
    (h2 : p.t ≤ 1 / 2) : InterW p := ⟨hp.α_pos, hα, h1, hp.t_le, h2⟩

namespace InterW

variable {p : Params} (A : InterW p)
include A

theorem t_ge : 1 - 2 * p.α ≤ 2 * p.t := by
  have := A.tj; simp only [Params.tj, Params.e] at this; linarith
theorem t_lo : 2 / 5 ≤ p.t := by linarith [t_ge A, A.α1]
theorem t0 : 0 < p.t := by linarith [t_lo A]
theorem t1 : 0 < 1 - p.t := by linarith [A.th]
theorem tlt : p.t < 1 := by linarith [A.th]

theorem inv_eq : p.invH0sq = p.α ^ 2 := by
  unfold Params.invH0sq
  split_ifs with h
  · have heq : p.t = p.tj := le_antisymm h A.tj
    have ha1 := A.α1
    have ha := A.α0
    have h1 : (0 : ℝ) < 1 - 2 * p.α := by linarith
    have hC : p.C = (1 - 2 * p.α) * (4 - (1 - 2 * p.α)) := rfl
    have he : p.e = 1 - 2 * p.α := rfl
    have htj : p.tj = (1 - 2 * p.α) / 2 := rfl
    rw [hC, he, heq, htj]
    have hden : (1 - 2 * p.α) ^ 2 * (1 - (1 - 2 * p.α) / 2) ≠ 0 :=
      (mul_pos (pow_pos h1 2) (by linarith)).ne'
    rw [div_eq_iff hden]
    ring
  · rfl

theorem H0_eq : p.H0 = 1 / p.α := by
  unfold Params.H0; rw [inv_eq A, Real.sqrt_sq A.α0.le]

theorem δ_eq : p.δ = 1 / 2 * √(iΔ p) := by
  unfold Params.δ
  split_ifs with h
  · have heq : p.t = p.tj := le_antisymm h A.tj
    have ha1 := A.α1
    have ha := A.α0
    have h1 : (0 : ℝ) < 1 - 2 * p.α := by linarith
    have he : p.e = 1 - 2 * p.α := rfl
    have htj : p.tj = (1 - 2 * p.α) / 2 := rfl
    have hd : (1 - (1 - 2 * p.α) / 2) ≠ 0 := by linarith
    have hΔ : iΔ p = (1 - 2 * p.α) ^ 2 := by
      unfold iΔ; rw [heq, htj, div_eq_iff hd]; ring
    rw [hΔ, Real.sqrt_sq h1.le, he, heq, htj]
    have hden : (1 - 2 * p.α) * (1 - (1 - 2 * p.α) / 2) ≠ 0 := (mul_pos h1 (by linarith)).ne'
    have key : p.α * (1 + 2 * p.α) * ((1 - 2 * p.α) / 2) /
        ((1 - 2 * p.α) * (1 - (1 - 2 * p.α) / 2)) = p.α := by
      rw [div_eq_iff hden]; ring
    rw [key]; ring
  · rfl

theorem Δ_nonneg : 0 ≤ iΔ p := by
  unfold iΔ
  have htm := A.tm
  unfold Params.tm at htm
  have ha := A.α0
  rw [le_div_iff₀ (by linarith)] at htm
  have h1 : (1 + 2 * p.α) ^ 2 * p.t ≤ 1 - 4 * p.α ^ 2 := by nlinarith
  exact div_nonneg (by linarith) (t1 A).le

theorem δ_nonneg : 0 ≤ p.δ := by rw [δ_eq A]; positivity

theorem δ_sq : p.δ ^ 2 = iΔ p / 4 := by
  rw [δ_eq A, mul_pow, Real.sq_sqrt (Δ_nonneg A)]; ring

theorem αa : p.α * ca p = 1 / 2 + p.δ := by
  unfold ca; rw [H0_eq A]; field_simp [A.α0.ne']
theorem αb : p.α * cb p = 1 / 2 - p.δ := by
  unfold cb; rw [H0_eq A]; field_simp [A.α0.ne']

theorem hsum : p.α * (ca p + cb p) = 1 := by
  have h1 := αa A; have h2 := αb A
  linear_combination h1 + h2

theorem hprod : p.α * (ca p * cb p) = p.α * (1 + 2 * fE p) + fE p := by
  have h1 := αa A; have h2 := αb A; have h3 := δ_sq A
  have ha := A.α0; have ht := t1 A
  have key : p.α * (p.α * (ca p * cb p)) = p.α * (p.α * (1 + 2 * fE p) + fE p) := by
    have e1 : p.α * (p.α * (ca p * cb p)) = (p.α * ca p) * (p.α * cb p) := by ring
    rw [e1, h1, h2]
    have e2 : (1 / 2 + p.δ) * (1 / 2 - p.δ) = 1 / 4 - p.δ ^ 2 := by ring
    rw [e2, h3]
    unfold iΔ fE
    field_simp
    ring
  exact mul_left_cancel₀ ha.ne' key

theorem b_ge_one : 1 ≤ cb p := by
  have ha := A.α0
  have hδ : p.δ ≤ 1 / 2 - p.α := by
    rw [δ_eq A]
    have hΔ : iΔ p ≤ (1 - 2 * p.α) ^ 2 := by
      unfold iΔ
      rw [div_le_iff₀ (t1 A)]
      nlinarith [t_ge A]
    have := Real.sqrt_le_sqrt hΔ
    rw [Real.sqrt_sq (by linarith [A.α1])] at this
    linarith
  have h := αb A
  have : p.α * 1 ≤ p.α * cb p := by linarith
  exact le_of_mul_le_mul_left this ha

theorem αb_le : p.α * cb p ≤ 1 / 2 := by rw [αb A]; linarith [δ_nonneg A]

theorem b_id : p.α * cb p ^ 2 - cb p + fE p + p.α * (1 + 2 * fE p) = 0 := by
  have h1 := hsum A; have h2 := hprod A
  linear_combination cb p * h1 - h2

theorem E_pos : 0 < fE p := fE_pos p (t0 A) (tlt A)
theorem E_lo : 2 / 3 ≤ fE p := by
  unfold fE; rw [le_div_iff₀ (t1 A)]; linarith [t_lo A]
theorem E_hi : fE p ≤ 1 := by
  unfold fE; rw [div_le_iff₀ (t1 A)]; linarith [A.th]

theorem E_le_b : fE p ≤ cb p := by
  have h := b_id A
  have : 0 ≤ p.α * (1 + 2 * fE p + cb p ^ 2) := by
    have := (E_pos A).le
    have := A.α0; positivity
  nlinarith

/-- `b < 1.536`: the smaller root is below `1.536` because the quadratic is negative there. -/
theorem b_lt : cb p < 1536 / 1000 := by
  have h := b_id A
  have hab := αb_le A
  have hE := E_hi A
  have hE0 := (E_pos A).le
  have ha := A.α0
  have ha1 := A.α1
  by_contra hge
  replace hge := not_lt.mp hge
  have h1 : 0 ≤ (cb p - 1536 / 1000) * (1 - p.α * cb p - p.α * (1536 / 1000)) :=
    mul_nonneg (by linarith) (by nlinarith)
  have h3 : 0 ≤ (1 / 10 - p.α) * ((1536 / 1000) ^ 2 + 1 + 2 * fE p) :=
    mul_nonneg (by linarith) (by positivity)
  nlinarith

theorem αb_lt : p.α * cb p < 154 / 1000 := by
  have := b_lt A
  have := b_ge_one A
  nlinarith [mul_nonneg (sub_nonneg.2 A.α1) (show (0 : ℝ) ≤ cb p by linarith)]

theorem H_sq : p.H ^ 2 = 1 + fE p := Equal.H_sq p (tlt A)

theorem K_eq : fK p = 0 := by
  unfold fK; rw [H0_eq A, mul_one_div_cancel A.α0.ne']; ring

theorem c2_sq : fc2 p ^ 2 = cb p ^ 2 + fE p := by
  unfold fc2; exact Real.sq_sqrt (by have := (E_pos A).le; positivity)

theorem c1_sq : fc1 p ^ 2 = ca p ^ 2 + fE p := by
  unfold fc1; exact Real.sq_sqrt (by have := (E_pos A).le; positivity)

theorem c2_pos : 0 < fc2 p := by
  unfold fc2; apply Real.sqrt_pos.2; have := E_pos A; positivity

theorem c1_pos : 0 < fc1 p := by
  unfold fc1; apply Real.sqrt_pos.2; have := E_pos A; positivity

theorem a_pos : 0 < ca p := by
  have h := αa A; have := δ_nonneg A
  have : 0 < p.α * ca p := by linarith
  exact pos_of_mul_pos_right this A.α0.le

theorem tE : p.t * (1 + fE p) = fE p := by
  unfold fE; have := t1 A; field_simp; ring

theorem cacb : ca p * cb p - p.H ^ 2 = fE p * (1 + p.α) / p.α := by
  have h := hprod A
  rw [H_sq A]
  have ha := A.α0
  field_simp
  linear_combination h

theorem N_pos : 0 < cb p ^ 2 + 1 + fE p := by have := E_pos A; positivity

theorem norm1_sq : ‖p.scaledPole 1‖ ^ 2 = cb p ^ 2 + 1 + fE p := by
  rw [norm_sq_scaledPole_one, H_sq A]; ring

theorem norm1_eq : ‖p.scaledPole 1‖ = √(cb p ^ 2 + 1 + fE p) := by
  rw [← norm1_sq A, Real.sqrt_sq (norm_nonneg _)]

theorem norm1_gt : 1 < ‖p.scaledPole 1‖ := by
  apply one_lt_of_sq (norm_nonneg _)
  rw [normsq1 p (tlt A)]; have := E_pos A; positivity

theorem norm0_gt : 1 < ‖p.scaledPole 0‖ := by
  apply one_lt_of_sq (norm_nonneg _)
  rw [normsq0 p (tlt A)]; have := E_pos A; positivity

theorem U_eq : π / 2 - p.width 1 = arctan (fc2 p) := by
  rw [show p.width 1 = arcsin (1 / ‖p.scaledPole 1‖) from rfl, arcsin_inv_eq (norm1_gt A),
    normsq1 p (tlt A)]
  unfold fc2; ring

theorem W0_eq : p.width 0 = arctan (1 / fc1 p) := by
  rw [show p.width 0 = arcsin (1 / ‖p.scaledPole 0‖) from rfl, arcsin_inv_eq (norm0_gt A),
    normsq0 p (tlt A), one_div, arctan_inv_of_pos (c1_pos A)]
  rfl

theorem one_add_c2_sq : 1 + fc2 p ^ 2 = cb p ^ 2 + 1 + fE p := by rw [c2_sq A]; ring

theorem cosU : cos (π / 2 - p.width 1) = 1 / √(cb p ^ 2 + 1 + fE p) := by
  rw [U_eq A, cos_arctan, one_add_c2_sq A]

theorem sinU : sin (π / 2 - p.width 1) = fc2 p / √(cb p ^ 2 + 1 + fE p) := by
  rw [U_eq A, sin_arctan, one_add_c2_sq A]

theorem tanU : tan (π / 2 - p.width 1) = fc2 p := by rw [U_eq A, tan_arctan]

theorem s_tanU_sq : (p.s * tan (π / 2 - p.width 1)) ^ 2 = p.t * (cb p ^ 2 + fE p) := by
  rw [tanU A, mul_pow, s_sq p (t0 A).le, c2_sq A]

theorem s_tanU_nonneg : 0 ≤ p.s * tan (π / 2 - p.width 1) := by
  rw [tanU A]; exact mul_nonneg (Real.sqrt_nonneg _) (c2_pos A).le

/-- The inequality behind (S3), with `τ = K₀ = s/(1 - t)` (from `Equal.inter_G`). -/
theorem S3_core (hS4 : (p.α * (1 + fE p) + fE p) ^ 2 + fE p + p.α ^ 2 -
      (p.s / (1 - p.t)) ^ 2 * (1 - 2 * p.α * (p.α * (1 + 2 * fE p) + fE p) + 2 * p.α ^ 2 * fE p) ≤
    2 * p.α * (1 + (p.s / (1 - p.t)) ^ 2) * (p.s / (1 - p.t)) * (1 + p.α)) :
    arctan (fc2 p) - arctan (1 / fc1 p) ≤ arctan (p.s / (1 - p.t)) := by
  have ha := A.α0
  have ht := t0 A
  have ht1 := t1 A
  have hE0 := (E_pos A).le
  have hs := s_pos p ht
  have hs2 := s_sq p ht.le
  have hsum := hsum A
  have hprod := hprod A
  have hc1sq := c1_sq A
  have hc2sq := c2_sq A
  have hc2 := c2_pos A
  have hc1 := c1_pos A
  set K0 := p.s / (1 - p.t) with hK0
  set X := fc1 p * fc2 p with hXdef
  have hX0 : 0 ≤ X := by positivity
  have hX2 : X ^ 2 = (ca p ^ 2 + fE p) * (cb p ^ 2 + fE p) := by
    rw [hXdef, mul_pow, hc1sq, hc2sq]
  have hαX2 : (p.α * X) ^ 2 = (p.α * (1 + fE p) + fE p) ^ 2 + fE p := by
    rw [mul_pow, hX2]
    linear_combination (p.α * ca p * cb p + (p.α * (1 + 2 * fE p) + fE p) - 2 * fE p * p.α) *
      hprod + fE p * (p.α * (ca p + cb p) + 1) * hsum
  have hK0sq : K0 ^ 2 = fE p * (1 + fE p) := by
    rw [hK0, div_pow, hs2]; unfold fE; field_simp; ring
  have hK00 : 0 ≤ K0 := by positivity
  have hXlow : K0 * (1 + p.α) ≤ p.α * X := by
    apply Equal.le_of_sq_le_sq' (by positivity)
    rw [mul_pow, hK0sq, hαX2]
    nlinarith [sq_nonneg p.α]
  have hab2 : p.α ^ 2 * (ca p ^ 2 + cb p ^ 2) =
      1 - 2 * p.α * (p.α * (1 + 2 * fE p) + fE p) := by
    have e : p.α ^ 2 * (ca p ^ 2 + cb p ^ 2) =
        (p.α * (ca p + cb p)) ^ 2 - 2 * p.α * (p.α * (ca p * cb p)) := by ring
    rw [e, hsum, hprod]; ring
  have hsq : (X - 1) ^ 2 ≤ K0 ^ 2 * (fc1 p + fc2 p) ^ 2 := by
    have e1 : (fc1 p + fc2 p) ^ 2 = ca p ^ 2 + cb p ^ 2 + 2 * fE p + 2 * X := by
      rw [add_sq, hc1sq, hc2sq, hXdef]; ring
    rw [e1]
    have key : p.α ^ 2 * ((X - 1) ^ 2 - K0 ^ 2 * (ca p ^ 2 + cb p ^ 2 + 2 * fE p + 2 * X)) ≤ 0 := by
      have e2 : p.α ^ 2 * ((X - 1) ^ 2 - K0 ^ 2 * (ca p ^ 2 + cb p ^ 2 + 2 * fE p + 2 * X)) =
          ((p.α * (1 + fE p) + fE p) ^ 2 + fE p + p.α ^ 2 -
            K0 ^ 2 * (1 - 2 * p.α * (p.α * (1 + 2 * fE p) + fE p) + 2 * p.α ^ 2 * fE p)) -
          2 * p.α * (1 + K0 ^ 2) * (p.α * X) := by
        have e3 : p.α ^ 2 * X ^ 2 = (p.α * (1 + fE p) + fE p) ^ 2 + fE p := by
          rw [← mul_pow]; exact hαX2
        linear_combination e3 - K0 ^ 2 * hab2
      rw [e2]
      have := mul_le_mul_of_nonneg_left hXlow (show 0 ≤ 2 * p.α * (1 + K0 ^ 2) by positivity)
      have e4 : 2 * p.α * (1 + K0 ^ 2) * (K0 * (1 + p.α)) =
          2 * p.α * (1 + K0 ^ 2) * K0 * (1 + p.α) := by ring
      linarith
    have hα2 : 0 < p.α ^ 2 := by positivity
    nlinarith
  have hlin : X - 1 ≤ K0 * (fc1 p + fc2 p) := by
    apply Equal.le_of_sq_le_sq' (by positivity)
    rw [mul_pow]; exact hsq
  rw [arctan_sub_inv hc1 hc2]
  apply arctan_le_arctan_iff.mpr
  rw [div_le_iff₀ (by positivity)]
  exact hlin

/-- (S4) in the form used by `S3_core`, from `sgap_nonneg`. -/
theorem S4_form : (p.α * (1 + fE p) + fE p) ^ 2 + fE p + p.α ^ 2 -
      (p.s / (1 - p.t)) ^ 2 * (1 - 2 * p.α * (p.α * (1 + 2 * fE p) + fE p) + 2 * p.α ^ 2 * fE p) ≤
    2 * p.α * (1 + (p.s / (1 - p.t)) ^ 2) * (p.s / (1 - p.t)) * (1 + p.α) := by
  have hs1 : √(2 / 5) ≤ p.s := Real.sqrt_le_sqrt (t_lo A)
  have hs2 : p.s ≤ √(1 / 2) := Real.sqrt_le_sqrt A.th
  have hg := sgap_nonneg hs1 hs2 A.α0.le A.α1
  have hs2' : p.s ^ 2 = p.t := s_sq p (t0 A).le
  have hEs : sE p.s = fE p := by unfold sE fE; rw [hs2']
  have hKs : sK p.s = p.s / (1 - p.t) := by unfold sK; rw [hs2']
  unfold sgap at hg
  rw [hEs, hKs] at hg
  have hK2 : (p.s / (1 - p.t)) ^ 2 = fE p * (1 + fE p) := by
    rw [div_pow, hs2']; unfold fE; have := t1 A; field_simp; ring
  rw [hK2] at hg ⊢
  nlinarith [mul_nonneg (by linarith [A.α0] : (0 : ℝ) ≤ 2 * p.α) hg]

/-- **(S3)**: `U - β₁ ≤ arctan (s/(1 - t))`. -/
theorem S3 : π / 2 - p.width 1 - p.width 0 ≤ arctan (p.s / (1 - p.t)) := by
  rw [U_eq A, W0_eq A]
  exact S3_core A (S4_form A)

end InterW

end EqC
end Coverage
end FiveZones
