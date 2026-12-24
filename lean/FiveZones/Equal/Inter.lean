/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Equal.Certs
public import FiveZones.Equal.Data

/-! # Sections 4.3-4.4: the interior branch `t > t_j`

Here `H₀ = 1/α`, `K = 0`, and the longitudinal coefficients `a, b` of `v₁, v₂` satisfy
`α (a + b) = 1` and `α a b = α (1 + 2E) + E` with `E = t/(1-t)`; hence `b` is the smaller root of
`α b² - b + E + α(1 + 2E) = 0`, `b ≥ 1` (because `t > t_j`) and `b ≥ E`. The scalar data are
`N₂ = b² + 1 + E`, `I = b/N₂`, `V² = (b²+E)/(t N₂)`, `cos² U = 1/N₂`, `g² = t(b² + E)` and
`a b - H² = E(1+α)/α`. The deficit is bounded through `tan (U - β₁) = (c₁c₂ - 1)/(c₁ + c₂)`
(inequality (S4) of the paper, with a small allowance `ε` above `t = 1/2`). -/

@[expose] public section
noncomputable section
namespace FiveZones
namespace Equal

open Real SphericalZones

/-- Standing assumptions of the interior branch. -/
structure InterA (p : Params) : Prop where
  α0 : 0 < p.α
  α1 : p.α ≤ 1 / 10
  ti : p.tj < p.t
  tm : p.t ≤ p.tm
  t52 : p.t ≤ 13 / 25

/-- `Δ = (1 - 4α² - (1+2α)² t)/(1 - t)`, so that `δ = √Δ / 2`. -/
def iΔ (p : Params) : ℝ := (1 - 4 * p.α ^ 2 - (1 + 2 * p.α) ^ 2 * p.t) / (1 - p.t)

namespace InterA

variable {p : Params} (A : InterA p)
include A

theorem t_ge : 1 - 2 * p.α < 2 * p.t := by
  have := A.ti; simp only [Params.tj, Params.e] at this; linarith
theorem t0 : 0 < p.t := by linarith [t_ge A, A.α1]
theorem t1 : 0 < 1 - p.t := by linarith [A.t52]

theorem inv_eq : p.invH0sq = p.α ^ 2 := by
  unfold Params.invH0sq; rw [if_neg (not_le.mpr A.ti)]
theorem H0_eq : p.H0 = 1 / p.α := by
  unfold Params.H0; rw [inv_eq A, Real.sqrt_sq A.α0.le]
theorem δ_eq : p.δ = 1 / 2 * √(iΔ p) := by
  unfold Params.δ; rw [if_neg (not_le.mpr A.ti)]; rfl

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

theorem E_le_b : fE p ≤ cb p := by
  have h := b_id A
  have : 0 ≤ p.α * (1 + 2 * fE p + cb p ^ 2) := by
    have := (fE_pos p (t0 A) (by linarith [t1 A])).le
    have := A.α0; positivity
  nlinarith

theorem αcond : 0 ≤ cb p ^ 2 - 10 * cb p + 12 * fE p + 1 := by
  have h := b_id A
  have hE := (fE_pos p (t0 A) (by linarith [t1 A])).le
  have ha1 := A.α1
  have : p.α * (1 + 2 * fE p + cb p ^ 2) ≤ (1 + 2 * fE p + cb p ^ 2) / 10 := by
    have : 0 ≤ 1 + 2 * fE p + cb p ^ 2 := by positivity
    nlinarith
  nlinarith

theorem b_le_three (Ehi : ℝ) (hE : fE p ≤ Ehi) (h3 : 2 * (Ehi + (1 + 2 * Ehi) / 10) ≤ 3) :
    cb p ≤ 3 := by
  have h := b_id A
  have hab := αb_le A
  have hE0 := (fE_pos p (t0 A) (by linarith [t1 A])).le
  have hb1 := b_ge_one A
  have ha1 := A.α1
  have ha := A.α0
  -- `b (1 - α b) = E + α (1 + 2E) ≤ Ehi + (1 + 2Ehi)/10` and `1 - α b ≥ 1/2`
  have h1 : cb p * (1 - p.α * cb p) = fE p + p.α * (1 + 2 * fE p) := by linear_combination -h
  have h2 : fE p + p.α * (1 + 2 * fE p) ≤ Ehi + (1 + 2 * Ehi) / 10 := by nlinarith
  nlinarith

theorem H_sq : p.H ^ 2 = 1 + fE p := by
  unfold Params.H fE
  have := t1 A
  rw [div_pow, one_pow, Real.sq_sqrt this.le]
  field_simp; ring

theorem N_eq : fN2 p = cb p ^ 2 + 1 + fE p := by
  unfold fN2; rw [H_sq A]; ring

theorem K_eq : fK p = 0 := by
  unfold fK; rw [H0_eq A, mul_one_div_cancel A.α0.ne']; ring

theorem I_eq : fI p = cb p / (cb p ^ 2 + 1 + fE p) := by
  unfold fI; rw [H0_eq A, N_eq A, mul_one_div_cancel A.α0.ne', one_mul]

theorem c2_sq : fc2 p ^ 2 = cb p ^ 2 + fE p := by
  unfold fc2
  exact Real.sq_sqrt (by have := (fE_pos p (t0 A) (by linarith [t1 A])).le; positivity)

theorem c1_sq : fc1 p ^ 2 = ca p ^ 2 + fE p := by
  unfold fc1
  exact Real.sq_sqrt (by have := (fE_pos p (t0 A) (by linarith [t1 A])).le; positivity)

theorem tE : p.t * (1 + fE p) = fE p := by
  unfold fE; have := t1 A; field_simp; ring

theorem V_sq : fV p ^ 2 = (cb p ^ 2 + fE p) / (p.t * (cb p ^ 2 + 1 + fE p)) := by
  unfold fV
  have hN := N2_pos p (t0 A) (by linarith [t1 A])
  rw [div_pow, mul_pow, Real.sq_sqrt hN.le, s_sq p (t0 A).le, ← c2_sq A, N_eq A]

theorem cacb : ca p * cb p - p.H ^ 2 = fE p * (1 + p.α) / p.α := by
  have h := hprod A
  rw [H_sq A]
  have ha := A.α0
  field_simp
  linear_combination h

end InterA

/-- `arctan c₂ - arctan (1/c₁) = arctan ((c₁ c₂ - 1)/(c₁ + c₂))`. -/
theorem arctan_sub_inv {c1 c2 : ℝ} (h1 : 0 < c1) (h2 : 0 < c2) :
    arctan c2 - arctan (1 / c1) = arctan ((c1 * c2 - 1) / (c1 + c2)) := by
  have hneg : c2 * (-(1 / c1)) < 1 := by
    have : 0 < c2 * (1 / c1) := by positivity
    linarith
  have := arctan_add hneg
  rw [arctan_neg] at this
  rw [sub_eq_add_neg, this]
  congr 1
  have hc1 : c1 ≠ 0 := h1.ne'
  have hs1 : c1 + c2 ≠ 0 := by positivity
  have hs2 : c2 + c1 ≠ 0 := by positivity
  rw [div_eq_div_iff (by
    have : 0 < 1 - c2 * -(1 / c1) := by
      have : 0 < c2 * (1 / c1) := by positivity
      linarith
    exact this.ne') hs1]
  field_simp
  ring

set_option maxHeartbeats 2000000 in
/-- **The deficit on the interior branch**, from inequality (S4τ) and `√τ² cos (sD₀) ≤ sin (sD₀)`. -/
theorem inter_G {p : Params} (A : InterA p) (τ2 D0 : ℝ) (hτ0 : 0 ≤ τ2)
    (hS4 : (p.α * (1 + fE p) + fE p) ^ 2 + fE p + p.α ^ 2 -
        τ2 * (1 - 2 * p.α * (p.α * (1 + 2 * fE p) + fE p) + 2 * p.α ^ 2 * fE p) ≤
      2 * p.α * (1 + τ2) * (p.s / (1 - p.t)) * (1 + p.α))
    (hD0 : 0 ≤ p.s * D0) (hD1 : p.s * D0 < π / 2)
    (htan : √τ2 * cos (p.s * D0) ≤ sin (p.s * D0)) :
    arctan (fc2 p) - arctan (1 / fc1 p) ≤ p.s * D0 := by
  have ha := A.α0
  have ht := A.t0
  have ht1 := A.t1
  have hE0 := (fE_pos p ht (by linarith)).le
  have hs := s_pos p ht
  have hs2 := s_sq p ht.le
  have hsum := A.hsum
  have hprod := A.hprod
  have hb1 := A.b_ge_one
  have hc1sq := A.c1_sq
  have hc2sq := A.c2_sq
  have hc2 : 0 < fc2 p := by
    unfold fc2; apply Real.sqrt_pos.mpr; positivity
  have ha0 : 0 < (ca p) := by
    have := A.αa; have := A.δ_nonneg
    have : 0 < p.α * (ca p) := by linarith
    exact pos_of_mul_pos_right this ha.le
  have hc1 : 0 < fc1 p := by
    unfold fc1; apply Real.sqrt_pos.mpr; positivity
  set X := fc1 p * fc2 p with hXdef
  have hX0 : 0 ≤ X := by positivity
  have hX2 : X ^ 2 = ((ca p) ^ 2 + (fE p)) * ((cb p) ^ 2 + (fE p)) := by
    rw [hXdef, mul_pow, hc1sq, hc2sq]
  -- `α² X² = (α(1+(fE p)) + (fE p))² + (fE p)`
  have hαX2 : (p.α * X) ^ 2 = (p.α * (1 + (fE p)) + (fE p)) ^ 2 + (fE p) := by
    rw [mul_pow, hX2]
    linear_combination (p.α * (ca p) * (cb p) + (p.α * (1 + 2 * (fE p)) + (fE p)) - 2 * (fE p) * p.α) * hprod +
      (fE p) * (p.α * ((ca p) + (cb p)) + 1) * hsum
  -- `K₀ (1 + α) ≤ α X`, `K₀ = s/(1-t)`, `K₀² = (fE p) (1 + (fE p))`
  set K0 := p.s / (1 - p.t) with hK0
  have hK0sq : K0 ^ 2 = (fE p) * (1 + (fE p)) := by
    rw [hK0, div_pow, hs2]; unfold fE; field_simp; ring
  have hK00 : 0 ≤ K0 := by positivity
  have hXlow : K0 * (1 + p.α) ≤ p.α * X := by
    apply le_of_sq_le_sq' (by positivity)
    rw [mul_pow, hK0sq, hαX2]
    nlinarith [sq_nonneg p.α]
  -- the main squared inequality
  have hab2 : p.α ^ 2 * ((ca p) ^ 2 + (cb p) ^ 2) = 1 - 2 * p.α * (p.α * (1 + 2 * (fE p)) + (fE p)) := by
    have e : p.α ^ 2 * ((ca p) ^ 2 + (cb p) ^ 2) = (p.α * ((ca p) + (cb p))) ^ 2 - 2 * p.α * (p.α * ((ca p) * (cb p))) := by ring
    rw [e, hsum, hprod]; ring
  have hsq : (X - 1) ^ 2 ≤ τ2 * (fc1 p + fc2 p) ^ 2 := by
    have e1 : (fc1 p + fc2 p) ^ 2 = (ca p) ^ 2 + (cb p) ^ 2 + 2 * (fE p) + 2 * X := by
      rw [add_sq, hc1sq, hc2sq, hXdef]; ring
    rw [e1]
    have key : p.α ^ 2 * ((X - 1) ^ 2 - τ2 * ((ca p) ^ 2 + (cb p) ^ 2 + 2 * (fE p) + 2 * X)) ≤ 0 := by
      have e2 : p.α ^ 2 * ((X - 1) ^ 2 - τ2 * ((ca p) ^ 2 + (cb p) ^ 2 + 2 * (fE p) + 2 * X)) =
          ((p.α * (1 + (fE p)) + (fE p)) ^ 2 + (fE p) + p.α ^ 2 -
            τ2 * (1 - 2 * p.α * (p.α * (1 + 2 * (fE p)) + (fE p)) + 2 * p.α ^ 2 * (fE p))) -
          2 * p.α * (1 + τ2) * (p.α * X) := by
        have e3 : p.α ^ 2 * X ^ 2 = (p.α * (1 + (fE p)) + (fE p)) ^ 2 + (fE p) := by rw [← mul_pow]; exact hαX2
        linear_combination e3 - τ2 * hab2
      rw [e2]
      have := mul_le_mul_of_nonneg_left hXlow (show 0 ≤ 2 * p.α * (1 + τ2) by positivity)
      have e4 : 2 * p.α * (1 + τ2) * (K0 * (1 + p.α)) = 2 * p.α * (1 + τ2) * K0 * (1 + p.α) := by
        ring
      linarith
    have hα2 : 0 < p.α ^ 2 := by positivity
    nlinarith
  have hlin : X - 1 ≤ √τ2 * (fc1 p + fc2 p) := by
    apply le_of_sq_le_sq' (by positivity)
    rw [mul_pow, Real.sq_sqrt hτ0]; exact hsq
  rw [arctan_sub_inv hc1 hc2]
  calc arctan ((fc1 p * fc2 p - 1) / (fc1 p + fc2 p)) ≤ arctan √τ2 := by
        apply arctan_le_arctan_iff.mpr
        rw [div_le_iff₀ (by positivity)]; exact hlin
    _ ≤ p.s * D0 := arctan_le_of hD0 hD1 htan

end Equal
end FiveZones
