/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Class.ConvScalar
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Coverage, group Triangle: the converse of Proposition 2.2, the tenth contact

`f T = T² H₀⁻² + (1 - t) (max 0 (1 - (1/2 - δ) T))²` of (2.1). Write `κ = H₀⁻²`, `L = 1 - t`,
`q = 1/2 - δ`. `Class.scal` gives a split `τ₀ ≥ 1` with `G = α τ₀ - q ≥ 0`, `κ + L G² = α²`,
`L G ≤ α` and `G = 0` or `τ₀ = 1`; then `max 0 (1 - q/α) = G/α`, so `f (1/α) = 1`, and
`g = α - L G` on both branches. If `G > 0` then `f` is the polynomial `T² κ + L (1 - qT)²` near
`1/α`; if `G = 0` then `f = T² κ` on the ray. Convexity: `max 0 (affine)` is convex and nonnegative,
its square is convex. The ray bound is the convex secant inequality at the left endpoint. -/

@[expose] public section
noncomputable section
namespace FiveZones.Coverage.Triangle

open Real Set SphericalZones FiveZones FiveZones.Class
open scoped RealInnerProductSpace BigOperators

/-- On the clipped branch `1/2 - δ ≤ α`. -/
theorem q_le_α_clip {p : Params} (hp : p.Admissible) (hj : p.t ≤ p.tj) : 1 / 2 - p.δ ≤ p.α := by
  have hα := hp.α_pos
  have hα2 := hp.α_lt
  have ht := hp.t_pos
  have he : p.e = 1 - 2 * p.α := rfl
  have htj : p.t ≤ (1 - 2 * p.α) / 2 := by have h : p.t ≤ p.e / 2 := hj; rwa [he] at h
  have he0 : 0 < p.e := by rw [he]; linarith
  have hL : 0 < 1 - p.t := by linarith
  rw [δ_clip hj, show (1 : ℝ) / 2 - (1 / 2 - p.α * (1 + 2 * p.α) * p.t / (p.e * (1 - p.t))) =
    p.α * (1 + 2 * p.α) * p.t / (p.e * (1 - p.t)) by ring, div_le_iff₀ (mul_pos he0 hL), he]
  have hb : (1 + 2 * p.α) * p.t ≤ (1 - 2 * p.α) * (1 - p.t) := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hb hα.le]

/-- `max 0 (affine)` squared, times a nonnegative constant, plus a nonnegative quadratic, is
convex. -/
theorem convex_f (κ L q : ℝ) (hκ : 0 ≤ κ) (hL : 0 ≤ L) :
    ConvexOn ℝ univ (fun T : ℝ => T ^ 2 * κ + L * (max 0 (1 - q * T)) ^ 2) := by
  have hlin : ConvexOn ℝ univ (fun T : ℝ => 1 - q * T) := by
    refine ⟨convex_univ, fun x _ y _ a b _ _ hab => le_of_eq ?_⟩
    simp only [smul_eq_mul]
    linear_combination (-1 : ℝ) * hab
  have hmax : ConvexOn ℝ univ (fun T : ℝ => max 0 (1 - q * T)) :=
    (convexOn_const 0 convex_univ).sup hlin
  have hsq : ConvexOn ℝ univ (fun T : ℝ => (max 0 (1 - q * T)) ^ 2) :=
    hmax.pow (fun _ _ => le_max_left _ _) 2
  have hA : ConvexOn ℝ univ (fun T : ℝ => κ • T ^ 2) := (Even.convexOn_pow even_two).smul hκ
  have hB : ConvexOn ℝ univ (fun T : ℝ => L • (max 0 (1 - q * T)) ^ 2) := hsq.smul hL
  have key : (fun T : ℝ => T ^ 2 * κ + L * (max 0 (1 - q * T)) ^ 2) =
      (fun T : ℝ => κ • T ^ 2) + (fun T : ℝ => L • (max 0 (1 - q * T)) ^ 2) := by
    funext T
    simp only [Pi.add_apply, smul_eq_mul]
    ring
  rw [key]
  exact hA.add hB

theorem cov_conv_tenth_proved (p : Params) (hp : p.Admissible) :
    let f : ℝ → ℝ := fun T => T ^ 2 * p.invH0sq + (1 - p.t) * (max 0 (1 - (1 / 2 - p.δ) * T)) ^ 2
    let g : ℝ := if p.t ≤ p.tj then p.α - (1 - p.t) * (p.α - 1 / 2 + p.δ) else p.α
    f (1 / p.α) = 1 ∧ ConvexOn ℝ univ f ∧ 0 < g ∧
    HasDerivWithinAt f (2 * g) (Ici (1 / p.α)) (1 / p.α) ∧ ∀ T, 1 / p.α ≤ T → 1 ≤ f T := by
  intro f g
  have S := scal hp
  obtain ⟨τ₀, G, hG, h1, -, hG0, -, hGn, hor⟩ := S.tenth
  have hα := S.α_pos
  have ht := S.t_pos
  have ht1 := S.t_lt_one
  have hκ := S.κ_pos
  have hL : 0 < 1 - p.t := by linarith
  have hq0 : 0 < 1 / 2 - p.δ := by
    have hM := S.M
    by_contra hc
    push Not at hc
    nlinarith [mul_pos hα ht, mul_nonneg (neg_nonneg.mpr hc) hL.le]
  -- the value at `1/α`
  have hmax : max 0 (1 - (1 / 2 - p.δ) * (1 / p.α)) = G / p.α := by
    have hv : 1 - (1 / 2 - p.δ) * (1 / p.α) = (G + p.α * (1 - τ₀)) / p.α := by
      rw [hG]
      field_simp
      ring
    rw [hv]
    rcases hor with h | h
    · rw [h, zero_add, zero_div]
      apply max_eq_left
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) hα.le
    · rw [h, sub_self, mul_zero, add_zero]
      exact max_eq_right (div_nonneg hG0 hα.le)
  have hval : f (1 / p.α) = 1 := by
    show (1 / p.α) ^ 2 * p.invH0sq + (1 - p.t) * (max 0 (1 - (1 / 2 - p.δ) * (1 / p.α))) ^ 2 = 1
    rw [hmax]
    field_simp
    linear_combination hGn
  -- the slope `g`
  have hg : g = p.α - (1 - p.t) * G := by
    show (if p.t ≤ p.tj then p.α - (1 - p.t) * (p.α - 1 / 2 + p.δ) else p.α) = _
    by_cases hj : p.t ≤ p.tj
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hj)]
      have hqa := q_le_α_clip hp hj
      have hGq : G = p.α - 1 / 2 + p.δ := by
        rcases hor with h | h
        · rw [h] at hG
          nlinarith [mul_le_mul_of_nonneg_left h1 hα.le]
        · rw [h] at hG; linarith
      rw [hGq]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hj)]
      have hk : p.invH0sq = p.α ^ 2 := invH0sq_int hj
      have hG2 : (1 - p.t) * G ^ 2 = 0 := by linarith
      have : G = 0 := by
        rcases mul_eq_zero.mp hG2 with h | h
        · linarith
        · exact pow_eq_zero_iff (two_ne_zero) |>.mp h
      rw [this, mul_zero, sub_zero]
  have hgpos : 0 < g := by
    rw [hg]
    rcases hor with h | h
    · rw [h, mul_zero, sub_zero]; exact hα
    · rw [h, mul_one] at hG
      rw [hG]
      nlinarith [mul_pos hα ht, mul_pos hL hq0]
  -- convexity
  have hconv : ConvexOn ℝ univ f := convex_f _ _ _ hκ.le hL.le
  -- the right derivative
  have hder : HasDerivWithinAt f (2 * g) (Ici (1 / p.α)) (1 / p.α) := by
    rcases lt_or_eq_of_le hG0 with hGp | hGz
    · -- `G > 0`: the clipped polynomial near `1/α`
      have hτ : τ₀ = 1 := by
        rcases hor with h | h
        · exact absurd h hGp.ne'
        · exact h
      have hq' : 1 / 2 - p.δ = p.α - G := by rw [hτ, mul_one] at hG; linarith
      have hk' : p.invH0sq = p.α ^ 2 - (1 - p.t) * G ^ 2 := by linarith
      have hpos : 0 < 1 - (1 / 2 - p.δ) * (1 / p.α) := by
        have : 0 < max 0 (1 - (1 / 2 - p.δ) * (1 / p.α)) := by
          rw [hmax]; exact div_pos hGp hα
        rcases le_or_gt (1 - (1 / 2 - p.δ) * (1 / p.α)) 0 with hc | hc
        · rw [max_eq_left hc] at this; exact absurd this (lt_irrefl 0)
        · exact hc
      have h1' := (hasDerivAt_pow 2 (1 / p.α)).mul_const p.invH0sq
      have h2' := ((((hasDerivAt_id' (1 / p.α)).const_mul (1 / 2 - p.δ)).const_sub 1).pow
        2).const_mul (1 - p.t)
      have hP := h1'.add h2'
      have hev : f =ᶠ[nhds (1 / p.α)]
          (fun T => T ^ 2 * p.invH0sq + (1 - p.t) * (1 - (1 / 2 - p.δ) * T) ^ 2) := by
        have hc : ContinuousAt (fun T : ℝ => 1 - (1 / 2 - p.δ) * T) (1 / p.α) :=
          (continuous_const.sub (continuous_const.mul continuous_id)).continuousAt
        filter_upwards [Filter.Tendsto.eventually hc (lt_mem_nhds hpos)] with T hT
        have hT' : 0 ≤ 1 - (1 / 2 - p.δ) * T := le_of_lt hT
        show T ^ 2 * p.invH0sq + (1 - p.t) * (max 0 (1 - (1 / 2 - p.δ) * T)) ^ 2 = _
        rw [max_eq_right hT']
      refine (HasDerivAt.congr_deriv (hP.congr_of_eventuallyEq hev) ?_).hasDerivWithinAt
      rw [hg, hq', hk']
      norm_num
      field_simp
      ring
    · -- `G = 0`: `f = T² κ` on the ray
      have hk' : p.invH0sq = p.α ^ 2 := by rw [← hGz] at hGn; linarith
      have hqa : p.α ≤ 1 / 2 - p.δ := by
        rw [← hGz] at hG; nlinarith [mul_le_mul_of_nonneg_left h1 hα.le]
      have h1' := (hasDerivAt_pow 2 (1 / p.α)).mul_const p.invH0sq
      refine (HasDerivWithinAt.congr_of_mem (HasDerivAt.congr_deriv h1' ?_).hasDerivWithinAt
        (fun T hT => ?_) self_mem_Ici)
      · rw [hg, ← hGz, hk']
        norm_num
        field_simp
      · have hT' : 1 ≤ T * p.α := (div_le_iff₀ hα).mp hT
        have hT0 : 0 ≤ T := by
          have : 0 < 1 / p.α := by positivity
          exact this.le.trans hT
        have hqT : 1 ≤ (1 / 2 - p.δ) * T := by nlinarith [mul_le_mul_of_nonneg_right hqa hT0]
        show T ^ 2 * p.invH0sq + (1 - p.t) * (max 0 (1 - (1 / 2 - p.δ) * T)) ^ 2 = _
        rw [max_eq_left (by linarith)]
        simp
  refine ⟨hval, hconv, hgpos, hder, fun T hT => ?_⟩
  rcases eq_or_lt_of_le hT with h | h
  · rw [← h, hval]
  · have hs := hconv.le_slope_of_hasDerivWithinAt_Ioi (mem_univ _) (mem_univ _) h
      (hder.mono Ioi_subset_Ici_self)
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h), hval] at hs
    nlinarith [mul_pos hgpos (sub_pos.mpr h)]

end FiveZones.Coverage.Triangle
