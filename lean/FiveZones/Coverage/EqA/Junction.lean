/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Coverage.EqA.Deficit

/-! # Coverage EqA: Section 4.2, convexity of the junction expression, and `cov_eq42_deficit_rows`

With `A(t) = arctan (1/√(1-t))`, `A' = 1/B`, `B = 2(2-t)√(1-t)` and `u = 1/√t`, the function
`f = A u - 1.4 (1/2 - t)` has `f'' = A'' u + 2 A' u' + A u''`. Here `A'' = -B'/B² ≥ 0` since `B`
decreases, and `2 A' u' + A u'' = (3 A (2-t)√(1-t) - 2t)/(4 t² √t (2-t)√(1-t)) ≥ 0` because
`A ≥ π/4`. (The paper argues through the power series of `A`; the second derivative is shorter.) -/

@[expose] public section
noncomputable section
namespace FiveZones
namespace Coverage
namespace EqA

open Real Set SphericalZones Equal

/-- `A(t) = arctan (1/√(1-t))`. -/
def Af (t : ℝ) : ℝ := arctan (1 / √(1 - t))
/-- `A'(t) = 1/(2(2-t)√(1-t))`. -/
def dAf (t : ℝ) : ℝ := 1 / (2 * (2 - t) * √(1 - t))
/-- `A''(t)` in the raw quotient-rule form. -/
def ddAf (t : ℝ) : ℝ :=
  (0 * (2 * (2 - t) * √(1 - t)) - 1 * (2 * -1 * √(1 - t) + 2 * (2 - t) * (-1 / (2 * √(1 - t))))) /
    (2 * (2 - t) * √(1 - t)) ^ 2
/-- `u(t) = 1/√t`, `u'`, `u''`. -/
def uf (t : ℝ) : ℝ := (√t)⁻¹
def duf (t : ℝ) : ℝ := -(1 / 2) * (t * √t)⁻¹
def dduf (t : ℝ) : ℝ := -(1 / 2) * (-(1 * √t + t * (1 / (2 * √t))) / (t * √t) ^ 2)

section Derivs

variable {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
include ht0

omit ht0 in
include ht1 in
theorem hasDerivAt_Af : HasDerivAt Af (dAf t) t := junction_deriv ht1

theorem hasDerivAt_uf : HasDerivAt uf (duf t) t := by
  have h := (Real.hasDerivAt_sqrt ht0.ne').inv (Real.sqrt_pos.mpr ht0).ne'
  refine h.congr_deriv ?_
  unfold duf
  have ha := Real.sqrt_pos.mpr ht0
  have ha2 : √t ^ 2 = t := Real.sq_sqrt ht0.le
  generalize √t = a at ha ha2 ⊢
  subst ha2
  field_simp

theorem hasDerivAt_duf : HasDerivAt duf (dduf t) t := by
  have h1 : HasDerivAt (fun x : ℝ => x * √x) (1 * √t + t * (1 / (2 * √t))) t :=
    (hasDerivAt_id' t).mul (Real.hasDerivAt_sqrt ht0.ne')
  have h2 : t * √t ≠ 0 := by have := Real.sqrt_pos.mpr ht0; positivity
  exact (h1.inv h2).const_mul (-(1 / 2))

omit ht0 in
include ht1 in
theorem hasDerivAt_dAf : HasDerivAt dAf (ddAf t) t := by
  have hq : 0 < 1 - t := by linarith
  have h2t : HasDerivAt (fun x : ℝ => 2 * (2 - x)) (2 * -1) t :=
    ((hasDerivAt_id' t).const_sub 2).const_mul 2
  have hsq : HasDerivAt (fun x : ℝ => √(1 - x)) (-1 / (2 * √(1 - t))) t :=
    ((hasDerivAt_id' t).const_sub 1).sqrt hq.ne'
  have hB : HasDerivAt (fun x : ℝ => 2 * (2 - x) * √(1 - x))
      (2 * -1 * √(1 - t) + 2 * (2 - t) * (-1 / (2 * √(1 - t)))) t := h2t.mul hsq
  have hB0 : 2 * (2 - t) * √(1 - t) ≠ 0 := by
    have := Real.sqrt_pos.mpr hq
    have : 0 < 2 - t := by linarith
    positivity
  exact (hasDerivAt_const t (1 : ℝ)).div hB hB0

end Derivs

/-- The function, its derivative and second derivative. -/
def jf (t : ℝ) : ℝ := Af t * uf t - 14 / 10 * (1 / 2 - t)
def djf (t : ℝ) : ℝ := dAf t * uf t + Af t * duf t - 14 / 10 * -1
def ddjf (t : ℝ) : ℝ := ddAf t * uf t + dAf t * duf t + (dAf t * duf t + Af t * dduf t)

theorem hasDerivAt_jf {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : HasDerivAt jf (djf t) t := by
  have hl : HasDerivAt (fun x : ℝ => 14 / 10 * (1 / 2 - x)) (14 / 10 * -1) t :=
    ((hasDerivAt_id' t).const_sub (1 / 2)).const_mul (14 / 10)
  exact ((hasDerivAt_Af ht1).mul (hasDerivAt_uf ht0)).sub hl

theorem hasDerivAt_djf {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : HasDerivAt djf (ddjf t) t := by
  exact (((hasDerivAt_dAf ht1).mul (hasDerivAt_uf ht0)).add
    ((hasDerivAt_Af ht1).mul (hasDerivAt_duf ht0))).sub_const (14 / 10 * -1)

theorem ddAf_nonneg {t : ℝ} (ht1 : t < 1) : 0 ≤ ddAf t := by
  unfold ddAf
  have hq : 0 < 1 - t := by linarith
  have hr := Real.sqrt_pos.mpr hq
  have h2 : 0 < 2 - t := by linarith
  apply div_nonneg _ (sq_nonneg _)
  have : 0 ≤ (2 - t) * (1 / √(1 - t)) := by positivity
  have e : 0 * (2 * (2 - t) * √(1 - t)) -
      1 * (2 * -1 * √(1 - t) + 2 * (2 - t) * (-1 / (2 * √(1 - t)))) =
      2 * √(1 - t) + (2 - t) * (1 / √(1 - t)) := by
    field_simp
    ring
  rw [e]
  positivity

theorem Af_ge {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) : 3 / 4 ≤ Af t := by
  unfold Af
  have hq : 0 < 1 - t := by linarith
  have hr : √(1 - t) ≤ 1 := by
    have := Real.sqrt_le_sqrt (show 1 - t ≤ 1 by linarith)
    rwa [Real.sqrt_one] at this
  have h1 : 1 ≤ 1 / √(1 - t) := by
    rw [le_div_iff₀ (Real.sqrt_pos.mpr hq)]
    linarith
  have := arctan_le_arctan_iff.mpr h1
  rw [arctan_one] at this
  linarith [pi_gt_three]

theorem ddjf_nonneg {t : ℝ} (ht : t ∈ Ioo (2 / 5 : ℝ) (1 / 2)) : 0 ≤ ddjf t := by
  have ht0 : 0 < t := by linarith [ht.1]
  have ht1 : t < 1 := by linarith [ht.2]
  have hA := Af_ge ht0.le ht1
  have hq : 0 < 1 - t := by linarith
  have hr0 := Real.sqrt_pos.mpr hq
  have hr : (7 / 10 : ℝ) ≤ √(1 - t) := Real.le_sqrt_of_sq_le (by nlinarith [ht.2])
  have ha := Real.sqrt_pos.mpr ht0
  have ha2 : √t ^ 2 = t := Real.sq_sqrt ht0.le
  have h2 : 0 < 2 - t := by linarith
  have T1 : 0 ≤ ddAf t * uf t := mul_nonneg (ddAf_nonneg ht1) (by unfold uf; positivity)
  have e : dAf t * duf t + (dAf t * duf t + Af t * dduf t) =
      (3 * Af t * (2 - t) * √(1 - t) - 2 * t) / (4 * t ^ 2 * √t * (2 - t) * √(1 - t)) := by
    unfold dAf duf dduf
    generalize Af t = A
    generalize √(1 - t) = r at hr0 ⊢
    generalize √t = a at ha ha2 ⊢
    subst ha2
    field_simp
    ring
  have T2 : 0 ≤ dAf t * duf t + (dAf t * duf t + Af t * dduf t) := by
    rw [e]
    apply div_nonneg _ (by positivity)
    have k1 : 3 / 4 * (3 / 2) ≤ Af t * (2 - t) :=
      mul_le_mul hA (by linarith [ht.2]) (by norm_num) (by linarith)
    have k2 : 3 / 4 * (3 / 2) * (7 / 10) ≤ Af t * (2 - t) * √(1 - t) :=
      mul_le_mul k1 hr (by norm_num) (by nlinarith)
    nlinarith [ht.2]
  unfold ddjf
  linarith

theorem jf_convex : ConvexOn ℝ (Icc (2 / 5) (1 / 2)) jf := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _) (f' := djf) (f'' := ddjf)
    ?_ ?_ ?_ ?_
  · intro t ht
    exact (hasDerivAt_jf (by linarith [ht.1]) (by linarith [ht.2])).continuousAt.continuousWithinAt
  · rw [interior_Icc]
    intro t ht
    exact (hasDerivAt_jf (by linarith [ht.1]) (by linarith [ht.2])).hasDerivWithinAt
  · rw [interior_Icc]
    intro t ht
    exact (hasDerivAt_djf (by linarith [ht.1]) (by linarith [ht.2])).hasDerivWithinAt
  · rw [interior_Icc]
    exact fun t ht => ddjf_nonneg ht

theorem junction_convex : ConvexOn ℝ (Icc (2 / 5) (1 / 2))
    (fun t => arctan (1 / √(1 - t)) / √t - 14 / 10 * (1 / 2 - t)) := by
  refine jf_convex.congr (fun t _ => ?_)
  unfold jf Af uf
  ring

theorem cov_eq42_deficit_rows_proved :
    let Cf : ℝ → ℝ := fun α => (1 - 2 * α) * (3 + 2 * α)
    let Us : ℝ → ℝ → ℝ := fun α t => arcsin (2 * √t / √(Cf α)) / √t
    let dUs : ℝ → ℝ → ℝ := fun α t => (4 + 8 * α) / (Cf α * √(Cf α - 4 * t))
    (∀ α t : ℝ, 0 < t → α < 1 / 2 → 4 * t < Cf α →
      HasDerivAt (fun α => Us α t) (dUs α t) α) ∧
    (∀ α ∈ Icc (0 : ℝ) (1 / 10), ∀ t ∈ Ioc (0 : ℝ) (1 / 4), dUs α t ≤ 151 / 100) ∧
    MonotoneOn (fun t => Us 0 t) (Ioc 0 (1 / 2)) ∧
    Us 0 (1 / 4) = 2 * arcsin (1 / √3) ∧ 2 * arcsin (1 / √3) < (1240 / 1000 : ℝ) ∧
    (∀ t ∈ Icc (1 / 4 : ℝ) (2 / 5), ConvexOn ℝ (Icc 0 (1 / 10)) (fun α => dUs α t)) ∧
    (∀ α ∈ Icc (0 : ℝ) (1 / 10), MonotoneOn (fun t => dUs α t) (Icc (1 / 4) (2 / 5))) ∧
    (dUs 0 (2 / 5) + dUs (1 / 10) (2 / 5)) / 2 < 1523 / 1000 ∧
    Us 0 (2 / 5) = arcsin (2 * √((2 / 5) / 3)) / √(2 / 5) ∧
    arcsin (2 * √((2 / 5) / 3)) / √(2 / 5) < (1295 / 1000 : ℝ) ∧
    (∀ t ∈ Ico (2 / 5 : ℝ) (1 / 2),
      ConvexOn ℝ (Icc 0 (1 / 2 - t)) (fun α => Us α t - 14 / 10 * α)) ∧
    (∀ t : ℝ, t < 1 →
      HasDerivAt (fun t => arctan (1 / √(1 - t))) (1 / (2 * (2 - t) * √(1 - t))) t) ∧
    ConvexOn ℝ (Icc (2 / 5) (1 / 2)) (fun t => arctan (1 / √(1 - t)) / √t - 14 / 10 * (1 / 2 - t)) ∧
    arctan (1 / √(1 - 2 / 5)) / √(2 / 5) - 14 / 10 * (1 / 2 - 2 / 5) < (1353 / 1000 : ℝ) ∧
    arctan (1 / √(1 - 1 / 2)) / √(1 / 2) - 14 / 10 * (1 / 2 - 1 / 2) < (1353 / 1000 : ℝ) ∧
    Us 0 (1 / 2) < 1353 / 1000 := by
  intro Cf Us dUs
  exact ⟨fun α t ht _ h4 => Us_deriv ht h4, fun α hα t ht => dUs_le_151 hα ht, Us_mono,
    Us_quarter, arcsin_third, fun t ht => dUs_convex ht, fun α hα => dUs_mono_t hα, dUs_mean,
    Us_twofifths, arcsin_twofifths, fun t ht => Us_convex ht, fun t ht => junction_deriv ht,
    junction_convex, junction_end1, junction_end2, Us_half⟩

end EqA
end Coverage
end FiveZones
