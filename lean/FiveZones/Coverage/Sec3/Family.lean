/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.FamilyFacts.Facts
public import FiveZones.Widths.Horizontal
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-! # Section 3 opening and Section 3.1: three claims about the family

* `cov_inf_proved`. If `cos A_h > cos θ`, `θ = min (ε/2) 1`, then `A_h < θ`; the wall `h` has
  half-width at most `F` (`FamilyFacts.width_le_F`), and every other wall `m` has `A_m > π/2 - A_h`
  (the third angle is below `π/2`), so `sin β_m ≤ s z_m ≤ cos A_m ≤ sin A_h` and `β_m ≤ A_h`.
  Hence the sum is at most `F + 2 A_h < F + ε`.
* `cov_bsin_proved`. `κ = t ((α H₀)² - 1) ≥ 0` from `(α H₀)² ≥ 1`; the half-width is
  `arctan (1/√(c² + 1/(t z²) - 1)) = arctan (s z / √(1 + κ z²))`; the chain rule with
  `r = √(1 + κ sin² x)`, `r² - κ sin² x = 1`, `1 + (s sin x / r)² = (1 + M sin² x)/r²` gives the
  derivative; it decreases strictly (numerator `s cos x` decreases, denominator increases), so
  `b ∘ sin` is strictly concave and, its derivative being positive inside, strictly increasing; the
  chord from `(0, 0)` to `(π/2, b 1)` lies strictly below it.
* `cov_w31_delta_tm_proved`. At `t = t_m > t_j` the interior formula applies and
  `1 - 4α² - (1 + 2α)² t_m = 0`, so `δ = 0`. -/

@[expose] public section
noncomputable section
namespace FiveZones.Coverage.Sec3

open Real Set SphericalZones
open scoped BigOperators

/-! ## The horizontal sum tends to `F` (Section 3, opening) -/

/-- In an acute triangle, a second angle `m ≠ h` exceeds `π/2 - A h`. -/
theorem other_angle_gt (A : Fin 3 → ℝ) (hA1 : ∀ h, A h < π / 2) (hsum : A 0 + A 1 + A 2 = π)
    (h m : Fin 3) (hmh : m ≠ h) : π / 2 - A h < A m := by
  have h0 := hA1 0
  have h1 := hA1 1
  have h2 := hA1 2
  have hc : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by
    intro k
    fin_cases k <;> simp
  rcases hc h with rfl | rfl | rfl <;> rcases hc m with rfl | rfl | rfl <;>
    first | exact absurd rfl hmh | linarith

open FamilyFacts in
/-- Section 3, opening: the horizontal half-width sum tends to `F = b(1)` as the cosines
tend to `(1, 0, 0)`, uniformly over acute triangles: it is below `F + ε` once one cosine is
within `η` of one. -/
theorem cov_inf_proved (p : Params) (hp : p.Admissible) (ε : ℝ) (hε : 0 < ε) :
    ∃ η > 0, ∀ A : Fin 3 → ℝ, (∀ h, 0 < A h) → (∀ h, A h < π / 2) → A 0 + A 1 + A 2 = π →
      ∀ h, 1 - η < cos (A h) →
        ∑ m, Params.width ⟨p.α, p.t, A⟩ (hw m) <
          arctan (p.s / √(1 + (p.t * (p.α * p.H0) ^ 2 - p.t))) + ε := by
  obtain ⟨θ, hθ0, hθ1, hθε⟩ : ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ θ ≤ ε / 2 :=
    ⟨min (ε / 2) 1, lt_min (by linarith) one_pos, min_le_right _ _, min_le_left _ _⟩
  have hpi : (1 : ℝ) ≤ π / 2 := one_le_pi_div_two
  have hcosθ : cos θ < 1 := by
    have := cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) hθ0
    rwa [cos_zero] at this
  refine ⟨1 - cos θ, by linarith, ?_⟩
  intro A hA0 hA1 hsum h hh
  have hAh : A h < θ := by
    rcases lt_or_ge (A h) θ with hlt | hge
    · exact hlt
    · have := cos_le_cos_of_nonneg_of_le_pi hθ0.le (by linarith [hA1 h]) hge
      linarith
  have ht : 0 < p.t := hp.t_pos
  have ht1 : p.t < 1 := t_lt_one p hp
  set q : Params := ⟨p.α, p.t, A⟩ with hq
  have hs : 0 < q.s := Real.sqrt_pos.mpr ht
  have hs1 : q.s ≤ 1 := Real.sqrt_le_one.mpr ht1.le
  have hzpos : ∀ m, 0 < q.z m := fun m =>
    cos_pos_of_mem_Ioo ⟨by linarith [hA0 m, pi_pos], hA1 m⟩
  have wh : q.width (hw h) ≤ arctan (p.s / √(1 + (p.t * (p.α * p.H0) ^ 2 - p.t))) := by
    rw [width_hw]
    exact width_le_F q h ht ht1 (hzpos h) (cos_le_one _)
  have wm : ∀ m, m ≠ h → q.width (hw m) ≤ A h := by
    intro m hmh
    have hgt := other_angle_gt A hA1 hsum h m hmh
    rw [width_hw]
    have hsz : 0 < q.s * q.z m := mul_pos hs (hzpos m)
    calc arcsin (1 / ‖q.horizPole m‖) ≤ arcsin (sin (A h)) := by
          apply arcsin_le_arcsin
          calc 1 / ‖q.horizPole m‖ ≤ q.s * q.z m := inv_norm_horizPole_le q m hsz
            _ ≤ q.z m := mul_le_of_le_one_left (hzpos m).le hs1
            _ = cos (A m) := rfl
            _ ≤ cos (π / 2 - A h) :=
                cos_le_cos_of_nonneg_of_le_pi (by linarith [hA1 h]) (by linarith [hA1 m]) hgt.le
            _ = sin (A h) := cos_pi_div_two_sub _
      _ = A h := arcsin_sin (by linarith [hA0 h, pi_pos]) (by linarith [hA1 h])
  have hsplit : q.width (hw h) + ∑ m ∈ Finset.univ.erase h, q.width (hw m)
      = ∑ m, q.width (hw m) :=
    Finset.add_sum_erase Finset.univ (fun m => q.width (hw m)) (Finset.mem_univ h)
  have hrest : ∑ m ∈ Finset.univ.erase h, q.width (hw m) ≤ (Finset.univ.erase h).card • A h :=
    Finset.sum_le_card_nsmul _ _ _ (fun m hm => wm m (Finset.ne_of_mem_erase hm))
  have hcard : (Finset.univ.erase h).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ h)]
    simp
  rw [hcard, nsmul_eq_mul] at hrest
  push_cast at hrest
  linarith

/-! ## The derivative of `b ∘ sin` (Sections 3, 3.3 and 4.2) -/

/-- The derivative of `x ↦ arctan (s sin x / √(1 + κ sin² x))`, with `M = κ + s²`. -/
theorem hasDerivAt_bsin {s κ M : ℝ} (hκ : 0 ≤ κ) (hM : M = κ + s ^ 2) (x : ℝ) :
    HasDerivAt (fun x => arctan (s * sin x / √(1 + κ * sin x ^ 2)))
      (s * cos x / ((1 + M * sin x ^ 2) * √(1 + κ * sin x ^ 2))) x := by
  subst hM
  have hD : 0 < 1 + κ * sin x ^ 2 := by nlinarith [mul_nonneg hκ (sq_nonneg (sin x))]
  have hr0 : 0 < √(1 + κ * sin x ^ 2) := Real.sqrt_pos.2 hD
  have hr2 : √(1 + κ * sin x ^ 2) ^ 2 = 1 + κ * sin x ^ 2 := Real.sq_sqrt hD.le
  have hsq : HasDerivAt (fun x => sin x ^ 2) (2 * sin x * cos x) x := by
    have := (hasDerivAt_sin x).fun_pow 2
    convert this using 1
    norm_num
  have h1 : HasDerivAt (fun x => 1 + κ * sin x ^ 2) (κ * (2 * sin x * cos x)) x :=
    (hsq.const_mul κ).const_add 1
  have h2 := h1.sqrt hD.ne'
  have h3 := ((hasDerivAt_sin x).const_mul s).fun_div h2 hr0.ne'
  have h4 := h3.arctan
  convert h4 using 1
  generalize √(1 + κ * sin x ^ 2) = r at hr0 hr2 ⊢
  have hr0' : r ≠ 0 := hr0.ne'
  have hM0 : 0 < 1 + (κ + s ^ 2) * sin x ^ 2 := by
    nlinarith [mul_nonneg hκ (sq_nonneg (sin x)), sq_nonneg (s * sin x)]
  have hA : 1 + (s * sin x / r) ^ 2 = (1 + (κ + s ^ 2) * sin x ^ 2) / r ^ 2 := by
    rw [div_pow, mul_pow, eq_div_iff (pow_ne_zero 2 hr0'), add_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hr0'), hr2]
    ring
  have hB : (s * cos x * r - s * sin x * (κ * (2 * sin x * cos x) / (2 * r))) / r ^ 2
      = s * cos x / r ^ 3 := by
    rw [div_eq_div_iff (pow_ne_zero 2 hr0') (pow_ne_zero 3 hr0')]
    have e : s * sin x * (κ * (2 * sin x * cos x) / (2 * r)) = s * cos x * (κ * sin x ^ 2) / r := by
      field_simp
    rw [e, show κ * sin x ^ 2 = r ^ 2 - 1 by linarith]
    field_simp
    ring
  rw [hA, hB]
  field_simp

/-- `x ↦ s cos x / ((1 + M sin² x) √(1 + κ sin² x))` decreases strictly on `[0, π/2]`. -/
theorem bprime_anti {s κ M : ℝ} (hs : 0 < s) (hκ : 0 ≤ κ) (hM : 0 ≤ M) :
    StrictAntiOn (fun x => s * cos x / ((1 + M * sin x ^ 2) * √(1 + κ * sin x ^ 2)))
      (Icc 0 (π / 2)) := by
  intro x hx y hy hxy
  obtain ⟨hx0, hx1⟩ := hx
  obtain ⟨hy0, hy1⟩ := hy
  show s * cos y / ((1 + M * sin y ^ 2) * √(1 + κ * sin y ^ 2))
    < s * cos x / ((1 + M * sin x ^ 2) * √(1 + κ * sin x ^ 2))
  have hpi := pi_pos
  have hcos : cos y < cos x := cos_lt_cos_of_nonneg_of_le_pi hx0 (by linarith) hxy
  have hcy : 0 ≤ cos y := cos_nonneg_of_mem_Icc ⟨by linarith, hy1⟩
  have hsx0 : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi hx0 (by linarith)
  have hsin : sin x ≤ sin y := sin_le_sin_of_le_of_le_pi_div_two (by linarith) hy1 hxy.le
  have hsq : sin x ^ 2 ≤ sin y ^ 2 := by nlinarith
  have hDx : 0 < (1 + M * sin x ^ 2) * √(1 + κ * sin x ^ 2) :=
    mul_pos (by nlinarith [mul_nonneg hM (sq_nonneg (sin x))])
      (Real.sqrt_pos.2 (by nlinarith [mul_nonneg hκ (sq_nonneg (sin x))]))
  have hDy : 0 < (1 + M * sin y ^ 2) * √(1 + κ * sin y ^ 2) :=
    mul_pos (by nlinarith [mul_nonneg hM (sq_nonneg (sin y))])
      (Real.sqrt_pos.2 (by nlinarith [mul_nonneg hκ (sq_nonneg (sin y))]))
  have hD : (1 + M * sin x ^ 2) * √(1 + κ * sin x ^ 2)
      ≤ (1 + M * sin y ^ 2) * √(1 + κ * sin y ^ 2) :=
    mul_le_mul (by nlinarith [mul_le_mul_of_nonneg_left hsq hM])
      (Real.sqrt_le_sqrt (by nlinarith [mul_le_mul_of_nonneg_left hsq hκ])) (Real.sqrt_nonneg _)
      (by nlinarith [mul_nonneg hM (sq_nonneg (sin y))])
  rw [div_lt_div_iff₀ hDy hDx]
  nlinarith [mul_le_mul_of_nonneg_left hD (mul_nonneg hs.le hcy),
    mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hcos hs) hDy]

/-- Section 3, opening; Section 3.3; Section 4.2: with `M = t (α H₀)²`, `κ = M - t ≥ 0`
and `b(z) = arctan (s z / √(1 + κ z²))` (the horizontal half-width), `x ↦ b (sin x)` has derivative
`s cos x / ((1 + M sin² x) √(1 + κ sin² x))`, which decreases strictly on `[0, π/2]`; so
`b ∘ sin` is strictly increasing and strictly concave there and lies strictly above its chord. -/
theorem cov_bsin_proved (p : Params) (hp : p.Admissible) :
    let M := p.t * (p.α * p.H0) ^ 2
    let κ := M - p.t
    let b : ℝ → ℝ := fun z => arctan (p.s * z / √(1 + κ * z ^ 2))
    let b' : ℝ → ℝ := fun x => p.s * cos x / ((1 + M * sin x ^ 2) * √(1 + κ * sin x ^ 2))
    0 ≤ κ ∧ (∀ h, p.width (hw h) = b (p.z h)) ∧
    (∀ x, HasDerivAt (fun x => b (sin x)) (b' x) x) ∧
    StrictAntiOn b' (Icc 0 (π / 2)) ∧
    StrictMonoOn (fun x => b (sin x)) (Icc 0 (π / 2)) ∧
    StrictConcaveOn ℝ (Icc 0 (π / 2)) (fun x => b (sin x)) ∧
    ∀ x ∈ Ioo 0 (π / 2), 2 * x / π * b 1 < b (sin x) := by
  intro M κ b b'
  have hM : M = p.t * (p.α * p.H0) ^ 2 := rfl
  have hκ : κ = M - p.t := rfl
  have hb : b = fun z => arctan (p.s * z / √(1 + κ * z ^ 2)) := rfl
  have hb' : b' = fun x => p.s * cos x / ((1 + M * sin x ^ 2) * √(1 + κ * sin x ^ 2)) := rfl
  clear_value b b' κ M
  subst hb hb'
  dsimp only
  have ht := hp.t_pos
  have hs : 0 < p.s := Real.sqrt_pos.2 ht
  have hs2 : p.s ^ 2 = p.t := hp.wd_s_sq
  have hc := hp.wd_one_le_cH_sq
  have hκ0 : 0 ≤ κ := by
    rw [hκ, hM]
    nlinarith [mul_le_mul_of_nonneg_left hc ht.le]
  have hM0 : 0 ≤ M := by linarith
  have hMκ : M = κ + p.s ^ 2 := by rw [hs2]; linarith
  have hderiv : ∀ x, HasDerivAt (fun x => arctan (p.s * sin x / √(1 + κ * sin x ^ 2)))
      (p.s * cos x / ((1 + M * sin x ^ 2) * √(1 + κ * sin x ^ 2))) x :=
    hasDerivAt_bsin hκ0 hMκ
  have hcont : ContinuousOn (fun x => arctan (p.s * sin x / √(1 + κ * sin x ^ 2)))
      (Icc 0 (π / 2)) := fun x _ => (hderiv x).continuousAt.continuousWithinAt
  have hd : deriv (fun x => arctan (p.s * sin x / √(1 + κ * sin x ^ 2)))
      = fun x => p.s * cos x / ((1 + M * sin x ^ 2) * √(1 + κ * sin x ^ 2)) :=
    funext fun x => (hderiv x).deriv
  have hanti := bprime_anti hs hκ0 hM0
  have hconc : StrictConcaveOn ℝ (Icc 0 (π / 2))
      (fun x => arctan (p.s * sin x / √(1 + κ * sin x ^ 2))) := by
    apply StrictAntiOn.strictConcaveOn_of_deriv (convex_Icc 0 (π / 2)) hcont
    rw [hd, interior_Icc]
    exact hanti.mono Ioo_subset_Icc_self
  refine ⟨hκ0, ?_, hderiv, hanti, ?_, hconc, ?_⟩
  · intro h
    rw [hp.wd_width_hw h]
    congr 1
    have hz := hp.wd_z_pos h
    have ht' : p.t ≠ 0 := ht.ne'
    have hz' : p.z h ≠ 0 := hz.ne'
    rw [hκ, hM]
    have e1 : (p.α * p.H0) ^ 2 + 1 / (p.t * p.z h ^ 2) - 1
        = (1 + (p.t * (p.α * p.H0) ^ 2 - p.t) * p.z h ^ 2) / (p.s * p.z h) ^ 2 := by
      rw [show (p.s * p.z h) ^ 2 = p.t * p.z h ^ 2 by rw [mul_pow, hs2]]
      field_simp
      ring
    rw [e1, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq (mul_pos hs hz).le, one_div_div]
  · apply strictMonoOn_of_deriv_pos (convex_Icc 0 (π / 2)) hcont
    intro x hx
    rw [interior_Icc] at hx
    obtain ⟨hx0, hx1⟩ := hx
    rw [(hderiv x).deriv]
    have hcos : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hx1⟩
    exact div_pos (mul_pos hs hcos)
      (mul_pos (by nlinarith [mul_nonneg hM0 (sq_nonneg (sin x))])
        (Real.sqrt_pos.2 (by nlinarith [mul_nonneg hκ0 (sq_nonneg (sin x))])))
  · intro x hx
    obtain ⟨hx0, hx1⟩ := hx
    have hpi := pi_pos
    have hl0 : 0 < 2 * x / π := by positivity
    have hl1 : 0 < 1 - 2 * x / π := by
      rw [sub_pos, div_lt_one hpi]
      linarith
    have key := hconc.2 (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith))
      (by positivity : (0 : ℝ) < π / 2).ne hl1 hl0 (by ring)
    have e1 : (1 - 2 * x / π) • (0 : ℝ) + (2 * x / π) • (π / 2) = x := by
      simp only [smul_eq_mul]
      field_simp
      ring
    rw [e1] at key
    simp only [smul_eq_mul, sin_zero, sin_pi_div_two, mul_zero, zero_div, arctan_zero,
      mul_one, one_pow, zero_add] at key ⊢
    linarith

/-! ## Section 3.1, the value of `δ` at `t = t_m` -/

/-- Section 3.1, the interior branch: at `t = t_m` the two distinguished longitudinal
coefficients agree. -/
theorem cov_w31_delta_tm_proved (p : Params) (hp : p.Admissible) (h : p.t = p.tm) :
    p.δ = 0 ∧ (1 / 2 + p.δ) * p.H0 = (1 / 2 - p.δ) * p.H0 := by
  have hα := hp.α_pos
  have hα' := hp.α_lt
  have h12 : 0 < 1 + 2 * p.α := by linarith
  have h2a : 0 < 1 - 2 * p.α := by linarith
  have hnot : ¬ p.t ≤ p.tj := by
    rw [h, not_le]
    unfold Params.tm Params.tj Params.e
    rw [div_lt_div_iff₀ (by norm_num) h12]
    nlinarith [mul_pos h2a h2a]
  have hδ : p.δ = 0 := by
    unfold Params.δ
    simp only [hnot, ↓reduceIte]
    rw [h]
    unfold Params.tm
    have e : 1 - 4 * p.α ^ 2 - (1 + 2 * p.α) ^ 2 * ((1 - 2 * p.α) / (1 + 2 * p.α)) = 0 := by
      field_simp
      ring
    rw [e, zero_div, Real.sqrt_zero, mul_zero]
  exact ⟨hδ, by rw [hδ]; ring⟩

end FiveZones.Coverage.Sec3
