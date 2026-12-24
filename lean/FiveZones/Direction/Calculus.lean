/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Section 3.3: the real-variable estimates behind "a limiting triangle controls the cost"

* `excess_mono`: the excess `arcsin (sin (b + r) / q) - r` is nondecreasing in the trial radius.
* `phi_mono`: `tan (x + r) (s² cos² x - κ sin² x)` is nondecreasing under the directional bound.
* `hasDerivAt_arcsin_div_sqrt`: the `w`-derivative of `arcsin (K / √(1 + w A))`. -/

@[expose] public section
noncomputable section
namespace FiveZones.Direction

open Real Set

/-- A function with a derivative at every point of `[a, b]`, nonnegative inside, has
`f a ≤ f b`. -/
theorem le_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hnn : ∀ x ∈ Ioo a b, 0 ≤ f' x) : f a ≤ f b := by
  have hmono : MonotoneOn f (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    · intro x hx
      exact (hd x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (hd x (Ioo_subset_Icc_self hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hd x (Ioo_subset_Icc_self hx)).deriv]
      exact hnn x hx
  exact hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

/-- The same with continuity on `[a, b]` and derivatives only inside. -/
theorem le_of_hasDerivAt_nonneg' {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hnn : ∀ x ∈ Ioo a b, 0 ≤ f' x) : f a ≤ f b := by
  have hmono : MonotoneOn f (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b) hc
    · intro x hx
      rw [interior_Icc] at hx
      exact (hd x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hd x hx).deriv]
      exact hnn x hx
  exact hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

/-- Section 3.3: the excess `arcsin (sin (b + r) / q) - r` is nondecreasing in `r` on its
admissible interval (`b + r ≤ π / 2`, `sin (b + r) ≤ q`), when `0 < q ≤ 1`. -/
theorem excess_mono {b q r₁ r₂ : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (hb : 0 ≤ b) (hr₁ : 0 ≤ r₁)
    (h12 : r₁ ≤ r₂) (hπ : b + r₂ ≤ π / 2) (hadm : sin (b + r₂) ≤ q) :
    arcsin (sin (b + r₁) / q) - r₁ ≤ arcsin (sin (b + r₂) / q) - r₂ := by
  apply le_of_hasDerivAt_nonneg' (f := fun r => arcsin (sin (b + r) / q) - r)
    (f' := fun r => 1 / √(1 - (sin (b + r) / q) ^ 2) * (cos (b + r) / q) - 1) h12
  · apply ContinuousOn.sub _ continuousOn_id
    exact (continuous_arcsin.comp
      ((continuous_sin.comp (continuous_const.add continuous_id)).div_const q)).continuousOn
  · intro r hr
    have hpos : 0 < b + r := by linarith [hr.1]
    have hs0 : 0 < sin (b + r) := sin_pos_of_pos_of_lt_pi hpos (by linarith [pi_pos, hr.2])
    have hs1 : sin (b + r) < q := lt_of_lt_of_le
      (sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) hπ (by linarith [hr.2])) hadm
    have hx1 : sin (b + r) / q ≠ 1 := by
      rw [Ne, div_eq_one_iff_eq hq.ne']
      exact hs1.ne
    have hxm1 : sin (b + r) / q ≠ -1 := by
      have : 0 < sin (b + r) / q := div_pos hs0 hq
      intro h
      linarith
    have h1 : HasDerivAt (fun r => sin (b + r) / q) (cos (b + r) / q) r := by
      have := (((hasDerivAt_id r).const_add b).sin).div_const q
      simpa using this
    exact ((hasDerivAt_arcsin hxm1 hx1).comp r h1).sub (hasDerivAt_id r)
  · intro r hr
    have hpos : 0 < b + r := by linarith [hr.1]
    have hlt : b + r < π / 2 := by linarith [hr.2]
    have hs0 : 0 < sin (b + r) := sin_pos_of_pos_of_lt_pi hpos (by linarith [pi_pos])
    have hs1 : sin (b + r) < q := lt_of_lt_of_le
      (sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) hπ (by linarith [hr.2])) hadm
    have hc : 0 < cos (b + r) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hlt⟩
    have hx : sin (b + r) / q < 1 := by rwa [div_lt_one hq]
    have hx0 : 0 < sin (b + r) / q := div_pos hs0 hq
    have hrad : 0 < 1 - (sin (b + r) / q) ^ 2 := by nlinarith
    have hsq : 0 < √(1 - (sin (b + r) / q) ^ 2) := sqrt_pos.mpr hrad
    have key : √(1 - (sin (b + r) / q) ^ 2) ≤ cos (b + r) / q := by
      rw [sqrt_le_left (div_nonneg hc.le hq.le), div_pow, div_pow, sub_le_iff_le_add,
        ← add_div, le_div_iff₀ (by positivity)]
      have := sin_sq_add_cos_sq (b + r)
      nlinarith
    have : 1 ≤ 1 / √(1 - (sin (b + r) / q) ^ 2) * (cos (b + r) / q) := by
      rw [one_div_mul_eq_div, one_le_div hsq]
      exact key
    linarith

/-- The algebra of the `w`-derivative, with `μ = 1 + w A` as a variable. -/
theorem deriv_alg {K A μ : ℝ} (hμ : 0 < μ) (hD : K ^ 2 < μ) :
    1 / √(1 - (K / √μ) ^ 2) * ((0 * √μ - K * (A / (2 * √μ))) / √μ ^ 2) =
      -(A / 2) * (K / (μ * √(μ - K ^ 2))) := by
  have hs : 0 < √μ := sqrt_pos.mpr hμ
  have hD' : 0 < μ - K ^ 2 := by linarith
  have hd : 0 < √(μ - K ^ 2) := sqrt_pos.mpr hD'
  have e1 : 1 - (K / √μ) ^ 2 = (μ - K ^ 2) / μ := by
    rw [div_pow, sq_sqrt hμ.le]
    have := hμ.ne'
    field_simp
    try ring
  rw [e1, sqrt_div hD'.le, sq_sqrt hμ.le]
  have hs' := hs.ne'
  have hd' := hd.ne'
  have hμ' := hμ.ne'
  field_simp
  try ring

/-- The `w`-derivative of `arcsin (K / √(1 + w A))` where `K² < 1 + w A`. -/
theorem hasDerivAt_arcsin_div_sqrt {K A w : ℝ} (hK : 0 < K) (hμ : 0 < 1 + w * A)
    (hD : K ^ 2 < 1 + w * A) :
    HasDerivAt (fun w => arcsin (K / √(1 + w * A)))
      (-(A / 2) * (K / ((1 + w * A) * √(1 + w * A - K ^ 2)))) w := by
  have hs : 0 < √(1 + w * A) := sqrt_pos.mpr hμ
  have h1 : HasDerivAt (fun w => 1 + w * A) A w := by
    simpa using ((hasDerivAt_id w).mul_const A).const_add 1
  have h2 : HasDerivAt (fun w => √(1 + w * A)) (A / (2 * √(1 + w * A))) w := h1.sqrt hμ.ne'
  have h3 : HasDerivAt (fun w => K / √(1 + w * A))
      ((0 * √(1 + w * A) - K * (A / (2 * √(1 + w * A)))) / √(1 + w * A) ^ 2) w :=
    (hasDerivAt_const w K).div h2 hs.ne'
  have hx : K / √(1 + w * A) < 1 := by
    rw [div_lt_one hs]
    exact (lt_sqrt hK.le).mpr hD
  have hx' : -1 < K / √(1 + w * A) := by
    have := div_pos hK hs
    linarith
  have h4 := (hasDerivAt_arcsin hx'.ne' hx.ne).comp w h3
  exact h4.congr_deriv (deriv_alg hμ hD)

/-- Section 3.3: `Φ (x) = tan (x + r) (s² cos² x - κ sin² x)`, `κ = M - s²`, is nondecreasing
on `[0, F]` when `M sin x cos x sin (2 (x + r)) ≤ s² cos² x - κ sin² x` there. -/
theorem phi_mono {s M r F x : ℝ} (hr : 0 ≤ r) (hFr : F + r < π / 2)
    (hK : ∀ y ∈ Icc 0 F,
      M * sin y * cos y * sin (2 * (y + r)) ≤ s ^ 2 * cos y ^ 2 - (M - s ^ 2) * sin y ^ 2)
    (hx : x ∈ Icc 0 F) :
    tan (x + r) * (s ^ 2 * cos x ^ 2 - (M - s ^ 2) * sin x ^ 2) ≤
      tan (F + r) * (s ^ 2 * cos F ^ 2 - (M - s ^ 2) * sin F ^ 2) := by
  have hcos : ∀ y ∈ Icc x F, 0 < cos (y + r) := fun y hy =>
    cos_pos_of_mem_Ioo ⟨by linarith [pi_pos, hx.1, hy.1], by linarith [hy.2]⟩
  apply le_of_hasDerivAt_nonneg
    (f := fun y => tan (y + r) * (s ^ 2 * cos y ^ 2 - (M - s ^ 2) * sin y ^ 2))
    (f' := fun y => 1 / cos (y + r) ^ 2 * (s ^ 2 * cos y ^ 2 - (M - s ^ 2) * sin y ^ 2) +
      tan (y + r) * (s ^ 2 * (2 * cos y * (-sin y)) - (M - s ^ 2) * (2 * sin y * cos y))) hx.2
  · intro y hy
    have ht : HasDerivAt (fun y => tan (y + r)) (1 / cos (y + r) ^ 2) y := by
      have h1 : HasDerivAt (fun y : ℝ => y + r) 1 y := (hasDerivAt_id' y).add_const r
      have h2 := (hasDerivAt_tan (hcos y hy).ne').comp y h1
      exact h2.congr_deriv (mul_one _)
    have hc2 : HasDerivAt (fun y => cos y ^ 2) (2 * cos y * (-sin y)) y := by
      have := (hasDerivAt_cos y).pow 2
      convert this using 1
      simp
    have hs2 : HasDerivAt (fun y => sin y ^ 2) (2 * sin y * cos y) y := by
      have := (hasDerivAt_sin y).pow 2
      convert this using 1
      simp
    exact ht.mul ((hc2.const_mul (s ^ 2)).sub (hs2.const_mul (M - s ^ 2)))
  · intro y hy
    have hy' : y ∈ Icc 0 F := ⟨by linarith [hx.1, hy.1], hy.2.le⟩
    have hc := hcos y (Ioo_subset_Icc_self hy)
    have hk := hK y hy'
    have e : 1 / cos (y + r) ^ 2 * (s ^ 2 * cos y ^ 2 - (M - s ^ 2) * sin y ^ 2) +
        tan (y + r) * (s ^ 2 * (2 * cos y * (-sin y)) - (M - s ^ 2) * (2 * sin y * cos y)) =
        ((s ^ 2 * cos y ^ 2 - (M - s ^ 2) * sin y ^ 2) -
          M * sin y * cos y * sin (2 * (y + r))) / cos (y + r) ^ 2 := by
      have hc' := hc.ne'
      rw [tan_eq_sin_div_cos, sin_two_mul]
      field_simp
      try ring
    rw [e]
    apply div_nonneg (by linarith) (by positivity)

end FiveZones.Direction
