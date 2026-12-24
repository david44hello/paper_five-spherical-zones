/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add

/-! # Elementary bounds for Section 4

Polynomial bounds for `sin`, `cos` and `arctan` on `[0, ∞)`, the comparison
`s arctan (s' x) ≤ s' arctan (s x)` for `0 < s ≤ s'` (the function `arctan w / w` decreases), and the
mean-value bound `(y - x) cos y ≤ sin y - sin x` on `[0, π]`. -/

@[expose] public section
noncomputable section
namespace FiveZones
namespace Equal

open Real Set

/-- A function with a nonnegative derivative on `(0, ∞)` grows on `[0, ∞)`. -/
theorem mono_from_zero {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (h : ∀ x, 0 < x → 0 ≤ f' x) {x : ℝ} (hx : 0 ≤ x) : f 0 ≤ f x := by
  have hm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    · exact fun y _ => (hf y).continuousAt.continuousWithinAt
    · intro y _; exact (hf y).hasDerivWithinAt
    · intro y hy; rw [interior_Ici] at hy; exact h y hy
  exact hm (Set.mem_Ici.mpr le_rfl) hx hx

theorem sin_ge3 {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ sin x := by
  have hd : ∀ u : ℝ, HasDerivAt (fun u => sin u - (u - u ^ 3 / 6)) (cos u - (1 - u ^ 2 / 2)) u :=
    fun u => ((hasDerivAt_sin u).sub ((hasDerivAt_id' u).sub
      ((hasDerivAt_pow 3 u).div_const 6))).congr_deriv (by norm_num <;> ring)
  have := mono_from_zero hd (fun u _ => by
    show 0 ≤ cos u - (1 - u ^ 2 / 2)
    linarith [one_sub_sq_div_two_le_cos (x := u)]) hx
  norm_num at this
  linarith

theorem cos_le4 {x : ℝ} (hx : 0 ≤ x) : cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have hd : ∀ u : ℝ, HasDerivAt (fun u => 1 - u ^ 2 / 2 + u ^ 4 / 24 - cos u)
      (sin u - (u - u ^ 3 / 6)) u :=
    fun u => ((((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_pow 2 u).div_const 2)).add
      ((hasDerivAt_pow 4 u).div_const 24)).sub (hasDerivAt_cos u)).congr_deriv
      (by norm_num <;> ring)
  have := mono_from_zero hd (fun u hu => by
    show 0 ≤ sin u - (u - u ^ 3 / 6)
    linarith [sin_ge3 hu.le]) hx
  norm_num at this
  linarith

theorem sin_le5 {x : ℝ} (hx : 0 ≤ x) : sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have hd : ∀ u : ℝ, HasDerivAt (fun u => u - u ^ 3 / 6 + u ^ 5 / 120 - sin u)
      (1 - u ^ 2 / 2 + u ^ 4 / 24 - cos u) u :=
    fun u => ((((hasDerivAt_id' u).sub ((hasDerivAt_pow 3 u).div_const 6)).add
      ((hasDerivAt_pow 5 u).div_const 120)).sub (hasDerivAt_sin u)).congr_deriv
      (by norm_num <;> ring)
  have := mono_from_zero hd (fun u hu => by
    show 0 ≤ 1 - u ^ 2 / 2 + u ^ 4 / 24 - cos u
    linarith [cos_le4 hu.le]) hx
  norm_num at this
  linarith

theorem cos_ge6 {x : ℝ} (hx : 0 ≤ x) : 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ cos x := by
  have hd : ∀ u : ℝ, HasDerivAt (fun u => cos u - (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720))
      (u - u ^ 3 / 6 + u ^ 5 / 120 - sin u) u :=
    fun u => ((hasDerivAt_cos u).sub ((((hasDerivAt_const u (1 : ℝ)).sub
      ((hasDerivAt_pow 2 u).div_const 2)).add ((hasDerivAt_pow 4 u).div_const 24)).sub
      ((hasDerivAt_pow 6 u).div_const 720))).congr_deriv (by norm_num <;> ring)
  have := mono_from_zero hd (fun u hu => by
    show 0 ≤ u - u ^ 3 / 6 + u ^ 5 / 120 - sin u
    linarith [sin_le5 hu.le]) hx
  norm_num at this
  linarith

theorem sin_ge7 {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ sin x := by
  have hd : ∀ u : ℝ, HasDerivAt (fun u => sin u - (u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040))
      (cos u - (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720)) u :=
    fun u => ((hasDerivAt_sin u).sub ((((hasDerivAt_id' u).sub
      ((hasDerivAt_pow 3 u).div_const 6)).add ((hasDerivAt_pow 5 u).div_const 120)).sub
      ((hasDerivAt_pow 7 u).div_const 5040))).congr_deriv (by norm_num <;> ring)
  have := mono_from_zero hd (fun u hu => by
    show 0 ≤ cos u - (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720)
    linarith [cos_ge6 hu.le]) hx
  norm_num at this
  linarith

theorem cos_le8 {x : ℝ} (hx : 0 ≤ x) :
    cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 := by
  have hd : ∀ u : ℝ, HasDerivAt
      (fun u => 1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320 - cos u)
      (sin u - (u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040)) u :=
    fun u => ((((((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_pow 2 u).div_const 2)).add
      ((hasDerivAt_pow 4 u).div_const 24)).sub ((hasDerivAt_pow 6 u).div_const 720)).add
      ((hasDerivAt_pow 8 u).div_const 40320)).sub (hasDerivAt_cos u)).congr_deriv
      (by norm_num <;> ring)
  have := mono_from_zero hd (fun u hu => by
    show 0 ≤ sin u - (u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040)
    linarith [sin_ge7 hu.le]) hx
  norm_num at this
  linarith

/-- The alternating Taylor polynomial of `arctan` that ends with a negative term. -/
def AL (x : ℝ) : ℝ := x - x ^ 3 / 3 + x ^ 5 / 5 - x ^ 7 / 7 + x ^ 9 / 9 - x ^ 11 / 11

theorem AL_le_arctan {x : ℝ} (hx : 0 ≤ x) : AL x ≤ arctan x := by
  have hd : ∀ u : ℝ, HasDerivAt (fun u => arctan u - (u - u ^ 3 / 3 + u ^ 5 / 5 - u ^ 7 / 7 +
      u ^ 9 / 9 - u ^ 11 / 11))
      (1 / (1 + u ^ 2) - (1 - u ^ 2 + u ^ 4 - u ^ 6 + u ^ 8 - u ^ 10)) u :=
    fun u => ((hasDerivAt_arctan u).sub ((((((hasDerivAt_id' u).sub
      ((hasDerivAt_pow 3 u).div_const 3)).add ((hasDerivAt_pow 5 u).div_const 5)).sub
      ((hasDerivAt_pow 7 u).div_const 7)).add ((hasDerivAt_pow 9 u).div_const 9)).sub
      ((hasDerivAt_pow 11 u).div_const 11))).congr_deriv (by norm_num <;> ring)
  have := mono_from_zero hd (fun u _ => by
    show 0 ≤ 1 / (1 + u ^ 2) - (1 - u ^ 2 + u ^ 4 - u ^ 6 + u ^ 8 - u ^ 10)
    have h1 : (0 : ℝ) < 1 + u ^ 2 := by positivity
    have h2 : (1 - u ^ 2 + u ^ 4 - u ^ 6 + u ^ 8 - u ^ 10) * (1 + u ^ 2) = 1 - u ^ 12 := by ring
    have h3 : (0 : ℝ) ≤ u ^ 12 := by positivity
    have h4 : (1 - u ^ 2 + u ^ 4 - u ^ 6 + u ^ 8 - u ^ 10) ≤ 1 / (1 + u ^ 2) := by
      rw [le_div_iff₀ h1]; linarith
    linarith) hx
  norm_num at this
  unfold AL
  linarith

/-- `w / (1 + w²) ≤ arctan w` for `w ≥ 0`. -/
theorem div_le_arctan {w : ℝ} (hw : 0 ≤ w) : w / (1 + w ^ 2) ≤ arctan w := by
  have hd : ∀ u : ℝ, HasDerivAt (fun u => arctan u - u / (1 + u ^ 2))
      (1 / (1 + u ^ 2) - (1 * (1 + u ^ 2) - u * (2 * u)) / (1 + u ^ 2) ^ 2) u := by
    intro u
    have h1 : (1 + u ^ 2) ≠ 0 := by positivity
    exact ((hasDerivAt_arctan u).sub ((hasDerivAt_id' u).div
      ((hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_pow 2 u)) h1)).congr_deriv
      (by norm_num <;> ring)
  have := mono_from_zero hd (fun u _ => by
    show 0 ≤ 1 / (1 + u ^ 2) - (1 * (1 + u ^ 2) - u * (2 * u)) / (1 + u ^ 2) ^ 2
    have h1 : (0 : ℝ) < 1 + u ^ 2 := by positivity
    have e : 1 / (1 + u ^ 2) - (1 * (1 + u ^ 2) - u * (2 * u)) / (1 + u ^ 2) ^ 2 =
        2 * u ^ 2 / (1 + u ^ 2) ^ 2 := by
      field_simp
      ring
    rw [e]
    positivity) hw
  norm_num at this
  linarith

/-- `arctan w / w` decreases on `(0, ∞)`. -/
theorem arctan_div_anti : AntitoneOn (fun w => arctan w / w) (Ioi 0) := by
  have hd : ∀ w : ℝ, w ≠ 0 → HasDerivAt (fun w => arctan w / w)
      ((1 / (1 + w ^ 2) * w - arctan w * 1) / w ^ 2) w := by
    intro w hw
    exact (hasDerivAt_arctan w).div (hasDerivAt_id' w) hw
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi 0)
  · intro w hw
    exact (hd w (ne_of_gt hw)).continuousAt.continuousWithinAt
  · intro w hw
    rw [interior_Ioi] at hw
    exact (hd w (ne_of_gt hw)).hasDerivWithinAt
  · intro w hw
    rw [interior_Ioi] at hw
    have hw0 : (0 : ℝ) < w := hw
    have key := div_le_arctan hw0.le
    have h1 : 1 / (1 + w ^ 2) * w = w / (1 + w ^ 2) := by ring
    rw [h1]
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    linarith

/-- `s arctan (s' x) ≤ s' arctan (s x)` for `0 < s ≤ s'` and `x ≥ 0`. -/
theorem arctan_scale {s s' x : ℝ} (hs : 0 < s) (hss : s ≤ s') (hx : 0 ≤ x) :
    s * arctan (s' * x) ≤ s' * arctan (s * x) := by
  rcases hx.eq_or_lt with rfl | hx0
  · simp
  have hs' : 0 < s' := hs.trans_le hss
  have hu : s * x ∈ Ioi (0 : ℝ) := mul_pos hs hx0
  have hv : s' * x ∈ Ioi (0 : ℝ) := mul_pos hs' hx0
  have h : arctan (s' * x) / (s' * x) ≤ arctan (s * x) / (s * x) :=
    arctan_div_anti hu hv (mul_le_mul_of_nonneg_right hss hx0.le)
  rw [div_le_div_iff₀ (mul_pos hs' hx0) (mul_pos hs hx0)] at h
  have : x * (s * arctan (s' * x)) ≤ x * (s' * arctan (s * x)) := by nlinarith
  exact le_of_mul_le_mul_left this hx0

/-- The mean-value bound `(y - x) cos y ≤ sin y - sin x` for `0 ≤ x ≤ y ≤ π`. -/
theorem sin_sub_ge {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ π) :
    (y - x) * cos y ≤ sin y - sin x := by
  have hm : MonotoneOn (fun u => sin u - u * cos y) (Icc x y) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun u => cos u - cos y) (convex_Icc x y)
    · intro u _
      exact (((hasDerivAt_sin u).sub ((hasDerivAt_id' u).mul_const (cos y))).continuousAt).continuousWithinAt
    · intro u _
      have h := (hasDerivAt_sin u).sub ((hasDerivAt_id' u).mul_const (cos y))
      convert h.hasDerivWithinAt using 1
      ring
    · intro u hu
      rw [interior_Icc] at hu
      have := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [hu.1]) hy hu.2.le
      show 0 ≤ cos u - cos y
      linarith
  have h2 : sin x - x * cos y ≤ sin y - y * cos y :=
    hm (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy) hxy
  linarith

/-- An angle beats `arctan τ` as soon as `τ cos θ ≤ sin θ`. -/
theorem arctan_le_of {τ θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < π / 2) (h : τ * cos θ ≤ sin θ) :
    arctan τ ≤ θ := by
  have hc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h1⟩
  have ht : τ ≤ tan θ := by
    rw [tan_eq_sin_div_cos, le_div_iff₀ hc]; exact h
  calc arctan τ ≤ arctan (tan θ) := arctan_le_arctan_iff.mpr ht
    _ = θ := arctan_tan (by linarith [pi_pos]) h1

end Equal
end FiveZones
