/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Equal.Trig
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public import Mathlib.Analysis.Convex.Jensen

/-! # Coverage EqD: concavity tools and three arctangent evaluations

* `arctan` is concave on `[0, ∞)`; composing a nonnegative concave function with it, scaling by a
  nonnegative constant, and precomposing with an affine map keep concavity.
* `major`: for a concave `G`, `G m + G M ≤ G a + G b` when `m ≤ a, b ≤ M` and `a + b = m + M`.
* `transfer2`: `arctan (s c)/s` decreases in `s`, so a lower bound `K s'` at `s' = √(13/25)` for a
  nonnegative combination of `arctan (s' c_i)` transfers to every `0 < s ≤ s'`.
* `N1, N2, N3`: the endpoint inequalities at `s' = √(13/25)`, by the alternating Taylor polynomial
  of degree 11 (`AL_le_arctan`). -/

@[expose] public section
noncomputable section
namespace FiveZones
namespace Coverage
namespace EqD

open Real Set Equal

theorem concaveOn_arctan : ConcaveOn ℝ (Ici 0) arctan := by
  apply AntitoneOn.concaveOn_of_deriv (convex_Ici 0) continuous_arctan.continuousOn
    differentiable_arctan.differentiableOn
  rw [interior_Ici, Real.deriv_arctan]
  intro x hx y hy hxy
  have hx0 : 0 < x := hx
  show 1 / (1 + y ^ 2) ≤ 1 / (1 + x ^ 2)
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith

theorem arctan_comp {S : Set ℝ} {f : ℝ → ℝ} (hf : ConcaveOn ℝ S f) (h0 : ∀ x ∈ S, 0 ≤ f x) :
    ConcaveOn ℝ S (fun x => arctan (f x)) := by
  refine ⟨hf.1, ?_⟩
  intro x hx y hy a b ha hb hab
  have h1 := hf.2 hx hy ha hb hab
  have h2 := concaveOn_arctan.2 (show f x ∈ Ici (0 : ℝ) from h0 x hx)
    (show f y ∈ Ici (0 : ℝ) from h0 y hy) ha hb hab
  simp only [smul_eq_mul] at h1 h2 ⊢
  exact h2.trans (arctan_le_arctan_iff.mpr h1)

theorem concave_mul {S : Set ℝ} {f : ℝ → ℝ} (hf : ConcaveOn ℝ S f) {c : ℝ} (hc : 0 ≤ c) :
    ConcaveOn ℝ S (fun x => c * f x) := by
  refine ⟨hf.1, ?_⟩
  intro x hx y hy a b ha hb hab
  have h := hf.2 hx hy ha hb hab
  simp only [smul_eq_mul] at h ⊢
  nlinarith [mul_le_mul_of_nonneg_left h hc]

theorem concave_comp_affine {S T : Set ℝ} {G L : ℝ → ℝ} (hG : ConcaveOn ℝ S G) (m q : ℝ)
    (hL : ∀ x, L x = m * x + q) (hT : Convex ℝ T) (hTS : ∀ x ∈ T, m * x + q ∈ S) :
    ConcaveOn ℝ T (fun x => G (L x)) := by
  refine ⟨hT, ?_⟩
  intro x hx y hy a b ha hb hab
  have h := hG.2 (hTS x hx) (hTS y hy) ha hb hab
  simp only [smul_eq_mul] at h ⊢
  have e : a * (m * x + q) + b * (m * y + q) = m * (a * x + b * y) + q := by
    linear_combination q * hab
  rw [e] at h
  rw [hL, hL, hL]
  exact h

theorem concaveOn_of_affine {T : Set ℝ} (hT : Convex ℝ T) {f : ℝ → ℝ} (c0 c1 : ℝ)
    (hf : ∀ x, f x = c0 + c1 * x) : ConcaveOn ℝ T f := by
  refine ⟨hT, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul, hf]
  apply le_of_eq
  linear_combination c0 * hab

/-- Majorization for a concave function of one variable. -/
theorem major {G : ℝ → ℝ} {S : Set ℝ} (hG : ConcaveOn ℝ S G) {m M a b : ℝ} (hm : m ∈ S)
    (hM : M ∈ S) (ham : m ≤ a) (haM : a ≤ M) (hab : a + b = m + M) :
    G m + G M ≤ G a + G b := by
  rcases eq_or_lt_of_le (ham.trans haM) with heq | hlt
  · have ha : a = m := by linarith
    have hb : b = M := by linarith
    rw [ha, hb]
  · have hpos : 0 < M - m := by linarith
    have hne : M - m ≠ 0 := hpos.ne'
    obtain ⟨l, hl⟩ : ∃ l, l = (M - a) / (M - m) := ⟨_, rfl⟩
    have l0 : 0 ≤ l := by rw [hl]; exact div_nonneg (by linarith) hpos.le
    have l1 : 0 ≤ 1 - l := by
      rw [hl, sub_nonneg, div_le_one hpos]; linarith
    have hlm : l * (M - m) = M - a := by rw [hl, div_mul_cancel₀ _ hne]
    have ea : l * m + (1 - l) * M = a := by linear_combination (-1 : ℝ) * hlm
    have eb : (1 - l) * m + l * M = b := by linear_combination hlm - hab
    have h1 := hG.2 hm hM l0 l1 (by ring)
    have h2 := hG.2 hm hM l1 l0 (by ring)
    simp only [smul_eq_mul] at h1 h2
    rw [ea] at h1
    rw [eb] at h2
    linarith

/-- Transfer of a lower bound from `s'` down to `s ≤ s'` (`arctan (s c)/s` decreases in `s`). -/
theorem transfer2 {s s' K w1 w2 c1 c2 : ℝ} (hs : 0 < s) (hss : s ≤ s') (hw1 : 0 ≤ w1)
    (hw2 : 0 ≤ w2) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2)
    (h : K * s' ≤ w1 * arctan (s' * c1) + w2 * arctan (s' * c2)) :
    K * s ≤ w1 * arctan (s * c1) + w2 * arctan (s * c2) := by
  have hs' : 0 < s' := hs.trans_le hss
  have e1 := arctan_scale hs hss hc1
  have e2 := arctan_scale hs hss hc2
  have h3 := mul_le_mul_of_nonneg_left h hs.le
  have h4 : s' * (K * s) ≤ s' * (w1 * arctan (s * c1) + w2 * arctan (s * c2)) := by
    nlinarith [mul_le_mul_of_nonneg_left e1 hw1, mul_le_mul_of_nonneg_left e2 hw2]
  exact le_of_mul_le_mul_left h4 hs'

/-- `arctan x ≥ x P(x²)` with the alternating polynomial `P` of degree 5 in `w = x²`. -/
theorem arctan_ge_poly {x w : ℝ} (hx : 0 ≤ x) (hw : x ^ 2 = w) :
    x * (1 - w / 3 + w ^ 2 / 5 - w ^ 3 / 7 + w ^ 4 / 9 - w ^ 5 / 11) ≤ arctan x := by
  have h := AL_le_arctan hx
  unfold AL at h
  have e : x - x ^ 3 / 3 + x ^ 5 / 5 - x ^ 7 / 7 + x ^ 9 / 9 - x ^ 11 / 11 =
      x * (1 - x ^ 2 / 3 + (x ^ 2) ^ 2 / 5 - (x ^ 2) ^ 3 / 7 + (x ^ 2) ^ 4 / 9 -
        (x ^ 2) ^ 5 / 11) := by ring
  rw [e, hw] at h
  exact h

theorem sp_pos : 0 < √(13 / 25 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
theorem sp_sq : √(13 / 25 : ℝ) ^ 2 = 13 / 25 := Real.sq_sqrt (by norm_num)

/-- `θ = 0`: `1.37 s' ≤ arctan s' + 2 arctan (.26 s')`. -/
theorem N1 : 137 / 100 * √(13 / 25) ≤
    1 * arctan (√(13 / 25) * 1) + 2 * arctan (√(13 / 25) * (260 / 1000)) := by
  have h0 := sp_pos
  have a1 := arctan_ge_poly (x := √(13 / 25) * 1) (w := 13 / 25) (by positivity)
    (by rw [mul_one, sp_sq])
  have a2 := arctan_ge_poly (x := √(13 / 25) * (260 / 1000)) (w := 13 / 25 * (260 / 1000) ^ 2)
    (by positivity) (by rw [mul_pow, sp_sq])
  linarith

/-- `θ = π/4`: `1.37 s' ≤ 2 arctan (s'/√2) + 2 arctan (.033 s')`. -/
theorem N2 : 137 / 100 * √(13 / 25) ≤
    2 * arctan (√(13 / 25) * (√2 / 2)) + 2 * arctan (√(13 / 25) * (33 / 1000)) := by
  have h0 := sp_pos
  have r2 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have r1 : (14142 / 10000 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  have a1 := arctan_ge_poly (x := √(13 / 25) * (√2 / 2)) (w := 13 / 50) (by positivity)
    (by rw [mul_pow, sp_sq, div_pow, r2]; norm_num)
  have a2 := arctan_ge_poly (x := √(13 / 25) * (33 / 1000)) (w := 13 / 25 * (33 / 1000) ^ 2)
    (by positivity) (by rw [mul_pow, sp_sq])
  nlinarith [mul_le_mul_of_nonneg_left r1 h0.le]

/-- `θ = π/3`: `1.37 s' ≤ 3 arctan (s'/2)`. -/
theorem N3 : 137 / 100 * √(13 / 25) ≤
    3 * arctan (√(13 / 25) * (1 / 2)) + 0 * arctan (√(13 / 25) * 0) := by
  have h0 := sp_pos
  have a1 := arctan_ge_poly (x := √(13 / 25) * (1 / 2)) (w := 13 / 100) (by positivity)
    (by rw [mul_pow, sp_sq]; norm_num)
  linarith

end EqD
end Coverage
end FiveZones
