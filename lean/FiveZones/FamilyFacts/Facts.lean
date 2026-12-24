/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Family
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! # Two facts about the family of Proposition 2.2 (Section 3 opening; Figure 2)

* `horizontal_sum_inf_proved`: the horizontal half-width sum comes within any `ε > 0` of
  `F = arctan (s / √(1 + κ))`, `κ = t (α H₀)² - t`. Take the acute triangle with angles
  `(θ, π/2 - θ/2, π/2 - θ/2)`, `θ = min (ε/2) (1/2)`. The wall with cosine `cos θ ≤ 1` has half-width
  at most `F` (`sin β = s z / √(1 + M z²)` increases with `z`), and the two walls with cosine
  `sin (θ/2)` have `sin β ≤ s z ≤ sin (θ/2)`, so half-width at most `θ/2` each.
* `figure2_tenth_proved`: for `α = 1/6`, `t = 1/2` (so `t = t_m`, `H₀ = 6`, `δ = 0`, `α H₀ = 1`) the
  weak cell of the sign negative on the three horizontal walls is the single point `e₀`. With the
  weights `s z_h sin A_h` the three horizontal inequalities `1 ≤ x₀ - n_h · (x₂, x₃) / (s z_h)` add
  up to `x₀ ≥ 1`, since `Σ sin A_h n_h = 0`; a unit vector with `x₀ ≥ 1` is `e₀`, and `e₀` meets
  all five weak inequalities, with scaled readings `3, 3` on the distinguished walls. -/

@[expose] public section
noncomputable section
namespace FiveZones

open Real Set SphericalZones
open scoped RealInnerProductSpace BigOperators

namespace FamilyFacts

/-! ## Coordinates of `Vec 4` -/

theorem inner_vec4 (y z : Vec 4) : ⟪y, z⟫ = y 0 * z 0 + y 1 * z 1 + y 2 * z 2 + y 3 * z 3 := by
  simp [PiLp.inner_apply, Fin.sum_univ_four]
  ring

theorem norm_sq_vec4 (y : Vec 4) : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_vec4]
  ring

theorem one_le_norm_of (v : Vec 4) (h : 1 ≤ v 0 ^ 2) : 1 ≤ ‖v‖ := by
  have h1 := norm_sq_vec4 v
  nlinarith [norm_nonneg v, sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]

/-- The point `e₀` of Figure 2. -/
def e₀ : Vec 4 := !₂[1, 0, 0, 0]

theorem inner_e₀ (v : Vec 4) : ⟪v, e₀⟫ = v 0 := by
  rw [inner_vec4]
  show v 0 * 1 + v 1 * 0 + v 2 * 0 + v 3 * 0 = v 0
  ring

theorem norm_e₀ : ‖e₀‖ = 1 := by
  have h := norm_sq_vec4 e₀
  have h' : e₀ 0 ^ 2 + e₀ 1 ^ 2 + e₀ 2 ^ 2 + e₀ 3 ^ 2 = 1 := by
    show (1 : ℝ) ^ 2 + 0 ^ 2 + 0 ^ 2 + 0 ^ 2 = 1
    norm_num
  rw [h'] at h
  nlinarith [norm_nonneg e₀]

/-! ## The horizontal scaled poles -/

theorem n₁_zero (q : Params) : q.n₁ 0 = -1 := rfl
theorem n₁_one (q : Params) : q.n₁ 1 = cos (q.A 2) := rfl
theorem n₁_two (q : Params) : q.n₁ 2 = cos (q.A 1) := rfl
theorem n₂_zero (q : Params) : q.n₂ 0 = 0 := rfl
theorem n₂_one (q : Params) : q.n₂ 1 = sin (q.A 2) := rfl
theorem n₂_two (q : Params) : q.n₂ 2 = -sin (q.A 1) := rfl

theorem n_sq (q : Params) (h : Fin 3) : q.n₁ h ^ 2 + q.n₂ h ^ 2 = 1 := by
  fin_cases h
  · show (-1 : ℝ) ^ 2 + 0 ^ 2 = 1
    norm_num
  · show cos (q.A 2) ^ 2 + sin (q.A 2) ^ 2 = 1
    exact cos_sq_add_sin_sq _
  · show cos (q.A 1) ^ 2 + (-sin (q.A 1)) ^ 2 = 1
    rw [neg_sq]
    exact cos_sq_add_sin_sq _

theorem scaledPole_hw (q : Params) (h : Fin 3) : q.scaledPole (hw h) = q.horizPole h := by
  fin_cases h <;> rfl

theorem horizPole_apply_zero (q : Params) (h : Fin 3) : q.horizPole h 0 = -(q.α * q.H0) := rfl

theorem width_hw (q : Params) (h : Fin 3) :
    q.width (hw h) = arcsin (1 / ‖q.horizPole h‖) := by
  rw [Params.width, scaledPole_hw]

theorem inner_horizPole (q : Params) (h : Fin 3) (x : Vec 4) :
    ⟪q.horizPole h, x⟫ = -(q.α * q.H0) * x 0 + q.n₁ h / (q.s * q.z h) * x 2 +
      q.n₂ h / (q.s * q.z h) * x 3 := by
  rw [inner_vec4]
  show -(q.α * q.H0) * x 0 + 0 * x 1 + q.n₁ h / (q.s * q.z h) * x 2 +
      q.n₂ h / (q.s * q.z h) * x 3 = _
  ring

/-- `|v_h|² = (α H₀)² + 1 / (s z_h)²`. -/
theorem norm_sq_horizPole (q : Params) (h : Fin 3) :
    ‖q.horizPole h‖ ^ 2 = (q.α * q.H0) ^ 2 + 1 / (q.s * q.z h) ^ 2 := by
  rw [norm_sq_vec4]
  show (-(q.α * q.H0)) ^ 2 + 0 ^ 2 + (q.n₁ h / (q.s * q.z h)) ^ 2 +
      (q.n₂ h / (q.s * q.z h)) ^ 2 = _
  linear_combination (1 / (q.s * q.z h) ^ 2) * n_sq q h

theorem norm_horizPole_pos (q : Params) (h : Fin 3) (hsz : 0 < q.s * q.z h) :
    0 < ‖q.horizPole h‖ := by
  have hN := norm_sq_horizPole q h
  have h2 : 0 < ‖q.horizPole h‖ ^ 2 := by
    rw [hN]
    have : 0 < 1 / (q.s * q.z h) ^ 2 := one_div_pos.mpr (pow_pos hsz 2)
    nlinarith [sq_nonneg (q.α * q.H0)]
  rcases (norm_nonneg (q.horizPole h)).lt_or_eq with h1 | h1
  · exact h1
  · rw [← h1] at h2
    simp at h2

/-- `sin β_h = 1 / |v_h| ≤ s z_h`. -/
theorem inv_norm_horizPole_le (q : Params) (h : Fin 3) (hsz : 0 < q.s * q.z h) :
    1 / ‖q.horizPole h‖ ≤ q.s * q.z h := by
  have hpos := norm_horizPole_pos q h hsz
  have hN := norm_sq_horizPole q h
  have key : (q.s * q.z h * ‖q.horizPole h‖) ^ 2 =
      (q.s * q.z h) ^ 2 * (q.α * q.H0) ^ 2 + 1 := by
    rw [mul_pow, hN, mul_add, mul_one_div_cancel (pow_pos hsz 2).ne']
  rw [div_le_iff₀ hpos]
  nlinarith [sq_nonneg (q.s * q.z h * (q.α * q.H0)), mul_pos hsz hpos]

/-- The real-variable core of the bound by `F`: if `N² = c² + 1 / (√t z)²` with `0 < z ≤ 1`, then
`1 / N ≤ X / √(1 + X²)` for `X = √t / √(1 + (t c² - t))`, i.e. `arcsin (1 / N) ≤ arctan X`. -/
theorem F_bound_real {c t z N X : ℝ} (ht : 0 < t) (ht1 : t < 1) (hz : 0 < z) (hz1 : z ≤ 1)
    (hN : N ^ 2 = c ^ 2 + 1 / (√t * z) ^ 2) (hN0 : 0 < N)
    (hX : X = √t / √(1 + (t * c ^ 2 - t))) :
    1 / N ≤ X / √(1 + X ^ 2) := by
  have hs : 0 < √t := Real.sqrt_pos.mpr ht
  have hs2 : (√t) ^ 2 = t := Real.sq_sqrt ht.le
  have hK : 0 < 1 + (t * c ^ 2 - t) := by nlinarith [mul_nonneg ht.le (sq_nonneg c)]
  have hX0 : 0 ≤ X := by rw [hX]; exact div_nonneg hs.le (Real.sqrt_nonneg _)
  have hX2 : X ^ 2 = t / (1 + (t * c ^ 2 - t)) := by
    rw [hX, div_pow, hs2, Real.sq_sqrt hK.le]
  have hXK : X ^ 2 * (1 + (t * c ^ 2 - t)) = t := by
    rw [hX2, div_mul_cancel₀ _ hK.ne']
  have h1X : 0 < 1 + X ^ 2 := by positivity
  have hz2 : z ^ 2 ≤ 1 := by nlinarith
  have htz : 0 < t * z ^ 2 := by positivity
  have hden1 : 0 < t * z ^ 2 * c ^ 2 + 1 := by positivity
  have hden2 : 0 < 1 + t * c ^ 2 := by positivity
  have eL : (1 / N) ^ 2 = t * z ^ 2 / (t * z ^ 2 * c ^ 2 + 1) := by
    have hinv : t * z ^ 2 * (1 / (t * z ^ 2)) = 1 := mul_one_div_cancel htz.ne'
    rw [div_pow, one_pow, div_eq_div_iff (pow_pos hN0 2).ne' hden1.ne', hN, mul_pow, hs2]
    linear_combination (-1 : ℝ) * hinv
  have eR : (X / √(1 + X ^ 2)) ^ 2 = t / (1 + t * c ^ 2) := by
    rw [div_pow, Real.sq_sqrt h1X.le, div_eq_div_iff h1X.ne' hden2.ne']
    linear_combination hXK
  have hsq : (1 / N) ^ 2 ≤ (X / √(1 + X ^ 2)) ^ 2 := by
    rw [eL, eR, div_le_div_iff₀ hden1 hden2]
    nlinarith [mul_le_mul_of_nonneg_left hz2 ht.le]
  exact (sq_le_sq₀ (by positivity) (div_nonneg hX0 (Real.sqrt_nonneg _))).mp hsq

/-- A horizontal wall with cosine `z ≤ 1` has half-width at most `F`. -/
theorem width_le_F (q : Params) (h : Fin 3) (ht : 0 < q.t) (ht1 : q.t < 1) (hz : 0 < q.z h)
    (hz1 : q.z h ≤ 1) :
    arcsin (1 / ‖q.horizPole h‖) ≤ arctan (q.s / √(1 + (q.t * (q.α * q.H0) ^ 2 - q.t))) := by
  have hsz : 0 < q.s * q.z h := mul_pos (Real.sqrt_pos.mpr ht) hz
  rw [arctan_eq_arcsin]
  exact arcsin_le_arcsin (F_bound_real ht ht1 hz hz1 (norm_sq_horizPole q h)
    (norm_horizPole_pos q h hsz) rfl)

theorem t_lt_one (p : Params) (hp : p.Admissible) : p.t < 1 := by
  have h := hp.t_le
  have hα := hp.α_pos
  unfold Params.tm at h
  have : (1 - 2 * p.α) / (1 + 2 * p.α) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  linarith

/-! ## Averaging the three horizontal inequalities -/

/-- With the weights `s z_h sin A_h`, the three horizontal weak inequalities of a sign negative on
all horizontal walls add up to `1 ≤ α H₀ x₀`. -/
theorem horiz_avg (q : Params) (hsum : q.A 0 + q.A 1 + q.A 2 = π) (hs : 0 < q.s)
    (hA0 : ∀ h, 0 < q.A h) (hA1 : ∀ h, q.A h < π / 2) (x : Vec 4)
    (hx : ∀ h, 1 ≤ -⟪q.horizPole h, x⟫) : 1 ≤ q.α * q.H0 * x 0 := by
  have hz : ∀ h, 0 < q.z h := fun h =>
    cos_pos_of_mem_Ioo ⟨by linarith [hA0 h, pi_pos], hA1 h⟩
  have hsn : ∀ h, 0 < sin (q.A h) := fun h =>
    sin_pos_of_pos_of_lt_pi (hA0 h) (by linarith [hA1 h, pi_pos])
  have hw : ∀ h, 0 < q.s * q.z h * sin (q.A h) := fun h =>
    mul_pos (mul_pos hs (hz h)) (hsn h)
  have key : ∀ h, q.s * q.z h * sin (q.A h) * (-⟪q.horizPole h, x⟫) =
      q.s * q.z h * sin (q.A h) * (q.α * q.H0 * x 0) -
        sin (q.A h) * (q.n₁ h * x 2 + q.n₂ h * x 3) := by
    intro h
    have hinv : q.s * q.z h * (q.s * q.z h)⁻¹ = 1 := mul_inv_cancel₀ (mul_pos hs (hz h)).ne'
    rw [inner_horizPole]
    linear_combination (-(sin (q.A h) * (q.n₁ h * x 2 + q.n₂ h * x 3))) * hinv
  have hsin : sin (q.A 0) = sin (q.A 1) * cos (q.A 2) + cos (q.A 1) * sin (q.A 2) := by
    rw [← sin_add, show q.A 1 + q.A 2 = π - q.A 0 by linarith, sin_pi_sub]
  have i0 := mul_le_mul_of_nonneg_left (hx 0) (hw 0).le
  have i1 := mul_le_mul_of_nonneg_left (hx 1) (hw 1).le
  have i2 := mul_le_mul_of_nonneg_left (hx 2) (hw 2).le
  rw [key] at i0 i1 i2
  rw [n₁_zero, n₂_zero] at i0
  rw [n₁_one, n₂_one] at i1
  rw [n₁_two, n₂_two] at i2
  have hW : 0 < q.s * q.z 0 * sin (q.A 0) + q.s * q.z 1 * sin (q.A 1) +
      q.s * q.z 2 * sin (q.A 2) := by
    linarith [hw 0, hw 1, hw 2]
  have e2 : sin (q.A 0) * x 2 =
      (sin (q.A 1) * cos (q.A 2) + cos (q.A 1) * sin (q.A 2)) * x 2 := by rw [hsin]
  have hsum3 : (q.s * q.z 0 * sin (q.A 0) + q.s * q.z 1 * sin (q.A 1) +
      q.s * q.z 2 * sin (q.A 2)) * 1 ≤ (q.s * q.z 0 * sin (q.A 0) + q.s * q.z 1 * sin (q.A 1) +
      q.s * q.z 2 * sin (q.A 2)) * (q.α * q.H0 * x 0) := by
    linarith
  exact le_of_mul_le_mul_left hsum3 hW

/-! ## Figure 2: `α = 1/6`, `t = 1/2` -/

/-- The parameters of Figure 2. -/
abbrev fig (A : Fin 3 → ℝ) : Params := ⟨1 / 6, 1 / 2, A⟩

theorem fig_tm (A : Fin 3 → ℝ) : (fig A).tm = 1 / 2 := by
  norm_num [Params.tm, fig]

theorem fig_not_le_tj (A : Fin 3 → ℝ) : ¬ (fig A).t ≤ (fig A).tj := by
  norm_num [Params.tj, Params.e, fig]

theorem fig_H0 (A : Fin 3 → ℝ) : (fig A).H0 = 6 := by
  have h : (fig A).invH0sq = (1 / 6) ^ 2 := by
    rw [Params.invH0sq, ite_eq_right (fig_not_le_tj A)]
  rw [Params.H0, h, Real.sqrt_sq (by norm_num)]
  norm_num

theorem fig_δ (A : Fin 3 → ℝ) : (fig A).δ = 0 := by
  rw [Params.δ, ite_eq_right (fig_not_le_tj A)]
  norm_num [fig]

theorem fig_c (A : Fin 3 → ℝ) : (fig A).α * (fig A).H0 = 1 := by
  rw [fig_H0]
  norm_num [fig]

theorem fig_v0_zero (A : Fin 3 → ℝ) : (fig A).scaledPole 0 0 = 3 := by
  show (1 / 2 + (fig A).δ) * (fig A).H0 = 3
  rw [fig_δ, fig_H0]
  norm_num

theorem fig_v1_zero (A : Fin 3 → ℝ) : (fig A).scaledPole 1 0 = 3 := by
  show (1 / 2 - (fig A).δ) * (fig A).H0 = 3
  rw [fig_δ, fig_H0]
  norm_num

theorem fin5_cases (i : Fin 5) : i = 0 ∨ i = 1 ∨ ∃ h : Fin 3, i = hw h := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr ⟨0, rfl⟩)
  · exact Or.inr (Or.inr ⟨1, rfl⟩)
  · exact Or.inr (Or.inr ⟨2, rfl⟩)

theorem fig_hv (A : Fin 3 → ℝ) (i : Fin 5) : 1 ≤ ‖(fig A).scaledPole i‖ := by
  apply one_le_norm_of
  rcases fin5_cases i with rfl | rfl | ⟨h, rfl⟩
  · rw [fig_v0_zero]
    norm_num
  · rw [fig_v1_zero]
    norm_num
  · rw [scaledPole_hw, horizPole_apply_zero, fig_c]
    norm_num

/-! ## Weak inequalities in scaled form -/

theorem sin_width (q : Params) (i : Fin 5) (hv : 1 ≤ ‖q.scaledPole i‖) :
    sin (q.width i) = 1 / ‖q.scaledPole i‖ := by
  have hpos : 0 < ‖q.scaledPole i‖ := by linarith
  rw [Params.width]
  apply sin_arcsin
  · have : 0 ≤ 1 / ‖q.scaledPole i‖ := by positivity
    linarith
  · rw [div_le_one hpos]
    exact hv

/-- A weak wall inequality `sin β_i ≤ ε_i ⟪u_i, x⟫` is `1 ≤ ε_i ⟪v_i, x⟫` for the scaled pole. -/
theorem weak_wall_iff (q : Params) (e : Signs 5) (i : Fin 5) (x : Vec 4)
    (hv : 1 ≤ ‖q.scaledPole i‖) :
    sin (q.width i) ≤ ⟪oriented q.pole e i, x⟫ ↔
      1 ≤ (if e i then ⟪q.scaledPole i, x⟫ else -⟪q.scaledPole i, x⟫) := by
  have hpos : 0 < ‖q.scaledPole i‖ := by linarith
  rw [sin_width q i hv, one_div]
  unfold oriented Params.pole
  split_ifs
  · rw [real_inner_smul_left]
    exact le_mul_iff_one_le_right (inv_pos.mpr hpos)
  · rw [inner_neg_left, real_inner_smul_left, ← mul_neg]
    exact le_mul_iff_one_le_right (inv_pos.mpr hpos)

theorem minusOn_zero : minusOn ({2, 3, 4} : Finset (Fin 5)) 0 = true := by decide
theorem minusOn_one : minusOn ({2, 3, 4} : Finset (Fin 5)) 1 = true := by decide
theorem minusOn_hw (h : Fin 3) : minusOn ({2, 3, 4} : Finset (Fin 5)) (hw h) = false := by
  fin_cases h <;> decide

theorem mem_fig_weakCell (A : Fin 3 → ℝ) (x : Vec 4) :
    x ∈ weakCell (fig A).pole (fig A).width (minusOn {2, 3, 4}) ↔
      ‖x‖ = 1 ∧ 1 ≤ ⟪(fig A).scaledPole 0, x⟫ ∧ 1 ≤ ⟪(fig A).scaledPole 1, x⟫ ∧
        ∀ h : Fin 3, 1 ≤ -⟪(fig A).horizPole h, x⟫ := by
  have hv := fig_hv A
  rw [weakCell, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hx, hall⟩
    refine ⟨hx, ?_, ?_, fun h => ?_⟩
    · have := (weak_wall_iff _ _ 0 x (hv 0)).mp (hall 0)
      rwa [minusOn_zero, ite_eq_left rfl] at this
    · have := (weak_wall_iff _ _ 1 x (hv 1)).mp (hall 1)
      rwa [minusOn_one, ite_eq_left rfl] at this
    · have := (weak_wall_iff _ _ (hw h) x (hv (hw h))).mp (hall (hw h))
      rwa [minusOn_hw, ite_eq_right Bool.false_ne_true, scaledPole_hw] at this
  · rintro ⟨hx, h0, h1, hh⟩
    refine ⟨hx, fun i => ?_⟩
    rw [weak_wall_iff _ _ i x (hv i)]
    rcases fin5_cases i with rfl | rfl | ⟨h, rfl⟩
    · rw [minusOn_zero, ite_eq_left rfl]
      exact h0
    · rw [minusOn_one, ite_eq_left rfl]
      exact h1
    · rw [minusOn_hw, ite_eq_right Bool.false_ne_true, scaledPole_hw]
      exact hh h

/-- The weak cell of Figure 2's tenth contact is the single point `e₀`. -/
theorem fig_weakCell (A : Fin 3 → ℝ) (hp : (fig A).Admissible) :
    weakCell (fig A).pole (fig A).width (minusOn {2, 3, 4}) = {e₀} := by
  apply Set.eq_singleton_iff_unique_mem.mpr
  constructor
  · rw [mem_fig_weakCell]
    refine ⟨norm_e₀, ?_, ?_, fun h => ?_⟩
    · rw [inner_e₀, fig_v0_zero]
      norm_num
    · rw [inner_e₀, fig_v1_zero]
      norm_num
    · rw [inner_e₀, horizPole_apply_zero, fig_c]
      norm_num
  · intro x hx
    rw [mem_fig_weakCell] at hx
    obtain ⟨hxn, -, -, hh⟩ := hx
    have hs : 0 < (fig A).s := Real.sqrt_pos.mpr hp.t_pos
    have h0 := horiz_avg (fig A) hp.A_sum hs hp.A_pos hp.A_lt x hh
    rw [fig_c, one_mul] at h0
    have hn := norm_sq_vec4 x
    rw [hxn] at hn
    have hx0 : x 0 = 1 := by
      nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
    have hrest : x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = 0 := by
      rw [hx0] at hn
      linarith
    have hx1 : x 1 = 0 := by
      have : x 1 ^ 2 = 0 := by linarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
      exact (pow_eq_zero_iff two_ne_zero).mp this
    have hx2 : x 2 = 0 := by
      have : x 2 ^ 2 = 0 := by linarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
      exact (pow_eq_zero_iff two_ne_zero).mp this
    have hx3 : x 3 = 0 := by
      have : x 3 ^ 2 = 0 := by linarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
      exact (pow_eq_zero_iff two_ne_zero).mp this
    apply PiLp.ext
    intro i
    fin_cases i
    · exact hx0
    · exact hx1
    · exact hx2
    · exact hx3

end FamilyFacts

open FamilyFacts in
/-- Section 3, opening: the infimum of the horizontal half-width sum over acute triangles is `F`. -/
theorem horizontal_sum_inf_proved (p : Params) (hp : p.Admissible) (ε : ℝ) (hε : 0 < ε) :
    ∃ A : Fin 3 → ℝ, (∀ h, 0 < A h) ∧ (∀ h, A h < π / 2) ∧ A 0 + A 1 + A 2 = π ∧
      ∑ h, Params.width ⟨p.α, p.t, A⟩ (hw h) <
        arctan (p.s / √(1 + (p.t * (p.α * p.H0) ^ 2 - p.t))) + ε := by
  obtain ⟨θ, hθ0, hθ1, hθε⟩ : ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 2 ∧ θ ≤ ε / 2 :=
    ⟨min (ε / 2) (1 / 2), lt_min (by linarith) (by norm_num), min_le_right _ _, min_le_left _ _⟩
  have hpi : (1 : ℝ) ≤ π / 2 := one_le_pi_div_two
  refine ⟨![θ, π / 2 - θ / 2, π / 2 - θ / 2], ?_, ?_, ?_, ?_⟩
  · intro h
    fin_cases h
    · show 0 < θ
      exact hθ0
    · show 0 < π / 2 - θ / 2
      linarith
    · show 0 < π / 2 - θ / 2
      linarith
  · intro h
    fin_cases h
    · show θ < π / 2
      linarith
    · show π / 2 - θ / 2 < π / 2
      linarith
    · show π / 2 - θ / 2 < π / 2
      linarith
  · show θ + (π / 2 - θ / 2) + (π / 2 - θ / 2) = π
    ring
  · have ht : 0 < p.t := hp.t_pos
    have ht1 : p.t < 1 := t_lt_one p hp
    set q : Params := ⟨p.α, p.t, ![θ, π / 2 - θ / 2, π / 2 - θ / 2]⟩ with hq
    have hz0 : q.z 0 = cos θ := rfl
    have hz1 : q.z 1 = sin (θ / 2) := by
      show cos (π / 2 - θ / 2) = _
      rw [cos_pi_div_two_sub]
    have hz2 : q.z 2 = sin (θ / 2) := by
      show cos (π / 2 - θ / 2) = _
      rw [cos_pi_div_two_sub]
    have hcos0 : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hsin : 0 < sin (θ / 2) :=
      sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
    have hs : 0 < q.s := Real.sqrt_pos.mpr ht
    have hs1 : q.s ≤ 1 := Real.sqrt_le_one.mpr ht1.le
    have w0 : q.width (hw 0) ≤ arctan (p.s / √(1 + (p.t * (p.α * p.H0) ^ 2 - p.t))) := by
      rw [width_hw]
      exact width_le_F q 0 ht ht1 (by rw [hz0]; exact hcos0) (by rw [hz0]; exact cos_le_one θ)
    have wk : ∀ k : Fin 3, q.z k = sin (θ / 2) → q.width (hw k) ≤ θ / 2 := by
      intro k hk
      rw [width_hw]
      have hsz : 0 < q.s * q.z k := by rw [hk]; exact mul_pos hs hsin
      calc arcsin (1 / ‖q.horizPole k‖) ≤ arcsin (sin (θ / 2)) := by
            apply arcsin_le_arcsin
            calc 1 / ‖q.horizPole k‖ ≤ q.s * q.z k := inv_norm_horizPole_le q k hsz
              _ ≤ q.z k := mul_le_of_le_one_left (by rw [hk]; exact hsin.le) hs1
              _ = sin (θ / 2) := hk
        _ = θ / 2 := arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])
    rw [Fin.sum_univ_three]
    have w1 := wk 1 hz1
    have w2 := wk 2 hz2
    linarith

open FamilyFacts in
/-- Figure 2: for `α = 1/6`, `t = t_m = 1/2` the tenth contact is the single point with
distinguished scaled readings `(3, 3)` and zero horizontal component. -/
theorem figure2_tenth_proved (A : Fin 3 → ℝ) (hp : Params.Admissible ⟨1 / 6, 1 / 2, A⟩) :
    (⟨1 / 6, 1 / 2, A⟩ : Params).tm = 1 / 2 ∧
    ∃ x : Vec 4, weakCell (Params.pole ⟨1 / 6, 1 / 2, A⟩) (Params.width ⟨1 / 6, 1 / 2, A⟩)
        (minusOn {2, 3, 4}) = {x} ∧
      ⟪Params.scaledPole ⟨1 / 6, 1 / 2, A⟩ 0, x⟫ = 3 ∧
      ⟪Params.scaledPole ⟨1 / 6, 1 / 2, A⟩ 1, x⟫ = 3 ∧ x 2 = 0 ∧ x 3 = 0 :=
  ⟨fig_tm A, e₀, fig_weakCell A hp, by rw [inner_e₀]; exact fig_v0_zero A,
    by rw [inner_e₀]; exact fig_v1_zero A, rfl, rfl⟩

end FiveZones
