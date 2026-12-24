/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Equal.Reduction
public import FiveZones.Family

/-! # Section 4.1: the two centers

For three distinct horizontal walls `h, j, k` and numbers `λ, P, Q` we place the scaled center
`ξ = λ (b, -H) + s (P (-n_h) + Q w)`, where `(b, -H)` are the distinguished coordinates of `v₂`
and `w = (n_j + z_k n_h) / sin A_k` is the unit vector perpendicular to `n_h` with `n_j · w > 0`.
Its five scaled readings and its norm are computed exactly, and the scaled ball test then gives a
ball in the cell `onlyPos j`. -/

@[expose] public section
noncomputable section
namespace FiveZones
namespace Equal

open Real SphericalZones InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

theorem inner_vec4 (a0 a1 a2 a3 b0 b1 b2 b3 : ℝ) :
    ⟪(!₂[a0, a1, a2, a3] : Vec 4), !₂[b0, b1, b2, b3]⟫ =
      a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_succ]
  ring

theorem norm_sq_vec4 (a0 a1 a2 a3 : ℝ) :
    ‖(!₂[a0, a1, a2, a3] : Vec 4)‖ ^ 2 = a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_vec4]
  ring

/-- The longitudinal coefficients `a = (1/2 + δ) H₀`, `b = (1/2 - δ) H₀` of `v₁, v₂`. -/
def ca (p : Params) : ℝ := (1 / 2 + p.δ) * p.H0
def cb (p : Params) : ℝ := (1 / 2 - p.δ) * p.H0

/-- `n_i · n_l`. -/
def pdot (p : Params) (i l : Fin 3) : ℝ := p.n₁ i * p.n₁ l + p.n₂ i * p.n₂ l

/-- The scaled center. -/
def center (p : Params) (h j k : Fin 3) (lam P Q : ℝ) : Vec 4 :=
  !₂[lam * cb p, -(lam * p.H),
    p.s * (-(P * p.n₁ h) + Q * ((p.n₁ j + p.z k * p.n₁ h) / sin (p.A k))),
    p.s * (-(P * p.n₂ h) + Q * ((p.n₂ j + p.z k * p.n₂ h) / sin (p.A k)))]

theorem scaledPole_zero (p : Params) : p.scaledPole 0 = !₂[ca p, p.H, 0, 0] := rfl
theorem scaledPole_one (p : Params) : p.scaledPole 1 = !₂[cb p, -p.H, 0, 0] := rfl
theorem scaledPole_hw (p : Params) (i : Fin 3) : p.scaledPole (hw i) = p.horizPole i := by
  fin_cases i <;> rfl

theorem norm_sq_scaledPole_zero (p : Params) : ‖p.scaledPole 0‖ ^ 2 = ca p ^ 2 + p.H ^ 2 := by
  rw [scaledPole_zero, norm_sq_vec4]; ring

theorem norm_sq_scaledPole_one (p : Params) : ‖p.scaledPole 1‖ ^ 2 = cb p ^ 2 + p.H ^ 2 := by
  rw [scaledPole_one, norm_sq_vec4]; ring

theorem norm_sq_horizPole (p : Params) (i : Fin 3) (hn : pdot p i i = 1) :
    ‖p.horizPole i‖ ^ 2 = (p.α * p.H0) ^ 2 + 1 / (p.s * p.z i) ^ 2 := by
  rw [Params.horizPole, norm_sq_vec4]
  have h2 : (p.n₁ i / (p.s * p.z i)) ^ 2 + (p.n₂ i / (p.s * p.z i)) ^ 2 =
      1 / (p.s * p.z i) ^ 2 := by
    rw [div_pow, div_pow, ← add_div]
    congr 1
    unfold pdot at hn
    linear_combination hn
  linear_combination h2

section Readings

variable (p : Params) (h j k : Fin 3) (lam P Q : ℝ)

theorem inner_zero_center : ⟪p.scaledPole 0, center p h j k lam P Q⟫ =
    lam * (ca p * cb p - p.H ^ 2) := by
  rw [scaledPole_zero, center, inner_vec4]; ring

theorem inner_one_center : ⟪p.scaledPole 1, center p h j k lam P Q⟫ =
    lam * (cb p ^ 2 + p.H ^ 2) := by
  rw [scaledPole_one, center, inner_vec4]; ring

theorem inner_horiz_center (i : Fin 3) (hs : p.s ≠ 0) (hz : p.z i ≠ 0) :
    ⟪p.horizPole i, center p h j k lam P Q⟫ =
      -(p.α * p.H0 * (lam * cb p)) +
        (-(P * pdot p i h) + Q * ((pdot p i j + p.z k * pdot p i h) / sin (p.A k))) / p.z i := by
  rw [Params.horizPole, center, inner_vec4, pdot, pdot]
  field_simp
  ring

theorem norm_sq_center (hs : p.s ≠ 0) (hσ : sin (p.A k) ≠ 0) (hhh : pdot p h h = 1)
    (hjj : pdot p j j = 1) (hjh : pdot p j h = -p.z k) (hσk : sin (p.A k) ^ 2 = 1 - p.z k ^ 2) :
    ‖center p h j k lam P Q‖ ^ 2 = lam ^ 2 * (cb p ^ 2 + p.H ^ 2) + p.s ^ 2 * (P ^ 2 + Q ^ 2) := by
  rw [center, norm_sq_vec4]
  unfold pdot at hhh hjj hjh
  set m₁ := (p.n₁ j + p.z k * p.n₁ h) / sin (p.A k) with hm₁
  set m₂ := (p.n₂ j + p.z k * p.n₂ h) / sin (p.A k) with hm₂
  have e0 : p.n₁ h * m₁ + p.n₂ h * m₂ = 0 := by
    rw [hm₁, hm₂]
    field_simp
    have hhj : p.n₁ h * p.n₁ j + p.n₂ h * p.n₂ j = -p.z k := by linear_combination hjh
    linear_combination hhj + p.z k * hhh
  have e1 : m₁ ^ 2 + m₂ ^ 2 = 1 := by
    rw [hm₁, hm₂]
    field_simp
    linear_combination hjj + 2 * p.z k * hjh + p.z k ^ 2 * hhh - hσk
  have : (-(P * p.n₁ h) + Q * m₁) ^ 2 + (-(P * p.n₂ h) + Q * m₂) ^ 2 = P ^ 2 + Q ^ 2 := by
    linear_combination P ^ 2 * hhh - 2 * P * Q * e0 + Q ^ 2 * e1
  linear_combination p.s ^ 2 * this

end Readings

/-- Every wall index is one of `0, 1, hw h, hw j, hw k` for distinct `h, j, k`. -/
theorem fin5_cover : ∀ h j k : Fin 3, h ≠ j → h ≠ k → j ≠ k →
    ∀ i : Fin 5, i = 0 ∨ i = 1 ∨ i = hw h ∨ i = hw j ∨ i = hw k := by
  decide

theorem onlyPos_zero (j : Fin 3) : onlyPos j 0 = true := by simp [onlyPos]
theorem onlyPos_one (j : Fin 3) : onlyPos j 1 = true := by simp [onlyPos]
theorem onlyPos_self (j : Fin 3) : onlyPos j (hw j) = true := by simp [onlyPos]
theorem onlyPos_other : ∀ j i : Fin 3, i ≠ j → onlyPos j (hw i) = false := by
  decide

/-- The angular data of an ordered triple of distinct horizontal walls. -/
structure Triple (p : Params) (h j k : Fin 3) : Prop where
  hj : h ≠ j
  hk : h ≠ k
  jk : j ≠ k
  dhh : pdot p h h = 1
  djj : pdot p j j = 1
  dkk : pdot p k k = 1
  djh : pdot p j h = -p.z k
  dkh : pdot p k h = -p.z j
  dkj : pdot p k j = -p.z h
  σj : sin (p.A j) ^ 2 = 1 - p.z j ^ 2
  σk : sin (p.A k) ^ 2 = 1 - p.z k ^ 2
  prod : p.z h + p.z j * p.z k = sin (p.A j) * sin (p.A k)

/-- The scalar readings at the center, for the cell `onlyPos j`. -/
theorem readings (p : Params) {h j k : Fin 3} (T : Triple p h j k) (hs : p.s ≠ 0)
    (hz : ∀ i, p.z i ≠ 0) (hσ : sin (p.A k) ≠ 0) (lam P Q : ℝ) :
    ⟪p.scaledPole (hw h), center p h j k lam P Q⟫ = -(p.α * p.H0 * (lam * cb p)) - P / p.z h ∧
    ⟪p.scaledPole (hw j), center p h j k lam P Q⟫ =
      -(p.α * p.H0 * (lam * cb p)) + (P * p.z k + Q * sin (p.A k)) / p.z j ∧
    ⟪p.scaledPole (hw k), center p h j k lam P Q⟫ =
      -(p.α * p.H0 * (lam * cb p)) + (P * p.z j - Q * sin (p.A j)) / p.z k := by
  have hzh := hz h
  have hzj := hz j
  have hzk := hz k
  simp only [scaledPole_hw]
  refine ⟨?_, ?_, ?_⟩
  · rw [inner_horiz_center p h j k lam P Q h hs (hz h), T.dhh]
    have hjh' : pdot p h j = -p.z k := by rw [← T.djh]; unfold pdot; ring
    rw [hjh']
    field_simp
    ring
  · rw [inner_horiz_center p h j k lam P Q j hs (hz j), T.djh, T.djj]
    have e : (1 + p.z k * -p.z k) / sin (p.A k) = sin (p.A k) := by
      rw [show 1 + p.z k * -p.z k = sin (p.A k) ^ 2 by linear_combination -T.σk]
      rw [sq, mul_div_assoc, div_self hσ, mul_one]
    rw [e]
    ring
  · rw [inner_horiz_center p h j k lam P Q k hs (hz k), T.dkh, T.dkj]
    have e : (-p.z h + p.z k * -p.z j) / sin (p.A k) = -sin (p.A j) := by
      rw [show -p.z h + p.z k * -p.z j = -(sin (p.A j) * sin (p.A k)) by
        linear_combination -T.prod]
      rw [neg_div, mul_div_assoc, div_self hσ, mul_one]
    rw [e]
    ring

/-- **The center fits.** Scalar conditions at the center `center p h j k λ P Q` give a ball of
radius `arctan ρ` in the cell `onlyPos j`. Here `c i = √(|v_i|² - 1) = cot β_i`. -/
theorem fits_center (p : Params) {h j k : Fin 3} (T : Triple p h j k) (hs : p.s ≠ 0)
    (hz : ∀ i, p.z i ≠ 0) (hσ : sin (p.A k) ≠ 0)
    (hv : ∀ i, 1 < ‖p.scaledPole i‖) (ρ lam P Q : ℝ) (hρ : 0 ≤ ρ)
    (hρc : ∀ i, ρ ≤ √(‖p.scaledPole i‖ ^ 2 - 1))
    (h0 : 1 + ρ * √(‖p.scaledPole 0‖ ^ 2 - 1) ≤ lam * (ca p * cb p - p.H ^ 2))
    (h1 : 1 + ρ * √(‖p.scaledPole 1‖ ^ 2 - 1) ≤ lam * (cb p ^ 2 + p.H ^ 2))
    (hh : 1 + ρ * √(‖p.scaledPole (hw h)‖ ^ 2 - 1) ≤ p.α * p.H0 * (lam * cb p) + P / p.z h)
    (hj : 1 + ρ * √(‖p.scaledPole (hw j)‖ ^ 2 - 1) ≤
      -(p.α * p.H0 * (lam * cb p)) + (P * p.z k + Q * sin (p.A k)) / p.z j)
    (hk : 1 + ρ * √(‖p.scaledPole (hw k)‖ ^ 2 - 1) ≤
      p.α * p.H0 * (lam * cb p) - (P * p.z j - Q * sin (p.A j)) / p.z k)
    (hn : lam ^ 2 * (cb p ^ 2 + p.H ^ 2) + p.s ^ 2 * (P ^ 2 + Q ^ 2) ≤ 1 + ρ ^ 2) :
    ∃ x, Fits p.pole p.width (onlyPos j) x (arctan ρ) := by
  have hξ0 : center p h j k lam P Q ≠ 0 := by
    intro h0'
    have h1' := inner_one_center p h j k lam P Q
    rw [h0', inner_zero_right] at h1'
    have hc : 0 ≤ ρ * √(‖p.scaledPole 1‖ ^ 2 - 1) := mul_nonneg hρ (Real.sqrt_nonneg _)
    linarith
  have hnorm : ‖center p h j k lam P Q‖ ^ 2 ≤ 1 + ρ ^ 2 := by
    rw [norm_sq_center p h j k lam P Q hs hσ T.dhh T.djj T.djh T.σk]
    exact hn
  obtain ⟨rh, rj, rk⟩ := readings p T hs hz hσ lam P Q
  refine ⟨_, fits_of_scaled p.scaledPole (onlyPos j) ρ _ hv hρ hρc hξ0 hnorm ?_⟩
  intro i
  rcases fin5_cover h j k T.hj T.hk T.jk i with rfl | rfl | rfl | rfl | rfl
  · unfold oriented
    rw [if_pos (onlyPos_zero j), inner_zero_center]
    exact h0
  · unfold oriented
    rw [if_pos (onlyPos_one j), inner_one_center]
    exact h1
  · unfold oriented
    rw [if_neg (by simp [onlyPos_other j h T.hj]), inner_neg_left, rh]
    linarith
  · unfold oriented
    rw [if_pos (onlyPos_self j), rj]
    exact hj
  · unfold oriented
    rw [if_neg (by simp [onlyPos_other j k (Ne.symm T.jk)]), inner_neg_left, rk]
    linarith

end Equal
end FiveZones
