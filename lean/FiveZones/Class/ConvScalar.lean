/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Family
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Scalar facts for the converse of Proposition 2.2

Pure real algebra on the two branches of (2.2), and the trigonometry of the reference triangle.

* `Scal α t δ κ`: the facts used by the sign certificates. With `b = 1 + 2α`, `e = 1 - 2α`:
  the section equation `4κ + 4δ²(1-t) + b²t = 1`, `δ ≥ 0`, `αt ≤ (1/2 - δ)(1-t)` (the section
  coefficients are nonnegative), and the tenth contact: a split `τ₀` with `G = ατ₀ - (1/2 - δ) ≥ 0`,
  `κ + (1-t)G² = α²` and `G = 0` (interior branch) or `τ₀ = 1` (clipped branch).
* `Corner p h j k`: for `{h, j, k} = {0, 1, 2}` the angle-sum identities and the Gram matrix
  `n_j · n_k = -z_h` of the side normals. -/

@[expose] public section
noncomputable section
namespace FiveZones.Class

open Real FiveZones

/-- The scalar facts of an admissible parameter used by the sign certificates. -/
structure Scal (α t δ κ : ℝ) : Prop where
  α_pos : 0 < α
  α_lt : α < 1 / 2
  t_pos : 0 < t
  bt : (1 + 2 * α) * t ≤ 1 - 2 * α
  κ_pos : 0 < κ
  sec : 4 * κ + 4 * δ ^ 2 * (1 - t) + (1 + 2 * α) ^ 2 * t = 1
  δ_nonneg : 0 ≤ δ
  M : α * t ≤ (1 / 2 - δ) * (1 - t)
  tenth : ∃ τ₀ G : ℝ, G = α * τ₀ - (1 / 2 - δ) ∧ 1 ≤ τ₀ ∧ α * (τ₀ + 1) ≤ 1 ∧ 0 ≤ G ∧
    (1 - t) * G ≤ α ∧ κ + (1 - t) * G ^ 2 = α ^ 2 ∧ (G = 0 ∨ τ₀ = 1)

theorem Scal.t_lt_one {α t δ κ : ℝ} (h : Scal α t δ κ) : t < 1 := by
  have := h.bt; have := h.α_pos
  nlinarith

/-! ## The clipped branch -/

theorem clip_sec {α t e L : ℝ} (he : e = 1 - 2 * α) (hL : L = 1 - t) (he0 : e ≠ 0) (hL0 : L ≠ 0) :
    4 * (α ^ 2 * t * (e * (4 - e) - 4 * t) / (e ^ 2 * L)) +
      4 * (1 / 2 - α * (1 + 2 * α) * t / (e * L)) ^ 2 * L + (1 + 2 * α) ^ 2 * t = 1 := by
  field_simp
  subst he hL
  ring

theorem clip_tenth {α t e L : ℝ} (he : e = 1 - 2 * α) (hL : L = 1 - t) (he0 : e ≠ 0) (hL0 : L ≠ 0) :
    α ^ 2 * t * (e * (4 - e) - 4 * t) / (e ^ 2 * L) +
      L * (α - α * (1 + 2 * α) * t / (e * L)) ^ 2 = α ^ 2 := by
  field_simp
  subst he hL
  ring

theorem scal_clip {α t e L δ κ : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2) (ht : 0 < t)
    (he : e = 1 - 2 * α) (hL : L = 1 - t) (htj : t ≤ e / 2)
    (hκ : κ = α ^ 2 * t * (e * (4 - e) - 4 * t) / (e ^ 2 * L))
    (hδ : δ = 1 / 2 - α * (1 + 2 * α) * t / (e * L)) : Scal α t δ κ := by
  have he0 : 0 < e := by rw [he]; linarith
  have hL0 : 0 < L := by rw [hL]; linarith
  have heL : 0 < e * L := mul_pos he0 hL0
  -- `q = (1/2 - δ)`, with `q e L = α b t`
  obtain ⟨q, hq⟩ : ∃ q, q = α * (1 + 2 * α) * t / (e * L) := ⟨_, rfl⟩
  have hqe : q * (e * L) = α * (1 + 2 * α) * t := by rw [hq]; field_simp
  have hδq : δ = 1 / 2 - q := by rw [hδ, hq]
  have hb : 1 + 2 * α = 2 - e := by rw [he]; ring
  have hLt : L = 1 - t := hL
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  -- `b t ≤ e L`, i.e. `2t ≤ e`
  have hbt : (1 + 2 * α) * t ≤ e * L := by rw [hb, hLt]; nlinarith
  have hqα : q ≤ α := by
    have h1 : q * (e * L) ≤ α * (e * L) := by
      rw [hqe]; nlinarith [mul_le_mul_of_nonneg_left hbt hα.le]
    exact le_of_mul_le_mul_right h1 heL
  have he1 : e < 1 := by rw [he]; linarith
  refine ⟨hα, hα2, ht, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · nlinarith [mul_nonneg (show 0 ≤ 2 - e by linarith) (show 0 ≤ e / 2 - t by linarith)]
  · rw [hκ]
    have hC : 0 < e * (4 - e) - 4 * t := by
      nlinarith [mul_pos he0 (show 0 < 2 - e by linarith)]
    exact div_pos (mul_pos (mul_pos (pow_pos hα 2) ht) hC) (mul_pos (pow_pos he0 2) hL0)
  · rw [hκ, hδ, ← hL]
    exact clip_sec he hL he0.ne' hL0.ne'
  · rw [hδq]
    -- `2 α b t ≤ e L`: from `t ≤ e/2` and `2αb + e = 1 + 4α² ≤ 2`
    have h1 : q * (e * L) ≤ 1 / 2 * (e * L) := by
      rw [hqe, hLt, he]
      rw [he] at htj
      nlinarith [mul_nonneg ht.le (show 0 ≤ 1 - 4 * α ^ 2 by nlinarith)]
    linarith [le_of_mul_le_mul_right h1 heL]
  · rw [hδq, ← hLt]
    -- `α t ≤ q L` since `q L = α b t / e` and `e ≤ b`
    have h1 : α * t * e ≤ q * L * e := by
      have : q * L * e = α * (1 + 2 * α) * t := by rw [← hqe]; ring
      rw [this, he]; nlinarith [mul_pos (mul_pos hα hα) ht]
    have h2 := le_of_mul_le_mul_right h1 he0
    have h3 : (1 / 2 - (1 / 2 - q)) * L = q * L := by ring
    linarith
  · refine ⟨1, α - q, by rw [hδq]; ring, le_refl _, by linarith, by linarith, ?_, ?_, Or.inr rfl⟩
    · rw [← hLt]
      have : L ≤ 1 := by rw [hLt]; linarith
      nlinarith
    · rw [hκ, ← hLt, hq]
      exact clip_tenth he hL he0.ne' hL0.ne'

/-! ## The interior branch -/

theorem scal_int {α t δ : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2) (ht : 0 < t)
    (hbt : (1 + 2 * α) * t ≤ 1 - 2 * α) (htj : ¬ t ≤ (1 - 2 * α) / 2)
    (hδ : δ = 1 / 2 * √((1 - 4 * α ^ 2 - (1 + 2 * α) ^ 2 * t) / (1 - t))) :
    Scal α t δ (α ^ 2) := by
  have hL0 : 0 < 1 - t := by nlinarith
  have hR0 : 0 ≤ 1 - 4 * α ^ 2 - (1 + 2 * α) ^ 2 * t := by nlinarith
  have hδ0 : 0 ≤ δ := by rw [hδ]; positivity
  have hδ2 : 4 * δ ^ 2 * (1 - t) = 1 - 4 * α ^ 2 - (1 + 2 * α) ^ 2 * t := by
    rw [hδ, mul_pow, Real.sq_sqrt (div_nonneg hR0 hL0.le)]
    rw [show 4 * ((1 / 2) ^ 2 * ((1 - 4 * α ^ 2 - (1 + 2 * α) ^ 2 * t) / (1 - t))) * (1 - t) =
        (1 - 4 * α ^ 2 - (1 + 2 * α) ^ 2 * t) / (1 - t) * (1 - t) by ring,
      div_mul_cancel₀ _ hL0.ne']
  have htj' : (1 - 2 * α) / 2 < t := lt_of_not_ge htj
  -- `δ ≤ 1/2 - α`
  have hδe : δ ≤ 1 / 2 - α := by
    have h1 : δ ^ 2 * (1 - t) ≤ (1 / 2 - α) ^ 2 * (1 - t) := by
      nlinarith [mul_pos hα (show 0 < 2 * t - (1 - 2 * α) by linarith)]
    have h2 : δ ^ 2 ≤ (1 / 2 - α) ^ 2 := le_of_mul_le_mul_right h1 hL0
    nlinarith
  refine ⟨hα, hα2, ht, hbt, by positivity, by linarith, hδ0, ?_, ?_⟩
  · -- `δ (1-t) ≤ (1 - b t)/2`, by squares: the difference is `4α²`
    have hc : 0 ≤ 1 - (1 + 2 * α) * t := by nlinarith
    have h1 : (δ * (1 - t)) ^ 2 ≤ ((1 - (1 + 2 * α) * t) / 2) ^ 2 := by
      have : (δ * (1 - t)) ^ 2 = (1 - t) * (1 - 4 * α ^ 2 - (1 + 2 * α) ^ 2 * t) / 4 := by
        linear_combination (1 - t) / 4 * hδ2
      rw [this]; nlinarith [sq_nonneg α]
    have h2 : δ * (1 - t) ≤ (1 - (1 + 2 * α) * t) / 2 := by
      nlinarith [mul_nonneg hδ0 hL0.le]
    nlinarith
  · have hτ : α * ((1 / 2 - δ) / α) = 1 / 2 - δ := mul_div_cancel₀ _ hα.ne'
    refine ⟨(1 / 2 - δ) / α, 0, by rw [hτ]; ring, ?_, ?_, le_refl _,
      by rw [mul_zero]; exact hα.le, by ring, Or.inl rfl⟩
    · rw [le_div_iff₀ hα]; linarith
    · rw [mul_add, hτ]; linarith

/-! ## The family -/

theorem invH0sq_clip {p : Params} (h : p.t ≤ p.tj) :
    p.invH0sq = p.α ^ 2 * p.t * (p.C - 4 * p.t) / (p.e ^ 2 * (1 - p.t)) := by
  rw [Params.invH0sq, ite_eq_left_of_eq_true _ _ (eq_true h)]

theorem invH0sq_int {p : Params} (h : ¬ p.t ≤ p.tj) : p.invH0sq = p.α ^ 2 := by
  rw [Params.invH0sq, ite_eq_right_of_eq_false _ _ (eq_false h)]

theorem δ_clip {p : Params} (h : p.t ≤ p.tj) :
    p.δ = 1 / 2 - p.α * (1 + 2 * p.α) * p.t / (p.e * (1 - p.t)) := by
  rw [Params.δ, ite_eq_left_of_eq_true _ _ (eq_true h)]

theorem δ_int {p : Params} (h : ¬ p.t ≤ p.tj) :
    p.δ = 1 / 2 * √((1 - 4 * p.α ^ 2 - (1 + 2 * p.α) ^ 2 * p.t) / (1 - p.t)) := by
  rw [Params.δ, ite_eq_right_of_eq_false _ _ (eq_false h)]

/-- **The scalar facts of an admissible parameter.** -/
theorem scal {p : Params} (hp : p.Admissible) : Scal p.α p.t p.δ p.invH0sq := by
  have hα := hp.α_pos
  have hα2 := hp.α_lt
  have ht := hp.t_pos
  have hbt : (1 + 2 * p.α) * p.t ≤ 1 - 2 * p.α := by
    have h : p.t ≤ (1 - 2 * p.α) / (1 + 2 * p.α) := hp.t_le
    have h2 := (le_div_iff₀ (by linarith : (0 : ℝ) < 1 + 2 * p.α)).mp h
    linarith [mul_comm p.t (1 + 2 * p.α)]
  have hE : p.e = 1 - 2 * p.α := rfl
  have hC : p.C = p.e * (4 - p.e) := rfl
  by_cases hj : p.t ≤ p.tj
  · have hj' : p.t ≤ p.e / 2 := hj
    rw [invH0sq_clip hj, δ_clip hj, hC]
    exact scal_clip hα hα2 ht hE rfl hj' rfl rfl
  · have hj' : ¬ p.t ≤ (1 - 2 * p.α) / 2 := hj
    rw [invH0sq_int hj]
    exact scal_int hα hα2 ht hbt hj' (δ_int hj)

/-! ## The reference triangle -/

theorem sin_third {a b c : ℝ} (h : a + b + c = π) : sin c = sin a * cos b + cos a * sin b := by
  rw [show c = π - (a + b) by linarith, sin_pi_sub, sin_add]

theorem cos_third {a b c : ℝ} (h : a + b + c = π) : cos c = sin a * sin b - cos a * cos b := by
  rw [show c = π - (a + b) by linarith, cos_pi_sub, cos_add]
  ring

/-- The corner `h` of the reference triangle with the other two vertices `j, k`. -/
structure Corner (p : Params) (h j k : Fin 3) : Prop where
  hj : h ≠ j
  hk : h ≠ k
  jk : j ≠ k
  T1 : sin (p.A k) = p.z j * sin (p.A h) + p.z h * sin (p.A j)
  T2 : sin (p.A j) = p.z k * sin (p.A h) + p.z h * sin (p.A k)
  T3 : sin (p.A h) = p.z j * sin (p.A k) + sin (p.A j) * p.z k
  T4 : p.z h = sin (p.A j) * sin (p.A k) - p.z j * p.z k
  gjk : p.n₁ j * p.n₁ k + p.n₂ j * p.n₂ k = -p.z h
  ghj : p.n₁ h * p.n₁ j + p.n₂ h * p.n₂ j = -p.z k
  ghk : p.n₁ h * p.n₁ k + p.n₂ h * p.n₂ k = -p.z j

theorem corner_of {p : Params} {h j k : Fin 3} (hs : p.A h + p.A j + p.A k = π)
    (hj : h ≠ j) (hk : h ≠ k) (jk : j ≠ k)
    (gjk : p.n₁ j * p.n₁ k + p.n₂ j * p.n₂ k = -p.z h)
    (ghj : p.n₁ h * p.n₁ j + p.n₂ h * p.n₂ j = -p.z k)
    (ghk : p.n₁ h * p.n₁ k + p.n₂ h * p.n₂ k = -p.z j) : Corner p h j k := by
  refine ⟨hj, hk, jk, ?_, ?_, ?_, ?_, gjk, ghj, ghk⟩
  · show sin (p.A k) = cos (p.A j) * sin (p.A h) + cos (p.A h) * sin (p.A j)
    rw [sin_third (show p.A h + p.A j + p.A k = π from hs)]; ring
  · show sin (p.A j) = cos (p.A k) * sin (p.A h) + cos (p.A h) * sin (p.A k)
    rw [sin_third (show p.A h + p.A k + p.A j = π by linarith)]; ring
  · show sin (p.A h) = cos (p.A j) * sin (p.A k) + sin (p.A j) * cos (p.A k)
    rw [sin_third (show p.A j + p.A k + p.A h = π by linarith)]; ring
  · show cos (p.A h) = sin (p.A j) * sin (p.A k) - cos (p.A j) * cos (p.A k)
    rw [cos_third (show p.A j + p.A k + p.A h = π by linarith)]

theorem g01 (p : Params) : p.n₁ 0 * p.n₁ 1 + p.n₂ 0 * p.n₂ 1 = -p.z 2 := by
  show (-1) * cos (p.A 2) + 0 * sin (p.A 2) = -cos (p.A 2); ring

theorem g02 (p : Params) : p.n₁ 0 * p.n₁ 2 + p.n₂ 0 * p.n₂ 2 = -p.z 1 := by
  show (-1) * cos (p.A 1) + 0 * (-sin (p.A 1)) = -cos (p.A 1); ring

theorem g12 (p : Params) (hs : p.A 0 + p.A 1 + p.A 2 = π) :
    p.n₁ 1 * p.n₁ 2 + p.n₂ 1 * p.n₂ 2 = -p.z 0 := by
  show cos (p.A 2) * cos (p.A 1) + sin (p.A 2) * (-sin (p.A 1)) = -cos (p.A 0)
  rw [cos_third (show p.A 1 + p.A 2 + p.A 0 = π by linarith)]; ring

theorem corner0 {p : Params} (hs : p.A 0 + p.A 1 + p.A 2 = π) : Corner p 0 1 2 :=
  corner_of hs (by decide) (by decide) (by decide) (g12 p hs) (g01 p) (g02 p)

theorem corner1 {p : Params} (hs : p.A 0 + p.A 1 + p.A 2 = π) : Corner p 1 0 2 :=
  corner_of (by linarith) (by decide) (by decide) (by decide) (g02 p)
    (by linear_combination g01 p) (g12 p hs)

theorem corner2 {p : Params} (hs : p.A 0 + p.A 1 + p.A 2 = π) : Corner p 2 0 1 :=
  corner_of (by linarith) (by decide) (by decide) (by decide) (g01 p)
    (by linear_combination g02 p) (by linear_combination g12 p hs)

/-- `∑ sin A_h n_h = 0`: the sides of the triangle close up. -/
theorem sides_close {p : Params} (hs : p.A 0 + p.A 1 + p.A 2 = π) :
    sin (p.A 0) * p.n₁ 0 + sin (p.A 1) * p.n₁ 1 + sin (p.A 2) * p.n₁ 2 = 0 ∧
      sin (p.A 0) * p.n₂ 0 + sin (p.A 1) * p.n₂ 1 + sin (p.A 2) * p.n₂ 2 = 0 := by
  have h : sin (p.A 0) = cos (p.A 1) * sin (p.A 2) + sin (p.A 1) * cos (p.A 2) := (corner0 hs).T3
  constructor
  · show sin (p.A 0) * (-1) + sin (p.A 1) * cos (p.A 2) + sin (p.A 2) * cos (p.A 1) = 0
    rw [h]; ring
  · show sin (p.A 0) * 0 + sin (p.A 1) * sin (p.A 2) + sin (p.A 2) * (-sin (p.A 1)) = 0
    ring

theorem z_pos {p : Params} (hp : p.Admissible) (h : Fin 3) : 0 < p.z h :=
  cos_pos_of_mem_Ioo ⟨by linarith [hp.A_pos h, pi_pos], hp.A_lt h⟩

theorem sinA_pos {p : Params} (hp : p.Admissible) (h : Fin 3) : 0 < sin (p.A h) :=
  sin_pos_of_pos_of_lt_pi (hp.A_pos h) (by linarith [hp.A_lt h, pi_pos])

theorem z_lt_one {p : Params} (hp : p.Admissible) (h : Fin 3) : p.z h < 1 := by
  have h1 := cos_sq_add_sin_sq (p.A h)
  have h2 := sinA_pos hp h
  have h3 : 0 < cos (p.A h) := z_pos hp h
  show cos (p.A h) < 1
  nlinarith [mul_pos h2 h2]

end FiveZones.Class
