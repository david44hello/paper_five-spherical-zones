/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Assembly
public import FiveZones.Gram
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-! # Relabelling the vertices of the reference triangle does not change `total`

A linear isometry of the ambient space moves every fitted ball to a fitted ball, so `total` is
invariant (`total_isometry`). Relabelling the triangle's angles by `σ` gives a family whose unit
poles have the Gram matrix of the original poles relabelled by `σ` on the horizontal walls; the two
pole families then differ by an isometry, and `total_reorient` absorbs the relabelling
(`total_perm_angles`). Every angle triple can be sorted (`exists_sorted`). -/

@[expose] public section
noncomputable section
namespace FiveZones

open Real SphericalZones InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

/-! ### `total` is invariant under a linear isometry -/

section Isometry

variable {k n : ℕ} (Φ : Vec k ≃ₗᵢ[ℝ] Vec k) (u : Fin n → Vec k) (β : Fin n → ℝ)

theorem oriented_isometry (e : Signs n) (i : Fin n) :
    oriented (fun i => Φ (u i)) e i = Φ (oriented u e i) := by
  unfold oriented
  split <;> simp

theorem angle_isometry_right (y w : Vec k) : angle y (Φ w) = angle (Φ.symm y) w :=
  calc angle y (Φ w) = angle (Φ (Φ.symm y)) (Φ w) := by rw [Φ.apply_symm_apply]
    _ = angle (Φ.symm y) w := Φ.toLinearIsometry.angle_map _ _

theorem fits_isometry (e : Signs n) (y : Vec k) (r : ℝ) :
    Fits (fun i => Φ (u i)) β e y r ↔ Fits u β e (Φ.symm y) r := by
  unfold Fits
  simp only [oriented_isometry, angle_isometry_right, LinearIsometryEquiv.norm_map]

theorem radius_isometry (e : Signs n) : radius (fun i => Φ (u i)) β e = radius u β e := by
  unfold radius
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq, fits_isometry]
  constructor
  · rintro (h | ⟨hr, x, hx⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hr, _, hx⟩
  · rintro (h | ⟨hr, x, hx⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hr, Φ x, by rwa [Φ.symm_apply_apply]⟩

end Isometry

/-- A linear isometry of the ambient space does not change `total`. -/
theorem total_isometry {k n : ℕ} (Φ : Vec k ≃ₗᵢ[ℝ] Vec k) (u : Fin n → Vec k) (β : Fin n → ℝ) :
    total (fun i => Φ (u i)) β = total u β := by
  unfold total
  simp only [radius_isometry]

/-! ### Sorting three angles -/

theorem exists_sorted (A : Fin 3 → ℝ) :
    ∃ σ : Equiv.Perm (Fin 3), A (σ 0) ≤ A (σ 1) ∧ A (σ 1) ≤ A (σ 2) :=
  ⟨Tuple.sort A, Tuple.monotone_sort A (show (0 : Fin 3) ≤ 1 by decide),
    Tuple.monotone_sort A (show (1 : Fin 3) ≤ 2 by decide)⟩

/-! ### Lifting a permutation of the triangle's vertices to the five walls -/

/-- Fix the distinguished walls `0, 1` and move the horizontal wall `hw h` to `hw (f h)`. -/
def lift5 (f : Fin 3 → Fin 3) (i : Fin 5) : Fin 5 :=
  if h : i.val < 2 then i else hw (f ⟨i.val - 2, by omega⟩)

theorem fin5_cases : ∀ i : Fin 5, i = 0 ∨ i = 1 ∨ ∃ h : Fin 3, i = hw h := by
  decide

theorem lift5_zero (f : Fin 3 → Fin 3) : lift5 f 0 = 0 := by
  simp [lift5]

theorem lift5_one (f : Fin 3 → Fin 3) : lift5 f 1 = 1 := by
  simp [lift5]

theorem lift5_hw (f : Fin 3 → Fin 3) (h : Fin 3) : lift5 f (hw h) = hw (f h) := by
  have hn : ¬ (hw h).val < 2 := by simp [hw]
  rw [lift5, dite_eq_right hn]
  congr 2

/-- The permutation of the five walls induced by a permutation of the triangle's vertices. -/
def liftPerm (σ : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 5) where
  toFun := lift5 σ
  invFun := lift5 σ.symm
  left_inv i := by
    rcases fin5_cases i with rfl | rfl | ⟨h, rfl⟩
    · simp [lift5_zero]
    · simp [lift5_one]
    · simp [lift5_hw]
  right_inv i := by
    rcases fin5_cases i with rfl | rfl | ⟨h, rfl⟩
    · simp [lift5_zero]
    · simp [lift5_one]
    · simp [lift5_hw]

theorem liftPerm_zero (σ : Equiv.Perm (Fin 3)) : liftPerm σ 0 = 0 := lift5_zero σ

theorem liftPerm_one (σ : Equiv.Perm (Fin 3)) : liftPerm σ 1 = 1 := lift5_one σ

theorem liftPerm_hw (σ : Equiv.Perm (Fin 3)) (h : Fin 3) : liftPerm σ (hw h) = hw (σ h) :=
  lift5_hw σ h

/-! ### The relabelled family -/

namespace Params

/-- The family with the triangle's angles relabelled by `σ`. -/
def relabel (p : Params) (σ : Equiv.Perm (Fin 3)) : Params := ⟨p.α, p.t, p.A ∘ σ⟩

variable (p : Params) (σ : Equiv.Perm (Fin 3))

theorem relabel_α : (p.relabel σ).α = p.α := rfl
theorem relabel_A (h : Fin 3) : (p.relabel σ).A h = p.A (σ h) := rfl
theorem relabel_H0 : (p.relabel σ).H0 = p.H0 := rfl
theorem relabel_δ : (p.relabel σ).δ = p.δ := rfl
theorem relabel_H : (p.relabel σ).H = p.H := rfl
theorem relabel_s : (p.relabel σ).s = p.s := rfl
theorem relabel_z (h : Fin 3) : (p.relabel σ).z h = p.z (σ h) := rfl

theorem relabel_A_sum (hsum : p.A 0 + p.A 1 + p.A 2 = π) :
    (p.relabel σ).A 0 + (p.relabel σ).A 1 + (p.relabel σ).A 2 = π := by
  have hperm := Equiv.sum_comp σ p.A
  simp only [Fin.sum_univ_three] at hperm
  simp only [relabel_A]
  linarith

end Params

/-! ### Inner products of the scaled poles -/

theorem inner_vec4 (a0 a1 a2 a3 b0 b1 b2 b3 : ℝ) :
    ⟪(!₂[a0, a1, a2, a3] : Vec 4), !₂[b0, b1, b2, b3]⟫ =
      a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_succ]
  ring

/-- The horizontal unit normals: `n_h · n_h = 1`, and `n_h · n_k = -cos A_l = cos (A_h + A_k)` for
`{h, k, l} = {0, 1, 2}`. -/
theorem n_dot (q : Params) (hsum : q.A 0 + q.A 1 + q.A 2 = π) (h k : Fin 3) :
    q.n₁ h * q.n₁ k + q.n₂ h * q.n₂ k = if h = k then 1 else cos (q.A h + q.A k) := by
  have e01 : cos (q.A 0 + q.A 1) = -cos (q.A 2) := by
    rw [show q.A 0 + q.A 1 = π - q.A 2 by linarith, cos_pi_sub]
  have e02 : cos (q.A 0 + q.A 2) = -cos (q.A 1) := by
    rw [show q.A 0 + q.A 2 = π - q.A 1 by linarith, cos_pi_sub]
  fin_cases h <;> fin_cases k <;>
    simp [Params.n₁, Params.n₂, e01, e02, add_comm (q.A 1) (q.A 0),
      add_comm (q.A 2) (q.A 0)] <;>
    first
    | linear_combination sin_sq_add_cos_sq (q.A 2)
    | linear_combination sin_sq_add_cos_sq (q.A 1)
    | (rw [cos_add]; ring)

theorem inner_horizPole (q : Params) (h k : Fin 3) :
    ⟪q.horizPole h, q.horizPole k⟫ =
      (q.α * q.H0) ^ 2 + (q.n₁ h * q.n₁ k + q.n₂ h * q.n₂ k) / ((q.s * q.z h) * (q.s * q.z k)) := by
  rw [Params.horizPole, Params.horizPole, inner_vec4]
  ring

theorem inner_horizPole_relabel (p : Params) (hsum : p.A 0 + p.A 1 + p.A 2 = π)
    (σ : Equiv.Perm (Fin 3)) (h k : Fin 3) :
    ⟪(p.relabel σ).horizPole h, (p.relabel σ).horizPole k⟫ =
      ⟪p.horizPole (σ h), p.horizPole (σ k)⟫ := by
  rw [inner_horizPole, inner_horizPole, n_dot _ (p.relabel_A_sum σ hsum), n_dot _ hsum]
  simp only [Params.relabel_α, Params.relabel_H0, Params.relabel_s, Params.relabel_z,
    Params.relabel_A]
  by_cases hhk : h = k
  · subst hhk
    simp
  · rw [ite_eq_right hhk, ite_eq_right (σ.injective.ne hhk)]

theorem scaledPole_hw (q : Params) (h : Fin 3) : q.scaledPole (hw h) = q.horizPole h := by
  fin_cases h <;> rfl

theorem inner_s0_horiz (q : Params) (h : Fin 3) :
    ⟪q.scaledPole 0, q.horizPole h⟫ = -((1 / 2 + q.δ) * q.H0 * (q.α * q.H0)) := by
  rw [show q.scaledPole 0 = !₂[(1 / 2 + q.δ) * q.H0, q.H, 0, 0] from rfl, Params.horizPole,
    inner_vec4]
  ring

theorem inner_s1_horiz (q : Params) (h : Fin 3) :
    ⟪q.scaledPole 1, q.horizPole h⟫ = -((1 / 2 - q.δ) * q.H0 * (q.α * q.H0)) := by
  rw [show q.scaledPole 1 = !₂[(1 / 2 - q.δ) * q.H0, -q.H, 0, 0] from rfl, Params.horizPole,
    inner_vec4]
  ring

/-- The Gram matrix of the relabelled scaled poles is that of the original scaled poles,
relabelled by `liftPerm σ`. -/
theorem inner_scaledPole_relabel (p : Params) (hsum : p.A 0 + p.A 1 + p.A 2 = π)
    (σ : Equiv.Perm (Fin 3)) (i j : Fin 5) :
    ⟪(p.relabel σ).scaledPole i, (p.relabel σ).scaledPole j⟫ =
      ⟪p.scaledPole (liftPerm σ i), p.scaledPole (liftPerm σ j)⟫ := by
  rcases fin5_cases i with rfl | rfl | ⟨h, rfl⟩ <;>
    rcases fin5_cases j with rfl | rfl | ⟨k, rfl⟩ <;>
    simp only [liftPerm_zero, liftPerm_one, liftPerm_hw, scaledPole_hw]
  · rfl
  · rfl
  · rw [inner_s0_horiz, inner_s0_horiz]; rfl
  · rfl
  · rfl
  · rw [inner_s1_horiz, inner_s1_horiz]; rfl
  · rw [← real_inner_comm, inner_s0_horiz, ← real_inner_comm, inner_s0_horiz]; rfl
  · rw [← real_inner_comm, inner_s1_horiz, ← real_inner_comm, inner_s1_horiz]; rfl
  · exact inner_horizPole_relabel p hsum σ h k

/-! ### Unit poles and widths of the relabelled family -/

theorem norm_eq_of_inner_self_eq {k : ℕ} {x y : Vec k} (h : ⟪x, x⟫ = ⟪y, y⟫) : ‖x‖ = ‖y‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, h]

theorem norm_scaledPole_relabel (p : Params) (hsum : p.A 0 + p.A 1 + p.A 2 = π)
    (σ : Equiv.Perm (Fin 3)) (i : Fin 5) :
    ‖(p.relabel σ).scaledPole i‖ = ‖p.scaledPole (liftPerm σ i)‖ :=
  norm_eq_of_inner_self_eq (inner_scaledPole_relabel p hsum σ i i)

theorem inner_pole_relabel (p : Params) (hsum : p.A 0 + p.A 1 + p.A 2 = π)
    (σ : Equiv.Perm (Fin 3)) (i j : Fin 5) :
    ⟪(p.relabel σ).pole i, (p.relabel σ).pole j⟫ =
      ⟪p.pole (liftPerm σ i), p.pole (liftPerm σ j)⟫ := by
  simp only [Params.pole, real_inner_smul_left, real_inner_smul_right]
  rw [norm_scaledPole_relabel p hsum σ i, norm_scaledPole_relabel p hsum σ j,
    inner_scaledPole_relabel p hsum σ i j]

theorem width_relabel (p : Params) (hsum : p.A 0 + p.A 1 + p.A 2 = π)
    (σ : Equiv.Perm (Fin 3)) (i : Fin 5) :
    (p.relabel σ).width i = p.width (liftPerm σ i) := by
  simp only [Params.width]
  rw [norm_scaledPole_relabel p hsum σ i]

/-! ### Relabelling the triangle's vertices does not change `total` -/

theorem total_perm_angles (p : Params) (hp : p.Admissible) (σ : Equiv.Perm (Fin 3)) :
    total (Params.pole ⟨p.α, p.t, p.A ∘ σ⟩) (Params.width ⟨p.α, p.t, p.A ∘ σ⟩) =
      total p.pole p.width := by
  have hsum := hp.A_sum
  obtain ⟨Φ, hΦ⟩ := exists_isometry_of_inner_eq (fun i => p.pole (liftPerm σ i))
    (p.relabel σ).pole (fun i j => (inner_pole_relabel p hsum σ i j).symm)
  have hΦ' : ∀ i, Φ (p.pole (liftPerm σ i)) = (p.relabel σ).pole i := hΦ
  let Ψ : Vec 4 ≃ₗᵢ[ℝ] Vec 4 := Φ.toLinearIsometryEquiv rfl
  have hu : (p.relabel σ).pole =
      fun i => Ψ (reorient (liftPerm σ) (fun _ => true) p.pole i) := by
    funext i
    simp only [Ψ, reorient, LinearIsometry.toLinearIsometryEquiv_apply, ite_true, hΦ']
  have hwidth : (p.relabel σ).width = fun i => p.width (liftPerm σ i) :=
    funext (width_relabel p hsum σ)
  change total (p.relabel σ).pole (p.relabel σ).width = total p.pole p.width
  rw [hu, hwidth, total_isometry]
  exact total_reorient (liftPerm σ) (fun _ => true) p.pole p.width

end FiveZones
