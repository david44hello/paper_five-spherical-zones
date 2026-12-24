/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! # Two families of vectors with the same Gram matrix differ by a linear isometry

`exists_span_isometry` is the core: a linear isometry from the span of the first family that sends
it to the second. Two corollaries: the same-space version (extend to the whole space) and the
spanning version (the first family spans its space, so the target may be any inner product space). -/

@[expose] public section
noncomputable section
namespace FiveZones

open Real SphericalZones
open scoped RealInnerProductSpace BigOperators

theorem mem_span_range {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ} (u : Fin n → E)
    (i : Fin n) : u i ∈ Submodule.span ℝ (Set.range u) :=
  Submodule.subset_span (Set.mem_range_self i)

theorem exists_span_isometry {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ} (u : Fin n → E) (u' : Fin n → F)
    (h : ∀ i j, ⟪u i, u j⟫ = ⟪u' i, u' j⟫) :
    ∃ Li : Submodule.span ℝ (Set.range u) →ₗᵢ[ℝ] F,
      ∀ i, Li ⟨u i, mem_span_range u i⟩ = u' i := by
  let T : (Fin n → ℝ) →ₗ[ℝ] E := Fintype.linearCombination ℝ u
  let T' : (Fin n → ℝ) →ₗ[ℝ] F := Fintype.linearCombination ℝ u'
  have hT : ∀ c, T c = ∑ i, c i • u i := fun c => Fintype.linearCombination_apply ℝ u c
  have hT' : ∀ c, T' c = ∑ i, c i • u' i := fun c => Fintype.linearCombination_apply ℝ u' c
  have hinner : ∀ c c', ⟪T c, T c'⟫ = ⟪T' c, T' c'⟫ := by
    intro c c'
    simp only [hT, hT', sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, h]
  have hnorm : ∀ c, ‖T' c‖ = ‖T c‖ := by
    intro c
    rw [norm_eq_sqrt_real_inner (T' c), norm_eq_sqrt_real_inner (T c), hinner c c]
  have hker : LinearMap.ker T ≤ LinearMap.ker T' := by
    intro c hc
    rw [LinearMap.mem_ker] at hc ⊢
    have := hnorm c
    rw [hc, norm_zero] at this
    exact norm_eq_zero.mp this
  let Q := (LinearMap.ker T).liftQ T' hker
  let Eqv := T.quotKerEquivRange
  let L : LinearMap.range T →ₗ[ℝ] F := Q ∘ₗ Eqv.symm.toLinearMap
  have hL : ∀ c, L ⟨T c, LinearMap.mem_range_self T c⟩ = T' c := by
    intro c
    have hE : Eqv (Submodule.Quotient.mk c) = ⟨T c, LinearMap.mem_range_self T c⟩ :=
      Subtype.ext (LinearMap.quotKerEquivRange_apply_mk T c)
    simp only [L, LinearMap.comp_apply, LinearEquiv.coe_coe, ← hE, LinearEquiv.symm_apply_apply]
    exact Submodule.liftQ_apply _ _ _
  let Li0 : LinearMap.range T →ₗᵢ[ℝ] F :=
    { toLinearMap := L
      norm_map' := by
        rintro ⟨x, c, rfl⟩
        rw [hL c, hnorm c]
        rfl }
  have hrange : Submodule.span ℝ (Set.range u) = LinearMap.range T :=
    (Fintype.range_linearCombination ..).symm
  refine ⟨Li0.comp (LinearIsometryEquiv.ofEq _ _ hrange).toLinearIsometry, fun i => ?_⟩
  have hi : T (Pi.single i 1) = u i := by
    rw [hT]
    simp [Pi.single_apply]
  have hi' : T' (Pi.single i 1) = u' i := by
    rw [hT']
    simp [Pi.single_apply]
  have hx : LinearIsometryEquiv.ofEq _ _ hrange ⟨u i, mem_span_range u i⟩ =
      ⟨T (Pi.single i 1), LinearMap.mem_range_self T _⟩ :=
    Subtype.ext ((LinearIsometryEquiv.coe_ofEq_apply hrange _).trans hi.symm)
  refine (congrArg Li0 hx).trans ?_
  change L ⟨T (Pi.single i 1), _⟩ = u' i
  rw [hL, hi']

theorem exists_isometry_of_inner_eq {k n : ℕ} (u u' : Fin n → Vec k)
    (h : ∀ i j, ⟪u i, u j⟫ = ⟪u' i, u' j⟫) :
    ∃ Φ : Vec k →ₗᵢ[ℝ] Vec k, ∀ i, Φ (u i) = u' i := by
  obtain ⟨Li, hLi⟩ := exists_span_isometry u u' h
  exact ⟨Li.extend, fun i => (LinearIsometry.extend_apply Li ⟨u i, _⟩).trans (hLi i)⟩

/-- If the first family spans its space, the isometry goes into any inner product space
(for example from `Vec 4` into `Vec d`). -/
theorem exists_isometry_of_inner_eq_of_span {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ}
    (u : Fin n → E) (u' : Fin n → F) (hspan : Submodule.span ℝ (Set.range u) = ⊤)
    (h : ∀ i j, ⟪u i, u j⟫ = ⟪u' i, u' j⟫) :
    ∃ Φ : E →ₗᵢ[ℝ] F, ∀ i, Φ (u i) = u' i := by
  obtain ⟨Li, hLi⟩ := exists_span_isometry u u' h
  refine ⟨Li.comp (LinearIsometryEquiv.ofTop E _ hspan).symm.toLinearIsometry, fun i => ?_⟩
  have hx : (LinearIsometryEquiv.ofTop E _ hspan).symm (u i) =
      ⟨u i, mem_span_range u i⟩ :=
    Subtype.ext (by simp)
  exact (congrArg Li hx).trans (hLi i)

end FiveZones
