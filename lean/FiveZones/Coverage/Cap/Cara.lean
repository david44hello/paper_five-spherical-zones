/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.Definitions
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! # Coverage `cov_cara`: Carathéodory's theorem in the three-dimensional tangent space

Proof of Lemma 3.3: if `0` is in the convex hull of `S ⊆ ℝ³`, then it is in the convex
hull of at most four points of `S`. Mathlib's `convexHull_eq_union` gives an affinely independent
finite subset, and an affinely independent family in `ℝ³` has at most `3 + 1` points. -/

@[expose] public section
noncomputable section
namespace FiveZones.Coverage.Cap

open SphericalZones

/-- **`cov_cara`** (Lemma 3.3, Carathéodory). -/
theorem cov_cara_proved (S : Set (Vec 3)) (h0 : (0 : Vec 3) ∈ convexHull ℝ S) :
    ∃ T : Finset (Vec 3), ↑T ⊆ S ∧ T.card ≤ 4 ∧ (0 : Vec 3) ∈ convexHull ℝ (T : Set (Vec 3)) := by
  rw [convexHull_eq_union] at h0
  simp only [Set.mem_iUnion, exists_prop] at h0
  obtain ⟨T, hTS, hTai, hT0⟩ := h0
  refine ⟨T, hTS, ?_, hT0⟩
  have h1 := hTai.card_le_finrank_succ
  have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : T → Vec 3))) ≤ 3 := by
    have := Submodule.finrank_le (vectorSpan ℝ (Set.range ((↑) : T → Vec 3)))
    simpa [finrank_euclideanSpace_fin] using this
  simp only [Fintype.card_coe] at h1
  omega

end FiveZones.Coverage.Cap
