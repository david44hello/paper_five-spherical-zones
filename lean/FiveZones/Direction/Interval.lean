/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Finset.Lattice.Fold

/-! # Section 3.5: closed angular intervals that meet pairwise have a common point

For unit vectors `(a i, b i)` of the open right half-plane, the condition `a i c + b i σ ≥ d i`
on the unit direction `(c, σ)` is an angular interval of half-length `arccos (d i)` about the
polar angle of the vector. The intervals meet pairwise exactly when (3.1) holds, and then by the
one-dimensional Helly theorem the largest left endpoint is a common point. -/

@[expose] public section
noncomputable section
namespace FiveZones.Direction

open Real Set

/-- **Section 3.5.** Pairwise tests (3.1) give a common unit direction. -/
theorem common_planar {ι : Type*} [Fintype ι] [Nonempty ι] (a b d : ι → ℝ)
    (hab : ∀ i, a i ^ 2 + b i ^ 2 = 1) (ha : ∀ i, 0 < a i)
    (hd0 : ∀ i, 0 ≤ d i) (hd1 : ∀ i, d i ≤ 1)
    (htest : ∀ i j, d i * d j ≤ a i * a j + b i * b j + √(1 - d i ^ 2) * √(1 - d j ^ 2)) :
    ∃ c σ : ℝ, c ^ 2 + σ ^ 2 = 1 ∧ ∀ i, d i ≤ a i * c + b i * σ := by
  have hb1 : ∀ i, b i < 1 := fun i => by nlinarith [hab i, ha i]
  have hbm1 : ∀ i, -1 < b i := fun i => by nlinarith [hab i, ha i]
  set φ : ι → ℝ := fun i => arcsin (b i) with hφ
  set ρ : ι → ℝ := fun i => arccos (d i) with hρ
  have sinφ : ∀ i, sin (φ i) = b i := fun i => sin_arcsin (hbm1 i).le (hb1 i).le
  have cosφ : ∀ i, cos (φ i) = a i := fun i => by
    simp only [hφ]
    rw [cos_arcsin]
    have : 1 - b i ^ 2 = a i ^ 2 := by linarith [hab i]
    rw [this, sqrt_sq (ha i).le]
  have φlo : ∀ i, -(π / 2) < φ i := fun i => neg_pi_div_two_lt_arcsin.mpr (hbm1 i)
  have φhi : ∀ i, φ i < π / 2 := fun i => arcsin_lt_pi_div_two.mpr (hb1 i)
  have cosρ : ∀ i, cos (ρ i) = d i := fun i => cos_arccos (by linarith [hd0 i]) (hd1 i)
  have sinρ : ∀ i, sin (ρ i) = √(1 - d i ^ 2) := fun i => sin_arccos _
  have ρ0 : ∀ i, 0 ≤ ρ i := fun i => arccos_nonneg _
  have ρπ2 : ∀ i, ρ i ≤ π / 2 := fun i => arccos_le_pi_div_two.mpr (hd0 i)
  have pair : ∀ i j, φ j - φ i ≤ ρ i + ρ j := by
    intro i j
    by_contra hcon0
    have hcon := lt_of_not_ge hcon0
    have h1 : |φ j - φ i| < π := by
      rw [abs_lt]
      constructor <;> linarith [φlo i, φlo j, φhi i, φhi j]
    have h2 : ρ i + ρ j < |φ j - φ i| := lt_of_lt_of_le hcon (le_abs_self _)
    have h3 := cos_lt_cos_of_nonneg_of_le_pi (by linarith [ρ0 i, ρ0 j]) h1.le h2
    rw [cos_abs, cos_sub, cos_add, cosφ, cosφ, sinφ, sinφ, cosρ, cosρ, sinρ, sinρ] at h3
    have := htest i j
    linarith
  obtain ⟨j0, -, hj0⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => φ i - ρ i)
  refine ⟨cos (Finset.univ.sup' Finset.univ_nonempty (fun i => φ i - ρ i)),
    sin (Finset.univ.sup' Finset.univ_nonempty (fun i => φ i - ρ i)),
    cos_sq_add_sin_sq _, fun i => ?_⟩
  have hlo : φ i - ρ i ≤ Finset.univ.sup' Finset.univ_nonempty (fun i => φ i - ρ i) :=
    Finset.le_sup' (fun i => φ i - ρ i) (Finset.mem_univ i)
  have hhi : Finset.univ.sup' Finset.univ_nonempty (fun i => φ i - ρ i) ≤ φ i + ρ i := by
    rw [hj0]
    linarith [pair i j0]
  have habs : |Finset.univ.sup' Finset.univ_nonempty (fun i => φ i - ρ i) - φ i| ≤ ρ i :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [ρπ2 i, pi_pos]) habs
  rw [cos_abs, cos_sub, cosφ, sinφ, cosρ] at this
  linarith

end FiveZones.Direction
