/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Class.Readings
public import FiveZones.Gram
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # Frame transfer (Section 2.4)

If an orthonormal frame `f₀, …, f₃` lies in the pole span (of dimension four) and the readings
`⟪v_i, f_a⟫` of the scaled poles are the coordinates of vectors `sp i ∈ Vec 4`, the isometry
`Vec 4 → Vec d` sending the unit vectors to the frame sends each `sp i` to the scaled pole `v_i`.
Unit poles and half-widths then follow: `u_i = Φ (sp_i / |sp_i|)` and `β_i = arcsin (1/|sp_i|)`. -/

@[expose] public section
noncomputable section
namespace FiveZones.Class

open Real SphericalZones FiveZones
open scoped RealInnerProductSpace BigOperators

/-- Every vector of `Vec 4` is the sum of its coordinates times the unit vectors. -/
theorem vec4_expand (x : Vec 4) :
    x = ∑ a : Fin 4, x a • (EuclideanSpace.single a 1 : Vec 4) := by
  ext j; fin_cases j <;> simp [Fin.sum_univ_four]

theorem span_singles :
    Submodule.span ℝ (Set.range (fun a : Fin 4 => (EuclideanSpace.single a 1 : Vec 4))) = ⊤ := by
  have h1 : (fun a : Fin 4 => (EuclideanSpace.single a 1 : Vec 4)) =
      ⇑(EuclideanSpace.basisFun (Fin 4) ℝ) := by
    funext a; simp
  rw [h1]; simpa using (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.span_eq

theorem inner_singles (a b : Fin 4) :
    ⟪(EuclideanSpace.single a 1 : Vec 4), EuclideanSpace.single b 1⟫ = if a = b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> simp [EuclideanSpace.inner_single_left]

variable {d n : ℕ} {u : Fin n → Vec d} {β : Fin n → ℝ}

/-- A vector of a span orthogonal to the spanning family vanishes. -/
theorem eq_zero_of_mem_span_of_inner {k : ℕ} {f : Fin k → Vec d} {y : Vec d}
    (hy : y ∈ Submodule.span ℝ (Set.range f)) (h : ∀ a, ⟪y, f a⟫ = 0) : y = 0 := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hy
  have h0 : ⟪y, y⟫ = 0 := by
    nth_rewrite 2 [← hc]
    rw [inner_sum]
    exact Finset.sum_eq_zero fun a _ => by rw [real_inner_smul_right, h a, mul_zero]
  exact inner_self_eq_zero.mp h0

/-- **Frame transfer.** -/
theorem frame_transfer (hrank : Module.finrank ℝ (Submodule.span ℝ (Set.range u)) = 4)
    (f : Fin 4 → Vec d) (hf : ∀ a b, ⟪f a, f b⟫ = if a = b then 1 else 0)
    (hfW : ∀ a, f a ∈ Submodule.span ℝ (Set.range u))
    (sp : Fin n → Vec 4) (hc : ∀ i a, rd u β i (f a) = sp i a) :
    ∃ Φ : Vec 4 →ₗᵢ[ℝ] Vec d, ∀ i, Φ (sp i) = scaled u β i := by
  obtain ⟨Φ, hΦ⟩ := exists_isometry_of_inner_eq_of_span
    (fun a : Fin 4 => (EuclideanSpace.single a 1 : Vec 4)) f span_singles
    (fun a b => by rw [inner_singles, hf])
  refine ⟨Φ, fun i => ?_⟩
  -- the frame spans the pole span
  have hli : LinearIndependent ℝ f := (orthonormal_iff_ite.mpr hf).linearIndependent
  have hle : Submodule.span ℝ (Set.range f) ≤ Submodule.span ℝ (Set.range u) :=
    Submodule.span_le.mpr (by rintro _ ⟨a, rfl⟩; exact hfW a)
  have heq : Submodule.span ℝ (Set.range f) = Submodule.span ℝ (Set.range u) :=
    Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_span_eq_card hli, hrank]; simp)
  -- the image of the family vector
  have himg : Φ (sp i) = ∑ a, sp i a • f a := by
    have h := congrArg Φ (vec4_expand (sp i))
    simp only [map_sum, map_smul, hΦ] at h
    exact h
  rw [himg]
  have hv : scaled u β i ∈ Submodule.span ℝ (Set.range u) :=
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  have hsum : ∑ a, sp i a • f a ∈ Submodule.span ℝ (Set.range u) :=
    Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (hfW a)
  have hmem : scaled u β i - ∑ a, sp i a • f a ∈ Submodule.span ℝ (Set.range f) := by
    rw [heq]; exact Submodule.sub_mem _ hv hsum
  refine (sub_eq_zero.mp (eq_zero_of_mem_span_of_inner hmem fun b => ?_)).symm
  have hb := hc i b
  unfold rd at hb
  rw [inner_sub_left, sum_inner, hb]
  simp [real_inner_smul_left, hf]

/-- From scaled poles to unit poles and half-widths. -/
theorem pole_width_of_scaled (hu : ∀ i, ‖u i‖ = 1) (hpos : ∀ i, 0 < β i)
    (hlt : ∀ i, β i < π / 2) (Φ : Vec 4 →ₗᵢ[ℝ] Vec d) (sp : Fin n → Vec 4)
    (h : ∀ i, Φ (sp i) = scaled u β i) (i : Fin n) :
    u i = Φ (‖sp i‖⁻¹ • sp i) ∧ β i = arcsin (1 / ‖sp i‖) := by
  have hs : 0 < sin (β i) := sin_pos_of_pos_of_lt_pi (hpos i) (by linarith [hlt i, pi_pos])
  have hsc : scaled u β i = (sin (β i))⁻¹ • u i := rfl
  have hn : ‖sp i‖ = (sin (β i))⁻¹ := by
    rw [← Φ.norm_map, h i, hsc, norm_smul, hu i, mul_one, norm_inv, Real.norm_of_nonneg hs.le]
  refine ⟨?_, ?_⟩
  · rw [map_smul, h i, hn, inv_inv, hsc, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  · rw [hn, one_div, inv_inv,
      Real.arcsin_sin (by linarith [hpos i, pi_pos]) (by linarith [hlt i, pi_pos])]

end FiveZones.Class
