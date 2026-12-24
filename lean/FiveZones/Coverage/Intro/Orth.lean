/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Defs
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith

/-! # Coverage, proof of Lemma 2.1, second paragraph

The readings map `L x = (⟪v i, x⟫)_i` has kernel `(span v)ᗮ`, so its range has dimension
`dim span v = dim span u = 4`. The dependence `∑ p i v i = 0` puts the range inside the hyperplane
`p^⊥ = ker f`, `f y = ∑ p i y i`, which also has dimension four; hence they are equal. For a
nonconstant sign, `y i = S₋` on the plus walls and `y i = -S₊` on the minus walls (`S_±` the sums of
`p` over the walls of each sign) lies in `p^⊥`; a preimage `x` is a strict solution with threshold
zero, and the open half-space `0 < ⟪x, ·⟫` is a convex set holding the signed poles but not zero. -/

@[expose] public section
noncomputable section
namespace FiveZones.Coverage.Intro

open Real Set SphericalZones
open scoped RealInnerProductSpace BigOperators

variable {d : ℕ}

/-- Rescaling every vector by a nonzero scalar does not change the span. -/
theorem span_range_inv_smul (u : Fin 5 → Vec d) (c : Fin 5 → ℝ) (hc : ∀ i, c i ≠ 0) :
    Submodule.span ℝ (Set.range fun i => (c i)⁻¹ • u i) = Submodule.span ℝ (Set.range u) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have h : u i = c i • ((c i)⁻¹ • u i) := by rw [smul_smul, mul_inv_cancel₀ (hc i), one_smul]
    rw [SetLike.mem_coe, h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- The kernel of the readings map is the orthogonal complement of the span. -/
theorem ker_readings (v : Fin 5 → Vec d) :
    LinearMap.ker (LinearMap.pi fun i => innerₛₗ ℝ (v i)) =
      (Submodule.span ℝ (Set.range v))ᗮ := by
  ext x
  rw [LinearMap.mem_ker, Submodule.mem_orthogonal]
  constructor
  · intro hx w hw
    have hx' : ∀ i, ⟪v i, x⟫ = 0 := fun i => by
      have := congrFun hx i
      simpa using this
    induction hw using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      exact hx' i
    | zero => simp
    | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
    | smul a b _ hb => rw [real_inner_smul_left, hb, mul_zero]
  · intro hx
    funext i
    simpa using hx (v i) (Submodule.subset_span ⟨i, rfl⟩)

/-- The hyperplane `∑ p i y i = 0` of `ℝ⁵` has dimension four when `p 0 ≠ 0`. -/
theorem finrank_ker_weights (p : Fin 5 → ℝ) (hp0 : p 0 ≠ 0) :
    Module.finrank ℝ (LinearMap.ker (∑ i, p i • LinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) i)) = 4 := by
  set f := ∑ i, p i • LinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) i with hfdef
  have hf : ∀ y, f y = ∑ i, p i * y i := fun y => by simp [hfdef]
  have hsurj : Function.Surjective f := fun c => by
    refine ⟨fun i => if i = 0 then c / p 0 else 0, ?_⟩
    rw [hf]
    simp
    field_simp
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
    Module.finrank_fin_fun] at h1
  omega

/-- **Proof of Lemma 2.1, second paragraph** (exact statement of `FiveZones.cov_orth`). -/
theorem cov_orth_proved (u : Fin 5 → Vec d) (β : Fin 5 → ℝ) (hpos : ∀ i, 0 < β i)
    (hlt : ∀ i, β i < π / 2)
    (hrank : Module.finrank ℝ (Submodule.span ℝ (Set.range u)) = 4)
    (p : Fin 5 → ℝ) (hp : ∀ i, 0 < p i) (hdep : ∑ i, p i • ((sin (β i))⁻¹ • u i) = 0) :
    let v : Fin 5 → Vec d := fun i => (sin (β i))⁻¹ • u i
    Set.range (fun x : Vec d => fun i => ⟪v i, x⟫) = {y : Fin 5 → ℝ | ∑ i, p i * y i = 0} ∧
    ∀ e : Signs 5, (∃ i j, e i ≠ e j) →
      (∃ y : Fin 5 → ℝ, ∑ i, p i * y i = 0 ∧ ∀ i, 0 < (if e i then 1 else -1) * y i) ∧
      (∃ x : Vec d, ∀ i, 0 < ⟪oriented v e i, x⟫) ∧
      (0 : Vec d) ∉ convexHull ℝ (Set.range (oriented v e)) := by
  intro v
  have hs : ∀ i, 0 < sin (β i) := fun i =>
    sin_pos_of_pos_of_lt_pi (hpos i) (by linarith [hlt i, pi_pos])
  set L : Vec d →ₗ[ℝ] (Fin 5 → ℝ) := LinearMap.pi fun i => innerₛₗ ℝ (v i) with hLdef
  have hL : ∀ x i, L x i = ⟪v i, x⟫ := fun x i => by simp [hLdef]
  set f := ∑ i, p i • LinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) i with hfdef
  have hf : ∀ y, f y = ∑ i, p i * y i := fun y => by simp [hfdef]
  -- the range of the readings map has dimension four
  have hspan : Module.finrank ℝ (Submodule.span ℝ (Set.range v)) = 4 := by
    rw [span_range_inv_smul u (fun i => sin (β i)) (fun i => (hs i).ne'), hrank]
  have hdim : Module.finrank ℝ (LinearMap.range L) = 4 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker L
    have h2 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ (Set.range v))
    rw [ker_readings v] at h1
    omega
  -- it lies in the hyperplane `p^⊥`
  have hle : LinearMap.range L ≤ LinearMap.ker f := by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, hf]
    simp only [hL]
    have h : ∑ i, p i * ⟪v i, x⟫ = ⟪∑ i, p i • v i, x⟫ := by
      rw [sum_inner]
      simp only [real_inner_smul_left]
    rw [h]
    have hdep' : ∑ i, p i • v i = 0 := hdep
    rw [hdep', inner_zero_left]
  have heq : LinearMap.range L = LinearMap.ker f :=
    Submodule.eq_of_le_of_finrank_eq hle (by rw [hdim, finrank_ker_weights p (hp 0).ne'])
  have hpre : ∀ y : Fin 5 → ℝ, ∑ i, p i * y i = 0 → ∃ x : Vec d, ∀ i, ⟪v i, x⟫ = y i := by
    intro y hy
    have hmem : y ∈ LinearMap.range L := by rw [heq, LinearMap.mem_ker, hf]; exact hy
    obtain ⟨x, hx⟩ := hmem
    exact ⟨x, fun i => by rw [← hL, hx]⟩
  have hrange : Set.range (fun x : Vec d => fun i => ⟪v i, x⟫) =
      {y : Fin 5 → ℝ | ∑ i, p i * y i = 0} := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      have hm : L x ∈ LinearMap.ker f := hle ⟨x, rfl⟩
      rw [LinearMap.mem_ker, hf] at hm
      show ∑ i, p i * ⟪v i, x⟫ = 0
      simpa only [hL] using hm
    · intro hy
      obtain ⟨x, hx⟩ := hpre y hy
      exact ⟨x, funext hx⟩
  refine ⟨hrange, fun e he => ?_⟩
  -- a plus wall and a minus wall
  obtain ⟨i0, j0, hij⟩ := he
  obtain ⟨a, b, ha, hb⟩ : ∃ a b, e a = true ∧ e b = false := by
    cases h : e i0
    · exact ⟨j0, i0, by cases h' : e j0 <;> simp_all, h⟩
    · exact ⟨i0, j0, h, by cases h' : e j0 <;> simp_all⟩
  set Sp : ℝ := ∑ i, if e i then p i else 0 with hSp
  set Sm : ℝ := ∑ i, if e i then 0 else p i with hSm
  have hSp0 : 0 < Sp := Finset.sum_pos' (fun i _ => by split_ifs <;> linarith [hp i])
    ⟨a, Finset.mem_univ _, by simp [ha, hp a]⟩
  have hSm0 : 0 < Sm := Finset.sum_pos' (fun i _ => by split_ifs <;> linarith [hp i])
    ⟨b, Finset.mem_univ _, by simp [hb, hp b]⟩
  set y : Fin 5 → ℝ := fun i => if e i then Sm else -Sp with hy
  have hysum : ∑ i, p i * y i = 0 := by
    have h : ∀ i, p i * y i = (if e i then p i else 0) * Sm - (if e i then 0 else p i) * Sp := by
      intro i
      cases h : e i <;> simp [hy, h]
    rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.sum_mul, ← hSp, ← hSm]
    ring
  have hysign : ∀ i, 0 < (if e i then 1 else -1) * y i := by
    intro i
    cases h : e i <;> simp [hy, h, hSp0, hSm0]
  obtain ⟨x, hx⟩ := hpre y hysum
  have hxpos : ∀ i, 0 < ⟪oriented v e i, x⟫ := by
    intro i
    have h1 := hysign i
    have h2 := hx i
    cases h : e i
    · have ho : oriented v e i = -(v i) := by simp [oriented, h]
      rw [ho, inner_neg_left, h2]
      rw [h] at h1
      norm_num at h1
      linarith
    · have ho : oriented v e i = v i := by simp [oriented, h]
      rw [ho, h2]
      rw [h] at h1
      norm_num at h1
      linarith
  refine ⟨⟨y, hysum, hysign⟩, ⟨x, hxpos⟩, fun h0 => ?_⟩
  have hconv : Convex ℝ {z : Vec d | 0 < innerₛₗ ℝ x z} :=
    convex_halfSpace_gt (innerₛₗ ℝ x).isLinear 0
  have hsub : Set.range (oriented v e) ⊆ {z : Vec d | 0 < innerₛₗ ℝ x z} := by
    rintro _ ⟨i, rfl⟩
    show 0 < innerₛₗ ℝ x (oriented v e i)
    rw [innerₛₗ_apply_apply, real_inner_comm]
    exact hxpos i
  have := convexHull_min hsub hconv h0
  simp at this

end FiveZones.Coverage.Intro
