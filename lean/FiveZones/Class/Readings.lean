/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Class.Signs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-! # Scaled readings (Section 2)

The scaled reading of a vector `x` on wall `i` is `v_i · x` with `v_i = u_i / sin β_i`. Under a
dependence `∑ p_i v_i = 0` the readings of every vector satisfy `∑ p_i (v_i · x) = 0`. A vector in the
span of the poles is determined by its readings, and when `p_h ≠ 0` already by its readings on the
walls other than `h`. A tight wall of a weak solution has reading `±1`. -/

@[expose] public section
noncomputable section
namespace FiveZones.Class

open Real Set SphericalZones FiveZones
open scoped RealInnerProductSpace BigOperators

variable {d n : ℕ} {u : Fin n → Vec d} {β : Fin n → ℝ}

/-- The scaled reading `v_i · x`. -/
def rd (u : Fin n → Vec d) (β : Fin n → ℝ) (i : Fin n) (x : Vec d) : ℝ := ⟪scaled u β i, x⟫

theorem rd_add (i : Fin n) (x y : Vec d) : rd u β i (x + y) = rd u β i x + rd u β i y :=
  inner_add_right _ _ _

theorem rd_sub (i : Fin n) (x y : Vec d) : rd u β i (x - y) = rd u β i x - rd u β i y :=
  inner_sub_right _ _ _

theorem rd_smul (i : Fin n) (a : ℝ) (x : Vec d) : rd u β i (a • x) = a * rd u β i x :=
  real_inner_smul_right _ _ _

theorem rd_sum {ι : Type*} (s : Finset ι) (i : Fin n) (c : ι → ℝ) (X : ι → Vec d) :
    rd u β i (∑ k ∈ s, c k • X k) = ∑ k ∈ s, c k * rd u β i (X k) := by
  simp only [rd, inner_sum, real_inner_smul_right]

theorem rd_dep {p : Fin n → ℝ} (hdep : ∑ i, p i • scaled u β i = 0) (x : Vec d) :
    ∑ i, p i * rd u β i x = 0 := by
  have : ⟪∑ i, p i • scaled u β i, x⟫ = ∑ i, p i * rd u β i x := by
    simp only [rd, sum_inner, real_inner_smul_left]
  rw [← this, hdep, inner_zero_left]

/-- A tight wall of sign `e` has reading `+1` or `-1`. -/
theorem rd_of_tight (hs : ∀ i, 0 < sin (β i)) {e : Signs n} {i : Fin n} {x : Vec d}
    (h : ⟪oriented u e i, x⟫ = sin (β i)) : rd u β i x = if e i then 1 else -1 := by
  have hsi := (hs i).ne'
  unfold rd scaled
  rw [real_inner_smul_left]
  unfold oriented at h
  split at h
  · rename_i he; simp only [he, ↓reduceIte]; rw [h, inv_mul_cancel₀ hsi]
  · rename_i he
    rw [inner_neg_left] at h
    simp only [he, Bool.false_eq_true, ↓reduceIte]
    rw [show ⟪u i, x⟫ = -sin (β i) by linarith, mul_neg, inv_mul_cancel₀ hsi]

/-- Two vectors in the pole span with the same readings are equal. -/
theorem eq_of_rd (hs : ∀ i, sin (β i) ≠ 0) {x y : Vec d}
    (hx : x ∈ Submodule.span ℝ (Set.range u)) (hy : y ∈ Submodule.span ℝ (Set.range u))
    (h : ∀ i, rd u β i x = rd u β i y) : x = y := by
  have hz : x - y ∈ Submodule.span ℝ (Set.range u) := Submodule.sub_mem _ hx hy
  have hi : ∀ i, ⟪u i, x - y⟫ = 0 := fun i => by
    have := h i
    unfold rd scaled at this
    rw [real_inner_smul_left, real_inner_smul_left] at this
    rw [inner_sub_right, mul_left_cancel₀ (inv_ne_zero (hs i)) this, sub_self]
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hz
  have h0 : ⟪x - y, x - y⟫ = 0 := by
    nth_rewrite 1 [← hc]
    rw [sum_inner]
    exact Finset.sum_eq_zero fun i _ => by rw [real_inner_smul_left, hi i, mul_zero]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)

/-- A statement about the five walls, wall by wall. -/
theorem fin5_cases {P : Fin 5 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) :
    ∀ i, P i := by
  intro i; fin_cases i
  exacts [h0, h1, h2, h3, h4]

/-- Under a dependence with `p h ≠ 0`, two vectors of the pole span with equal readings on every wall
other than `h` are equal. -/
theorem eq_of_rd_but (hs : ∀ i, sin (β i) ≠ 0) {p : Fin n → ℝ}
    (hdep : ∑ i, p i • scaled u β i = 0) {h : Fin n} (hph : p h ≠ 0) {x y : Vec d}
    (hx : x ∈ Submodule.span ℝ (Set.range u)) (hy : y ∈ Submodule.span ℝ (Set.range u))
    (hr : ∀ i, i ≠ h → rd u β i x = rd u β i y) : x = y := by
  refine eq_of_rd hs hx hy fun i => ?_
  by_cases hih : i = h
  · subst hih
    have e1 := rd_dep hdep x
    have e2 := rd_dep hdep y
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at e1 e2
    have : ∑ k ∈ Finset.univ.erase i, p k * rd u β k x =
        ∑ k ∈ Finset.univ.erase i, p k * rd u β k y :=
      Finset.sum_congr rfl fun k hk => by rw [hr k (Finset.ne_of_mem_erase hk)]
    have h3 : p i * rd u β i x = p i * rd u β i y := by linarith
    exact mul_left_cancel₀ hph h3
  · exact hr i hih

/-- Weak solutions of two signs differing on a wall are different. -/
theorem weak_ne (hs : ∀ i, 0 < sin (β i)) {e f : Signs n} {i : Fin n} (hef : e i ≠ f i)
    {x y : Vec d} (hx : x ∈ weakCell u β e) (hy : y ∈ weakCell u β f) : x ≠ y := by
  rintro rfl
  have h1 := hx.2 i
  have h2 := hy.2 i
  have := hs i
  unfold oriented at h1 h2
  have hsi := hs i
  cases he : e i <;> cases hf : f i <;> simp_all [inner_neg_left] <;> linarith [hs i]

end FiveZones.Class
