/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Defs
public import FiveZones.Class.Hull
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Signs, scaled poles and the omitted-sign argument (proof of Lemma 2.1)

With `v i = u i / sin (β i)`, a sign `e` is live, tangent or absent according to the nearest point of
the convex hull of the signed scaled poles `± v i`. Under a positive linear dependence
`∑ p i • v i = 0` the all-positive sign is absent, and every non-live sign other than the two constant
ones has an absent neighbour: reversing a wall of weight zero. A tangent sign whose only absent
neighbour is reached through the wall `j₀` has all other walls tight at its unique weak solution. -/

@[expose] public section
noncomputable section
namespace FiveZones.Class

open Real Set SphericalZones FiveZones
open scoped RealInnerProductSpace BigOperators

variable {d n : ℕ} (u : Fin n → Vec d) (β : Fin n → ℝ)

/-- Reverse the sign of wall `j`. -/
def flip (e : Signs n) (j : Fin n) : Signs n := Function.update e j (!e j)

/-- The all-positive sign (the root `Z`). -/
def root : Signs n := fun _ => true

/-- The signed scaled poles `ε i v i`, with `v i = u i / sin (β i)`. -/
def sw (e : Signs n) : Fin n → Vec d := fun i => (sin (β i))⁻¹ • oriented u e i

/-- The scaled poles `v i = u i / sin (β i)`. -/
def scaled : Fin n → Vec d := fun i => (sin (β i))⁻¹ • u i

variable {u β}

theorem flip_self (e : Signs n) (j : Fin n) : flip e j j = !e j := by
  simp [flip]

theorem flip_ne (e : Signs n) {i j : Fin n} (h : i ≠ j) : flip e j i = e i := by
  simp [flip, Function.update_of_ne h]

theorem sw_flip (e : Signs n) (j : Fin n) :
    sw u β (flip e j) = Function.update (sw u β e) j (-(sw u β e j)) := by
  funext i
  by_cases h : i = j
  · subst h
    simp only [sw, Function.update_self, oriented, flip_self]
    cases e i <;> simp
  · simp only [sw, Function.update_of_ne h, oriented, flip_ne e h]

theorem sw_root : sw u β root = scaled u β := by
  funext i; simp [sw, scaled, oriented, root]

theorem inner_sw (e : Signs n) (i : Fin n) (x : Vec d) :
    ⟪sw u β e i, x⟫ = ⟪oriented u e i, x⟫ / sin (β i) := by
  rw [sw, real_inner_smul_left, inv_mul_eq_div]

theorem live_iff (hs : ∀ i, 0 < sin (β i)) (e : Signs n) :
    Live u β e ↔ StrictSol (sw u β e) := by
  unfold Live cell StrictSol
  constructor
  · rintro ⟨x, hx, hw⟩
    exact ⟨x, hx, fun i => by rw [inner_sw, one_lt_div (hs i)]; exact hw i⟩
  · rintro ⟨x, hx, hw⟩
    exact ⟨x, hx, fun i => by have := hw i; rwa [inner_sw, one_lt_div (hs i)] at this⟩

theorem weak_iff (hs : ∀ i, 0 < sin (β i)) (e : Signs n) :
    (weakCell u β e).Nonempty ↔ WeakSol (sw u β e) := by
  unfold weakCell WeakSol
  constructor
  · rintro ⟨x, hx, hw⟩
    exact ⟨x, hx, fun i => by rw [inner_sw, one_le_div (hs i)]; exact hw i⟩
  · rintro ⟨x, hx, hw⟩
    exact ⟨x, hx, fun i => by have := hw i; rwa [inner_sw, one_le_div (hs i)] at this⟩

theorem absent_iff (hs : ∀ i, 0 < sin (β i)) (e : Signs n) :
    Absent u β e ↔ ¬ WeakSol (sw u β e) := by
  rw [Absent, weak_iff hs]

/-- The signed dependence coefficients `ε i p i`. -/
def signedCoeff (p : Fin n → ℝ) (e : Signs n) : Fin n → ℝ := fun i => if e i then p i else -p i

theorem signedCoeff_dep (p : Fin n → ℝ) (hdep : ∑ i, p i • scaled u β i = 0) (e : Signs n) :
    ∑ i, signedCoeff p e i • sw u β e i = 0 := by
  rw [← hdep]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [signedCoeff, sw, scaled, oriented]
  cases e i <;> simp

theorem signedCoeff_ne_zero {p : Fin n → ℝ} (hp : ∀ i, 0 < p i) (hn : 0 < n) (e : Signs n) :
    signedCoeff p e ≠ 0 := by
  intro h
  have := congrFun h ⟨0, hn⟩
  simp only [signedCoeff, Pi.zero_apply] at this
  have h0 := hp ⟨0, hn⟩
  split_ifs at this <;> linarith

/-- **The root is absent** under a positive dependence. -/
theorem root_absent (hs : ∀ i, 0 < sin (β i)) {p : Fin n → ℝ} (hp : ∀ i, 0 < p i) (hn : 0 < n)
    (hdep : ∑ i, p i • scaled u β i = 0) : Absent u β root := by
  rw [absent_iff hs, sw_root]
  rintro ⟨x, -, hw⟩
  have h0 : ⟪∑ i, p i • scaled u β i, x⟫ = ∑ i, p i * ⟪scaled u β i, x⟫ := by
    simp only [sum_inner, real_inner_smul_left]
  rw [hdep, inner_zero_left] at h0
  have : 0 < ∑ i, p i * ⟪scaled u β i, x⟫ :=
    Finset.sum_pos (fun i _ => mul_pos (hp i) (by linarith [hw i]))
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  linarith

/-- A sign is constant if all its walls have the same sign. -/
def IsConst (e : Signs n) : Prop := ∀ i j, e i = e j

/-- Under a unique positive dependence, the convex hull of the signed scaled poles of a nonconstant
sign omits zero. -/
theorem hullPt_ne_zero {p : Fin n → ℝ} (hp : ∀ i, 0 < p i)
    (huniq : ∀ μ : Fin n → ℝ, ∑ i, μ i • scaled u β i = 0 → ∃ k : ℝ, μ = k • p)
    {e : Signs n} (he : ¬ IsConst e) {l : Fin n → ℝ} (hl : l ∈ Simplex n) :
    hullPt (sw u β e) l ≠ 0 := by
  intro h0
  have hdep : ∑ i, (l i * (if e i then 1 else -1)) • scaled u β i = 0 := by
    rw [← h0]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [sw, scaled, oriented]
    cases e i <;> simp
  obtain ⟨k, hk⟩ := huniq _ hdep
  have hki (i) : l i * (if e i then 1 else -1) = k * p i := by
    have := congrFun hk i; simpa using this
  obtain ⟨i0, hi0⟩ := exists_pos_weight hl
  apply he
  -- every weight is nonzero and every sign agrees with the sign of `k`
  have hsgn (i) : e i = decide (0 < k) := by
    have hli := hki i
    have hl0 := hl.1 i
    have hpi := hp i
    have h0' := hki i0
    have hpi0 := hp i0
    rcases lt_trichotomy k 0 with hk0 | rfl | hk0
    · have hkp : k * p i < 0 := mul_neg_of_neg_of_pos hk0 hpi
      rw [decide_eq_false (not_lt.mpr hk0.le)]
      cases hei : e i
      · rfl
      · simp [hei] at hli; linarith
    · exfalso
      cases hei0 : e i0 <;> simp [hei0] at h0' <;> linarith
    · have hkp : 0 < k * p i := mul_pos hk0 hpi
      rw [decide_eq_true hk0]
      cases hei : e i
      · simp [hei] at hli; linarith
      · rfl
  intro i j
  rw [hsgn i, hsgn j]

/-- **The omitted-sign argument for signs.** Under a unique positive dependence, every non-live
nonconstant sign has an absent neighbour. -/
theorem exists_absent_flip (hs : ∀ i, 0 < sin (β i)) {p : Fin n → ℝ} (hp : ∀ i, 0 < p i)
    (hn : 0 < n) (hdep : ∑ i, p i • scaled u β i = 0)
    (huniq : ∀ μ : Fin n → ℝ, ∑ i, μ i • scaled u β i = 0 → ∃ k : ℝ, μ = k • p)
    {e : Signs n} (he : ¬ IsConst e) (hlive : ¬ Live u β e) :
    ∃ j, Absent u β (flip e j) := by
  obtain ⟨l, hl⟩ := exists_nearest hn (sw u β e)
  have hy1 : ‖hullPt (sw u β e) l‖ ≤ 1 := by
    rw [live_iff hs, strictSol_iff hl] at hlive; linarith
  obtain ⟨l', hl', hsame, j, hj⟩ := exists_nearest_zero hl (hullPt_ne_zero hp huniq he hl.1)
    (signedCoeff_ne_zero hp hn e) (signedCoeff_dep p hdep e)
  refine ⟨j, ?_⟩
  rw [absent_iff hs, sw_flip]
  exact not_weakSol_flip hl' (hsame ▸ hy1) hj

/-- **Tight walls of a tangent sign.** If the only absent neighbour of a tangent sign is reached
through the wall `j₀`, its weak unit solution is unique and every other wall is tight there. -/
theorem tangent_tight (hs : ∀ i, 0 < sin (β i)) (hn : 0 < n) {e : Signs n}
    (he : Tangent u β e) {j₀ : Fin n} (hone : ∀ j, j ≠ j₀ → ¬ Absent u β (flip e j)) :
    ∃ x : Vec d, x ∈ weakCell u β e ∧ (∀ x' ∈ weakCell u β e, x' = x) ∧
      x ∈ Submodule.span ℝ (Set.range u) ∧ ∀ i, i ≠ j₀ → ⟪oriented u e i, x⟫ = sin (β i) := by
  obtain ⟨l, hl⟩ := exists_nearest hn (sw u β e)
  have hy1 : ‖hullPt (sw u β e) l‖ ≤ 1 := by
    have := he.1; rw [live_iff hs, strictSol_iff hl] at this; linarith
  obtain ⟨x0, hx0⟩ := he.2
  have hw0 : ∀ i, 1 ≤ ⟪sw u β e i, x0⟫ := fun i => by
    rw [inner_sw, one_le_div (hs i)]; exact hx0.2 i
  obtain ⟨hxy, hn1⟩ := weakSol_unique hl hy1 hx0.1 hw0
  have hspan : x0 ∈ Submodule.span ℝ (Set.range u) := by
    rw [hxy]
    simp only [hullPt, sw]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ?_)
    have hu : u i ∈ Submodule.span ℝ (Set.range u) := Submodule.subset_span (Set.mem_range_self i)
    unfold oriented; split
    · exact hu
    · exact Submodule.neg_mem _ hu
  refine ⟨x0, hx0, fun x' hx' => ?_, hspan, fun i hi => ?_⟩
  · have hw' : ∀ i, 1 ≤ ⟪sw u β e i, x'⟫ := fun i => by
      rw [inner_sw, one_le_div (hs i)]; exact hx'.2 i
    rw [(weakSol_unique hl hy1 hx'.1 hw').1, ← hxy]
  · have hli : 0 < l i := by
      rcases (hl.1.1 i).lt_or_eq with h | h
      · exact h
      · exfalso
        apply hone i hi
        rw [absent_iff hs, sw_flip]
        exact not_weakSol_flip hl hy1 h.symm
    have ht := nearest_tight hl hli
    rw [hn1, ← hxy, one_pow, real_inner_comm, inner_sw, div_eq_one_iff_eq (hs i).ne'] at ht
    exact ht

end FiveZones.Class
