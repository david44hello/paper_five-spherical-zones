/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Basic
public import FiveZones.Class.Path
public import FiveZones.Class.Witness
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.Linarith

/-! # Signs and contacts (Sections 1 and 2)

Five rows of the paper about signs and contacts.

* `tangent_witness_isolated_proved`: two different signs differ at a wall, whose two weak
  inequalities `sin β ≤ ±⟪u i, x⟫` cannot both hold.
* `root_absent_proved`: the all-positive sign `minusOn ∅` is the root of `Class`, absent under a
  positive dependence of the scaled poles.
* `dependence_unique_proved`: a dependence with one zero coefficient vanishes (`Class.dep_eq_zero`);
  hence a nonzero dependence has no zero coefficient and every dependence is a multiple of it.
* `six_components_proved`: the components are the nonempty cells, the live signs are six, and
  distinct signs have disjoint cells.
* `isolated_contacts_proved`: a unit vector outside the open zones lies in the weak cell of its own
  sign pattern; that sign is live (the point is in the closure of the cell) or tangent (the point is
  the unique weak witness). The twenty witnesses of the tangent signs are isolated, because near a
  witness the signs of the `⟪u i, ·⟫` do not change. -/

@[expose] public section
noncomputable section
namespace FiveZones

open Real Set SphericalZones
open scoped RealInnerProductSpace BigOperators

variable {d : ℕ}

namespace Contacts

variable {n : ℕ} {u : Fin n → Vec d} {β : Fin n → ℝ}

/-- At a wall where two signs differ, their oriented poles are opposite. -/
theorem oriented_of_ne (u : Fin n → Vec d) {e e' : Signs n} {i : Fin n} (h : e' i ≠ e i) :
    oriented u e' i = -oriented u e i := by
  unfold oriented
  cases h1 : e' i <;> cases h2 : e i <;> simp_all

theorem weak_of_cell {e : Signs n} {x : Vec d} (hx : x ∈ cell u β e) : x ∈ weakCell u β e :=
  ⟨hx.1, fun i => (hx.2 i).le⟩

/-- The unit vectors outside the open zones. -/
def contactSet (u : Fin n → Vec d) (β : Fin n → ℝ) : Set (Vec d) :=
  {y | ‖y‖ = 1 ∧ ∀ i, sin (β i) ≤ |⟪u i, y⟫|}

theorem abs_inner_oriented (u : Fin n → Vec d) (e : Signs n) (i : Fin n) (y : Vec d) :
    |⟪oriented u e i, y⟫| = |⟪u i, y⟫| := by
  unfold oriented
  split
  · rfl
  · rw [inner_neg_left, abs_neg]

theorem weak_sub_contact (e : Signs n) : weakCell u β e ⊆ contactSet u β := fun y hy =>
  ⟨hy.1, fun i => (hy.2 i).trans ((le_abs_self _).trans (abs_inner_oriented u e i y).le)⟩

theorem isClosed_contact (u : Fin n → Vec d) (β : Fin n → ℝ) : IsClosed (contactSet u β) := by
  unfold contactSet
  rw [Set.ofPred_and, Set.ofPred_forall]
  refine (isClosed_eq continuous_norm continuous_const).inter (isClosed_iInter fun i => ?_)
  exact isClosed_le continuous_const (by fun_prop)

/-- A unit vector outside the open zones solves the weak inequalities of its own sign pattern. -/
theorem exists_weak_of_contact {y : Vec d} (hy : y ∈ contactSet u β) :
    ∃ e : Signs n, y ∈ weakCell u β e := by
  refine ⟨fun i => decide (0 < ⟪u i, y⟫), hy.1, fun i => ?_⟩
  have h := hy.2 i
  unfold oriented
  split_ifs with hd
  · have hp : 0 < ⟪u i, y⟫ := by simpa using hd
    rwa [abs_of_pos hp] at h
  · have hp : ⟪u i, y⟫ ≤ 0 := by simpa using hd
    rw [inner_neg_left]
    rwa [abs_of_nonpos hp] at h

open Classical in
/-- A chosen weak solution of a sign (zero if there is none). -/
def wit (u : Fin n → Vec d) (β : Fin n → ℝ) (e : Signs n) : Vec d :=
  if h : (weakCell u β e).Nonempty then h.some else 0

theorem wit_mem {e : Signs n} (h : (weakCell u β e).Nonempty) : wit u β e ∈ weakCell u β e := by
  unfold wit
  rw [dite_eq_left h]
  exact h.some_mem

theorem eq_wit (hn : 0 < n) (hpos : ∀ i, 0 < β i) (hlt : ∀ i, β i < π / 2) {e : Signs n}
    (he : Tangent u β e) {y : Vec d} (hy : y ∈ weakCell u β e) : y = wit u β e := by
  obtain ⟨x0, -, huniq⟩ := Class.tangent_unique_witness_proof hn u β hpos hlt e he
  rw [huniq y hy, huniq _ (wit_mem he.2)]

theorem neg_mem_weak_reverse {e : Signs n} {x : Vec d} (hx : x ∈ weakCell u β e) :
    -x ∈ weakCell u β (reverseSigns e) := by
  refine ⟨by rw [norm_neg]; exact hx.1, fun i => ?_⟩
  rw [oriented_reverse, inner_neg_left, inner_neg_right, neg_neg]
  exact hx.2 i

end Contacts

/-! ## Section 2, before Lemma 2.1 -/

/-- Section 2, before Lemma 2.1: the weak witness of a tangent sign satisfies the weak inequalities
of no other sign. -/
theorem tangent_witness_isolated_proved {n : ℕ} (u : Fin n → Vec d) (β : Fin n → ℝ)
    (hpos : ∀ i, 0 < β i) (hlt : ∀ i, β i < π / 2) (e : Signs n) (x : Vec d) (hx : x ∈ weakCell u β e) (e' : Signs n)
    (he' : e' ≠ e) : x ∉ weakCell u β e' := by
  rintro ⟨-, hw'⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.mp he'
  have h1 := hx.2 i
  have h2 := hw' i
  rw [Contacts.oriented_of_ne u hi, inner_neg_left] at h2
  have hs := Class.sin_pos_of_bounds hpos hlt i
  linarith

/-- Section 2, before Lemma 2.1: when the scaled poles have a positive dependence, the all-positive
sign is absent. -/
theorem root_absent_proved {n : ℕ} (hn : 1 ≤ n) (u : Fin n → Vec d) (β : Fin n → ℝ)
    (hpos : ∀ i, 0 < β i) (hlt : ∀ i, β i < π / 2) (p : Fin n → ℝ) (hp : ∀ i, 0 < p i) (hdep : ∑ i, p i • ((sin (β i))⁻¹ • u i) = 0) :
    Absent u β (minusOn ∅) := by
  have hroot : (minusOn ∅ : Signs n) = Class.root := by
    funext i
    simp [minusOn, Class.root]
  rw [hroot]
  exact Class.root_absent (Class.sin_pos_of_bounds hpos hlt) hp (by omega) hdep

set_option linter.unusedVariables false in
/-- Section 2, before Lemma 2.1: the linear dependence of the five poles is unique up to scale and
has no zero coefficient. -/
theorem dependence_unique_proved (u : Fin 5 → Vec d)
    (hrank : Module.finrank ℝ (Submodule.span ℝ (Set.range u)) = 4)
    (hfour : ∀ s : Finset (Fin 5), s.card = 4 → LinearIndependent ℝ (fun i : s => u i))
    (μ ν : Fin 5 → ℝ) (hμ : ∑ i, μ i • u i = 0) (hν : ∑ i, ν i • u i = 0) (hν0 : ν ≠ 0) :
    (∃ c : ℝ, μ = c • ν) ∧ ∀ i, ν i ≠ 0 := by
  have hnz : ∀ i, ν i ≠ 0 := fun i hi => hν0 (Class.dep_eq_zero hfour hν hi)
  refine ⟨⟨μ 0 / ν 0, ?_⟩, hnz⟩
  set w := μ - (μ 0 / ν 0) • ν with hw
  have hwdep : ∑ i, w i • u i = 0 := by
    simp only [hw, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_smul, mul_smul,
      Finset.sum_sub_distrib, ← Finset.smul_sum, hμ, hν, smul_zero, sub_zero]
  have hw0 : w 0 = 0 := by
    simp only [hw, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [div_mul_cancel₀ _ (hnz 0), sub_self]
  have hz := Class.dep_eq_zero hfour hwdep hw0
  funext i
  have hi := congrFun hz i
  simp only [hw, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
  linarith

/-! ## Section 1 -/

set_option linter.unusedVariables false in
/-- Abstract and Section 1, first paragraph: under the hypotheses of Theorem 1.1 the five bands leave
six gaps, that is, the complement of the closed zones has exactly six components. -/
theorem six_components_proved (u : Fin 5 → Vec d) (β : Fin 5 → ℝ)
    (hu : ∀ i, ‖u i‖ = 1) (hpos : ∀ i, 0 < β i) (hlt : ∀ i, β i < π / 2)
    (hrank : Module.finrank ℝ (Submodule.span ℝ (Set.range u)) = 4)
    (hfour : ∀ s : Finset (Fin 5), s.card = 4 → LinearIndependent ℝ (fun i : s => u i))
    (hlive : (livePairs u β).card = 3) (htan : (tangentPairs u β).card = 10) :
    (components u β).ncard = 6 := by
  classical
  rw [components_eq_cells_proved u β (by norm_num) hu (fun i => (hpos i).le)
    (fun i => (hlt i).le)]
  have hset : {C | ∃ e : Signs 5, (cell u β e).Nonempty ∧ C = cell u β e} =
      (((Finset.univ.filter (Live u β)).image (cell u β) : Finset (Set (Vec d))) :
        Set (Set (Vec d))) := by
    ext C
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨e, he, rfl⟩; exact ⟨e, he, rfl⟩
    · rintro ⟨e, he, rfl⟩; exact ⟨e, he, rfl⟩
  rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injOn]
  · have h := Class.card_live_all u β
    omega
  · intro e he e' he' heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at he he'
    by_contra hne
    obtain ⟨x, hx⟩ := he
    have hx' : x ∈ cell u β e' := by rw [← heq]; exact hx
    exact tangent_witness_isolated_proved u β hpos hlt e x (Contacts.weak_of_cell hx) e'
      (Ne.symm hne) (Contacts.weak_of_cell hx')

set_option linter.unusedVariables false in
/-- Abstract and Section 1, first paragraph: removing only the interiors of the zones leaves the
closures of the six gaps and ten antipodal pairs of isolated points. -/
theorem isolated_contacts_proved (u : Fin 5 → Vec d) (β : Fin 5 → ℝ)
    (hu : ∀ i, ‖u i‖ = 1) (hpos : ∀ i, 0 < β i) (hlt : ∀ i, β i < π / 2)
    (hrank : Module.finrank ℝ (Submodule.span ℝ (Set.range u)) = 4)
    (hfour : ∀ s : Finset (Fin 5), s.card = 4 → LinearIndependent ℝ (fun i : s => u i))
    (hlive : (livePairs u β).card = 3) (htan : (tangentPairs u β).card = 10) :
    ∃ T : Finset (Vec d), T.card = 20 ∧ (∀ x ∈ T, -x ∈ T) ∧
      (∀ x ∈ T, ∃ ε > 0, Metric.ball x ε ∩
        {y : Vec d | ‖y‖ = 1 ∧ ∀ i, sin (β i) ≤ |⟪u i, y⟫|} = {x}) ∧
      {y : Vec d | ‖y‖ = 1 ∧ ∀ i, sin (β i) ≤ |⟪u i, y⟫|} =
        (⋃ e ∈ {e : Signs 5 | Live u β e}, closure (cell u β e)) ∪ (T : Set (Vec d)) := by
  classical
  have hs := Class.sin_pos_of_bounds hpos hlt
  have hn : (0 : ℕ) < 5 := by norm_num
  set T := (Finset.univ.filter (Tangent u β)).image (Contacts.wit u β) with hT
  have hmemT (x : Vec d) : x ∈ T ↔ ∃ e, Tangent u β e ∧ Contacts.wit u β e = x := by
    simp only [hT, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  · -- twenty distinct witnesses
    rw [hT, Finset.card_image_of_injOn]
    · have h := Class.card_tangent_all u β
      omega
    · intro e he e' he' heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at he he'
      by_contra hne
      have hw' := Contacts.wit_mem he'.2
      rw [← heq] at hw'
      exact tangent_witness_isolated_proved u β hpos hlt e _ (Contacts.wit_mem he.2) e'
        (Ne.symm hne) hw'
  · -- antipodal symmetry
    intro x hx
    obtain ⟨e, he, rfl⟩ := (hmemT x).mp hx
    have hneg := Contacts.neg_mem_weak_reverse (Contacts.wit_mem he.2)
    have hre : Tangent u β (reverseSigns e) :=
      ⟨fun h => he.1 ((Class.live_reverse u β e).mp h), ⟨_, hneg⟩⟩
    exact (hmemT _).mpr ⟨reverseSigns e, hre, (Contacts.eq_wit hn hpos hlt hre hneg).symm⟩
  · -- isolation
    intro x hx
    obtain ⟨e, he, rfl⟩ := (hmemT x).mp hx
    obtain ⟨i0, hi0⟩ : ∃ i0, ∀ i, sin (β i0) ≤ sin (β i) := Finite.exists_min _
    have hxw := Contacts.wit_mem he.2
    refine ⟨sin (β i0), hs i0, ?_⟩
    ext y
    simp only [Set.mem_inter_iff, Metric.mem_ball, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hyx, hy⟩
      refine Contacts.eq_wit hn hpos hlt he ⟨hy.1, fun i => ?_⟩
      have hcs := real_inner_le_norm (oriented u e i) (Contacts.wit u β e - y)
      rw [oriented_unit hu e i, one_mul, inner_sub_right, ← dist_eq_norm, dist_comm] at hcs
      have hpos' : 0 < ⟪oriented u e i, y⟫ := by
        linarith [hxw.2 i, hi0 i]
      rw [← abs_of_pos hpos', Contacts.abs_inner_oriented]
      exact hy.2 i
    · rintro rfl
      exact ⟨by simpa using hs i0, Contacts.weak_sub_contact e hxw⟩
  · -- the contact set
    ext y
    constructor
    · intro hy
      obtain ⟨e, hyw⟩ := Contacts.exists_weak_of_contact hy
      by_cases hl : Live u β e
      · left
        exact Set.mem_iUnion₂.mpr
          ⟨e, hl, Class.live_weak_closure_proof hn u β hpos hlt e hl hyw⟩
      · right
        have ht : Tangent u β e := ⟨hl, ⟨y, hyw⟩⟩
        rw [Finset.mem_coe, hmemT]
        exact ⟨e, ht, (Contacts.eq_wit hn hpos hlt ht hyw).symm⟩
    · rintro (hy | hy)
      · obtain ⟨e, -, hy⟩ := Set.mem_iUnion₂.mp hy
        exact closure_minimal (fun z hz => Contacts.weak_sub_contact e (Contacts.weak_of_cell hz))
          (Contacts.isClosed_contact u β) hy
      · rw [Finset.mem_coe, hmemT] at hy
        obtain ⟨e, he, rfl⟩ := hy
        exact Contacts.weak_sub_contact e (Contacts.wit_mem he.2)

end FiveZones
