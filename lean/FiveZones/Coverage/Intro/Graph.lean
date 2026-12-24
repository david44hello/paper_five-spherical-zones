/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Defs
public import FiveZones.Family
public import FiveZones.Checks
public import SphericalZones.Definitions
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

/-! # Coverage, proof of Lemma 2.1, third paragraph

The graph of the sixteen antipodal sign pairs (two pairs joined when they differ by one flip).

Method. A sign `a` is encoded by the bitmask `enc a < 32`. Two signs are in the same pair exactly
when their masks differ by `0` or `31`, and `b` is in the closed neighbourhood of `a` exactly when
the masks differ by a mask of weight `0, 1, 4` or `5` (twelve masks). These two transfer facts are
checked by the kernel once over the `1024` pairs of signs; after rewriting with them, each finite
claim is a kernel check on cheap bit operations. The inclusion-exclusion count for three pairs is
derived from the counts six and two of closed neighbourhoods and of their pairwise intersections.

(The imports are those of `FiveZones.Paper.Coverage`, so that the decidability instances inside the
statement elaborate exactly as there.) -/

@[expose] public section
noncomputable section
namespace FiveZones.Coverage.Intro

open SphericalZones FiveZones

/-- `a, b` are the same antipodal pair (the `same` of the statement). -/
def gSame : Signs 5 → Signs 5 → Bool := fun a b => decide (a = b ∨ a = fun i => !(b i))

/-- `b` is in the closed neighbourhood of `a` (the `nb` of the statement). -/
def gNb : Signs 5 → Signs 5 → Bool := fun a b =>
  gSame a b || decide (∃ x : Fin 5, gSame (Function.update a x (!(a x))) b = true)

/-- `a, b` are neighbours (the `adj` of the statement). -/
def gAdj : Signs 5 → Signs 5 → Bool := fun a b => !(gSame a b) && gNb a b

/-- The bitmask of a sign. -/
def enc (a : Signs 5) : ℕ :=
  (a 0).toNat + 2 * (a 1).toNat + 4 * (a 2).toNat + 8 * (a 3).toNat + 16 * (a 4).toNat

/-- Same pair: the masks differ by no wall or by all five. -/
def sameN (x y : ℕ) : Bool := x ^^^ y == 0 || x ^^^ y == 31

/-- Closed neighbourhood: the masks differ by `0, 1, 4` or `5` walls. -/
def nbN (x y : ℕ) : Bool :=
  let z := x ^^^ y
  z == 0 || z == 31 || z == 1 || z == 2 || z == 4 || z == 8 || z == 16 ||
    z == 30 || z == 29 || z == 27 || z == 23 || z == 15

def adjN (x y : ℕ) : Bool := !(sameN x y) && nbN x y

theorem gSame_eq : ∀ a b : Signs 5, gSame a b = sameN (enc a) (enc b) := by decide +kernel

theorem gNb_eq : ∀ a b : Signs 5, gNb a b = nbN (enc a) (enc b) := by decide +kernel

theorem gAdj_eq (a b : Signs 5) : gAdj a b = adjN (enc a) (enc b) := by
  simp only [gAdj, gSame_eq, gNb_eq, adjN]

theorem g1 : (pairReps : Finset (Signs 5)).card = 16 := by decide +kernel

theorem g2 : ∀ a : Signs 5, (pairReps.filter fun b => gNb a b = true).card = 6 := by
  simp only [gNb_eq]
  decide +kernel

theorem g3 : ∀ a b : Signs 5, gSame a b = false →
    (pairReps.filter fun c => gNb a c = true ∧ gNb b c = true).card = 2 := by
  simp only [gSame_eq, gNb_eq]
  decide +kernel

theorem g4 : ∀ a b c : Signs 5, gAdj a b = true → gNb a c = true → gNb b c = true →
    gSame c a = true ∨ gSame c b = true := by
  simp only [gAdj_eq, gSame_eq, gNb_eq]
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem g5 : ∀ a b c : Signs 5, gSame a b = false → gAdj a b = false → gNb a c = true →
    gNb b c = true → gAdj a c = true ∧ gAdj c b = true := by
  simp only [gAdj_eq, gSame_eq, gNb_eq]
  decide +kernel

theorem g6 : ∀ a b : Signs 5, ∃ c : Signs 5, gNb a c = true ∧ gNb c b = true := by
  simp only [gNb_eq]
  decide +kernel

theorem g7 : ∀ a b : Signs 5,
    (pairReps.filter fun c => gNb a c = true ∨ gNb b c = true).card ≤ 10 := by
  simp only [gNb_eq]
  decide +kernel

/-- Inclusion-exclusion for three distinct pairs, from the counts `6` and `2`. -/
theorem g8 : ∀ a b c : Signs 5, gSame a b = false → gSame a c = false → gSame b c = false →
    (pairReps.filter fun x => gNb a x = true ∨ gNb b x = true ∨ gNb c x = true).card =
      12 + (pairReps.filter fun x => gNb a x = true ∧ gNb b x = true ∧ gNb c x = true).card := by
  intro a b c hab hac hbc
  have hA := g2 a
  have hB := g2 b
  have hC := g2 c
  have hAB := g3 a b hab
  have hAC := g3 a c hac
  have hBC := g3 b c hbc
  simp only [Finset.filter_or, Finset.filter_and] at hAB hAC hBC ⊢
  set A := pairReps.filter fun x : Signs 5 => gNb a x = true
  set B := pairReps.filter fun x : Signs 5 => gNb b x = true
  set C := pairReps.filter fun x : Signs 5 => gNb c x = true
  have e1 := Finset.card_union_add_card_inter A (B ∪ C)
  have e2 := Finset.card_union_add_card_inter B C
  have e3 : A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C) := Finset.inter_union_distrib_left A B C
  have e4 := Finset.card_union_add_card_inter (A ∩ B) (A ∩ C)
  have e5 : (A ∩ B) ∩ (A ∩ C) = A ∩ (B ∩ C) := by
    ext x
    simp only [Finset.mem_inter]
    tauto
  rw [e3] at e1
  rw [e5] at e4
  omega

theorem g9 : ∀ a b c : Signs 5, gAdj a b = true → gAdj b c = true → gAdj a c = false := by
  simp only [gAdj_eq]
  decide +kernel

theorem g10 : ∀ a b c : Signs 5, gSame a b = false → gSame a c = false → gAdj b c = true →
    gAdj a b = false → gAdj a c = false →
    ¬ ∃ x : Signs 5, gNb a x = true ∧ gNb b x = true ∧ gNb c x = true := by
  simp only [gAdj_eq, gSame_eq, gNb_eq]
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem g11 : ∀ a b c : Signs 5, gSame a b = false → gSame a c = false → gSame b c = false →
    (gAdj b a = true ∨ gAdj b c = true) → (gAdj c a = true ∨ gAdj c b = true) →
    (∃ x : Signs 5, gNb a x = true ∧ gNb b x = true ∧ gNb c x = true) →
    (gAdj a b = true ∧ gAdj a c = true ∧ gAdj b c = false) ∨
    (gAdj b a = true ∧ gAdj b c = true ∧ gAdj a c = false) ∨
    (gAdj c a = true ∧ gAdj c b = true ∧ gAdj a b = false) := by
  simp only [gAdj_eq, gSame_eq, gNb_eq]
  decide +kernel

/-- **Proof of Lemma 2.1, third paragraph** (exact statement of `FiveZones.cov_graph`). -/
theorem cov_graph_proved :
    let same : Signs 5 → Signs 5 → Bool := fun a b => decide (a = b ∨ a = fun i => !(b i))
    let nb : Signs 5 → Signs 5 → Bool := fun a b =>
      same a b || decide (∃ x : Fin 5, same (Function.update a x (!(a x))) b = true)
    let adj : Signs 5 → Signs 5 → Bool := fun a b => !(same a b) && nb a b
    (pairReps : Finset (Signs 5)).card = 16 ∧
    (∀ a : Signs 5, (pairReps.filter fun b => nb a b = true).card = 6) ∧
    (∀ a b : Signs 5, same a b = false →
      (pairReps.filter fun c => nb a c = true ∧ nb b c = true).card = 2) ∧
    (∀ a b c : Signs 5, adj a b = true → nb a c = true → nb b c = true →
      same c a = true ∨ same c b = true) ∧
    (∀ a b c : Signs 5, same a b = false → adj a b = false → nb a c = true → nb b c = true →
      adj a c = true ∧ adj c b = true) ∧
    (∀ a b : Signs 5, ∃ c : Signs 5, nb a c = true ∧ nb c b = true) ∧
    (∀ a b : Signs 5, (pairReps.filter fun c => nb a c = true ∨ nb b c = true).card ≤ 10) ∧
    (∀ a b c : Signs 5, same a b = false → same a c = false → same b c = false →
      (pairReps.filter fun x => nb a x = true ∨ nb b x = true ∨ nb c x = true).card =
        12 + (pairReps.filter fun x => nb a x = true ∧ nb b x = true ∧ nb c x = true).card) ∧
    (∀ a b c : Signs 5, adj a b = true → adj b c = true → adj a c = false) ∧
    (∀ a b c : Signs 5, same a b = false → same a c = false → adj b c = true →
      adj a b = false → adj a c = false →
      ¬ ∃ x : Signs 5, nb a x = true ∧ nb b x = true ∧ nb c x = true) ∧
    (∀ a b c : Signs 5, same a b = false → same a c = false → same b c = false →
      (adj b a = true ∨ adj b c = true) → (adj c a = true ∨ adj c b = true) →
      (∃ x : Signs 5, nb a x = true ∧ nb b x = true ∧ nb c x = true) →
      (adj a b = true ∧ adj a c = true ∧ adj b c = false) ∨
      (adj b a = true ∧ adj b c = true ∧ adj a c = false) ∨
      (adj c a = true ∧ adj c b = true ∧ adj a b = false)) := by
  intro same nb adj
  exact ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11⟩

end FiveZones.Coverage.Intro
