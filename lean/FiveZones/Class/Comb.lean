/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Class.Signs
public import SphericalZones.Radius

/-! # The graph of antipodal sign pairs (proof of Lemma 2.1, third paragraph)

Finite facts about the sixteen antipodal pairs of signs on five walls, checked by the kernel. Two
signs are in the same pair if they are equal or reversed. The root `Z` is the all-positive sign,
`B_i = minusOn {i}` and `C_ij = minusOn {i, j}`. Given the root and two further absent pairs `a, b`,
each with an absent neighbour, and at most three pairs with no absent neighbour, the three absent
pairs form a path: `B_i, Z, B_j` (centre) or `Z, B_i, C_ij` (endpoint). After relabelling the walls by
`relabel i j` (sending walls `0, 1` to `i, j`) both shapes and the pairs with no absent neighbour are
the canonical ones. -/

@[expose] public section
noncomputable section
namespace FiveZones.Class

open SphericalZones FiveZones

/-- Two signs belong to the same antipodal pair. -/
def SamePair (f g : Signs 5) : Prop := f = g ∨ f = reverseSigns g

instance (f g : Signs 5) : Decidable (SamePair f g) := by unfold SamePair; infer_instance

/-- A sign with walls of both signs. -/
def Nonconst (f : Signs 5) : Prop := ∃ i j, f i ≠ f j

instance (f : Signs 5) : Decidable (Nonconst f) := by unfold Nonconst; infer_instance

/-- The signs in the pairs of `Z`, `a` and `b`. -/
def A3 (a b f : Signs 5) : Prop := SamePair f root ∨ SamePair f a ∨ SamePair f b

instance (a b f : Signs 5) : Decidable (A3 a b f) := by unfold A3; infer_instance

/-- Nonconstant signs with no neighbour in the pairs of `Z`, `a`, `b`. -/
def Out3 (a b f : Signs 5) : Prop := Nonconst f ∧ ∀ x, ¬ A3 a b (flip f x)

instance (a b f : Signs 5) : Decidable (Out3 a b f) := by unfold Out3; infer_instance

/-- The relabelling sending walls `0, 1` to `i, j`. -/
def relabel (i j : Fin 5) : Equiv.Perm (Fin 5) :=
  (Equiv.swap 1 (Equiv.swap 0 i j)).trans (Equiv.swap 0 i)

/-- Canonical centre: absent `B₁, Z, B₂`, live `C₃₄, C₃₅, C₄₅` (walls `0, …, 4`). -/
def CA (f : Signs 5) : Prop :=
  SamePair f root ∨ SamePair f (minusOn {0}) ∨ SamePair f (minusOn {1})
def CL (f : Signs 5) : Prop :=
  SamePair f (minusOn {2, 3}) ∨ SamePair f (minusOn {2, 4}) ∨ SamePair f (minusOn {3, 4})

/-- Canonical endpoint: absent `Z, B₁, C₁₂`, no absent neighbour at `C₂₃, C₂₄, C₂₅`. -/
def EA (f : Signs 5) : Prop :=
  SamePair f root ∨ SamePair f (minusOn {0}) ∨ SamePair f (minusOn {0, 1})
def EL (f : Signs 5) : Prop :=
  SamePair f (minusOn {1, 2}) ∨ SamePair f (minusOn {1, 3}) ∨ SamePair f (minusOn {1, 4})

instance (f : Signs 5) : Decidable (CA f) := by unfold CA; infer_instance
instance (f : Signs 5) : Decidable (CL f) := by unfold CL; infer_instance
instance (f : Signs 5) : Decidable (EA f) := by unfold EA; infer_instance
instance (f : Signs 5) : Decidable (EL f) := by unfold EL; infer_instance

/-- **The path.** The three absent pairs form a path with the root at its centre or at an end. -/
theorem absent_shape : ∀ a b : Signs 5, (∃ x, A3 a b (flip a x)) → (∃ x, A3 a b (flip b x)) →
    a 0 = true → b 0 = true → a ≠ root → b ≠ root → a ≠ b →
    (Finset.univ.filter fun f : Signs 5 => f 0 = true ∧ Out3 a b f).card ≤ 3 →
    (∃ i j : Fin 5, i ≠ j ∧ SamePair a (minusOn {i}) ∧ SamePair b (minusOn {j})) ∨
    (∃ i j : Fin 5, i ≠ j ∧ SamePair a (minusOn {i}) ∧ SamePair b (minusOn {i, j})) ∨
    (∃ i j : Fin 5, i ≠ j ∧ SamePair b (minusOn {i}) ∧ SamePair a (minusOn {i, j})) := by
  decide +kernel

/-- The centre after relabelling. -/
theorem centre_relabel : ∀ i j : Fin 5, i ≠ j → ∀ f : Signs 5,
    (A3 (minusOn {i}) (minusOn {j}) f ↔ CA (f ∘ relabel i j)) ∧
    (Out3 (minusOn {i}) (minusOn {j}) f ↔ CL (f ∘ relabel i j)) := by
  decide +kernel

/-- Six signs (three pairs) have no absent neighbour in the centre shape. -/
theorem centre_out_card : ∀ i j : Fin 5, i ≠ j →
    (Finset.univ.filter (Out3 (minusOn {i}) (minusOn {j}))).card = 6 := by
  decide +kernel

/-- Six signs (three pairs) have no absent neighbour in the endpoint shape. -/
theorem endpoint_out_card : ∀ i j : Fin 5, i ≠ j →
    (Finset.univ.filter (Out3 (minusOn {i}) (minusOn {i, j}))).card = 6 := by
  decide +kernel

/-- Same pair as a representative with first sign `+`. -/
theorem samePair_rep : ∀ f g : Signs 5, g 0 = true →
    (SamePair f g ↔ if f 0 = true then f = g else reverseSigns f = g) := by
  decide +kernel

theorem samePair_congr {a g f : Signs 5} (h : SamePair a g) : SamePair f a ↔ SamePair f g := by
  unfold SamePair at *
  rcases h with rfl | rfl
  · rfl
  · simp only [reverseSigns_reverseSigns]; tauto

/-- The canonical centre sets in the form of the statements. -/
theorem CA_iff_mem : ∀ e : Signs 5, CA e ↔
    (e ∈ ({minusOn {0}, minusOn ∅, minusOn {1}} : Finset (Signs 5)) ∨
      reverseSigns e ∈ ({minusOn {0}, minusOn ∅, minusOn {1}} : Finset (Signs 5))) := by
  decide +kernel

theorem CL_iff_mem : ∀ e : Signs 5, CL e ↔
    (e ∈ ({minusOn {2, 3}, minusOn {2, 4}, minusOn {3, 4}} : Finset (Signs 5)) ∨
      reverseSigns e ∈ ({minusOn {2, 3}, minusOn {2, 4}, minusOn {3, 4}} : Finset (Signs 5))) := by
  decide +kernel

/-- The endpoint after relabelling. -/
theorem endpoint_relabel : ∀ i j : Fin 5, i ≠ j → ∀ f : Signs 5,
    (A3 (minusOn {i}) (minusOn {i, j}) f ↔ EA (f ∘ relabel i j)) ∧
    (Out3 (minusOn {i}) (minusOn {i, j}) f ↔ EL (f ∘ relabel i j)) := by
  decide +kernel

end FiveZones.Class
