/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Basic
public import FiveZones.Contacts.Rows

/-! # Coverage, Section 1, footnote to the doubled inequality

With one zone the components are the two cells of the two signs (both nonempty, disjoint, hence
distinct), each of inradius `π / 2 - β`. So the doubled sum is `2 β + 2 (π / 2 - β) = π`. -/

@[expose] public section
noncomputable section
namespace FiveZones.Coverage.Intro

open Real Set SphericalZones
open scoped BigOperators

variable {d : ℕ}

/-- **Section 1, footnote to the doubled inequality** (exact statement of `FiveZones.cov_onezone`). -/
theorem cov_onezone_proved (hd : 2 ≤ d) (u : Fin 1 → Vec d) (β : Fin 1 → ℝ) (hu : ‖u 0‖ = 1)
    (hb : 0 < β 0) (hL : β 0 < π / 2) :
    (components u β).Finite ∧ ∀ C : Finset (Set (Vec d)),
      (C : Set (Set (Vec d))) = components u β → 2 * (∑ i, β i) + ∑ c ∈ C, inradius c = π := by
  have hu' : ∀ i, ‖u i‖ = 1 := fun i => by rw [Subsingleton.elim i 0]; exact hu
  have hpos : ∀ i, 0 < β i := fun i => by rw [Subsingleton.elim i 0]; exact hb
  have hlt : ∀ i, β i < π / 2 := fun i => by rw [Subsingleton.elim i 0]; exact hL
  have hone := one_zone_proved hd u β hu hb hL
  have hcomp : components u β = Set.range (cell u β) := by
    rw [components_eq_cells_proved u β le_rfl hu' (fun i => (hpos i).le) (fun i => (hlt i).le)]
    ext C
    constructor
    · rintro ⟨e, -, rfl⟩
      exact ⟨e, rfl⟩
    · rintro ⟨e, rfl⟩
      exact ⟨e, (hone e).1, rfl⟩
  have hinj : Function.Injective (cell u β) := by
    intro e e' heq
    by_contra hne
    obtain ⟨x, hx⟩ := (hone e).1
    have hx' : x ∈ cell u β e' := heq ▸ hx
    exact tangent_witness_isolated_proved u β hpos hlt e x (Contacts.weak_of_cell hx) e'
      (Ne.symm hne) (Contacts.weak_of_cell hx')
  refine ⟨hcomp ▸ Set.finite_range _, fun C hC => ?_⟩
  have hCeq : C = Finset.univ.image (cell u β) := by
    apply Finset.coe_injective
    rw [hC, hcomp, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  rw [hCeq, Finset.sum_image (fun a _ b _ h => hinj h)]
  simp only [fun e => (hone e).2, Finset.sum_const, Finset.card_univ, Fin.sum_univ_one,
    nsmul_eq_mul]
  have hcard : Fintype.card (Signs 1) = 2 := by simp
  rw [hcard]
  push_cast
  ring

end FiveZones.Coverage.Intro
