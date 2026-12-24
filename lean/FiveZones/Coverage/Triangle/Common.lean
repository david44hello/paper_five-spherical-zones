/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel

/-! # Coverage, group Triangle: three distinct indices of `Fin 3`

`perm3` lists the six orderings `(h, j, k)` of three distinct indices; `sum_fin3` reorders a sum
over `Fin 3` as `f h + f j + f k`. -/

@[expose] public section
namespace FiveZones.Coverage.Triangle

open scoped BigOperators

/-- The six orderings of three distinct indices of `Fin 3`. -/
theorem perm3 (h j k : Fin 3) (hhj : h ≠ j) (hhk : h ≠ k) (hjk : j ≠ k) :
    (h = 0 ∧ j = 1 ∧ k = 2) ∨ (h = 0 ∧ j = 2 ∧ k = 1) ∨ (h = 1 ∧ j = 0 ∧ k = 2) ∨
      (h = 1 ∧ j = 2 ∧ k = 0) ∨ (h = 2 ∧ j = 0 ∧ k = 1) ∨ (h = 2 ∧ j = 1 ∧ k = 0) := by
  revert h j k; decide

/-- A sum over `Fin 3`, in the order `h, j, k` of three distinct indices. -/
theorem sum_fin3 {M : Type*} [AddCommMonoid M] (f : Fin 3 → M) {h j k : Fin 3} (hhj : h ≠ j)
    (hhk : h ≠ k) (hjk : j ≠ k) : ∑ l, f l = f h + f j + f k := by
  rw [Fin.sum_univ_three]
  rcases perm3 h j k hhj hhk hjk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> abel

end FiveZones.Coverage.Triangle
