/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Defs
public import SphericalZones.Bridge
public import SphericalZones.Radius

/-! # The paper's sum `∑ β + r₁ + r₂ + r₃` is the companion library's `total` -/

@[expose] public section
noncomputable section
namespace FiveZones

open Real Set SphericalZones
open scoped RealInnerProductSpace BigOperators

variable {d n : ℕ}

theorem mem_pairReps (e : Signs (n + 1)) : e ∈ (pairReps : Finset (Signs (n + 1))) ↔ e 0 = true := by
  simp [pairReps]

/-- Summing over all signs is summing over the representatives and their reverses. -/
theorem sum_signs_eq_pairReps (f : Signs (n + 1) → ℝ) :
    ∑ e, f e = ∑ e ∈ pairReps, (f e + f (reverseSigns e)) := by
  rw [Finset.sum_add_distrib,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e : Signs (n + 1) => e 0 = true)]
  congr 1
  symm
  apply Finset.sum_nbij' reverseSigns reverseSigns
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, reverseSigns]
    have := (mem_pairReps e).mp he
    simp [this]
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    rw [mem_pairReps]
    simpa [reverseSigns] using he
  · intro e _
    simp
  · intro e _
    simp
  · intro e _
    rfl

/-- `∑ β + ∑_{live pairs} inradius = total`, for unit poles and half-widths in `[0, π/2]`. -/
theorem width_add_live_eq_total (hd : 2 ≤ d) (u : Fin (n + 1) → Vec d) (β : Fin (n + 1) → ℝ)
    (hu : ∀ i, ‖u i‖ = 1) (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ π / 2) :
    ∑ i, β i + ∑ e ∈ livePairs u β, inradius (cell u β e) = total u β := by
  classical
  have hL' : ∀ i, β i ≤ L := hL
  have hn : 1 ≤ n + 1 := Nat.succ_pos n
  unfold total
  congr 1
  have hlive : ∑ e ∈ livePairs u β, inradius (cell u β e) = ∑ e ∈ pairReps, radius u β e := by
    unfold livePairs
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro e _
    rw [inradius_eq_radius hd hu hb hL' e]
    split_ifs with h
    · rfl
    · have hn' : ¬ 0 < radius u β e := fun hp =>
        h ((radius_pos_iff_cell hn hu hb hL').mp hp)
      exact (le_antisymm (le_of_not_gt hn') (radius_nonneg _ _ _)).symm
  rw [hlive, sum_signs_eq_pairReps]
  simp_rw [radius_neg_sign]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro e _
  ring

end FiveZones
