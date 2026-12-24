/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Paper.Statements
public import FiveZones.Cert.EndpointCheck

/-! # The statements without the computer check of Appendix A.4

The check of Appendix A.4 (`Checks.EndpointCheck`) is proved in Lean (`Cert.endpoint_check_proved`).
The rows of `FiveZones.Paper.Statements` that take it as a hypothesis therefore hold without it. -/

@[expose] public section
noncomputable section
namespace FiveZones

open Real Set SphericalZones
open scoped RealInnerProductSpace BigOperators

variable {d : ℕ}

/-- Appendix A.4, proved in Lean: at every point of `[1/8, 1] × [1/32, 1]` the endpoint test holds. -/
theorem endpoint_check : Checks.EndpointCheck :=
  Cert.endpoint_check_proved

/-- Section 5.5, the uniform estimate on the remaining rectangle: for `t ≥ 63/64` and a triangle whose
ordered complementary angles `π/2 - A_c` are `yAngle u v c` with `1/8 ≤ u ≤ 1` and `1/32 ≤ v ≤ 1`,
(1.1) holds. -/
theorem collar_without_check (p : Params) (hp : p.Admissible) (ht : 63 / 64 ≤ p.t)
    (u v : ℝ) (hu : 1 / 8 ≤ u) (hu' : u ≤ 1) (hv : 1 / 32 ≤ v) (hv' : v ≤ 1)
    (hy : ∀ c, π / 2 - p.A c = Checks.yAngle u v c) :
    π / 2 ≤ ∑ i, p.width i + ∑ e ∈ livePairs p.pole p.width, inradius (cell p.pole p.width e) :=
  collar endpoint_check p hp ht u v hu hu' hv hv' hy

/-- Sections 5.2-5.5: for `63/64 ≤ t < 1` the inequality (1.1) holds. -/
theorem endpoint_without_check (p : Params) (hp : p.Admissible) (ht : 63 / 64 ≤ p.t) :
    π / 2 ≤ ∑ i, p.width i + ∑ e ∈ livePairs p.pole p.width, inradius (cell p.pole p.width e) :=
  endpoint endpoint_check p hp ht

/-- Theorem 1.1 where no open check is needed. Inequality (1.1) holds for the arrangements (2.2), (2.3) with admissible parameters, if `α ≥
7/20`, or `α ≥ 1/10` and `t ≤ 1/1600`, or `α ≤ 1/10` and `t ≤ 13/25`, or `t ≥ 63/64`. No computer check is a hypothesis. -/
theorem inequality_without_open_checks (p : Params) (hp : p.Admissible)
    (h : 7 / 20 ≤ p.α ∨ (1 / 10 ≤ p.α ∧ p.t ≤ 1 / 1600) ∨ (p.α ≤ 1 / 10 ∧ p.t ≤ 13 / 25) ∨ 63 / 64 ≤ p.t) :
    π / 2 ≤ ∑ i, p.width i + ∑ e ∈ livePairs p.pole p.width, inradius (cell p.pole p.width e) := by
  have hnonneg := live_sum_nonneg p.pole p.width
  by_cases hB : π / 2 ≤ ∑ i, p.width i
  · linarith
  push Not at hB
  rcases h with hα | ⟨hα, ht⟩ | ⟨hα, ht⟩ | ht
  · linarith [widths_suffice p hp hα]
  · rcases le_total p.α (7 / 20) with h7 | h7
    · exact small_cap p hp hα h7 ht
    · linarith [widths_suffice p hp h7]
  · obtain ⟨h, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun j => p.width (hw j)) Finset.univ_nonempty
    obtain ⟨j, k, hjk, hjh, hkh⟩ := exists_two_others h
    have hwide : ∀ j, p.width (hw j) ≤ p.width (hw h) := fun j => hmax j (Finset.mem_univ _)
    obtain ⟨xj, rj, hrj, hfj⟩ := prop_4_1 p hp hα ht hB h hwide j hjh
    obtain ⟨xk, rk, hrk, hfk⟩ := prop_4_1 p hp hα ht hB h hwide k hkh
    obtain ⟨hunit, hpos, hlt, -⟩ := prop_2_2_converse p hp
    rw [width_add_live_eq_total (by norm_num) p.pole p.width hunit (fun i => (hpos i).le) (fun i => (hlt i).le)]
    exact bound_of_two_balls p.pole p.width hjk xj xk rj rk hrj hrk hfj hfk
  · exact endpoint_without_check p hp ht

/-- Proposition 5.1. Inequality (1.1) holds for the arrangements (2.2), (2.3) with admissible parameters and `t ≥ 13/25`. Hypothesis: the
computer check of Appendix A.3 (`BandCheck`), which is not proved in Lean. -/
theorem prop_5_1_given_band_check (hB : Checks.BandCheck) (p : Params) (hp : p.Admissible)
    (ht : 13 / 25 ≤ p.t) :
    π / 2 ≤ ∑ i, p.width i + ∑ e ∈ livePairs p.pole p.width, inradius (cell p.pole p.width e) :=
  prop_5_1 hB endpoint_check p hp ht

/-- Theorem 1.1. Let five zones have half-widths `0 < β_i < π/2` and unit poles of rank four, every four of them linearly independent, with
three live and ten tangent sign pairs. Then the half-widths plus the inradii of the three live pairs sum to at least `π/2`. Hypotheses: the
computer checks of Appendix A.2 (`SliceCheck`) and A.3 (`BandCheck`), which are not proved in Lean. -/
theorem main_theorem_given_two_checks (hS : Checks.SliceCheck) (hB : Checks.BandCheck)
    (u : Fin 5 → Vec d) (β : Fin 5 → ℝ)
    (hu : ∀ i, ‖u i‖ = 1) (hpos : ∀ i, 0 < β i) (hlt : ∀ i, β i < π / 2)
    (hrank : Module.finrank ℝ (Submodule.span ℝ (Set.range u)) = 4)
    (hfour : ∀ s : Finset (Fin 5), s.card = 4 → LinearIndependent ℝ (fun i : s => u i))
    (hlive : (livePairs u β).card = 3) (htan : (tangentPairs u β).card = 10) :
    π / 2 ≤ ∑ i, β i + ∑ e ∈ livePairs u β, inradius (cell u β e) :=
  main_theorem hS hB endpoint_check u β hu hpos hlt hrank hfour hlive htan

/-- Theorem 1.1, doubled. Let five zones have half-widths `0 < β_i < π/2` and unit poles of rank four, every four of them linearly
independent, with three live and ten tangent sign pairs. Then the complement of the zones has finitely many components, and the full widths
plus the inradii of all components sum to at least `π`. Hypotheses: the computer checks of Appendix A.2 (`SliceCheck`) and A.3
(`BandCheck`), which are not proved in Lean. -/
theorem main_theorem_components_given_two_checks (hS : Checks.SliceCheck)
    (hB : Checks.BandCheck) (u : Fin 5 → Vec d) (β : Fin 5 → ℝ)
    (hu : ∀ i, ‖u i‖ = 1) (hpos : ∀ i, 0 < β i) (hlt : ∀ i, β i < π / 2)
    (hrank : Module.finrank ℝ (Submodule.span ℝ (Set.range u)) = 4)
    (hfour : ∀ s : Finset (Fin 5), s.card = 4 → LinearIndependent ℝ (fun i : s => u i))
    (hlive : (livePairs u β).card = 3) (htan : (tangentPairs u β).card = 10) :
    componentBound u β :=
  main_theorem_components hS hB endpoint_check u β hu hpos hlt hrank hfour hlive htan

end FiveZones
