/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Basic
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.MetricSpace.ProperSpace

/-! # Section 2, first paragraph: the signed clearance is attained

For a sign `e` the signed clearance of a unit vector `y` is `min_i (arcsin ⟪ε_i u_i, y⟫ - β_i)`.
It is upper semicontinuous (a finite minimum of continuous functions), so it attains its maximum on
the compact unit sphere. A ball of radius `r` fits at `x` exactly when `r` is at most the clearance
of `x`, because `angle x v = π / 2 - arcsin ⟪v, x⟫` for unit `x, v`. Hence the positive part of the
maximal clearance is the inradius of the cell. -/

@[expose] public section
noncomputable section
namespace FiveZones

open Real Set SphericalZones InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

variable {d n : ℕ}

/-- For unit vectors the angle is the complement of the arcsine of the scalar product. -/
theorem angle_eq_pi_div_two_sub_arcsin {x v : Vec d} (hx : ‖x‖ = 1) (hv : ‖v‖ = 1) :
    angle x v = π / 2 - arcsin ⟪v, x⟫ := by
  rw [angle, hx, hv, mul_one, div_one, Real.arccos_eq_pi_div_two_sub_arcsin, real_inner_comm]

/-- A ball of radius `r` fits at the unit vector `x` iff `r` is at most the signed clearance. -/
theorem fits_iff_le_clearance (hn : 1 ≤ n) {u : Fin n → Vec d} (β : Fin n → ℝ)
    (hu : ∀ i, ‖u i‖ = 1) (e : Signs n) {x : Vec d} (hx : ‖x‖ = 1) (r : ℝ) :
    Fits u β e x r ↔ r ≤ ⨅ i, (arcsin ⟪oriented u e i, x⟫ - β i) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  unfold Fits
  rw [le_ciInf_iff (Finite.bddBelow_range _)]
  simp only [hx, true_and]
  refine forall_congr' fun i => ?_
  rw [angle_eq_pi_div_two_sub_arcsin hx (oriented_unit hu e i), L]
  constructor <;> intro h <;> linarith

theorem clearance_attained_proved (hd : 2 ≤ d) {n : ℕ} (hn : 1 ≤ n) (u : Fin n → Vec d)
    (β : Fin n → ℝ) (hu : ∀ i, ‖u i‖ = 1) (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ π / 2)
    (e : Signs n) :
    ∃ x : Vec d, ‖x‖ = 1 ∧
      (∀ y : Vec d, ‖y‖ = 1 → (⨅ i, (arcsin ⟪oriented u e i, y⟫ - β i)) ≤
        ⨅ i, (arcsin ⟪oriented u e i, x⟫ - β i)) ∧
      inradius (cell u β e) = max 0 (⨅ i, (arcsin ⟪oriented u e i, x⟫ - β i)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let c : Vec d → ℝ := fun y => ⨅ i, (arcsin ⟪oriented u e i, y⟫ - β i)
  have hcont (i : Fin n) : Continuous fun y : Vec d => arcsin ⟪oriented u e i, y⟫ - β i :=
    (Real.continuous_arcsin.comp (continuous_const.inner continuous_id)).sub continuous_const
  have usc : UpperSemicontinuous c :=
    upperSemicontinuous_ciInf (fun _ => Finite.bddBelow_range _)
      (fun i => (hcont i).upperSemicontinuous)
  have hne : (Metric.sphere (0 : Vec d) 1).Nonempty :=
    ⟨oriented u e ⟨0, hn⟩, by simp [oriented_unit hu e ⟨0, hn⟩]⟩
  obtain ⟨x, hxs, hmax⟩ :=
    (usc.upperSemicontinuousOn _).exists_isMaxOn hne (isCompact_sphere (0 : Vec d) 1)
  have hx : ‖x‖ = 1 := by simpa using hxs
  have hmax' : ∀ y : Vec d, ‖y‖ = 1 → c y ≤ c x := fun y hy =>
    isMaxOn_iff.mp hmax y (by simpa using hy)
  refine ⟨x, hx, hmax', ?_⟩
  rw [inradius_eq_radius hd hu hb hL e]
  apply le_antisymm
  · apply radius_le_of_forall (le_max_left _ _)
    intro y r _ hfit
    have h1 := (fits_iff_le_clearance hn β hu e hfit.1 r).mp hfit
    exact (h1.trans (hmax' y hfit.1)).trans (le_max_right _ _)
  · exact max_le (radius_nonneg _ _ _)
      (le_radius_of_fits hn ((fits_iff_le_clearance hn β hu e hx _).mpr le_rfl))

/-- The inradius of a cell is realized by an open cap at some unit center (empty if the radius is
zero). -/
theorem exists_cap_radius (hd : 2 ≤ d) (hn : 1 ≤ n) (u : Fin n → Vec d) (β : Fin n → ℝ)
    (hu : ∀ i, ‖u i‖ = 1) (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ π / 2) (e : Signs n) :
    ∃ x : Vec d, ‖x‖ = 1 ∧ openCap x (radius u β e) ⊆ cell u β e := by
  obtain ⟨x, hx, -, hrad⟩ := clearance_attained_proved hd hn u β hu hb hL e
  rw [inradius_eq_radius hd hu hb hL e] at hrad
  refine ⟨x, hx, ?_⟩
  by_cases hpos : 0 < radius u β e
  · have hcx : 0 < ⨅ i, (arcsin ⟪oriented u e i, x⟫ - β i) := by
      rw [hrad] at hpos
      rcases lt_max_iff.mp hpos with h | h
      · exact absurd h (lt_irrefl 0)
      · exact h
    have hfit : Fits u β e x (radius u β e) := by
      rw [fits_iff_le_clearance hn β hu e hx, hrad, max_eq_right hcx.le]
    exact (cap_fits_iff hd hu hb hL hx hpos).mpr hfit
  · intro y hy
    exfalso
    exact hpos (lt_of_le_of_lt (angle_nonneg x y) hy.2)

end FiveZones
