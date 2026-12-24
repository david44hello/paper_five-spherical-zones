/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Defs
public import SphericalZones.Statements
public import SphericalZones.Antipodes
public import SphericalZones.Bridge
public import SphericalZones.Cap
public import SphericalZones.Cells

/-! # Section 1: cells, components, one zone, the ball test -/

@[expose] public section
noncomputable section
namespace FiveZones

open Real Set SphericalZones InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

variable {d n : ℕ}

theorem cell_connected_proved (u : Fin n → Vec d) (β : Fin n → ℝ) (hn : 1 ≤ n)
    (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ π / 2) (e : Signs n) (hne : (cell u β e).Nonempty) :
    IsConnected (cell u β e) :=
  ⟨hne, cell_preconnected hn hb hL e⟩

theorem components_eq_cells_proved (u : Fin n → Vec d) (β : Fin n → ℝ) (hn : 1 ≤ n)
    (hu : ∀ i, ‖u i‖ = 1) (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ π / 2) :
    components u β = {C | ∃ e : Signs n, (cell u β e).Nonempty ∧ C = cell u β e} := by
  have bij := components_image hn hu hb hL
  rw [← bij.image_eq]
  ext C
  simp only [Set.mem_image, Finset.mem_coe, Set.mem_setOf_eq]
  constructor
  · rintro ⟨e, he, rfl⟩
    exact ⟨e, (mem_live_iff hn hu hb hL).mp he, rfl⟩
  · rintro ⟨e, he, rfl⟩
    exact ⟨e, (mem_live_iff hn hu hb hL).mpr he, rfl⟩

theorem cell_reverse_proved (u : Fin n → Vec d) (β : Fin n → ℝ) (e : Signs n) :
    cell u β (reverseSigns e) = (fun x => -x) '' cell u β e :=
  (cell_antipode u β e).symm

theorem one_zone_proved (hd : 2 ≤ d) (u : Fin 1 → Vec d) (β : Fin 1 → ℝ) (hu : ‖u 0‖ = 1)
    (hb : 0 < β 0) (hL : β 0 < π / 2) (e : Signs 1) :
    (cell u β e).Nonempty ∧ inradius (cell u β e) = π / 2 - β 0 := by
  have hu' : ∀ i, ‖u i‖ = 1 := fun i => by rw [Subsingleton.elim i 0]; exact hu
  have hb' : ∀ i, 0 ≤ β i := fun i => by rw [Subsingleton.elim i 0]; exact hb.le
  have hL' : ∀ i, β i ≤ L := fun i => by rw [Subsingleton.elim i 0]; exact hL.le
  refine ⟨⟨oriented u e 0, oriented_unit hu' e 0, fun i => ?_⟩, ?_⟩
  · rw [Subsingleton.elim i 0, real_inner_self_eq_norm_sq, oriented_unit hu' e 0]
    have : sin (β 0) < 1 := by
      rw [← Real.sin_pi_div_two]
      exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) le_rfl hL
    simpa using this
  · rw [inradius_eq_radius hd hu' hb' hL' e, one_radius u β hu' hL' e]
    rfl

theorem companion_four_proved (hd : 2 ≤ d) {n : ℕ} (hn : 1 ≤ n) (hn4 : n ≤ 4)
    (u : Fin n → Vec d) (β : Fin n → ℝ) (hu : ∀ i, ‖u i‖ = 1) (hb : ∀ i, 0 < β i)
    (hL : ∀ i, β i ≤ π / 2) : componentBound u β :=
  up_to_four u β hd hn hn4 hu hb hL

theorem companion_two_pairs_proved (hd : 2 ≤ d) {n : ℕ} (hn : 1 ≤ n) (u : Fin n → Vec d)
    (β : Fin n → ℝ) (hu : ∀ i, ‖u i‖ = 1) (hb : ∀ i, 0 < β i) (hL : ∀ i, β i ≤ π / 2)
    (hm : (components u β).ncard ≤ 4) : componentBound u β :=
  at_most_two_pairs u β hd hn hu hb hL hm

/-- The angular form of one wall of the ball test. -/
theorem angle_add_le_iff {x v : Vec d} (hx : ‖x‖ = 1) (hv : ‖v‖ = 1) {b r : ℝ} (hb : 0 ≤ b)
    (hr : 0 ≤ r) :
    angle x v + b + r ≤ π / 2 ↔ sin (b + r) ≤ ⟪v, x⟫ ∧ b + r ≤ π / 2 := by
  have hin : ⟪x, v⟫ ∈ Icc (-1 : ℝ) 1 := by
    constructor
    · have := neg_le_of_abs_le (abs_real_inner_le_norm x v)
      simpa [hx, hv] using this
    · have := le_of_abs_le (abs_real_inner_le_norm x v)
      simpa [hx, hv] using this
  have hangle : angle x v = π / 2 - arcsin ⟪x, v⟫ := by
    rw [angle, hx, hv, mul_one, div_one, Real.arccos_eq_pi_div_two_sub_arcsin]
  have hc : ⟪v, x⟫ = ⟪x, v⟫ := real_inner_comm x v
  rw [hangle, hc]
  constructor
  · intro h
    have h1 : b + r ≤ arcsin ⟪x, v⟫ := by linarith
    have h2 : b + r ≤ π / 2 := h1.trans (Real.arcsin_le_pi_div_two _)
    refine ⟨?_, h2⟩
    exact (Real.le_arcsin_iff_sin_le' ⟨by linarith [Real.pi_pos], h2⟩).mp h1
  · rintro ⟨h1, h2⟩
    have := (Real.le_arcsin_iff_sin_le' ⟨by linarith [Real.pi_pos], h2⟩).mpr h1
    linarith

theorem ball_test_proved (hd : 2 ≤ d) {n : ℕ} (u : Fin n → Vec d) (β : Fin n → ℝ)
    (hu : ∀ i, ‖u i‖ = 1) (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ π / 2) (e : Signs n)
    (x : Vec d) (hx : ‖x‖ = 1) (r : ℝ) (hr : 0 < r) :
    openCap x r ⊆ cell u β e ↔
      ∀ i, sin (β i + r) ≤ ⟪oriented u e i, x⟫ ∧ β i + r ≤ π / 2 := by
  rw [cap_fits_iff hd hu hb hL hx hr]
  unfold Fits
  constructor
  · rintro ⟨_, h⟩ i
    exact (angle_add_le_iff hx (oriented_unit hu e i) (hb i) hr.le).mp (h i)
  · intro h
    exact ⟨hx, fun i => (angle_add_le_iff hx (oriented_unit hu e i) (hb i) hr.le).mpr (h i)⟩

end FiveZones
