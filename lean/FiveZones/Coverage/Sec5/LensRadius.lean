/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.Bridge
public import SphericalZones.Four.Arc
import Mathlib.Tactic.Linarith

/-! # Section 5.2: the inradius of a two-zone cell

For two zones in dimension `d ≥ 2`, when neither cap contains the other (`|β₀ - β₁| ≤ d'`) and
the lens is nonempty (`β₀ + β₁ + d' < π`), the inradius of the cell is `(π - β₀ - β₁ - d')/2`,
`d'` the angle between the signed poles. The upper bound is the triangle inequality at the
center; the lower bound puts the center on the joining arc at distances
`(d' ∓ (β₀ - β₁))/2` from the two signed poles. -/

@[expose] public section
noncomputable section
namespace FiveZones.Coverage.Sec5

open Real Set SphericalZones InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

variable {d : ℕ}

theorem cov_lens_radius_proved (hd : 2 ≤ d) (u : Fin 2 → Vec d) (β : Fin 2 → ℝ)
    (hu : ∀ i, ‖u i‖ = 1)
    (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i < π / 2) (e : Signs 2)
    (hsep : |β 0 - β 1| ≤ InnerProductGeometry.angle (oriented u e 0) (oriented u e 1))
    (hpos : 0 < π - β 0 - β 1 - InnerProductGeometry.angle (oriented u e 0) (oriented u e 1)) :
    inradius (cell u β e) =
      (π - β 0 - β 1 - InnerProductGeometry.angle (oriented u e 0) (oriented u e 1)) / 2 := by
  rw [inradius_eq_radius hd hu hb (fun i => (hL i).le) e]
  apply le_antisymm
  · apply radius_le_of_forall (by linarith)
    intro x r _ hx
    have h0 := hx.2 0
    have h1 := hx.2 1
    have htri := angle_le_angle_add_angle (oriented u e 0) x (oriented u e 1)
    rw [angle_comm (oriented u e 0) x] at htri
    unfold L at h0 h1
    linarith
  · have hab := abs_le.mp hsep
    have hθπ : angle (oriented u e 0) (oriented u e 1) < π := by linarith [hb 0, hb 1]
    obtain ⟨z, hz, hz0, hz1, -⟩ := Four.joining_arc (oriented_unit hu e 0) (oriented_unit hu e 1)
      (A := (angle (oriented u e 0) (oriented u e 1) - β 0 + β 1) / 2)
      (B := (angle (oriented u e 0) (oriented u e 1) + β 0 - β 1) / 2)
      (by linarith) (by linarith) (by linarith) hθπ
    refine le_radius_of_fits (by norm_num) ⟨hz, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
    · unfold L; linarith
    · unfold L; linarith

end FiveZones.Coverage.Sec5
