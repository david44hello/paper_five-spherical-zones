/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Sphere.Circle
public import FiveZones.Assembly
public import FiveZones.Class.Projection

/-! # Section 6, beyond the contact hypotheses

The circle examples give equality in every dimension: a linear isometric embedding of the plane
keeps every cell's inradius (`pole_span_reduction_proof`), hence `total` (`total_embed`), and on
the circle `total = π/2` (`circle_equality_proved`). -/

@[expose] public section
noncomputable section
namespace FiveZones.Coverage.Disc

open Real Set SphericalZones FiveZones
open scoped RealInnerProductSpace BigOperators

variable {d : ℕ}

theorem cov_circ_proved {n : ℕ} (hn : 1 ≤ n) (Φ : Vec 2 →ₗᵢ[ℝ] Vec d) (u : Fin n → Vec 2)
    (β : Fin n → ℝ) (hu : ∀ i, ‖u i‖ = 1) (hb : ∀ i, 0 < β i) (hL : ∀ i, β i < π / 2)
    (hdisj : ∀ i j, i ≠ j → Disjoint {x : Vec 2 | ‖x‖ = 1 ∧ |⟪u i, x⟫| < sin (β i)}
      {x : Vec 2 | ‖x‖ = 1 ∧ |⟪u j, x⟫| < sin (β j)}) :
    total (fun i => Φ (u i)) β = π / 2 := by
  have hd : 2 ≤ d := FiveZones.Class.two_le_of_isometry (le_refl 2) Φ
  have hL' : ∀ i, β i ≤ π / 2 := fun i => (hL i).le
  rw [total_embed (le_refl 2) hd Φ u β hu (fun i => (hb i).le) hL'
    (fun e => (FiveZones.Class.pole_span_reduction_proof (le_refl 2) Φ u β hu hb hL' e).1)]
  exact circle_equality_proved hn u β hu hb hL hdisj

end FiveZones.Coverage.Disc
