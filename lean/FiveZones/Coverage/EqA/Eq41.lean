/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Defs

/-! # Coverage EqA: Section 4.1, a tight continuous family of centres fits a larger ball

The walls of `S` stay tight near `r₀` by hypothesis; every other wall is strictly clear at `r₀`, so
by continuity of the angle it stays clear for all `r` near `r₀`. A radius slightly above `r₀` works. -/

@[expose] public section
noncomputable section
namespace FiveZones
namespace Coverage
namespace EqA

open Real Set SphericalZones Filter Topology
open scoped RealInnerProductSpace

variable {d : ℕ}

/-- `r ↦ angle (X r) w` is continuous at `r₀` when `X` is and `X r₀ ≠ 0`. -/
theorem continuousAt_angle_comp {X : ℝ → Vec d} {r₀ : ℝ} (hX : ContinuousAt X r₀)
    (hX0 : X r₀ ≠ 0) (w : Vec d) :
    ContinuousAt (fun r => InnerProductGeometry.angle (X r) w) r₀ := by
  by_cases hw : w = 0
  · subst hw
    simp only [InnerProductGeometry.angle_zero_right]
    exact continuousAt_const
  · have h1 : ContinuousAt (fun y : Vec d × Vec d => InnerProductGeometry.angle y.1 y.2)
        (X r₀, w) := InnerProductGeometry.continuousAt_angle hX0 hw
    have h2 : ContinuousAt (fun r => (X r, w)) r₀ := hX.prodMk continuousAt_const
    exact ContinuousAt.comp (g := fun y : Vec d × Vec d => InnerProductGeometry.angle y.1 y.2)
      (f := fun r => (X r, w)) (x := r₀) h1 h2

theorem cov_eq41_proved {n : ℕ} (u : Fin n → Vec d) (β : Fin n → ℝ) (e : Signs n) (X : ℝ → Vec d)
    (r₀ : ℝ) (hX : ContinuousAt X r₀) (hunit : ∀ r, ‖X r‖ = 1) (S : Finset (Fin n))
    (htight : Filter.Eventually (fun r => ∀ i ∈ S,
      InnerProductGeometry.angle (X r) (oriented u e i) + β i + r ≤ π / 2) (nhds r₀))
    (hstrict : ∀ i ∉ S,
      InnerProductGeometry.angle (X r₀) (oriented u e i) + β i + r₀ < π / 2) :
    ∃ r > r₀, Fits u β e (X r) r := by
  have hX0 : X r₀ ≠ 0 := by
    intro h
    have := hunit r₀
    rw [h, norm_zero] at this
    exact zero_ne_one this
  have hall : ∀ᶠ r in 𝓝 r₀, ∀ i,
      InnerProductGeometry.angle (X r) (oriented u e i) + β i + r ≤ π / 2 := by
    refine Filter.eventually_all.2 (fun i => ?_)
    by_cases hi : i ∈ S
    · exact htight.mono (fun r hr => hr i hi)
    · have hc : ContinuousAt
          (fun r => InnerProductGeometry.angle (X r) (oriented u e i) + β i + r) r₀ :=
        ((continuousAt_angle_comp hX hX0 _).add continuousAt_const).add continuousAt_id
      exact (hc.eventually_lt continuousAt_const (hstrict i hi)).mono (fun r hr => hr.le)
  have hR : ∀ᶠ r in 𝓝[>] r₀, (∀ i,
      InnerProductGeometry.angle (X r) (oriented u e i) + β i + r ≤ π / 2) ∧ r ∈ Ioi r₀ :=
    (hall.filter_mono nhdsWithin_le_nhds).and eventually_mem_nhdsWithin
  obtain ⟨r, hr, hgt⟩ := hR.exists
  exact ⟨r, hgt, hunit r, hr⟩

end EqA
end Coverage
end FiveZones
