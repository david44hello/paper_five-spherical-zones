/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Transfer.BandsFinal
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds

/-! # The row `endpoint`: Sections 5.2-5.5 for `63/64 ≤ t`

Sort the triangle's angles. With the horizontal cosines ordered `z₀ ≥ z₁ ≥ z₂`, either the two
spherical lenses apply (`z₁ + z₂ ≤ 0.14` or `z₂ ≤ 0.02`), or the angle coordinates `(u, v)` of
Section 5.1 lie in the collar rectangle `[1/8, 1] × [1/32, 1]`:
`z₁ + z₂ ≤ y₁ + y₂ ≤ uπ/3` (as `sin y ≤ y`, `v ≤ 1`) and `z₂ ≤ y₂ ≤ vπ/6` (as `u ≤ 1`).
The two estimates enter as hypotheses `hlens` and `hcollar`, of the same shape as the rows
`lens_strips` and `collar`. -/

@[expose] public section
noncomputable section
namespace FiveZones

open Real Set SphericalZones
open scoped RealInnerProductSpace BigOperators

namespace Endpoint

/-- The ordered angles give ordered cosines. -/
theorem z_antitone (q : Params) (hq : q.Admissible) {a b : Fin 3} (hab : q.A a ≤ q.A b) :
    q.z b ≤ q.z a :=
  Real.cos_le_cos_of_nonneg_of_le_pi (hq.A_pos a).le (by linarith [hq.A_lt b, Real.pi_pos]) hab

/-- Outside the two lens strips, the angle coordinates lie in the collar rectangle. -/
theorem uv_bounds (q : Params) (hq : q.Admissible) (u v : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hy : ∀ c, Checks.yAngle u v c = π / 2 - q.A c)
    (hs : 7 / 50 < q.z 1 + q.z 2 ∧ 1 / 50 < q.z 2) : 1 / 8 ≤ u ∧ 1 / 32 ≤ v := by
  have hz : ∀ c, q.z c = sin (Checks.yAngle u v c) := fun c => by
    rw [hy c, Real.sin_pi_div_two_sub]
    rfl
  have hy1 : Checks.yAngle u v 1 = u * (π / 4 - v * (π / 12)) := rfl
  have hy2 : Checks.yAngle u v 2 = u * v * (π / 6) := rfl
  have hn1 : 0 ≤ Checks.yAngle u v 1 := by rw [hy 1]; linarith [hq.A_lt 1]
  have hn2 : 0 ≤ Checks.yAngle u v 2 := by rw [hy 2]; linarith [hq.A_lt 2]
  have s1 := Real.sin_le hn1
  have s2 := Real.sin_le hn2
  rw [hy1] at s1
  rw [hy2] at s2
  rw [hz 1, hz 2, hy1, hy2] at hs
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  constructor
  · by_contra hlt
    push Not at hlt
    have h1 : u * π < 1 / 8 * π := mul_lt_mul_of_pos_right hlt hpi0
    have h2 : u * v * π ≤ u * π :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hu0 hv1) hpi0.le
    linarith
  · by_contra hlt
    push Not at hlt
    have h1 : v * π < 1 / 32 * π := mul_lt_mul_of_pos_right hlt hpi0
    have h2 : u * v * π ≤ v * π :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hv0 hu1) hpi0.le
    linarith

end Endpoint

open Endpoint in
/-- **The row `endpoint`**, parametrized by the two estimates `lens_strips` and `collar`. -/
theorem endpoint_of (p : Params) (hp : p.Admissible) (ht : 63 / 64 ≤ p.t)
    (hlens : ∀ q : Params, q.Admissible → 63 / 64 ≤ q.t → q.z 1 ≤ q.z 0 → q.z 2 ≤ q.z 1 →
      (q.z 1 + q.z 2 ≤ 7 / 50 ∨ q.z 2 ≤ 1 / 50) →
      π / 2 ≤ ∑ i, q.width i + ∑ e ∈ livePairs q.pole q.width, inradius (cell q.pole q.width e))
    (hcollar : ∀ q : Params, q.Admissible → 63 / 64 ≤ q.t → ∀ u v : ℝ, 1 / 8 ≤ u → u ≤ 1 →
      1 / 32 ≤ v → v ≤ 1 → (∀ c, π / 2 - q.A c = Checks.yAngle u v c) →
      π / 2 ≤ ∑ i, q.width i + ∑ e ∈ livePairs q.pole q.width, inradius (cell q.pole q.width e)) :
    π / 2 ≤ ∑ i, p.width i + ∑ e ∈ livePairs p.pole p.width, inradius (cell p.pole p.width e) := by
  obtain ⟨σ, hσ⟩ := exists_sorted p.A
  have hq := Bands.admissible_relabel p hp σ
  have hqt : (13 : ℝ) / 25 ≤ (⟨p.α, p.t, p.A ∘ σ⟩ : Params).t := by
    show 13 / 25 ≤ p.t
    linarith
  have key : π / 2 ≤ total (Params.pole ⟨p.α, p.t, p.A ∘ σ⟩) (Params.width ⟨p.α, p.t, p.A ∘ σ⟩) := by
    rw [← width_add_live_eq_total (by norm_num) _ _ (Bands.pole_unit _ hq hqt)
      (Bands.width_nonneg _) (Bands.width_le _)]
    by_cases hs : (⟨p.α, p.t, p.A ∘ σ⟩ : Params).z 1 + (⟨p.α, p.t, p.A ∘ σ⟩ : Params).z 2 ≤ 7 / 50 ∨
        (⟨p.α, p.t, p.A ∘ σ⟩ : Params).z 2 ≤ 1 / 50
    · exact hlens _ hq ht (z_antitone _ hq hσ.1) (z_antitone _ hq hσ.2) hs
    · push Not at hs
      obtain ⟨u, v, hu0, hu1, hv0, hv1, hy⟩ := Bands.exists_uv _ hq hσ
      obtain ⟨hu, hv⟩ := uv_bounds _ hq u v hu0 hu1 hv0 hv1 hy hs
      exact hcollar _ hq ht u v hu hu1 hv hv1 (fun c => (hy c).symm)
  rw [total_perm_angles p hp σ] at key
  rw [width_add_live_eq_total (by norm_num) p.pole p.width (Bands.pole_unit p hp (by linarith))
    (Bands.width_nonneg p) (Bands.width_le p)]
  exact key

end FiveZones
