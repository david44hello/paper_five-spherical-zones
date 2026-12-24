/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Coverage.Sec.Canon
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! # The tenth contact, second step (Section 2.2)

In the canonical frame, `C₁₂ = minusOn {2, 3, 4}` is neither absent nor live, so it is tangent with
a unique weak solution `x`. Its flips across the horizontal walls are live (not absent), so `x` is
tight there: horizontal readings `-1`. The dependence then gives `a₁ (v₀·x) + a₂ (v₁·x) = 1`, and
`x` has the readings of `(v₀·x) m₁ + (v₁·x) m₂ ∈ 𝓔`, hence equals it. -/

@[expose] public section
noncomputable section
namespace FiveZones.Coverage.Sec

open Real Set SphericalZones FiveZones FiveZones.Class
open scoped RealInnerProductSpace BigOperators

variable {d : ℕ} {u : Fin 5 → Vec d} {β : Fin 5 → ℝ} {p : Fin 5 → ℝ}
  {m1 m2 : Vec d} {D : Fin 3 → Vec d} {t : ℝ}

/-- The tenth contact in the canonical frame. -/
theorem contact_main (hc : Canon u β p) (hd : SecData u β p m1 m2 D t) :
    Tangent u β (minusOn {2, 3, 4}) ∧ ∀ x ∈ weakCell u β (minusOn {2, 3, 4}),
      x ∈ Submodule.span ℝ {scaled u β 0, scaled u β 1} ∧
      (p 0 / ∑ h, p (hw h)) * rd u β 0 x + (p 1 / ∑ h, p (hw h)) * rd u β 1 x = 1 := by
  have hs := hc.hs
  have hT : Tangent u β (minusOn {2, 3, 4}) := by
    refine ⟨by rw [hc.live]; decide, ?_⟩
    have : ¬ Absent u β (minusOn {2, 3, 4}) := by rw [hc.absent]; decide
    unfold Absent at this
    exact not_not.mp this
  refine ⟨hT, ?_⟩
  obtain ⟨x0, -, huniq, hx0s, hxt⟩ := tangent_tight_at hs (by norm_num) hT
  intro x hx
  rw [huniq x hx]
  -- the horizontal walls are tight
  have r2 : rd u β 2 x0 = -1 := by
    simpa [minusOn] using rd_of_tight hs (hxt 2 (by rw [hc.absent]; decide))
  have r3 : rd u β 3 x0 = -1 := by
    simpa [minusOn] using rd_of_tight hs (hxt 3 (by rw [hc.absent]; decide))
  have r4 : rd u β 4 x0 = -1 := by
    simpa [minusOn] using rd_of_tight hs (hxt 4 (by rw [hc.absent]; decide))
  -- the dependence
  have dep := rd_dep hc.dep x0
  simp only [Fin.sum_univ_five] at dep
  rw [r2, r3, r4] at dep
  have hP : 0 < p 2 + p 3 + p 4 := by linarith [hc.hp 2, hc.hp 3, hc.hp 4]
  have hsum : (p 0 / ∑ h, p (hw h)) * rd u β 0 x0 + (p 1 / ∑ h, p (hw h)) * rd u β 1 x0 = 1 := by
    rw [sum_hw]
    field_simp
    linarith
  refine ⟨?_, hsum⟩
  -- `x0` is `(v₀·x0) m₁ + (v₁·x0) m₂`
  rw [sum_hw] at hsum
  obtain ⟨m10, m11, m1h⟩ := hd.rd_m1
  obtain ⟨m20, m21, m2h⟩ := hd.rd_m2
  have m12 : rd u β 2 m1 = -(p 0 / (p 2 + p 3 + p 4)) := m1h 0
  have m13 : rd u β 3 m1 = -(p 0 / (p 2 + p 3 + p 4)) := m1h 1
  have m14 : rd u β 4 m1 = -(p 0 / (p 2 + p 3 + p 4)) := m1h 2
  have m22 : rd u β 2 m2 = -(p 1 / (p 2 + p 3 + p 4)) := m2h 0
  have m23 : rd u β 3 m2 = -(p 1 / (p 2 + p 3 + p 4)) := m2h 1
  have m24 : rd u β 4 m2 = -(p 1 / (p 2 + p 3 + p 4)) := m2h 2
  have hy : rd u β 0 x0 • m1 + rd u β 1 x0 • m2 ∈ Submodule.span ℝ {scaled u β 0, scaled u β 1} :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ (m1_mem_E hc hd))
      (Submodule.smul_mem _ _ (m2_mem_E hc hd))
  have hxy : x0 = rd u β 0 x0 • m1 + rd u β 1 x0 • m2 := by
    refine eq_of_rd (fun i => (hs i).ne') hx0s (E_le hy) (fin5_cases ?_ ?_ ?_ ?_ ?_) <;>
      rw [rd_add, rd_smul, rd_smul]
    · rw [m10, m20]; ring
    · rw [m11, m21]; ring
    · rw [r2, m12, m22]; linear_combination hsum
    · rw [r3, m13, m23]; linear_combination hsum
    · rw [r4, m14, m24]; linear_combination hsum
  rw [hxy]
  exact hy

/-- **Section 2.2, the tenth contact, second step** (exact statement of `FiveZones.cov_tenth_contact`). -/
theorem cov_tenth_contact_proved (u : Fin 5 → Vec d) (β : Fin 5 → ℝ)
    (_hu : ∀ i, ‖u i‖ = 1) (hpos : ∀ i, 0 < β i) (hlt : ∀ i, β i < π / 2)
    (_hrank : Module.finrank ℝ (Submodule.span ℝ (Set.range u)) = 4)
    (hfour : ∀ s : Finset (Fin 5), s.card = 4 → LinearIndependent ℝ (fun i : s => u i))
    (hlive : (livePairs u β).card = 3) (_htan : (tangentPairs u β).card = 10)
    (p : Fin 5 → ℝ) (hp : ∀ i, 0 < p i) (hdep : ∑ i, p i • ((sin (β i))⁻¹ • u i) = 0)
    (habs : ∀ e : Signs 5, Absent u β e ↔
      (e ∈ ({minusOn {0}, minusOn ∅, minusOn {1}} : Finset (Signs 5)) ∨
        (fun i => !(e i)) ∈ ({minusOn {0}, minusOn ∅, minusOn {1}} : Finset (Signs 5)))) :
    let v : Fin 5 → Vec d := fun i => (sin (β i))⁻¹ • u i
    let E : Submodule ℝ (Vec d) := Submodule.span ℝ {v 0, v 1}
    let a₁ : ℝ := p 0 / ∑ h, p (hw h)
    let a₂ : ℝ := p 1 / ∑ h, p (hw h)
    Tangent u β (minusOn {2, 3, 4}) ∧
    ∀ x ∈ weakCell u β (minusOn {2, 3, 4}), x ∈ E ∧ a₁ * ⟪v 0, x⟫ + a₂ * ⟪v 1, x⟫ = 1 := by
  intro v E a₁ a₂
  have hc := canon_of u β hpos hlt hfour hlive p hp hdep habs
  obtain ⟨m1, m2, D, t, hd⟩ := sections hc
  exact contact_main hc hd

end FiveZones.Coverage.Sec
