/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Discussion.EqualFail
public import FiveZones.Class.Converse
public import FiveZones.Bridge

/-! # Section 6, after Proposition 4.1

The example at `t = 3/5` limits how far Proposition 4.1 extends. By Proposition 2.2 (converse) the
live pairs of the family are the three cells `onlyPos j`; near the limit configuration the deficit
is positive and the two cells `onlyPos 0`, `onlyPos 1` have inradius below half the deficit
(`equal_radii_fail_proved`), so no two distinct live pairs both reach half the deficit. Explicit
parameters with `α ≤ 1/10` lie in that neighbourhood. -/

@[expose] public section
noncomputable section
namespace FiveZones.Coverage.Disc

open Real SphericalZones FiveZones
open scoped RealInnerProductSpace BigOperators

/-- The sign bookkeeping: a representative (first sign `+`) of one of the three live pairs of
Proposition 2.2 is one of the three cells `onlyPos j`. -/
theorem live_rep_cases : ∀ e : Signs 5, e 0 = true →
    (e ∈ ({minusOn {2, 3}, minusOn {2, 4}, minusOn {3, 4}} : Finset (Signs 5)) ∨
      reverseSigns e ∈ ({minusOn {2, 3}, minusOn {2, 4}, minusOn {3, 4}} : Finset (Signs 5))) →
    e = onlyPos 0 ∨ e = onlyPos 1 ∨ e = onlyPos 2 := by
  decide +kernel

theorem livePairs_family_sub (p : Params) (hp : p.Admissible) {e : Signs 5}
    (he : e ∈ livePairs p.pole p.width) : e = onlyPos 0 ∨ e = onlyPos 1 ∨ e = onlyPos 2 := by
  classical
  unfold livePairs at he
  rw [Finset.mem_filter, mem_pairReps] at he
  exact live_rep_cases e he.1
    (((FiveZones.Class.prop_2_2_converse_proof p hp).2.2.2.2.2.2.2.2 e).mp he.2)

theorem cov_oq_proved :
    let bad : Params → Prop := fun p =>
      0 < π / 2 - ∑ i, p.width i ∧
      ¬ ∃ e₁ ∈ livePairs p.pole p.width, ∃ e₂ ∈ livePairs p.pole p.width, e₁ ≠ e₂ ∧
        (π / 2 - ∑ i, p.width i) / 2 ≤ inradius (cell p.pole p.width e₁) ∧
        (π / 2 - ∑ i, p.width i) / 2 ≤ inradius (cell p.pole p.width e₂)
    (∃ ε > 0, ∀ p : Params, p.Admissible → p.t = 3 / 5 → p.α < ε → |p.A 2 - π / 2| < ε →
      |p.A 0 - π / 4| < ε → |p.A 1 - π / 4| < ε → bad p) ∧
    ∃ p : Params, p.Admissible ∧ p.α ≤ 1 / 10 ∧ p.t = 3 / 5 ∧ bad p := by
  intro bad
  obtain ⟨ε, hε, hfail⟩ := FiveZones.Discussion.equal_radii_fail_proved
  have hbad : ∀ p : Params, p.Admissible → p.t = 3 / 5 → p.α < ε → |p.A 2 - π / 2| < ε →
      |p.A 0 - π / 4| < ε → |p.A 1 - π / 4| < ε → bad p := by
    intro p hp ht hα hA2 hA0 hA1
    obtain ⟨hL, -, h0, h1⟩ := hfail p hp ht hα hA2 hA0 hA1
    refine ⟨hL, ?_⟩
    rintro ⟨e₁, he₁, e₂, he₂, hne, hr₁, hr₂⟩
    have hsmall : ∀ e ∈ livePairs p.pole p.width, e ≠ onlyPos 2 →
        inradius (cell p.pole p.width e) < (π / 2 - ∑ i, p.width i) / 2 := by
      intro e he hne2
      rcases livePairs_family_sub p hp he with rfl | rfl | rfl
      · exact h0
      · exact h1
      · exact absurd rfl hne2
    by_cases hc : e₁ = onlyPos 2
    · have hne2 : e₂ ≠ onlyPos 2 := fun h => hne (hc.trans h.symm)
      exact absurd hr₂ (not_le.mpr (hsmall e₂ he₂ hne2))
    · exact absurd hr₁ (not_le.mpr (hsmall e₁ he₁ hc))
  refine ⟨⟨ε, hε, hbad⟩, ?_⟩
  -- explicit parameters close to the limit configuration
  set η := min ε (1 / 10) / 2 with hη
  have hm0 : 0 < min ε (1 / 10) := lt_min hε (by norm_num)
  have hmε : min ε (1 / 10) ≤ ε := min_le_left _ _
  have hm1 : min ε (1 / 10) ≤ 1 / 10 := min_le_right _ _
  have hη0 : 0 < η := by positivity
  have hηε : η < ε := by rw [hη]; linarith only [hm0, hmε]
  have hη1 : η ≤ 1 / 20 := by rw [hη]; linarith only [hm1]
  have hpi := Real.pi_gt_three
  let p : Params := ⟨η, 3 / 5, ![π / 4 + η / 2, π / 4 + η / 2, π / 2 - η]⟩
  have hA0 : p.A 0 = π / 4 + η / 2 := rfl
  have hA1 : p.A 1 = π / 4 + η / 2 := rfl
  have hA2 : p.A 2 = π / 2 - η := rfl
  have hadm : p.Admissible := by
    refine ⟨hη0, by show η < 1 / 2; linarith only [hη1], by show (0 : ℝ) < 3 / 5; norm_num,
      ?_, ?_, ?_, ?_⟩
    · show (3 / 5 : ℝ) ≤ (1 - 2 * η) / (1 + 2 * η)
      rw [le_div_iff₀ (by linarith only [hη0])]
      linarith only [hη1]
    · intro h
      fin_cases h
      · show 0 < π / 4 + η / 2; linarith only [hpi, hη0]
      · show 0 < π / 4 + η / 2; linarith only [hpi, hη0]
      · show 0 < π / 2 - η; linarith only [hpi, hη1]
    · intro h
      fin_cases h
      · show π / 4 + η / 2 < π / 2; linarith only [hpi, hη1]
      · show π / 4 + η / 2 < π / 2; linarith only [hpi, hη1]
      · show π / 2 - η < π / 2; linarith only [hη0]
    · rw [hA0, hA1, hA2]; ring
  refine ⟨p, hadm, by show η ≤ 1 / 10; linarith only [hη1], rfl, ?_⟩
  apply hbad p hadm rfl hηε
  · rw [hA2, show π / 2 - η - π / 2 = -η by ring, abs_neg, abs_of_pos hη0]; exact hηε
  · rw [hA0, show π / 4 + η / 2 - π / 4 = η / 2 by ring, abs_of_pos (by positivity)]
    linarith only [hηε, hη0]
  · rw [hA1, show π / 4 + η / 2 - π / 4 = η / 2 by ring, abs_of_pos (by positivity)]
    linarith only [hηε, hη0]

end FiveZones.Coverage.Disc
