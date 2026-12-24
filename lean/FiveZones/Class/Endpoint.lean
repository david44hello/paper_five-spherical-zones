/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Class.Readings
public import FiveZones.Class.Comb
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-! # The root is not an endpoint (proof of Lemma 2.1, last paragraph)

In the endpoint shape `Z, B₁, C₁₂` (walls `0, …, 4`, horizontal walls `2, 3, 4`), the singletons
`B_h` and the doubletons on the two horizontal walls other than `h` are tangent, each with its only
absent neighbour reached by flipping `h`. Their six witnesses `X_h`, `Y_h` lie in the pole span with
readings `1` on walls `0, 1` and `+1`, resp. `-1`, on the horizontal walls other than `h`. With
`q = p₀ + p₁`, `P = p₂ + p₃ + p₄` and `S = ∑ p_h X_h`, comparing readings gives
`(q + P) Y_h = 2 S + (q - P) X_h` (the paper's homothety about the point with readings `-b`,
`b = q / P`). Taking norms of unit vectors forces `‖S‖ = P` and then either `X₂ = X₃` (if `q ≠ P`)
or `Y₂ = Y₃` (if `q = P`, the collapsed triangle), against distinct signs. -/

@[expose] public section
noncomputable section
namespace FiveZones.Class

open Real Set SphericalZones FiveZones
open scoped RealInnerProductSpace BigOperators

variable {d : ℕ} {u : Fin 5 → Vec d} {β : Fin 5 → ℝ}

/-- The witness of a tangent sign with a single absent neighbour, read off from absent and live
predicates `A`, `Lv` that agree with the arrangement. -/
theorem witness_of (hs : ∀ i, 0 < sin (β i)) {A Lv : Signs 5 → Prop}
    (hA : ∀ f, Absent u β f ↔ A f) (hL : ∀ f, Live u β f ↔ Lv f)
    (e : Signs 5) (j₀ : Fin 5) (hnl : ¬ Lv e) (hna : ¬ A e) (hfl : ∀ x, x ≠ j₀ → ¬ A (flip e x)) :
    ∃ X, X ∈ weakCell u β e ∧ X ∈ Submodule.span ℝ (Set.range u) ∧
      ∀ i, i ≠ j₀ → rd u β i X = if e i then 1 else -1 := by
  have he : Tangent u β e := by
    refine ⟨by rwa [hL], ?_⟩
    have : ¬ Absent u β e := by rwa [hA]
    unfold Absent at this
    exact not_not.mp this
  obtain ⟨X, hX, -, hspan, ht⟩ := tangent_tight hs (by norm_num) he (j₀ := j₀)
    (fun j hj => by rw [hA]; exact hfl j hj)
  exact ⟨X, hX, hspan, fun i hi => rd_of_tight hs (ht i hi)⟩

theorem inner_smul_self (a : ℝ) (Y : Vec d) : ⟪a • Y, a • Y⟫ = a ^ 2 * ⟪Y, Y⟫ := by
  rw [real_inner_smul_left, real_inner_smul_right]; ring

theorem inner_comb_self (S X : Vec d) (c : ℝ) :
    ⟪(2 : ℝ) • S + c • X, (2 : ℝ) • S + c • X⟫ = 4 * ⟪S, S⟫ + 4 * c * ⟪S, X⟫ + c ^ 2 * ⟪X, X⟫ := by
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm S X]
  ring

theorem inner_sub_smul_self (S X : Vec d) (c : ℝ) :
    ⟪S - c • X, S - c • X⟫ = ⟪S, S⟫ - 2 * c * ⟪S, X⟫ + c ^ 2 * ⟪X, X⟫ := by
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm S X]
  ring

theorem inner_self_one {e : Signs 5} {X : Vec d} (h : X ∈ weakCell u β e) : ⟪X, X⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, h.1]; norm_num

/-- **The root is not an endpoint.** -/
theorem no_endpoint (hs : ∀ i, 0 < sin (β i)) {p : Fin 5 → ℝ} (hp : ∀ i, 0 < p i)
    (hdep : ∑ i, p i • scaled u β i = 0)
    (hA : ∀ f, Absent u β f ↔ EA f) (hL : ∀ f, Live u β f ↔ EL f) : False := by
  have hs0 : ∀ i, sin (β i) ≠ 0 := fun i => (hs i).ne'
  obtain ⟨X2, hX2w, hX2s, hX2⟩ := witness_of hs hA hL (minusOn {2}) 2 (by decide) (by decide)
    (by decide)
  obtain ⟨X3, hX3w, hX3s, hX3⟩ := witness_of hs hA hL (minusOn {3}) 3 (by decide) (by decide)
    (by decide)
  obtain ⟨X4, hX4w, hX4s, hX4⟩ := witness_of hs hA hL (minusOn {4}) 4 (by decide) (by decide)
    (by decide)
  obtain ⟨Y2, hY2w, hY2s, hY2⟩ := witness_of hs hA hL (minusOn {3, 4}) 2 (by decide) (by decide)
    (by decide)
  obtain ⟨Y3, hY3w, hY3s, hY3⟩ := witness_of hs hA hL (minusOn {2, 4}) 3 (by decide) (by decide)
    (by decide)
  obtain ⟨Y4, hY4w, hY4s, hY4⟩ := witness_of hs hA hL (minusOn {2, 3}) 4 (by decide) (by decide)
    (by decide)
  -- the known readings
  have a20 : rd u β 0 X2 = 1 := by simpa [minusOn] using hX2 0 (by decide)
  have a21 : rd u β 1 X2 = 1 := by simpa [minusOn] using hX2 1 (by decide)
  have a23 : rd u β 3 X2 = 1 := by simpa [minusOn] using hX2 3 (by decide)
  have a24 : rd u β 4 X2 = 1 := by simpa [minusOn] using hX2 4 (by decide)
  have a30 : rd u β 0 X3 = 1 := by simpa [minusOn] using hX3 0 (by decide)
  have a31 : rd u β 1 X3 = 1 := by simpa [minusOn] using hX3 1 (by decide)
  have a32 : rd u β 2 X3 = 1 := by simpa [minusOn] using hX3 2 (by decide)
  have a34 : rd u β 4 X3 = 1 := by simpa [minusOn] using hX3 4 (by decide)
  have a40 : rd u β 0 X4 = 1 := by simpa [minusOn] using hX4 0 (by decide)
  have a41 : rd u β 1 X4 = 1 := by simpa [minusOn] using hX4 1 (by decide)
  have a42 : rd u β 2 X4 = 1 := by simpa [minusOn] using hX4 2 (by decide)
  have a43 : rd u β 3 X4 = 1 := by simpa [minusOn] using hX4 3 (by decide)
  have b20 : rd u β 0 Y2 = 1 := by simpa [minusOn] using hY2 0 (by decide)
  have b21 : rd u β 1 Y2 = 1 := by simpa [minusOn] using hY2 1 (by decide)
  have b23 : rd u β 3 Y2 = -1 := by simpa [minusOn] using hY2 3 (by decide)
  have b24 : rd u β 4 Y2 = -1 := by simpa [minusOn] using hY2 4 (by decide)
  have b30 : rd u β 0 Y3 = 1 := by simpa [minusOn] using hY3 0 (by decide)
  have b31 : rd u β 1 Y3 = 1 := by simpa [minusOn] using hY3 1 (by decide)
  have b32 : rd u β 2 Y3 = -1 := by simpa [minusOn] using hY3 2 (by decide)
  have b34 : rd u β 4 Y3 = -1 := by simpa [minusOn] using hY3 4 (by decide)
  have b40 : rd u β 0 Y4 = 1 := by simpa [minusOn] using hY4 0 (by decide)
  have b41 : rd u β 1 Y4 = 1 := by simpa [minusOn] using hY4 1 (by decide)
  have b42 : rd u β 2 Y4 = -1 := by simpa [minusOn] using hY4 2 (by decide)
  have b43 : rd u β 3 Y4 = -1 := by simpa [minusOn] using hY4 3 (by decide)
  have dX2 := rd_dep hdep X2; have dX3 := rd_dep hdep X3; have dX4 := rd_dep hdep X4
  simp only [Fin.sum_univ_five] at dX2 dX3 dX4
  rw [a20, a21, a23, a24] at dX2
  rw [a30, a31, a32, a34] at dX3
  rw [a40, a41, a42, a43] at dX4
  -- the weighted sum of the singleton witnesses
  obtain ⟨S, hSdef⟩ : ∃ S : Vec d, S = p 2 • X2 + p 3 • X3 + p 4 • X4 := ⟨_, rfl⟩
  have hSs : S ∈ Submodule.span ℝ (Set.range u) := by
    rw [hSdef]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hX2s)
      (Submodule.smul_mem _ _ hX3s)) (Submodule.smul_mem _ _ hX4s)
  have rS (i : Fin 5) : rd u β i S = p 2 * rd u β i X2 + p 3 * rd u β i X3 + p 4 * rd u β i X4 := by
    rw [hSdef, rd_add, rd_add, rd_smul, rd_smul, rd_smul]
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = p 0 + p 1 := ⟨_, rfl⟩
  obtain ⟨P, hPd⟩ : ∃ P : ℝ, P = p 2 + p 3 + p 4 := ⟨_, rfl⟩
  have hqpos : 0 < q := by rw [hq]; linarith [hp 0, hp 1]
  have hPpos : 0 < P := by rw [hPd]; linarith [hp 2, hp 3, hp 4]
  have hmem (a c : ℝ) {Y X : Vec d} (hY : Y ∈ Submodule.span ℝ (Set.range u))
      (hX : X ∈ Submodule.span ℝ (Set.range u)) :
      a • Y ∈ Submodule.span ℝ (Set.range u) ∧
        (2 : ℝ) • S + c • X ∈ Submodule.span ℝ (Set.range u) :=
    ⟨Submodule.smul_mem _ _ hY, Submodule.add_mem _ (Submodule.smul_mem _ _ hSs)
      (Submodule.smul_mem _ _ hX)⟩
  -- the homothety, wall by wall
  have E2 : (q + P) • Y2 = (2 : ℝ) • S + (q - P) • X2 := by
    obtain ⟨m1, m2⟩ := hmem (q + P) (q - P) hY2s hX2s
    refine eq_of_rd_but hs0 hdep (h := 2) (hp 2).ne' m1 m2 (fin5_cases ?_ ?_ ?_ ?_ ?_)
    all_goals intro hi; rw [rd_smul, rd_add, rd_smul, rd_smul, rS]
    · rw [a20, a30, a40, b20]; linarith
    · rw [a21, a31, a41, b21]; linarith
    · exact absurd rfl hi
    · rw [a23, a43, b23]; linarith
    · rw [a24, a34, b24]; linarith
  have E3 : (q + P) • Y3 = (2 : ℝ) • S + (q - P) • X3 := by
    obtain ⟨m1, m2⟩ := hmem (q + P) (q - P) hY3s hX3s
    refine eq_of_rd_but hs0 hdep (h := 3) (hp 3).ne' m1 m2 (fin5_cases ?_ ?_ ?_ ?_ ?_)
    all_goals intro hi; rw [rd_smul, rd_add, rd_smul, rd_smul, rS]
    · rw [a20, a30, a40, b30]; linarith
    · rw [a21, a31, a41, b31]; linarith
    · rw [a32, a42, b32]; linarith
    · exact absurd rfl hi
    · rw [a24, a34, b34]; linarith
  have E4 : (q + P) • Y4 = (2 : ℝ) • S + (q - P) • X4 := by
    obtain ⟨m1, m2⟩ := hmem (q + P) (q - P) hY4s hX4s
    refine eq_of_rd_but hs0 hdep (h := 4) (hp 4).ne' m1 m2 (fin5_cases ?_ ?_ ?_ ?_ ?_)
    all_goals intro hi; rw [rd_smul, rd_add, rd_smul, rd_smul, rS]
    · rw [a20, a30, a40, b40]; linarith
    · rw [a21, a31, a41, b41]; linarith
    · rw [a32, a42, b42]; linarith
    · rw [a23, a43, b43]; linarith
    · exact absurd rfl hi
  -- norms of unit vectors
  have nrm {X Y : Vec d} {e f : Signs 5} (hXw : X ∈ weakCell u β e) (hYw : Y ∈ weakCell u β f)
      (E : (q + P) • Y = (2 : ℝ) • S + (q - P) • X) :
      (q + P) ^ 2 = 4 * ⟪S, S⟫ + 4 * (q - P) * ⟪S, X⟫ + (q - P) ^ 2 := by
    have := congrArg (fun z => ⟪z, z⟫) E
    rw [inner_smul_self, inner_comb_self, inner_self_one hXw, inner_self_one hYw] at this
    linarith
  have n2 := nrm hX2w hY2w E2
  have n3 := nrm hX3w hY3w E3
  have n4 := nrm hX4w hY4w E4
  have hN : ⟪S, S⟫ = p 2 * ⟪S, X2⟫ + p 3 * ⟪S, X3⟫ + p 4 * ⟪S, X4⟫ := by
    nth_rewrite 2 [hSdef]
    simp only [inner_add_right, real_inner_smul_right]
  have key : q * (⟪S, S⟫ - P ^ 2) = 0 := by
    linear_combination (-1 / 4 : ℝ) * (p 2 * n2 + p 3 * n3 + p 4 * n4) + (q - P) * hN
      - (q * P - ⟪S, S⟫) * hPd
  have hNP : ⟪S, S⟫ = P ^ 2 := by
    rcases mul_eq_zero.mp key with h | h
    · linarith
    · linarith
  by_cases hqP : q = P
  · -- the collapsed triangle: `Y₂ = Y₃`
    have h23 : (q + P) • Y2 = (q + P) • Y3 := by rw [E2, E3, hqP, sub_self, zero_smul, zero_smul]
    have hne : q + P ≠ 0 := by linarith
    exact weak_ne hs (i := 2) (by decide) hY2w hY3w (smul_right_injective _ hne h23)
  · have hk (X : Vec d) (n : (q + P) ^ 2 = 4 * ⟪S, S⟫ + 4 * (q - P) * ⟪S, X⟫ + (q - P) ^ 2) :
        ⟪S, X⟫ = P := by
      have : (q - P) * (⟪S, X⟫ - P) = 0 := by linear_combination (-1 / 4 : ℝ) * n - hNP
      rcases mul_eq_zero.mp this with h | h
      · exact absurd (by linarith : q = P) hqP
      · linarith
    have hX (X : Vec d) {e : Signs 5} (hXw : X ∈ weakCell u β e) (hk' : ⟪S, X⟫ = P) :
        S = P • X := by
      have h0 : ⟪S - P • X, S - P • X⟫ = 0 := by
        rw [inner_sub_smul_self, hNP, hk', inner_self_one hXw]; ring
      exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)
    have h23 : P • X2 = P • X3 := by
      rw [← hX X2 hX2w (hk X2 n2), ← hX X3 hX3w (hk X3 n3)]
    exact weak_ne hs (i := 2) (by decide) hX2w hX3w (smul_right_injective _ hPpos.ne' h23)

end FiveZones.Class
