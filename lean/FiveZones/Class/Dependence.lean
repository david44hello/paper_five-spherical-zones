/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Class.Signs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The positive dependence of the scaled poles (Section 2, before Lemma 2.1)

Five poles of rank four are linearly dependent. Since every four are independent, a dependence with
one zero coefficient vanishes; hence every coefficient of a nonzero dependence is nonzero, the
dependence is unique up to scale, and reorienting the poles by its signs makes it positive. -/

@[expose] public section
noncomputable section
namespace FiveZones.Class

open Real Set SphericalZones FiveZones
open scoped RealInnerProductSpace BigOperators

variable {d : ℕ} {u : Fin 5 → Vec d} {β : Fin 5 → ℝ}

/-- A dependence of five vectors, every four of them independent, with one zero coefficient vanishes. -/
theorem dep_eq_zero
    (hfour : ∀ s : Finset (Fin 5), s.card = 4 → LinearIndependent ℝ (fun i : s => u i))
    {c : Fin 5 → ℝ} (hc : ∑ i, c i • u i = 0) {j : Fin 5} (hj : c j = 0) : c = 0 := by
  have hs : (Finset.univ.erase j).card = 4 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j)]; rfl
  have hli := hfour _ hs
  have hsum : ∑ i : (Finset.univ.erase j : Finset (Fin 5)), c i • u i = 0 := by
    rw [Finset.sum_coe_sort (Finset.univ.erase j) (fun i => c i • u i),
      Finset.sum_erase _ (by simp [hj])]
    exact hc
  have hz := Fintype.linearIndependent_iff.mp hli (fun i => c i) hsum
  funext i
  by_cases hij : i = j
  · subst hij; exact hj
  · exact hz ⟨i, Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩⟩

/-- The coefficients of a combination of the reoriented scaled poles, written on the original
poles. -/
def coef (τ : Fin 5 → Bool) (β : Fin 5 → ℝ) (μ : Fin 5 → ℝ) (i : Fin 5) : ℝ :=
  μ i * (if τ i then 1 else -1) * (sin (β i))⁻¹

theorem sum_scaled_reorient (τ : Fin 5 → Bool) (μ : Fin 5 → ℝ) :
    ∑ i, μ i • scaled (reorient (Equiv.refl _) τ u) β i = ∑ i, coef τ β μ i • u i := by
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [scaled, reorient, Equiv.refl_apply, coef, smul_smul]
  cases τ i <;> simp

/-- **Uniqueness of the dependence**: every dependence of the reoriented scaled poles is a multiple
of a given one with nonzero first coefficient. -/
theorem dep_unique
    (hfour : ∀ s : Finset (Fin 5), s.card = 4 → LinearIndependent ℝ (fun i : s => u i))
    (hs : ∀ i, sin (β i) ≠ 0) (τ : Fin 5 → Bool) {p : Fin 5 → ℝ} (hp0 : p 0 ≠ 0)
    (hdep : ∑ i, p i • scaled (reorient (Equiv.refl _) τ u) β i = 0) (μ : Fin 5 → ℝ)
    (hμ : ∑ i, μ i • scaled (reorient (Equiv.refl _) τ u) β i = 0) :
    ∃ k : ℝ, μ = k • p := by
  refine ⟨μ 0 / p 0, ?_⟩
  set ν := μ - (μ 0 / p 0) • p with hν
  have hνdep : ∑ i, ν i • scaled (reorient (Equiv.refl _) τ u) β i = 0 := by
    simp only [hν, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_smul, mul_smul,
      Finset.sum_sub_distrib, ← Finset.smul_sum, hμ, hdep, smul_zero, sub_zero]
  rw [sum_scaled_reorient] at hνdep
  have hν0 : coef τ β ν 0 = 0 := by
    simp only [coef, hν, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [div_mul_cancel₀ _ hp0, sub_self, zero_mul, zero_mul]
  have hz := dep_eq_zero hfour hνdep hν0
  funext i
  have hi := congrFun hz i
  simp only [coef, Pi.zero_apply] at hi
  have hsgn : (if τ i then (1 : ℝ) else -1) ≠ 0 := by split <;> norm_num
  have hνi : ν i = 0 := by
    rcases mul_eq_zero.mp hi with h | h
    · rcases mul_eq_zero.mp h with h' | h'
      · exact h'
      · exact absurd h' hsgn
    · exact absurd h (inv_ne_zero (hs i))
  have := congrFun hν i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
  rw [Pi.smul_apply, smul_eq_mul]
  linarith

/-- The unique linear dependence of the scaled poles has no zero coefficient, so after
reorienting the poles it is positive; it is normalized to total weight one. -/
theorem positive_dependence_proof (hpos : ∀ i, 0 < β i) (hlt : ∀ i, β i < π / 2)
    (hrank : Module.finrank ℝ (Submodule.span ℝ (Set.range u)) = 4)
    (hfour : ∀ s : Finset (Fin 5), s.card = 4 → LinearIndependent ℝ (fun i : s => u i)) :
    ∃ τ : Fin 5 → Bool, ∃ p : Fin 5 → ℝ, (∀ i, 0 < p i) ∧ ∑ i, p i = 1 ∧
      ∑ i, p i • ((sin (β i))⁻¹ • reorient (Equiv.refl _) τ u i) = 0 := by
  have hs : ∀ i, 0 < sin (β i) := fun i =>
    sin_pos_of_pos_of_lt_pi (hpos i) (by linarith [hlt i, pi_pos])
  have hnli : ¬ LinearIndependent ℝ u := by
    intro hli
    have := finrank_span_eq_card hli
    rw [hrank] at this
    simp at this
  obtain ⟨c, hc, j, hj⟩ := Fintype.not_linearIndependent_iff.mp hnli
  have hc0 : ∀ i, c i ≠ 0 := fun i hi => hj (congrFun (dep_eq_zero hfour hc hi) j)
  set a : Fin 5 → ℝ := fun i => |c i| * sin (β i) with ha
  have hapos : ∀ i, 0 < a i := fun i => mul_pos (abs_pos.mpr (hc0 i)) (hs i)
  set N := ∑ i, a i with hN
  have hNpos : 0 < N := Finset.sum_pos (fun i _ => hapos i) ⟨0, Finset.mem_univ _⟩
  refine ⟨fun i => decide (0 < c i), fun i => a i / N, fun i => div_pos (hapos i) hNpos, ?_, ?_⟩
  · rw [← Finset.sum_div, div_self hNpos.ne']
  · have hterm : ∀ i, (a i / N) • ((sin (β i))⁻¹ •
        reorient (Equiv.refl _) (fun i => decide (0 < c i)) u i) = N⁻¹ • (c i • u i) := by
      intro i
      simp only [ha, reorient, Equiv.refl_apply, smul_smul]
      have hsi := (hs i).ne'
      rcases lt_or_gt_of_ne (hc0 i) with hneg | hpos'
      · simp only [decide_eq_false (not_lt.mpr hneg.le), Bool.false_eq_true, ite_false,
          smul_neg, abs_of_neg hneg]
        rw [← neg_smul]
        congr 1
        field_simp
      · simp only [decide_eq_true hpos', ite_true, abs_of_pos hpos']
        congr 1
        field_simp
    rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.smul_sum, hc, smul_zero]

end FiveZones.Class
