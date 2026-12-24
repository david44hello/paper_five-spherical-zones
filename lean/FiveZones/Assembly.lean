/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Bridge
public import FiveZones.Family
public import SphericalZones.Bridge

/-! # Assembly of Theorem 1.1 from the classification and the three propositions

Relabelling and reorienting the poles permutes the signs, so `total` is unchanged. Fitted balls in
distinct antipodal pairs bound `total` from below. -/

@[expose] public section
noncomputable section
namespace FiveZones

open Real Set SphericalZones InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

variable {d n : ℕ}

/-- The sign bijection induced by relabelling with `σ` and reorienting with `τ`. -/
def signMap (σ : Equiv.Perm (Fin n)) (τ : Fin n → Bool) : Signs n ≃ Signs n where
  toFun e := fun j => decide (e (σ.symm j) = τ (σ.symm j))
  invFun e := fun i => decide (e (σ i) = τ i)
  left_inv e := by
    funext i
    simp only [Equiv.symm_apply_apply]
    cases e i <;> cases τ i <;> simp
  right_inv e := by
    funext j
    simp only [Equiv.apply_symm_apply]
    cases e j <;> cases τ (σ.symm j) <;> simp

theorem oriented_reorient (σ : Equiv.Perm (Fin n)) (τ : Fin n → Bool) (u : Fin n → Vec d)
    (e : Signs n) (i : Fin n) :
    oriented (reorient σ τ u) e i = oriented u (signMap σ τ e) (σ i) := by
  simp only [oriented, reorient, signMap, Equiv.coe_fn_mk, Equiv.symm_apply_apply]
  cases e i <;> cases τ i <;> simp

theorem fits_reorient (σ : Equiv.Perm (Fin n)) (τ : Fin n → Bool) (u : Fin n → Vec d)
    (β : Fin n → ℝ) (e : Signs n) (x : Vec d) (r : ℝ) :
    Fits (reorient σ τ u) (fun i => β (σ i)) e x r ↔ Fits u β (signMap σ τ e) x r := by
  unfold Fits
  simp only [oriented_reorient]
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨hx, fun j => ?_⟩
    simpa using h (σ.symm j)
  · rintro ⟨hx, h⟩
    exact ⟨hx, fun i => h (σ i)⟩

theorem radius_reorient (σ : Equiv.Perm (Fin n)) (τ : Fin n → Bool) (u : Fin n → Vec d)
    (β : Fin n → ℝ) (e : Signs n) :
    radius (reorient σ τ u) (fun i => β (σ i)) e = radius u β (signMap σ τ e) := by
  unfold radius
  congr 1
  ext r
  simp only [Set.mem_setOf_eq, fits_reorient]

/-- Relabelling and reorienting the poles does not change `total`. -/
theorem total_reorient (σ : Equiv.Perm (Fin n)) (τ : Fin n → Bool) (u : Fin n → Vec d)
    (β : Fin n → ℝ) :
    total (reorient σ τ u) (fun i => β (σ i)) = total u β := by
  unfold total
  congr 1
  · exact Equiv.sum_comp σ β
  · congr 1
    simp only [radius_reorient]
    exact Equiv.sum_comp (signMap σ τ) (radius u β)

/-- Balls fitted in distinct representatives bound `total` from below. -/
theorem total_ge_of_fits (u : Fin (n + 1) → Vec d) (β : Fin (n + 1) → ℝ)
    (S : Finset (Signs (n + 1))) (hS : S ⊆ pairReps) (x : Signs (n + 1) → Vec d)
    (r : Signs (n + 1) → ℝ) (hfit : ∀ e ∈ S, Fits u β e (x e) (r e)) :
    ∑ i, β i + ∑ e ∈ S, r e ≤ total u β := by
  have hn : 1 ≤ n + 1 := Nat.succ_pos n
  unfold total
  gcongr
  rw [sum_signs_eq_pairReps]
  simp_rw [radius_neg_sign]
  rw [Finset.sum_div]
  calc ∑ e ∈ S, r e ≤ ∑ e ∈ S, radius u β e :=
        Finset.sum_le_sum fun e he => le_radius_of_fits hn (hfit e he)
    _ ≤ ∑ e ∈ pairReps, radius u β e :=
        Finset.sum_le_sum_of_subset_of_nonneg hS fun e _ _ => radius_nonneg u β e
    _ = ∑ e ∈ pairReps, (radius u β e + radius u β e) / 2 := by
        apply Finset.sum_congr rfl
        intro e _
        ring


/-- `total` does not change under a linear isometric embedding, given that every cell keeps its
inradius (Section 2, `pole_span_reduction`). -/
theorem total_embed {m : ℕ} (hm : 2 ≤ m) (hd : 2 ≤ d) (Φ : Vec m →ₗᵢ[ℝ] Vec d)
    (u : Fin n → Vec m) (β : Fin n → ℝ) (hu : ∀ i, ‖u i‖ = 1) (hb : ∀ i, 0 ≤ β i)
    (hL : ∀ i, β i ≤ π / 2)
    (hred : ∀ e, inradius (cell (fun i => Φ (u i)) β e) = inradius (cell u β e)) :
    total (fun i => Φ (u i)) β = total u β := by
  have hu' : ∀ i, ‖Φ (u i)‖ = 1 := fun i => by rw [LinearIsometry.norm_map]; exact hu i
  unfold total
  congr 2
  apply Finset.sum_congr rfl
  intro e _
  rw [← inradius_eq_radius hd hu' hb hL e, ← inradius_eq_radius hm hu hb hL e, hred e]

theorem onlyPos_mem_pairReps (j : Fin 3) : onlyPos j ∈ (pairReps : Finset (Signs 5)) := by
  rw [mem_pairReps]
  simp [onlyPos]

theorem onlyPos_injective : Function.Injective onlyPos := by
  intro j k h
  have := congrFun h (hw j)
  fin_cases j <;> fin_cases k <;> simp_all [onlyPos, hw] <;> revert this <;> decide

/-- Two balls of radius more than half the deficit in distinct pairs give (1.1). -/
theorem bound_of_two_balls (u : Fin 5 → Vec d) (β : Fin 5 → ℝ) {j k : Fin 3} (hjk : j ≠ k)
    (xj xk : Vec d) (rj rk : ℝ) (hrj : (π / 2 - ∑ i, β i) / 2 < rj)
    (hrk : (π / 2 - ∑ i, β i) / 2 < rk) (hj : Fits u β (onlyPos j) xj rj)
    (hk : Fits u β (onlyPos k) xk rk) : π / 2 ≤ total u β := by
  classical
  have hne : onlyPos j ≠ onlyPos k := fun h => hjk (onlyPos_injective h)
  let S : Finset (Signs 5) := {onlyPos j, onlyPos k}
  have hS : S ⊆ pairReps := by
    intro e he
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> exact onlyPos_mem_pairReps _
  let x : Signs 5 → Vec d := fun e => if e = onlyPos j then xj else xk
  let r : Signs 5 → ℝ := fun e => if e = onlyPos j then rj else rk
  have hfit : ∀ e ∈ S, Fits u β e (x e) (r e) := by
    intro e he
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · simpa [x, r] using hj
    · simpa [x, r, Ne.symm hne] using hk
  have := total_ge_of_fits u β S hS x r hfit
  have hsum : ∑ e ∈ S, r e = rj + rk := by
    rw [Finset.sum_pair hne]
    simp [r, Ne.symm hne]
  linarith

/-- Every horizontal index has two others, distinct from each other. -/
theorem exists_two_others (h : Fin 3) : ∃ j k : Fin 3, j ≠ k ∧ j ≠ h ∧ k ≠ h := by
  fin_cases h
  · exact ⟨1, 2, by decide, by decide, by decide⟩
  · exact ⟨0, 2, by decide, by decide, by decide⟩
  · exact ⟨0, 1, by decide, by decide, by decide⟩

/-- **Assembly of Theorem 1.1** from the classification (Proposition 2.2), the
reduction to the pole span (Section 2), the unit poles and widths of the family (Proposition 2.2's
converse) and Propositions 3.1, 4.1 and 5.1. -/
theorem main_of (u : Fin 5 → Vec d) (β : Fin 5 → ℝ) (hd : 2 ≤ d)
    (hu : ∀ i, ‖u i‖ = 1) (hpos : ∀ i, 0 < β i) (hlt : ∀ i, β i < π / 2)
    (h22 : ∃ p : Params, p.Admissible ∧ ∃ (Φ : Vec 4 →ₗᵢ[ℝ] Vec d) (σ : Equiv.Perm (Fin 5))
      (τ : Fin 5 → Bool), ∀ i, reorient σ τ u i = Φ (p.pole i) ∧ β (σ i) = p.width i)
    (hred : ∀ (Φ : Vec 4 →ₗᵢ[ℝ] Vec d) (p : Params), (∀ i, ‖p.pole i‖ = 1) →
      (∀ i, 0 < p.width i) → (∀ i, p.width i ≤ π / 2) → ∀ e,
      inradius (cell (fun i => Φ (p.pole i)) p.width e) = inradius (cell p.pole p.width e))
    (h31 : ∀ p : Params, p.Admissible → 1 / 10 ≤ p.α →
      π / 2 ≤ ∑ i, p.width i + ∑ e ∈ livePairs p.pole p.width, inradius (cell p.pole p.width e))
    (h41 : ∀ p : Params, p.Admissible → p.α ≤ 1 / 10 → p.t ≤ 13 / 25 →
      ∑ i, p.width i < π / 2 → ∀ h : Fin 3, (∀ j, p.width (hw j) ≤ p.width (hw h)) →
      ∀ j, j ≠ h → ∃ x : Vec 4, ∃ r : ℝ, (π / 2 - ∑ i, p.width i) / 2 < r ∧
        Fits p.pole p.width (onlyPos j) x r)
    (h51 : ∀ p : Params, p.Admissible → 13 / 25 ≤ p.t →
      π / 2 ≤ ∑ i, p.width i + ∑ e ∈ livePairs p.pole p.width, inradius (cell p.pole p.width e)) :
    π / 2 ≤ ∑ i, β i + ∑ e ∈ livePairs u β, inradius (cell u β e) := by
  obtain ⟨p, hp, Φ, σ, τ, hmap⟩ := h22
  have hpu : ∀ i, ‖p.pole i‖ = 1 := fun i => by
    rw [← LinearIsometry.norm_map Φ, ← (hmap i).1]
    unfold reorient
    split_ifs
    · exact hu _
    · rw [norm_neg]; exact hu _
  have hpw : ∀ i, 0 < p.width i := fun i => (hmap i).2 ▸ hpos (σ i)
  have hpw' : ∀ i, p.width i < π / 2 := fun i => (hmap i).2 ▸ hlt (σ i)
  have hb : ∀ i, 0 ≤ β i := fun i => (hpos i).le
  have hL : ∀ i, β i ≤ π / 2 := fun i => (hlt i).le
  have hpb : ∀ i, 0 ≤ p.width i := fun i => (hpw i).le
  have hpL : ∀ i, p.width i ≤ π / 2 := fun i => (hpw' i).le
  have hu' : reorient σ τ u = fun i => Φ (p.pole i) := funext fun i => (hmap i).1
  have hβ' : (fun i => β (σ i)) = p.width := funext fun i => (hmap i).2
  have key : total u β = total p.pole p.width := by
    rw [← total_reorient σ τ u β, hu', hβ']
    exact total_embed (by norm_num) hd Φ p.pole p.width hpu hpb hpL (hred Φ p hpu hpw hpL)
  rw [width_add_live_eq_total hd u β hu hb hL, key]
  rw [← width_add_live_eq_total (by norm_num) p.pole p.width hpu hpb hpL]
  by_cases hα : 1 / 10 ≤ p.α
  · exact h31 p hp hα
  by_cases ht : 13 / 25 ≤ p.t
  · exact h51 p hp ht
  have hnonneg : 0 ≤ ∑ e ∈ livePairs p.pole p.width, inradius (cell p.pole p.width e) :=
    Finset.sum_nonneg fun e _ => by
      rw [inradius_eq_radius (by norm_num) hpu hpb hpL e]
      exact radius_nonneg _ _ _
  by_cases hB : π / 2 ≤ ∑ i, p.width i
  · linarith
  push_neg at hα ht hB
  obtain ⟨h, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun j => p.width (hw j))
    Finset.univ_nonempty
  obtain ⟨j, k, hjk, hjh, hkh⟩ := exists_two_others h
  have hwide : ∀ j, p.width (hw j) ≤ p.width (hw h) := fun j => hmax j (Finset.mem_univ _)
  obtain ⟨xj, rj, hrj, hfj⟩ := h41 p hp hα.le ht.le hB h hwide j hjh
  obtain ⟨xk, rk, hrk, hfk⟩ := h41 p hp hα.le ht.le hB h hwide k hkh
  rw [width_add_live_eq_total (by norm_num) p.pole p.width hpu hpb hpL]
  exact bound_of_two_balls p.pole p.width hjk xj xk rj rk hrj hrk hfj hfk


theorem inradius_nonneg (C : Set (Vec d)) : 0 ≤ inradius C := by
  apply Real.sSup_nonneg
  rintro r (rfl | ⟨hr, _⟩)
  · exact le_rfl
  · exact hr.le

theorem live_sum_nonneg (u : Fin (n + 1) → Vec d) (β : Fin (n + 1) → ℝ) :
    0 ≤ ∑ e ∈ livePairs u β, inradius (cell u β e) :=
  Finset.sum_nonneg fun e _ => inradius_nonneg _

end FiveZones
