/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Class.Frame
public import FiveZones.Class.Branch
public import FiveZones.Class.Path
import Mathlib.Tactic.Linarith

/-! # Proposition 2.2, necessary direction

Lemma 2.1 gives the canonical frame; the sections give the centres `m₁`, `m₂` and the reference
vertices; the tenth contact and the two branches give `α`, `t`, `δ`, `H₀`; the reference triangle gives
the angles; the orthonormal frame gives the isometry. If the offset `δ` is negative, the two
distinguished walls are swapped first (the canonical absent and live sets are symmetric). -/

@[expose] public section
noncomputable section
namespace FiveZones.Class

open Real SphericalZones FiveZones
open scoped RealInnerProductSpace BigOperators

/-- The swap of the two distinguished walls. -/
abbrev sw01 : Equiv.Perm (Fin 5) := Equiv.swap 0 1

theorem sw01_zero : sw01 0 = 1 := Equiv.swap_apply_left 0 1
theorem sw01_one : sw01 1 = 0 := Equiv.swap_apply_right 0 1
theorem sw01_two : sw01 2 = 2 := by decide
theorem sw01_three : sw01 3 = 3 := by decide
theorem sw01_four : sw01 4 = 4 := by decide
theorem sw01_hw (l : Fin 3) : sw01 (hw l) = hw l := by fin_cases l <;> decide

theorem CA_swap : ∀ f : Signs 5, CA (fun m => f (sw01.symm m)) ↔ CA f := by decide +kernel
theorem CL_swap : ∀ f : Signs 5, CL (fun m => f (sw01.symm m)) ↔ CL f := by decide +kernel

variable {d n : ℕ}

theorem span_comp_perm (σ : Equiv.Perm (Fin n)) (u : Fin n → Vec d) :
    Submodule.span ℝ (Set.range (fun i => u (σ i))) = Submodule.span ℝ (Set.range u) := by
  congr 1; exact σ.surjective.range_comp u

theorem span_reorient (σ : Equiv.Perm (Fin n)) (τ : Fin n → Bool) (u : Fin n → Vec d) :
    Submodule.span ℝ (Set.range (reorient σ τ u)) = Submodule.span ℝ (Set.range u) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hu : u (σ i) ∈ Submodule.span ℝ (Set.range u) :=
      Submodule.subset_span (Set.mem_range_self _)
    unfold reorient; split
    · exact hu
    · exact Submodule.neg_mem _ hu
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have hr : reorient σ τ u (σ.symm j) ∈ Submodule.span ℝ (Set.range (reorient σ τ u)) :=
      Submodule.subset_span (Set.mem_range_self _)
    rcases Bool.eq_false_or_eq_true (τ (σ.symm j)) with h | h
    · have e : reorient σ τ u (σ.symm j) = u j := by simp [reorient, h]
      rw [← e]; exact hr
    · have e : reorient σ τ u (σ.symm j) = -u j := by simp [reorient, h]
      rw [← neg_neg (u j), ← e]; exact Submodule.neg_mem _ hr

variable {u : Fin 5 → Vec d} {β : Fin 5 → ℝ} {p : Fin 5 → ℝ}

/-- The canonical frame survives the swap of the two distinguished walls. -/
theorem Canon.swap (hc : Canon u β p) :
    Canon (fun i => u (sw01 i)) (fun i => β (sw01 i)) (fun i => p (sw01 i)) where
  hs i := hc.hs (sw01 i)
  hp i := hc.hp (sw01 i)
  dep := (Equiv.sum_comp sw01 (fun j => p j • scaled u β j)).trans hc.dep
  absent f := by
    have h := hc.absent (fun m => f (sw01.symm m))
    unfold Absent at h ⊢
    rw [weakCell_perm, h]
    exact CA_swap f
  live f := by
    have h := hc.live (fun m => f (sw01.symm m))
    unfold Live at h ⊢
    rw [cell_perm, h]
    exact CL_swap f

/-- The sections survive the swap, with the two centres exchanged. -/
theorem SecData.swap {m1 m2 : Vec d} {D : Fin 3 → Vec d} {t : ℝ}
    (hd : SecData u β p m1 m2 D t) :
    SecData (fun i => u (sw01 i)) (fun i => β (sw01 i)) (fun i => p (sw01 i)) m2 m1 D t := by
  have hspan := span_comp_perm sw01 u
  have rsw (i : Fin 5) (x : Vec d) :
      rd (fun i => u (sw01 i)) (fun i => β (sw01 i)) i x = rd u β (sw01 i) x := rfl
  have hP : p (sw01 2) + p (sw01 3) + p (sw01 4) = p 2 + p 3 + p 4 := by
    rw [sw01_two, sw01_three, sw01_four]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hd.normD, hd.t_pos, hd.t_lt, ?_, ?_, ?_, hd.D_ne⟩
  · rw [hspan]; exact hd.m2_mem
  · rw [hspan]; exact hd.m1_mem
  · intro h; rw [hspan]; exact hd.D_mem h
  · rw [sw01_zero, sw01_one]; exact hd.p01.symm
  · refine ⟨?_, ?_, fun l => ?_⟩
    · rw [rsw, sw01_zero]; exact hd.rd_m2.2.1
    · rw [rsw, sw01_one]; exact hd.rd_m2.1
    · rw [rsw, sw01_hw, hP, sw01_zero]; exact hd.rd_m2.2.2 l
  · refine ⟨?_, ?_, fun l => ?_⟩
    · rw [rsw, sw01_zero]; exact hd.rd_m1.2.1
    · rw [rsw, sw01_one]; exact hd.rd_m1.1
    · rw [rsw, sw01_hw, hP, sw01_one]; exact hd.rd_m1.2.2 l
  · intro h
    refine ⟨?_, ?_, fun l hl => ?_⟩
    · rw [rsw, sw01_zero]; exact (hd.rd_D h).2.1
    · rw [rsw, sw01_one]; exact (hd.rd_D h).1
    · rw [rsw, sw01_hw]; exact (hd.rd_D h).2.2 l hl
  · simp only [sw01_hw]; exact hd.sumD
  · intro h; exact ⟨(hd.orth h).2, (hd.orth h).1⟩
  · rw [add_comm m2 m1, hP, sw01_zero, ← hd.p01]; exact hd.sec11
  · rw [← neg_sub, inner_neg_neg]; exact hd.secmp
  · rw [real_inner_comm m1 m2, hP, sw01_zero, ← hd.p01]; exact hd.cross

/-- **The family of a canonical arrangement.** -/
theorem canon_family {m1 m2 : Vec d} {D : Fin 3 → Vec d} {t : ℝ} (hu : ∀ i, ‖u i‖ = 1)
    (hpos : ∀ i, 0 < β i) (hlt : ∀ i, β i < π / 2)
    (hrank : Module.finrank ℝ (Submodule.span ℝ (Set.range u)) = 4)
    (hc : Canon u β p) (hd : SecData u β p m1 m2 D t)
    (hδ : 0 ≤ (⟪m2, m2⟫ - ⟪m1, m1⟫) / (2 * (1 - t))) :
    ∃ P : Params, P.Admissible ∧
      ∃ Φ : Vec 4 →ₗᵢ[ℝ] Vec d, ∀ i, u i = Φ (P.pole i) ∧ β i = P.width i := by
  have td := tenth hc hd
  obtain ⟨htm, hκ, hδe⟩ := branch_params (Tri.angles (p 2) (p 3) (p 4)) hd.t_pos hd.t_lt hδ td
  have hsum := hd.sumD
  rw [Fin.sum_univ_three] at hsum
  have htri : Tri (p 2) (p 3) (p 4) := tri_of_vertices hd.t_pos (hc.hp 2) (hc.hp 3) (hc.hp 4) (hd.normD 0) (hd.normD 1)
    (hd.normD 2) (hsum : p 2 • D 0 + p 3 • D 1 + p 4 • D 2 = 0) (hd.D_ne 0 1 (by decide))
    (hd.D_ne 0 2 (by decide)) (hd.D_ne 1 2 (by decide))
  obtain ⟨hON, hW, hRD⟩ := frame_facts hc hd hδe.symm hκ.symm td.κ_pos htri
  obtain ⟨Φ, hΦ⟩ := frame_transfer hrank _ hON hW _ hRD
  exact ⟨famParams p t, ⟨td.α_pos, td.α_lt, hd.t_pos, htm, Tri.angles_pos htri,
    Tri.angles_lt htri, Tri.angles_sum htri⟩, Φ, fun i => pole_width_of_scaled hu hpos hlt Φ _ hΦ i⟩

/-- **Proposition 2.2**, necessary direction (exact statement of `FiveZones.prop_2_2`). -/
theorem prop_2_2_proof (u : Fin 5 → Vec d) (β : Fin 5 → ℝ)
    (hu : ∀ i, ‖u i‖ = 1) (hpos : ∀ i, 0 < β i) (hlt : ∀ i, β i < π / 2)
    (hrank : Module.finrank ℝ (Submodule.span ℝ (Set.range u)) = 4)
    (hfour : ∀ s : Finset (Fin 5), s.card = 4 → LinearIndependent ℝ (fun i : s => u i))
    (hlive : (livePairs u β).card = 3) (htan : (tangentPairs u β).card = 10) :
    ∃ p : Params, p.Admissible ∧ ∃ (Φ : Vec 4 →ₗᵢ[ℝ] Vec d) (σ : Equiv.Perm (Fin 5))
      (τ : Fin 5 → Bool), ∀ i, reorient σ τ u i = Φ (p.pole i) ∧ β (σ i) = p.width i := by
  obtain ⟨σ, τ, ⟨p, hp, hdep⟩, habs, hliv⟩ :=
    lemma_2_1_proof u β hu hpos hlt hrank hfour hlive htan
  have hs : ∀ i, 0 < sin (β (σ i)) := fun i =>
    sin_pos_of_pos_of_lt_pi (hpos _) (by linarith [hlt (σ i), pi_pos])
  have hc : Canon (reorient σ τ u) (fun i => β (σ i)) p :=
    ⟨hs, hp, hdep, fun e => (habs e).trans (CA_iff_mem e).symm,
      fun e => (hliv e).trans (CL_iff_mem e).symm⟩
  have hu' : ∀ i, ‖reorient σ τ u i‖ = 1 := fun i => by
    unfold reorient; split <;> simp [hu]
  have hrank' : Module.finrank ℝ (Submodule.span ℝ (Set.range (reorient σ τ u))) = 4 := by
    rw [span_reorient]; exact hrank
  obtain ⟨m1, m2, D, t, hd⟩ := sections hc
  rcases le_or_gt 0 ((⟪m2, m2⟫ - ⟪m1, m1⟫) / (2 * (1 - t))) with hδ | hδ
  · obtain ⟨P, hP, Φ, hΦ⟩ := canon_family hu' (fun i => hpos _) (fun i => hlt _) hrank' hc hd hδ
    exact ⟨P, hP, Φ, σ, τ, hΦ⟩
  · -- swap the two distinguished walls
    have hδ' : 0 ≤ (⟪m1, m1⟫ - ⟪m2, m2⟫) / (2 * (1 - t)) := by
      rw [show (⟪m1, m1⟫ - ⟪m2, m2⟫) / (2 * (1 - t)) =
        -((⟪m2, m2⟫ - ⟪m1, m1⟫) / (2 * (1 - t))) by ring]
      linarith
    obtain ⟨P, hP, Φ, hΦ⟩ := canon_family (u := fun i => reorient σ τ u (sw01 i))
      (β := fun i => β (σ (sw01 i))) (fun i => hu' _) (fun i => hpos _) (fun i => hlt _)
      (by rw [span_comp_perm]; exact hrank') hc.swap hd.swap hδ'
    exact ⟨P, hP, Φ, sw01.trans σ, fun i => τ (sw01 i), hΦ⟩

end FiveZones.Class
