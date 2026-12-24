/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Class.Signs
public import SphericalZones.Compression
public import SphericalZones.Bridge
import Mathlib.Tactic.Linarith

/-! # Reduction to the pole span (Section 2, opening)

A linear isometric embedding `Φ : Vec m → Vec d` carries an arrangement to one with the same Gram
matrix. Inradii are then equal by the companion library (`same_gram`, `inradius_eq_radius`), live
signs are those of positive radius, and the weak inequalities have a unit solution exactly when the
nearest point of the signed convex hull has norm at least one, which the isometry preserves. -/

@[expose] public section
noncomputable section
namespace FiveZones.Class

open Real Set SphericalZones FiveZones
open scoped RealInnerProductSpace BigOperators

variable {d m n : ℕ}

theorem hullPt_comp (Φ : Vec m →ₗᵢ[ℝ] Vec d) (w : Fin n → Vec m) (l : Fin n → ℝ) :
    hullPt (fun i => Φ (w i)) l = Φ (hullPt w l) := by
  simp [hullPt, map_sum, map_smul]

theorem nearest_comp (Φ : Vec m →ₗᵢ[ℝ] Vec d) {w : Fin n → Vec m} {l : Fin n → ℝ}
    (h : Nearest w l) : Nearest (fun i => Φ (w i)) l := by
  refine ⟨h.1, fun k hk => ?_⟩
  rw [hullPt_comp, hullPt_comp, Φ.norm_map, Φ.norm_map]
  exact h.2 k hk

theorem weakSol_comp (Φ : Vec m →ₗᵢ[ℝ] Vec d) (hn : 0 < n) (w : Fin n → Vec m) :
    WeakSol (fun i => Φ (w i)) ↔ WeakSol w := by
  obtain ⟨l, hl⟩ := exists_nearest hn w
  rw [weakSol_iff hl, weakSol_iff (nearest_comp Φ hl), hullPt_comp, Φ.norm_map]

theorem oriented_comp (Φ : Vec m →ₗᵢ[ℝ] Vec d) (u : Fin n → Vec m) (e : Signs n) (i : Fin n) :
    oriented (fun i => Φ (u i)) e i = Φ (oriented u e i) := by
  unfold oriented; split <;> simp

theorem sw_comp (Φ : Vec m →ₗᵢ[ℝ] Vec d) (u : Fin n → Vec m) (β : Fin n → ℝ) (e : Signs n) :
    sw (fun i => Φ (u i)) β e = fun i => Φ (sw u β e i) := by
  funext i; simp [sw, oriented_comp, map_smul]

theorem two_le_of_isometry (hm : 2 ≤ m) (Φ : Vec m →ₗᵢ[ℝ] Vec d) : 2 ≤ d := by
  have := LinearMap.finrank_le_finrank_of_injective (f := Φ.toLinearMap) Φ.injective
  simp only [finrank_euclideanSpace_fin] at this
  omega

theorem exists_unit (hd : 1 ≤ d) : ∃ x : Vec d, ‖x‖ = 1 :=
  ⟨EuclideanSpace.single ⟨0, hd⟩ 1, by simp⟩

/-- With no zones every open cap lies in the only cell, the whole sphere. -/
theorem inradius_zero_zones (hd : 1 ≤ d) (u : Fin 0 → Vec d) (β : Fin 0 → ℝ) (e : Signs 0) :
    inradius (cell u β e) = sSup {r : ℝ | r = 0 ∨ 0 < r} := by
  unfold inradius
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro (h | ⟨h, -⟩)
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl h
    · obtain ⟨x, hx⟩ := exists_unit hd
      refine Or.inr ⟨h, x, hx, fun y hy => ⟨hy.1, fun i => i.elim0⟩⟩

theorem cell_zero_nonempty (hd : 1 ≤ d) (u : Fin 0 → Vec d) (β : Fin 0 → ℝ) (e : Signs 0) :
    (cell u β e).Nonempty := by
  obtain ⟨x, hx⟩ := exists_unit hd
  exact ⟨x, hx, fun i => i.elim0⟩

theorem weakCell_zero_nonempty (hd : 1 ≤ d) (u : Fin 0 → Vec d) (β : Fin 0 → ℝ) (e : Signs 0) :
    (weakCell u β e).Nonempty := by
  obtain ⟨x, hx⟩ := exists_unit hd
  exact ⟨x, hx, fun i => i.elim0⟩

/-- A linear isometric embedding preserves every cell's inradius and the type of every
sign. -/
theorem pole_span_reduction_proof (hm : 2 ≤ m) (Φ : Vec m →ₗᵢ[ℝ] Vec d)
    (u : Fin n → Vec m) (β : Fin n → ℝ) (hu : ∀ i, ‖u i‖ = 1) (hb : ∀ i, 0 < β i)
    (hL : ∀ i, β i ≤ π / 2) (e : Signs n) :
    inradius (cell (fun i => Φ (u i)) β e) = inradius (cell u β e) ∧
    (Live (fun i => Φ (u i)) β e ↔ Live u β e) ∧
    (Tangent (fun i => Φ (u i)) β e ↔ Tangent u β e) ∧
    (Absent (fun i => Φ (u i)) β e ↔ Absent u β e) := by
  have hd := two_le_of_isometry hm Φ
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hl1 := cell_zero_nonempty (by omega) (fun i => Φ (u i)) β e
    have hl2 := cell_zero_nonempty (by omega) u β e
    have hw1 := weakCell_zero_nonempty (by omega) (fun i => Φ (u i)) β e
    have hw2 := weakCell_zero_nonempty (by omega) u β e
    refine ⟨by rw [inradius_zero_zones (d := d) (by omega), inradius_zero_zones (d := m) (by omega)],
      ?_, ?_, ?_⟩
    · exact ⟨fun _ => hl2, fun _ => hl1⟩
    · simp only [Tangent, Live]; tauto
    · simp only [Absent]; tauto
  have hΦu : ∀ i, ‖Φ (u i)‖ = 1 := fun i => (Φ.norm_map _).trans (hu i)
  have hb0 : ∀ i, 0 ≤ β i := fun i => (hb i).le
  have hgram : ∀ i j, ⟪Φ (u i), Φ (u j)⟫ = ⟪u i, u j⟫ := fun i j => Φ.inner_map_map _ _
  have hrad := (same_gram hn hΦu hu hb0 hgram).1
  have hLL : ∀ i, β i ≤ L := hL
  have hs : ∀ i, 0 < sin (β i) := fun i =>
    sin_pos_of_pos_of_lt_pi (hb i) (by linarith [hL i, pi_pos])
  have hlive : Live (fun i => Φ (u i)) β e ↔ Live u β e := by
    unfold Live
    rw [← radius_pos_iff_cell hn hΦu hb0 hLL, ← radius_pos_iff_cell hn hu hb0 hLL, hrad]
  have hweak : (weakCell (fun i => Φ (u i)) β e).Nonempty ↔ (weakCell u β e).Nonempty := by
    rw [weak_iff hs, weak_iff hs, sw_comp, weakSol_comp Φ hn]
  refine ⟨?_, hlive, ?_, ?_⟩
  · rw [inradius_eq_radius hd hΦu hb0 hLL, inradius_eq_radius hm hu hb0 hLL, hrad]
  · unfold Tangent; rw [hlive, hweak]
  · unfold Absent; rw [hweak]

end FiveZones.Class
