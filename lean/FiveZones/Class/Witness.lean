/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Class.Signs
public import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith

/-! # Witnesses of tangent and live signs (Section 2, before Lemma 2.1)

For a tangent sign the weak inequalities have exactly one unit solution: the nearest point of the
signed convex hull. In a live sign every weak solution is a limit of strict solutions, by normalized
interpolation with a strict solution. -/

@[expose] public section
noncomputable section
namespace FiveZones.Class

open Real Set Filter Topology SphericalZones FiveZones
open scoped RealInnerProductSpace BigOperators

variable {d n : ℕ}

theorem sin_pos_of_bounds {β : Fin n → ℝ} (hpos : ∀ i, 0 < β i) (hlt : ∀ i, β i < π / 2) :
    ∀ i, 0 < sin (β i) := fun i =>
  sin_pos_of_pos_of_lt_pi (hpos i) (by linarith [hlt i, pi_pos])

/-- **Section 2.** For a tangent sign the weak inequalities have exactly one unit solution. -/
theorem tangent_unique_witness_proof (hn : 0 < n) (u : Fin n → Vec d) (β : Fin n → ℝ)
    (hpos : ∀ i, 0 < β i) (hlt : ∀ i, β i < π / 2) (e : Signs n) (he : Tangent u β e) :
    ∃! x, x ∈ weakCell u β e := by
  have hs := sin_pos_of_bounds hpos hlt
  obtain ⟨l, hl⟩ := exists_nearest hn (sw u β e)
  have hy1 : ‖hullPt (sw u β e) l‖ ≤ 1 := by
    have := he.1; rw [live_iff hs, strictSol_iff hl] at this; linarith
  have hw (x : Vec d) (hx : x ∈ weakCell u β e) : ∀ i, 1 ≤ ⟪sw u β e i, x⟫ := fun i => by
    rw [inner_sw, one_le_div (hs i)]; exact hx.2 i
  obtain ⟨x0, hx0⟩ := he.2
  refine ⟨x0, hx0, fun x hx => ?_⟩
  rw [(weakSol_unique hl hy1 hx.1 (hw x hx)).1, (weakSol_unique hl hy1 hx0.1 (hw x0 hx0)).1]

/-- **Section 2.** In a live sign every weak solution is a limit of strict solutions. -/
theorem live_weak_closure_proof (hn : 0 < n) (u : Fin n → Vec d) (β : Fin n → ℝ)
    (hpos : ∀ i, 0 < β i) (hlt : ∀ i, β i < π / 2) (e : Signs n) (he : Live u β e) :
    weakCell u β e ⊆ closure (cell u β e) := by
  have hs := sin_pos_of_bounds hpos hlt
  obtain ⟨x0, hx0, hw0⟩ := he
  intro x ⟨hx, hw⟩
  obtain ⟨g, hg⟩ : ∃ g : ℝ → Vec d, g = fun s => (1 - s) • x + s • x0 := ⟨_, rfl⟩
  have hg0 : g 0 = x := by simp [hg]
  have hgc : Continuous g := by rw [hg]; fun_prop
  have hfc : ContinuousAt (fun s => ‖g s‖⁻¹ • g s) 0 := by
    have hne : ‖g 0‖ ≠ 0 := by rw [hg0, hx]; norm_num
    exact ((continuous_norm.comp hgc).continuousAt.inv₀ hne).smul hgc.continuousAt
  have hlim : Tendsto (fun s => ‖g s‖⁻¹ • g s) (𝓝[>] 0) (𝓝 x) := by
    have := tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) hfc
    simpa [hg0, hx] using this
  refine mem_closure_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with s ⟨hs0, hs1⟩
  -- the interpolated point clears every wall strictly and has norm at most one
  have hin : ∀ i, sin (β i) < ⟪oriented u e i, g s⟫ := fun i => by
    rw [hg]
    simp only [inner_add_right, real_inner_smul_right]
    nlinarith [mul_le_mul_of_nonneg_left (hw i) (by linarith : (0 : ℝ) ≤ 1 - s),
      mul_lt_mul_of_pos_left (hw0 i) hs0]
  have hle : ‖g s‖ ≤ 1 := by
    rw [hg]
    calc ‖(1 - s) • x + s • x0‖ ≤ ‖(1 - s) • x‖ + ‖s • x0‖ := norm_add_le _ _
      _ = (1 - s) * ‖x‖ + s * ‖x0‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by linarith),
          abs_of_pos hs0]
      _ = 1 := by rw [hx, hx0]; ring
  have hpos' : 0 < ‖g s‖ := by
    have h0 := hin ⟨0, hn⟩
    have h1 := hs ⟨0, hn⟩
    have h2 := real_inner_le_norm (oriented u e ⟨0, hn⟩) (g s)
    rcases (norm_nonneg (g s)).lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at h2; linarith
  show ‖‖g s‖⁻¹ • g s‖ = 1 ∧ ∀ i, sin (β i) < ⟪oriented u e i, ‖g s‖⁻¹ • g s⟫
  refine ⟨by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos'.ne'], fun i => ?_⟩
  rw [real_inner_smul_right, inv_mul_eq_div, lt_div_iff₀ hpos']
  nlinarith [hin i, mul_le_mul_of_nonneg_left hle (hs i).le]

end FiveZones.Class
