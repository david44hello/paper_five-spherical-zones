/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Contacts.Rows
public import FiveZones.Class.TenBound
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.Linarith

/-! # Coverage, abstract: at most ten antipodal pairs of isolated points

An isolated point `x` of the set left by removing the open zones solves the weak inequalities of
its own sign `e`. The sign is not live: otherwise `x` lies in the closure of the open cell, hence
(being isolated) in the open cell itself, and in dimension at least two an open set of the sphere
around `x` holds other unit vectors of the cell. So `e` is tangent, and `x` is its unique weak
witness. The map `x ↦ e` is therefore injective into the tangent signs, of which there are at most
twenty (`tangent_le_ten`). -/

@[expose] public section
noncomputable section
namespace FiveZones.Coverage.Intro

open Real Set SphericalZones FiveZones
open scoped RealInnerProductSpace BigOperators

variable {d : ℕ}

/-- In dimension at least two, an open set around a unit vector `x` holds another unit vector. -/
theorem exists_unit_ne (hd : 2 ≤ d) {x : Vec d} (hx : ‖x‖ = 1) {U : Set (Vec d)}
    (hU : IsOpen U) (hxU : x ∈ U) : ∃ y ∈ U, ‖y‖ = 1 ∧ y ≠ x := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  -- a nonzero vector orthogonal to `x`
  obtain ⟨w, hwK, hw0⟩ : ∃ w ∈ (ℝ ∙ x)ᗮ, w ≠ 0 := by
    apply Submodule.exists_mem_ne_zero_of_ne_bot
    intro hbot
    have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ x)
    rw [hbot, finrank_bot, finrank_span_singleton hx0, finrank_euclideanSpace_fin] at h1
    omega
  have hxw : ⟪x, w⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hwK
  set g : ℝ → Vec d := fun t => x + t • w with hg
  have hgx : ∀ t, ⟪x, g t⟫ = 1 := fun t => by
    rw [hg]
    simp only [inner_add_right, real_inner_smul_right, hxw, mul_zero, add_zero,
      real_inner_self_eq_norm_sq, hx, one_pow]
  have hgne : ∀ t, g t ≠ 0 := fun t h => by have := hgx t; rw [h, inner_zero_right] at this; simp at this
  have hgc : Continuous g := by rw [hg]; fun_prop
  have hcont : ContinuousAt (fun t => ‖g t‖⁻¹ • g t) 0 := by
    have hne : ‖g 0‖ ≠ 0 := norm_ne_zero_iff.mpr (hgne 0)
    exact ((continuous_norm.comp hgc).continuousAt.inv₀ hne).smul hgc.continuousAt
  have hg0 : ‖g 0‖⁻¹ • g 0 = x := by simp [hg, hx]
  have hpre : (fun t => ‖g t‖⁻¹ • g t) ⁻¹' U ∈ nhds (0 : ℝ) :=
    hcont.preimage_mem_nhds (by rw [hg0]; exact hU.mem_nhds hxU)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hpre
  have ht : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
    linarith
  have hn : 0 < ‖g (δ / 2)‖ := norm_pos_iff.mpr (hgne _)
  refine ⟨‖g (δ / 2)‖⁻¹ • g (δ / 2), hball ht, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  · intro heq
    have h1 : ⟪w, ‖g (δ / 2)‖⁻¹ • g (δ / 2)⟫ = ‖g (δ / 2)‖⁻¹ * ((δ / 2) * ‖w‖ ^ 2) := by
      rw [real_inner_smul_right, hg]
      simp only [inner_add_right, real_inner_smul_right, real_inner_comm x w, hxw, zero_add,
        real_inner_self_eq_norm_sq]
    rw [heq, real_inner_comm, hxw] at h1
    have hw : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have : 0 < ‖g (δ / 2)‖⁻¹ * ((δ / 2) * ‖w‖ ^ 2) := by positivity
    linarith

/-- The sign pattern of a vector. -/
def sgnOf (u : Fin 5 → Vec d) (y : Vec d) : Signs 5 := fun i => decide (0 < ⟪u i, y⟫)

/-- A unit vector outside the open zones solves the weak inequalities of its own sign pattern. -/
theorem weak_sgnOf {u : Fin 5 → Vec d} {β : Fin 5 → ℝ} {y : Vec d}
    (hy : y ∈ Contacts.contactSet u β) : y ∈ weakCell u β (sgnOf u y) := by
  refine ⟨hy.1, fun i => ?_⟩
  have h := hy.2 i
  unfold oriented sgnOf
  split_ifs with hd
  · have hp : 0 < ⟪u i, y⟫ := by simpa using hd
    rwa [abs_of_pos hp] at h
  · have hp : ⟪u i, y⟫ ≤ 0 := by simpa using hd
    rw [inner_neg_left]
    rwa [abs_of_nonpos hp] at h

/-- **Abstract** (exact statement of `FiveZones.cov_iso`). -/
theorem cov_iso_proved (u : Fin 5 → Vec d) (β : Fin 5 → ℝ)
    (hu : ∀ i, ‖u i‖ = 1) (hpos : ∀ i, 0 < β i) (hlt : ∀ i, β i < π / 2)
    (hrank : Module.finrank ℝ (Submodule.span ℝ (Set.range u)) = 4)
    (hfour : ∀ s : Finset (Fin 5), s.card = 4 → LinearIndependent ℝ (fun i : s => u i))
    (hlive : (livePairs u β).card = 3) (T : Finset (Vec d))
    (hT : ∀ x ∈ T, ∃ ε > 0, Metric.ball x ε ∩
      {y : Vec d | ‖y‖ = 1 ∧ ∀ i, sin (β i) ≤ |⟪u i, y⟫|} = {x}) :
    T.card ≤ 20 := by
  classical
  have hn : (0 : ℕ) < 5 := by norm_num
  have hd : 2 ≤ d := by
    have h := Submodule.finrank_le (Submodule.span ℝ (Set.range u))
    rw [hrank, finrank_euclideanSpace_fin] at h
    omega
  -- every point of `T` lies in the contact set
  have hTS : ∀ x ∈ T, x ∈ Contacts.contactSet u β := by
    intro x hx
    obtain ⟨ε, hε, hb⟩ := hT x hx
    have : x ∈ Metric.ball x ε ∩ Contacts.contactSet u β := by
      unfold Contacts.contactSet; rw [hb]; rfl
    exact this.2
  -- its sign is tangent
  have htan : ∀ x ∈ T, Tangent u β (sgnOf u x) := by
    intro x hx
    have hxw := weak_sgnOf (hTS x hx)
    refine ⟨fun hl => ?_, ⟨x, hxw⟩⟩
    obtain ⟨ε, hε, hb⟩ := hT x hx
    have hbS : ∀ z, z ∈ Metric.ball x ε → z ∈ Contacts.contactSet u β → z = x := by
      intro z hz hzS
      have : z ∈ Metric.ball x ε ∩ Contacts.contactSet u β := ⟨hz, hzS⟩
      unfold Contacts.contactSet at this
      rw [hb] at this
      exact this
    have hcS : ∀ z ∈ cell u β (sgnOf u x), z ∈ Contacts.contactSet u β := fun z hz =>
      Contacts.weak_sub_contact _ (Contacts.weak_of_cell hz)
    -- `x` is in the open cell
    have hcl := Class.live_weak_closure_proof hn u β hpos hlt _ hl hxw
    obtain ⟨z, hzc, hzd⟩ := Metric.mem_closure_iff.mp hcl ε hε
    have hzx : z = x := hbS z (by rw [Metric.mem_ball, dist_comm]; exact hzd) (hcS z hzc)
    rw [hzx] at hzc
    -- another unit vector of the cell near `x`
    set U : Set (Vec d) := Metric.ball x ε ∩
      {y | ∀ i, sin (β i) < ⟪oriented u (sgnOf u x) i, y⟫} with hU
    have hUo : IsOpen U := by
      refine Metric.isOpen_ball.inter ?_
      rw [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (by fun_prop)
    obtain ⟨y, hyU, hy1, hyx⟩ :=
      exists_unit_ne hd (hTS x hx).1 hUo ⟨Metric.mem_ball_self hε, hzc.2⟩
    exact hyx (hbS y hyU.1 (hcS y ⟨hy1, hyU.2⟩))
  -- the sign map is injective on `T`
  have hle : T.card ≤ (Finset.univ.filter (Tangent u β)).card := by
    refine Finset.card_le_card_of_injOn (sgnOf u) ?_ ?_
    · intro x hx
      simpa using htan x hx
    · intro x hx y hy hxy
      obtain ⟨z, -, huniq⟩ := Class.tangent_unique_witness_proof hn u β hpos hlt _ (htan x hx)
      have hyw : y ∈ weakCell u β (sgnOf u x) := by
        rw [hxy]; exact weak_sgnOf (hTS y hy)
      rw [huniq x (weak_sgnOf (hTS x hx)), huniq y hyw]
  have h10 := Class.tangent_le_ten_proof u β hu hpos hlt hrank hfour hlive
  have h2 := Class.card_tangent_all u β
  omega

end FiveZones.Coverage.Intro
