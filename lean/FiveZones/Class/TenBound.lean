/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Class.Path
import Mathlib.Tactic.Linarith

/-! # At most ten tangent pairs (Section 1)

Under the positive dependence every tangent sign is nonconstant (the two constant signs are absent),
so by the omitted-sign argument it is one flip away from an absent sign. Hence the tangent signs are
at most five times the absent signs. With three live pairs out of sixteen,
`2T ≤ 10 (13 - T)`, so `T ≤ 10`. -/

@[expose] public section
noncomputable section
namespace FiveZones.Class

open Real SphericalZones FiveZones
open scoped RealInnerProductSpace BigOperators

variable {d : ℕ}

theorem flip_flip {n : ℕ} (e : Signs n) (j : Fin n) : flip (flip e j) j = e := by
  funext k; by_cases h : k = j <;> simp [flip, Function.update_apply, h]

/-- The two constant signs are absent, so a tangent sign is nonconstant. -/
theorem not_const_of_tangent {u : Fin 5 → Vec d} {β : Fin 5 → ℝ} (hs : ∀ i, 0 < sin (β i))
    {p : Fin 5 → ℝ} (hp : ∀ i, 0 < p i) (hdep : ∑ i, p i • scaled u β i = 0) {e : Signs 5}
    (he : Tangent u β e) : ¬ IsConst e := by
  intro hc
  have hroot := root_absent hs hp (by norm_num) hdep
  rcases Bool.eq_false_or_eq_true (e 0) with h0 | h0
  · have : e = root := funext fun i => by rw [hc i 0, h0]; rfl
    subst this; exact hroot he.2
  · have : e = reverseSigns root := funext fun i => by rw [hc i 0, h0]; rfl
    subst this; exact ((absent_reverse u β root).mpr hroot) he.2

/-- **At most ten tangent pairs**, under a unique positive dependence. -/
theorem tangent_le_ten_core {u : Fin 5 → Vec d} {β : Fin 5 → ℝ} (hs : ∀ i, 0 < sin (β i))
    {p : Fin 5 → ℝ} (hp : ∀ i, 0 < p i) (hdep : ∑ i, p i • scaled u β i = 0)
    (huniq : ∀ μ : Fin 5 → ℝ, ∑ i, μ i • scaled u β i = 0 → ∃ k : ℝ, μ = k • p)
    (hlive : (livePairs u β).card = 3) : (tangentPairs u β).card ≤ 10 := by
  classical
  have hpart := card_partition u β
  have hA := card_reps (Absent u β) (absent_reverse u β)
  have hT := card_tangent_all u β
  have hsub : Finset.univ.filter (Tangent u β) ⊆
      ((Finset.univ.filter (Absent u β)) ×ˢ (Finset.univ : Finset (Fin 5))).image
        (fun x => flip x.1 x.2) := by
    intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    obtain ⟨j, hj⟩ := exists_absent_flip hs hp (by norm_num) hdep huniq
      (not_const_of_tangent hs hp hdep he) he.1
    exact Finset.mem_image.mpr ⟨(flip e j, j),
      Finset.mem_product.mpr ⟨by simpa using hj, Finset.mem_univ _⟩, flip_flip e j⟩
  have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at hle
  omega

/-- **Section 1** (exact statement of `FiveZones.tangent_le_ten`). -/
theorem tangent_le_ten_proof (u : Fin 5 → Vec d) (β : Fin 5 → ℝ)
    (_hu : ∀ i, ‖u i‖ = 1) (hpos : ∀ i, 0 < β i) (hlt : ∀ i, β i < π / 2)
    (hrank : Module.finrank ℝ (Submodule.span ℝ (Set.range u)) = 4)
    (hfour : ∀ s : Finset (Fin 5), s.card = 4 → LinearIndependent ℝ (fun i : s => u i))
    (hlive : (livePairs u β).card = 3) : (tangentPairs u β).card ≤ 10 := by
  classical
  have hs : ∀ i, 0 < sin (β i) := fun i =>
    sin_pos_of_pos_of_lt_pi (hpos i) (by linarith [hlt i, pi_pos])
  obtain ⟨τ₀, p, hp, -, hdep₀⟩ := positive_dependence_proof hpos hlt hrank hfour
  set u' := reorient (Equiv.refl _) τ₀ u with hu'
  have hdep : ∑ i, p i • scaled u' β i = 0 := hdep₀
  have huniq := dep_unique hfour (fun i => (hs i).ne') τ₀ (hp 0).ne' hdep
  have hlive' : (livePairs u' β).card = 3 := by
    have h1 := card_live_all u' β
    have h2 := card_live_all u β
    have h3 : (Finset.univ.filter (Live u' β)).card = (Finset.univ.filter (Live u β)).card :=
      card_transfer _ _ τ₀ (live_reorient u β τ₀)
    omega
  have key := tangent_le_ten_core hs hp hdep huniq hlive'
  have h1 := card_tangent_all u' β
  have h2 := card_tangent_all u β
  have h3 : (Finset.univ.filter (Tangent u' β)).card = (Finset.univ.filter (Tangent u β)).card :=
    card_transfer _ _ τ₀ (tangent_reorient u β τ₀)
  omega

end FiveZones.Class
