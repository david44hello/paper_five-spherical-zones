/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Class.Endpoint
public import FiveZones.Class.Dependence
public import SphericalZones.Antipodes
import Mathlib.Tactic.Linarith

/-! # Lemma 2.1

Antipodal reversal, reorientation and relabelling of the walls act on signs and preserve the three
types. Under a unique positive dependence, three live and ten tangent pairs leave three absent pairs,
every non-live nonconstant sign has an absent neighbour, and the finite facts of `Comb` give the path
`B_i, Z, B_j` or `Z, B_i, C_ij`; the second is excluded by `no_endpoint`. -/

@[expose] public section
noncomputable section
namespace FiveZones.Class

open Real Set SphericalZones FiveZones
open scoped RealInnerProductSpace BigOperators

variable {d n : ℕ}

/-! ### Antipodes -/

theorem live_reverse (u : Fin n → Vec d) (β : Fin n → ℝ) (e : Signs n) :
    Live u β (reverseSigns e) ↔ Live u β e := by
  unfold Live; rw [← cell_antipode, Set.image_nonempty]

theorem weak_reverse (u : Fin n → Vec d) (β : Fin n → ℝ) (e : Signs n) :
    (weakCell u β (reverseSigns e)).Nonempty ↔ (weakCell u β e).Nonempty := by
  constructor
  · rintro ⟨x, hx, hw⟩
    refine ⟨-x, by rwa [norm_neg], fun i => ?_⟩
    have := hw i
    rwa [oriented_reverse, inner_neg_left, ← inner_neg_right] at this
  · rintro ⟨x, hx, hw⟩
    refine ⟨-x, by rwa [norm_neg], fun i => ?_⟩
    rw [oriented_reverse, inner_neg_left, inner_neg_right, neg_neg]
    exact hw i

theorem absent_reverse (u : Fin n → Vec d) (β : Fin n → ℝ) (e : Signs n) :
    Absent u β (reverseSigns e) ↔ Absent u β e := by
  unfold Absent; rw [weak_reverse]

theorem weak_of_live {u : Fin n → Vec d} {β : Fin n → ℝ} {e : Signs n} (h : Live u β e) :
    (weakCell u β e).Nonempty := by
  obtain ⟨x, hx, hw⟩ := h
  exact ⟨x, hx, fun i => (hw i).le⟩

theorem not_live_of_absent {u : Fin n → Vec d} {β : Fin n → ℝ} {e : Signs n}
    (h : Absent u β e) : ¬ Live u β e := fun hl => h (weak_of_live hl)

/-! ### Reorientation and relabelling -/

/-- The sign seen by the original poles when the poles are reoriented by `τ`. -/
def xorS (τ : Fin n → Bool) (e : Signs n) : Signs n := fun i => decide (e i = τ i)

theorem xorS_xorS (τ : Fin n → Bool) (e : Signs n) : xorS τ (xorS τ e) = e := by
  funext i; unfold xorS
  by_cases h1 : e i = true <;> by_cases h2 : τ i = true <;> simp_all

theorem oriented_reorient (u : Fin n → Vec d) (τ : Fin n → Bool) (e : Signs n) (i : Fin n) :
    oriented (reorient (Equiv.refl _) τ u) e i = oriented u (xorS τ e) i := by
  unfold oriented reorient xorS
  by_cases h1 : e i = true <;> by_cases h2 : τ i = true <;> simp_all

theorem live_reorient (u : Fin n → Vec d) (β : Fin n → ℝ) (τ : Fin n → Bool) (e : Signs n) :
    Live (reorient (Equiv.refl _) τ u) β e ↔ Live u β (xorS τ e) := by
  unfold Live cell; simp only [oriented_reorient]

theorem weak_reorient (u : Fin n → Vec d) (β : Fin n → ℝ) (τ : Fin n → Bool) (e : Signs n) :
    (weakCell (reorient (Equiv.refl _) τ u) β e).Nonempty ↔ (weakCell u β (xorS τ e)).Nonempty := by
  unfold weakCell; simp only [oriented_reorient]

theorem oriented_perm (σ : Equiv.Perm (Fin n)) (w : Fin n → Vec d) (e : Signs n) (k : Fin n) :
    oriented (fun i => w (σ i)) e k = oriented w (fun m => e (σ.symm m)) (σ k) := by
  simp [oriented]

theorem cell_perm (σ : Equiv.Perm (Fin n)) (w : Fin n → Vec d) (β : Fin n → ℝ) (e : Signs n) :
    cell (fun i => w (σ i)) (fun i => β (σ i)) e = cell w β (fun m => e (σ.symm m)) := by
  ext x
  simp only [cell, Set.mem_ofPred_eq, oriented_perm]
  constructor
  · rintro ⟨hx, h⟩; exact ⟨hx, fun m => by simpa using h (σ.symm m)⟩
  · rintro ⟨hx, h⟩; exact ⟨hx, fun k => h (σ k)⟩

theorem weakCell_perm (σ : Equiv.Perm (Fin n)) (w : Fin n → Vec d) (β : Fin n → ℝ)
    (e : Signs n) :
    weakCell (fun i => w (σ i)) (fun i => β (σ i)) e = weakCell w β (fun m => e (σ.symm m)) := by
  ext x
  simp only [weakCell, Set.mem_ofPred_eq, oriented_perm]
  constructor
  · rintro ⟨hx, h⟩; exact ⟨hx, fun m => by simpa using h (σ.symm m)⟩
  · rintro ⟨hx, h⟩; exact ⟨hx, fun k => h (σ k)⟩

/-! ### Counting -/

open Classical in
theorem card_reps (P : Signs 5 → Prop) (hP : ∀ e, P (reverseSigns e) ↔ P e) :
    2 * (pairReps.filter P).card = (Finset.univ.filter P).card := by
  set R := pairReps.filter P with hR
  have hinj : Function.Injective (reverseSigns : Signs 5 → Signs 5) :=
    Function.LeftInverse.injective reverseSigns_reverseSigns
  have hdisj : Disjoint R (R.image reverseSigns) := by
    rw [Finset.disjoint_left]
    intro e he he'
    simp only [hR, pairReps, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image] at he he'
    obtain ⟨f, ⟨hf0, -⟩, rfl⟩ := he'
    simp [reverseSigns, hf0] at he
  have hunion : Finset.univ.filter P = R ∪ R.image reverseSigns := by
    ext e
    simp only [hR, pairReps, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_image]
    constructor
    · intro he
      by_cases h0 : e 0 = true
      · exact Or.inl ⟨h0, he⟩
      · exact Or.inr ⟨reverseSigns e, ⟨by simpa [reverseSigns] using h0, (hP e).mpr he⟩,
          reverseSigns_reverseSigns e⟩
    · rintro (⟨-, he⟩ | ⟨f, ⟨-, hf⟩, rfl⟩)
      · exact he
      · exact (hP f).mpr hf
  rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj]
  ring

open Classical in
theorem card_partition (u : Fin 5 → Vec d) (β : Fin 5 → ℝ) :
    (livePairs u β).card + (tangentPairs u β).card + (pairReps.filter (Absent u β)).card = 16 := by
  have h16 : (pairReps : Finset (Signs 5)).card = 16 := by decide
  have hone : ∀ e : Signs 5, ((if Live u β e then 1 else 0) + (if Tangent u β e then 1 else 0) +
      (if Absent u β e then 1 else 0) : ℕ) = 1 := by
    intro e
    by_cases hl : Live u β e
    · have h1 : ¬ Tangent u β e := fun h => h.1 hl
      have h2 : ¬ Absent u β e := fun h => not_live_of_absent h hl
      simp only [hl, h1, h2, ↓reduceIte]
    · by_cases hw : (weakCell u β e).Nonempty
      · have h1 : Tangent u β e := ⟨hl, hw⟩
        have h2 : ¬ Absent u β e := fun h => h hw
        simp only [hl, h1, h2, ↓reduceIte]
      · have h1 : ¬ Tangent u β e := fun h => hw h.2
        have h2 : Absent u β e := hw
        simp only [hl, h1, h2, ↓reduceIte]
  unfold livePairs tangentPairs
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, Finset.sum_congr rfl fun e _ => hone e, Finset.sum_const, h16,
    smul_eq_mul, mul_one]

open Classical in
theorem card_live_all (u : Fin 5 → Vec d) (β : Fin 5 → ℝ) :
    2 * (livePairs u β).card = (Finset.univ.filter (Live u β)).card := by
  classical
  have := card_reps (Live u β) (live_reverse u β)
  unfold livePairs
  convert this using 2

open Classical in
theorem card_tangent_all (u : Fin 5 → Vec d) (β : Fin 5 → ℝ) :
    2 * (tangentPairs u β).card = (Finset.univ.filter (Tangent u β)).card := by
  classical
  have := card_reps (Tangent u β) fun e => by
    unfold Tangent; rw [live_reverse, weak_reverse]
  unfold tangentPairs
  convert this using 2

theorem card_transfer (P Q : Signs 5 → Prop) [DecidablePred P] [DecidablePred Q]
    (τ : Fin 5 → Bool) (h : ∀ e, P e ↔ Q (xorS τ e)) :
    (Finset.univ.filter P).card = (Finset.univ.filter Q).card := by
  refine Finset.card_equiv ⟨xorS τ, xorS τ, xorS_xorS τ, xorS_xorS τ⟩ fun e => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_fn_mk]
  exact h e

theorem tangent_reorient (u : Fin n → Vec d) (β : Fin n → ℝ) (τ : Fin n → Bool) (e : Signs n) :
    Tangent (reorient (Equiv.refl _) τ u) β e ↔ Tangent u β (xorS τ e) := by
  unfold Tangent; rw [live_reorient, weak_reorient]

/-! ### The path -/

variable {u : Fin 5 → Vec d} {β : Fin 5 → ℝ}

theorem path_core (hs : ∀ i, 0 < sin (β i)) {p : Fin 5 → ℝ} (hp : ∀ i, 0 < p i)
    (hdep : ∑ i, p i • scaled u β i = 0)
    (huniq : ∀ μ : Fin 5 → ℝ, ∑ i, μ i • scaled u β i = 0 → ∃ k : ℝ, μ = k • p)
    (hlive : (livePairs u β).card = 3) (htan : (tangentPairs u β).card = 10) :
    ∃ i j : Fin 5, i ≠ j ∧
      (((∀ f, Absent u β f ↔ CA (f ∘ relabel i j)) ∧ (∀ f, Live u β f ↔ CL (f ∘ relabel i j))) ∨
       ((∀ f, Absent u β f ↔ EA (f ∘ relabel i j)) ∧ (∀ f, Live u β f ↔ EL (f ∘ relabel i j)))) := by
  classical
  have hcard := card_partition u β
  rw [hlive, htan] at hcard
  have hA3 : (pairReps.filter (Absent u β)).card = 3 := by omega
  have hrootA : Absent u β root := root_absent hs hp (by norm_num) hdep
  have hroot : (root : Signs 5) ∈ pairReps.filter (Absent u β) := by
    simp only [Finset.mem_filter, pairReps, Finset.mem_univ, true_and]
    exact ⟨rfl, hrootA⟩
  have h2 : ((pairReps.filter (Absent u β)).erase root).card = 2 := by
    rw [Finset.card_erase_of_mem hroot, hA3]
  obtain ⟨a, b, hab, hAB⟩ := Finset.card_eq_two.mp h2
  have ha : a ∈ (pairReps.filter (Absent u β)).erase root := by rw [hAB]; simp
  have hb : b ∈ (pairReps.filter (Absent u β)).erase root := by rw [hAB]; simp
  simp only [Finset.mem_erase, Finset.mem_filter, pairReps, Finset.mem_univ, true_and] at ha hb
  -- the absent signs
  have hmemA : ∀ g : Signs 5, g 0 = true → (Absent u β g ↔ g = root ∨ g = a ∨ g = b) := by
    intro g hg0
    constructor
    · intro hg
      by_cases hgr : g = root
      · exact Or.inl hgr
      · have : g ∈ (pairReps.filter (Absent u β)).erase root := by
          simp [pairReps, hg0, hgr, hg]
        rw [hAB] at this
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        exact Or.inr this
    · rintro (rfl | rfl | rfl)
      · exact hrootA
      · exact ha.2.2
      · exact hb.2.2
  have hAiff : ∀ f, Absent u β f ↔ A3 a b f := by
    intro f
    unfold A3
    rw [samePair_rep f root rfl, samePair_rep f a ha.2.1, samePair_rep f b hb.2.1]
    cases hf : f 0
    · simp only [Bool.false_eq_true, ite_false]
      rw [← absent_reverse, hmemA _ (by simp [reverseSigns, hf])]
    · simp only [ite_true]
      exact hmemA f hf
  -- signs with no absent neighbour are live
  have hOutLive : ∀ f, Out3 a b f → Live u β f := by
    rintro f ⟨⟨i, j, hij⟩, hno⟩
    by_contra hnl
    obtain ⟨x, hx⟩ := exists_absent_flip hs hp (by norm_num) hdep huniq
      (fun hc => hij (hc i j)) hnl
    exact hno x ((hAiff _).mp hx)
  have hOutCard : (Finset.univ.filter fun f : Signs 5 => f 0 = true ∧ Out3 a b f).card ≤ 3 := by
    rw [← hlive]
    apply Finset.card_le_card
    intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    simp only [livePairs, pairReps, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hf.1, hOutLive f hf.2⟩
  have hnc (g : Signs 5) (hg0 : g 0 = true) (hgr : g ≠ root) : ¬ IsConst g := by
    intro hc; apply hgr; funext i; rw [hc i 0, hg0]; rfl
  obtain ⟨xa, hxa⟩ := exists_absent_flip hs hp (by norm_num) hdep huniq (hnc a ha.2.1 ha.1)
    (not_live_of_absent ha.2.2)
  obtain ⟨xb, hxb⟩ := exists_absent_flip hs hp (by norm_num) hdep huniq (hnc b hb.2.1 hb.1)
    (not_live_of_absent hb.2.2)
  have hshape := absent_shape a b ⟨xa, (hAiff _).mp hxa⟩ ⟨xb, (hAiff _).mp hxb⟩ ha.2.1 hb.2.1
    ha.1 hb.1 hab hOutCard
  -- live signs are exactly those with no absent neighbour, by counting
  have hlive6 : (Finset.univ.filter (Live u β)).card = 6 := by
    rw [← card_live_all, hlive]
  have hLiveIff (a' b' : Signs 5) (hA' : ∀ f, A3 a b f ↔ A3 a' b' f)
      (h6 : (Finset.univ.filter (Out3 a' b')).card = 6) : ∀ f, Live u β f ↔ Out3 a' b' f := by
    have hO : ∀ f, Out3 a b f ↔ Out3 a' b' f := fun f => by
      unfold Out3; simp only [hA']
    have hsub : Finset.univ.filter (Out3 a' b') ⊆ Finset.univ.filter (Live u β) := by
      intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      exact hOutLive f ((hO f).mpr hf)
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hlive6, h6])
    intro f
    have := congrArg (f ∈ ·) heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, eq_iff_iff] at this
    exact this.symm
  rcases hshape with ⟨i, j, hij, hai, hbj⟩ | ⟨i, j, hij, hai, hbj⟩ | ⟨i, j, hij, hbi, haj⟩
  · have hA' : ∀ f, A3 a b f ↔ A3 (minusOn {i}) (minusOn {j}) f := fun f => by
      unfold A3; rw [samePair_congr hai, samePair_congr hbj]
    refine ⟨i, j, hij, Or.inl ⟨fun f => ?_, fun f => ?_⟩⟩
    · rw [hAiff, hA']; exact (centre_relabel i j hij f).1
    · rw [hLiveIff _ _ hA' (centre_out_card i j hij)]; exact (centre_relabel i j hij f).2
  · have hA' : ∀ f, A3 a b f ↔ A3 (minusOn {i}) (minusOn {i, j}) f := fun f => by
      unfold A3; rw [samePair_congr hai, samePair_congr hbj]
    refine ⟨i, j, hij, Or.inr ⟨fun f => ?_, fun f => ?_⟩⟩
    · rw [hAiff, hA']; exact (endpoint_relabel i j hij f).1
    · rw [hLiveIff _ _ hA' (endpoint_out_card i j hij)]; exact (endpoint_relabel i j hij f).2
  · have hA' : ∀ f, A3 a b f ↔ A3 (minusOn {i}) (minusOn {i, j}) f := fun f => by
      unfold A3; rw [samePair_congr hbi, samePair_congr haj]; tauto
    refine ⟨i, j, hij, Or.inr ⟨fun f => ?_, fun f => ?_⟩⟩
    · rw [hAiff, hA']; exact (endpoint_relabel i j hij f).1
    · rw [hLiveIff _ _ hA' (endpoint_out_card i j hij)]; exact (endpoint_relabel i j hij f).2

/-- **Lemma 2.1.** After relabelling and reorienting the poles so that the scaled poles have a
positive dependence, the absent pairs are `B₁, Z, B₂` and the live pairs `C₃₄, C₃₅, C₄₅`. -/
theorem lemma_2_1_proof (u : Fin 5 → Vec d) (β : Fin 5 → ℝ)
    (_hu : ∀ i, ‖u i‖ = 1) (hpos : ∀ i, 0 < β i) (hlt : ∀ i, β i < π / 2)
    (hrank : Module.finrank ℝ (Submodule.span ℝ (Set.range u)) = 4)
    (hfour : ∀ s : Finset (Fin 5), s.card = 4 → LinearIndependent ℝ (fun i : s => u i))
    (hlive : (livePairs u β).card = 3) (htan : (tangentPairs u β).card = 10) :
    ∃ (σ : Equiv.Perm (Fin 5)) (τ : Fin 5 → Bool),
      (∃ p : Fin 5 → ℝ, (∀ i, 0 < p i) ∧
        ∑ i, p i • ((sin (β (σ i)))⁻¹ • reorient σ τ u i) = 0) ∧
      (∀ e, Absent (reorient σ τ u) (fun i => β (σ i)) e ↔
        (e ∈ ({minusOn {0}, minusOn ∅, minusOn {1}} : Finset (Signs 5)) ∨
          reverseSigns e ∈ ({minusOn {0}, minusOn ∅, minusOn {1}} : Finset (Signs 5)))) ∧
      (∀ e, Live (reorient σ τ u) (fun i => β (σ i)) e ↔
        (e ∈ ({minusOn {2, 3}, minusOn {2, 4}, minusOn {3, 4}} : Finset (Signs 5)) ∨
          reverseSigns e ∈ ({minusOn {2, 3}, minusOn {2, 4}, minusOn {3, 4}} : Finset (Signs 5)))) := by
  classical
  have hs : ∀ i, 0 < sin (β i) := fun i =>
    sin_pos_of_pos_of_lt_pi (hpos i) (by linarith [hlt i, pi_pos])
  obtain ⟨τ₀, p, hp, -, hdep₀⟩ := positive_dependence_proof hpos hlt hrank hfour
  set u' := reorient (Equiv.refl _) τ₀ u with hu'
  have hdep : ∑ i, p i • scaled u' β i = 0 := hdep₀
  have huniq := dep_unique hfour (fun i => (hs i).ne') τ₀ (hp 0).ne' hdep
  -- the counts for the reoriented poles
  have hlive' : (livePairs u' β).card = 3 := by
    have h1 := card_live_all u' β
    have h2 := card_live_all u β
    have h3 : (Finset.univ.filter (Live u' β)).card = (Finset.univ.filter (Live u β)).card :=
      card_transfer _ _ τ₀ (live_reorient u β τ₀)
    omega
  have htan' : (tangentPairs u' β).card = 10 := by
    have h1 := card_tangent_all u' β
    have h2 := card_tangent_all u β
    have h3 : (Finset.univ.filter (Tangent u' β)).card =
        (Finset.univ.filter (Tangent u β)).card :=
      card_transfer _ _ τ₀ (tangent_reorient u β τ₀)
    omega
  obtain ⟨i, j, hij, hshape⟩ := path_core hs hp hdep huniq hlive' htan'
  set σ := relabel i j
  have hfam : reorient σ (fun k => τ₀ (σ k)) u = fun k => u' (σ k) := by
    funext k; simp [hu', reorient]
  have hdepσ : ∑ k, p (σ k) • ((sin (β (σ k)))⁻¹ • u' (σ k)) = 0 :=
    (Equiv.sum_comp σ fun m => p m • ((sin (β m))⁻¹ • u' m)).trans hdep
  have hcomp (e : Signs 5) : (fun m => e (σ.symm m)) ∘ σ = e := by funext k; simp
  have habs (Q : Signs 5 → Prop) (hQ : ∀ f, Absent u' β f ↔ Q (f ∘ σ)) (e : Signs 5) :
      Absent (fun k => u' (σ k)) (fun k => β (σ k)) e ↔ Q e := by
    unfold Absent; rw [weakCell_perm]
    have := hQ (fun m => e (σ.symm m)); unfold Absent at this; rw [this, hcomp]
  have hliv (Q : Signs 5 → Prop) (hQ : ∀ f, Live u' β f ↔ Q (f ∘ σ)) (e : Signs 5) :
      Live (fun k => u' (σ k)) (fun k => β (σ k)) e ↔ Q e := by
    unfold Live; rw [cell_perm]
    have := hQ (fun m => e (σ.symm m)); unfold Live at this; rw [this, hcomp]
  rcases hshape with ⟨hA, hL⟩ | ⟨hA, hL⟩
  · refine ⟨σ, fun k => τ₀ (σ k), ⟨fun k => p (σ k), fun k => hp _, ?_⟩, fun e => ?_, fun e => ?_⟩
    · rw [hfam]; exact hdepσ
    · rw [hfam, habs CA hA, CA_iff_mem]
    · rw [hfam, hliv CL hL, CL_iff_mem]
  · exfalso
    have hsσ : ∀ k, 0 < sin (β (σ k)) := fun k => hs _
    exact no_endpoint (u := fun k => u' (σ k)) (β := fun k => β (σ k)) hsσ
      (p := fun k => p (σ k)) (fun k => hp _) hdepσ (habs EA hA) (hliv EL hL)

end FiveZones.Class
