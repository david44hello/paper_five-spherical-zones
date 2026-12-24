/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.Definitions
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Topology.Order.Lattice
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Lemma 3.3: Bang's sign choice with inscribed balls

Lemma 3.3 is stated and proved in Section 3.4 of the paper.

The proof has two parts.

* `bang_choice` (the averaging argument of Bang and Kadets). For finitely many sets, each given
  by a finite set of unit normals whose convex hull contains `0`, a centre `z j` and an offset
  `b j > 0`, maximize `‖∑ b j • ξ j‖ ^ 2 - 2 ∑ b j ⟪z j, ξ j⟫` over one normal per set. At a
  maximizer `x = ∑ b j • ξ j` satisfies `b j ≤ ⟪x - z j, ξ j⟫` for every `j`.
* `cell_normals` (inscribed balls). A set `{‖y‖ ≤ R, ⟪a i, y⟫ ≤ β i}` with unit normals lies in
  `{⟪y - z, ξ⟫ ≤ ρ}` for every `ξ` of a finite set of unit normals whose convex hull contains `0`,
  where `ρ` is its inradius. The centre `z` maximizes the depth (the least slack); if `0` were not in
  the hull of the active normals, a separating direction would increase the depth.

Planks contribute their two normals `± f i` about a point of the midplane. -/

@[expose] public section
noncomputable section
namespace FiveZones.Planks

open Set Filter Topology SphericalZones
open scoped RealInnerProductSpace BigOperators

variable {m : ℕ}

/-! ## Small facts -/

theorem exists_unit (hm : 1 ≤ m) : ∃ e : Vec m, ‖e‖ = 1 :=
  ⟨EuclideanSpace.single ⟨0, hm⟩ (1 : ℝ),
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin m)).1 _⟩

theorem zero_mem_convexHull_pair (e : Vec m) : (0 : Vec m) ∈ convexHull ℝ ({e, -e} : Set (Vec m)) := by
  have he : e ∈ ({e, -e} : Set (Vec m)) := Set.mem_insert _ _
  have hme : -e ∈ ({e, -e} : Set (Vec m)) := Set.mem_insert_of_mem _ (Set.mem_singleton _)
  refine segment_subset_convexHull he hme ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [smul_neg, add_neg_cancel]

theorem norm_mem_pair {e ξ : Vec m} (he : ‖e‖ = 1) (hξ : ξ ∈ ({e, -e} : Set (Vec m))) :
    ‖ξ‖ = 1 := by
  rcases hξ with rfl | hξ
  · exact he
  · rw [Set.mem_singleton_iff] at hξ
    rw [hξ, norm_neg, he]

theorem neg_ne_self_of_unit {v : Vec m} (hv : ‖v‖ = 1) : -v ≠ v := by
  intro h
  have h2 : v + v = 0 := by
    nth_rewrite 1 [← h]
    exact neg_add_cancel v
  have h3 := congrArg norm h2
  rw [← two_smul ℝ v, norm_smul, hv, norm_zero] at h3
  norm_num at h3

theorem inner_le_of_unit {y ξ : Vec m} (hξ : ‖ξ‖ = 1) : ⟪y, ξ⟫ ≤ ‖y‖ := by
  have h := real_inner_le_norm y ξ
  rwa [hξ, mul_one] at h

/-- A closed ball inside the ball of radius `R` about `0` has radius at most `R`. -/
theorem radius_le (hm : 1 ≤ m) {R r : ℝ} {z : Vec m} (hr : 0 ≤ r)
    (h : ∀ y ∈ Metric.closedBall z r, ‖y‖ ≤ R) : r ≤ R := by
  obtain ⟨e, he⟩ := exists_unit hm
  have hre : ‖r • e‖ = r := by rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_nonneg hr]
  have h1 := h (z + r • e) (by rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, hre])
  have h2 := h (z - r • e) (by
    rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, hre])
  have h3 : ‖(z + r • e) - (z - r • e)‖ ≤ ‖z + r • e‖ + ‖z - r • e‖ := norm_sub_le _ _
  have h4 : (z + r • e) - (z - r • e) = r • e + r • e := by abel
  rw [h4] at h3
  have h5 : ‖r • e + r • e‖ = 2 * r := by
    rw [← two_smul ℝ (r • e), norm_smul, hre, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith

/-! ## Bang's averaging argument -/

theorem sum_update_eq {J M : Type*} [Fintype J] [DecidableEq J] [AddCommGroup M] (g : J → M)
    (j : J) (v : M) : ∑ i, Function.update g j v i = ∑ i, g i + (v - g j) := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ j), Finset.sdiff_singleton_eq_erase,
    ← Finset.add_sum_erase _ g (Finset.mem_univ j)]
  abel

theorem halfspace_convex (v : Vec m) (c : ℝ) : Convex ℝ {η : Vec m | ⟪v, η⟫ ≤ c} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq, inner_add_right, real_inner_smul_right] at hx hy ⊢
  calc a * ⟪v, x⟫ + b * ⟪v, y⟫ ≤ a * c + b * c :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = c := by rw [← add_mul, hab, one_mul]

/-- **Bang's sign choice.** Among the choices of one normal per set, a maximizer of
`‖∑ b j • ξ j‖ ^ 2 - 2 ∑ b j ⟪z j, ξ j⟫` puts `x = ∑ b j • ξ j` at signed distance at least `b j`
from every centre `z j` along the chosen normal. -/
theorem bang_choice {J : Type*} [Fintype J] (N : J → Set (Vec m)) (hfin : ∀ j, (N j).Finite)
    (hunit : ∀ j, ∀ ξ ∈ N j, ‖ξ‖ = 1) (h0 : ∀ j, (0 : Vec m) ∈ convexHull ℝ (N j))
    (z : J → Vec m) (b : J → ℝ) (hb : ∀ j, 0 < b j) :
    ∃ ξ : J → Vec m, (∀ j, ξ j ∈ N j) ∧ ∀ j, b j ≤ ⟪(∑ i, b i • ξ i) - z j, ξ j⟫ := by
  classical
  have hne : ∀ j, (N j).Nonempty := fun j => by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have h' := h0 j
    rw [h, convexHull_empty] at h'
    exact h'
  have hSfin : (Set.pi Set.univ N).Finite := Set.Finite.pi hfin
  have hSne : (Set.pi Set.univ N).Nonempty := Set.univ_pi_nonempty_iff.2 hne
  let F : (J → Vec m) → ℝ := fun ξ => ‖∑ i, b i • ξ i‖ ^ 2 - 2 * ∑ i, b i * ⟪z i, ξ i⟫
  obtain ⟨ξ, hξS, hmax⟩ := Finset.exists_max_image hSfin.toFinset F
    ((Set.Finite.toFinset_nonempty hSfin).2 hSne)
  rw [Set.Finite.mem_toFinset] at hξS
  have hξ : ∀ j, ξ j ∈ N j := fun j => hξS j (Set.mem_univ j)
  refine ⟨ξ, hξ, fun j => ?_⟩
  set x := ∑ i, b i • ξ i with hx
  have key : N j ⊆ {η : Vec m | ⟪x - z j - b j • ξ j, η⟫ ≤ ⟪x - z j, ξ j⟫ - b j} := by
    intro η hη
    have hupd : Function.update ξ j η ∈ Set.pi Set.univ N := by
      intro i _
      by_cases h : i = j
      · subst h
        simpa using hη
      · simpa [Function.update_of_ne h] using hξ i
    have hle := hmax _ ((Set.Finite.mem_toFinset hSfin).2 hupd)
    have e1 : (fun i => b i • Function.update ξ j η i) =
        Function.update (fun i => b i • ξ i) j (b j • η) := by
      funext i
      by_cases h : i = j
      · subst h
        simp
      · simp [Function.update_of_ne h]
    have e2 : (fun i => b i * ⟪z i, Function.update ξ j η i⟫) =
        Function.update (fun i => b i * ⟪z i, ξ i⟫) j (b j * ⟪z j, η⟫) := by
      funext i
      by_cases h : i = j
      · subst h
        simp
      · simp [Function.update_of_ne h]
    have s1 : ∑ i, b i • Function.update ξ j η i = x + (b j • η - b j • ξ j) := by
      rw [show (∑ i, b i • Function.update ξ j η i) = ∑ i, (fun i => b i • Function.update ξ j η i) i
        from rfl, e1, sum_update_eq]
    have s2 : ∑ i, b i * ⟪z i, Function.update ξ j η i⟫ =
        ∑ i, b i * ⟪z i, ξ i⟫ + (b j * ⟪z j, η⟫ - b j * ⟪z j, ξ j⟫) := by
      rw [show (∑ i, b i * ⟪z i, Function.update ξ j η i⟫) =
        ∑ i, (fun i => b i * ⟪z i, Function.update ξ j η i⟫) i from rfl, e2, sum_update_eq]
    simp only [F] at hle
    rw [s1, s2, ← hx] at hle
    have hη1 : ‖η‖ = 1 := hunit j η hη
    have hξ1 : ‖ξ j‖ = 1 := hunit j (ξ j) (hξ j)
    have nsq : ‖x + (b j • η - b j • ξ j)‖ ^ 2 =
        ‖x‖ ^ 2 + 2 * (b j * ⟪x, η⟫ - b j * ⟪x, ξ j⟫) + (2 * b j ^ 2 - 2 * b j ^ 2 * ⟪η, ξ j⟫) := by
      rw [norm_add_sq_real, norm_sub_sq_real, inner_sub_right, real_inner_smul_right,
        real_inner_smul_right, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
        hη1, hξ1, Real.norm_eq_abs]
      have : |b j| ^ 2 = b j ^ 2 := sq_abs _
      nlinarith [this]
    rw [nsq] at hle
    simp only [Set.mem_ofPred_eq, inner_sub_left, real_inner_smul_left]
    rw [real_inner_comm (ξ j) η] at hle
    have hbj := hb j
    nlinarith
  have hconv := convexHull_min key (halfspace_convex _ _)
  have h0' := hconv (h0 j)
  simp only [Set.mem_ofPred_eq, inner_zero_right] at h0'
  linarith

/-! ## Inscribed balls: incentre and contact normals -/

/-- Slack of constraint `o` at `z`: `none` is the ball `‖y‖ ≤ R`, `some i` the half-space
`⟪a i, y⟫ ≤ β i`. -/
def slack {k : ℕ} (R : ℝ) (a : Fin k → Vec m) (β : Fin k → ℝ) : Option (Fin k) → Vec m → ℝ
  | none, z => R - ‖z‖
  | some i, z => β i - ⟪a i, z⟫

theorem continuous_slack {k : ℕ} (R : ℝ) (a : Fin k → Vec m) (β : Fin k → ℝ) (o : Option (Fin k)) :
    Continuous (slack R a β o) := by
  cases o with
  | none => exact continuous_const.sub continuous_norm
  | some i => exact continuous_const.sub (continuous_const.inner continuous_id)

/-- The depth of `z`: its least slack, i.e. the largest radius of a ball about `z` that fits. -/
def depth {k : ℕ} (R : ℝ) (a : Fin k → Vec m) (β : Fin k → ℝ) (z : Vec m) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun o => slack R a β o z

theorem continuous_depth {k : ℕ} (R : ℝ) (a : Fin k → Vec m) (β : Fin k → ℝ) :
    Continuous (depth R a β) :=
  Continuous.finset_inf'_apply Finset.univ_nonempty fun o _ => continuous_slack R a β o

theorem depth_le_slack {k : ℕ} (R : ℝ) (a : Fin k → Vec m) (β : Fin k → ℝ) (z : Vec m)
    (o : Option (Fin k)) : depth R a β z ≤ slack R a β o z :=
  Finset.inf'_le _ (Finset.mem_univ o)

/-- **Incentre normals.** The convex set `C = {‖y‖ ≤ R, ⟪a i, y⟫ ≤ β i}` lies in the half-spaces
`⟪y - z, ξ⟫ ≤ ρ` for a finite set of unit normals `ξ` whose convex hull contains `0`, where `ρ` is
the inradius of `C` (`0` if no closed ball fits). -/
theorem cell_normals {k : ℕ} (hm : 1 ≤ m) (R : ℝ) (a : Fin k → Vec m) (ha : ∀ i, ‖a i‖ = 1)
    (β : Fin k → ℝ) (C : Set (Vec m)) (hC : ∀ y, y ∈ C ↔ ‖y‖ ≤ R ∧ ∀ i, ⟪a i, y⟫ ≤ β i) :
    ∃ z : Vec m, ∃ N : Set (Vec m), N.Finite ∧ (∀ ξ ∈ N, ‖ξ‖ = 1) ∧
      (0 : Vec m) ∈ convexHull ℝ N ∧
      ∀ ξ ∈ N, ∀ y ∈ C, ⟪y - z, ξ⟫ ≤ sSup {r : ℝ | 0 ≤ r ∧ ∃ z, Metric.closedBall z r ⊆ C} := by
  classical
  obtain ⟨e, he⟩ := exists_unit hm
  by_cases hne : C.Nonempty
  swap
  · refine ⟨0, {e, -e}, (Set.finite_singleton _).insert _, fun ξ hξ => norm_mem_pair he hξ,
      zero_mem_convexHull_pair e, ?_⟩
    intro ξ _ y hy
    exact absurd ⟨y, hy⟩ hne
  obtain ⟨y0, hy0⟩ := hne
  have hy0' := (hC y0).1 hy0
  -- the depth attains its maximum at `zs`
  obtain ⟨zs, -, hmaxOn⟩ := (isCompact_closedBall (0 : Vec m) R).exists_isMaxOn
    ⟨y0, mem_closedBall_zero_iff.2 hy0'.1⟩ (continuous_depth R a β).continuousOn
  rw [isMaxOn_iff] at hmaxOn
  have hDy0 : 0 ≤ depth R a β y0 := by
    refine Finset.le_inf' _ _ fun o _ => ?_
    cases o with
    | none => simp only [slack]; linarith [hy0'.1]
    | some i => simp only [slack]; linarith [hy0'.2 i]
  have hmax : ∀ z, depth R a β z ≤ depth R a β zs := by
    intro z
    by_cases hz : ‖z‖ ≤ R
    · exact hmaxOn z (mem_closedBall_zero_iff.2 hz)
    · have h1 := depth_le_slack R a β z none
      simp only [slack] at h1
      have h2 := hmaxOn y0 (mem_closedBall_zero_iff.2 hy0'.1)
      linarith
  set r := depth R a β zs with hr
  have hr0 : 0 ≤ r := hDy0.trans (hmax y0)
  have hball : Metric.closedBall zs r ⊆ C := by
    intro y hy
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    rw [hC]
    constructor
    · have h1 := depth_le_slack R a β zs none
      simp only [slack] at h1
      have h2 : ‖y‖ ≤ ‖zs‖ + ‖y - zs‖ := by
        have := norm_add_le zs (y - zs)
        rwa [add_sub_cancel] at this
      linarith
    · intro i
      have h1 := depth_le_slack R a β zs (some i)
      simp only [slack] at h1
      have h2 : ⟪a i, y - zs⟫ ≤ ‖y - zs‖ := by
        rw [real_inner_comm]
        exact inner_le_of_unit (ha i)
      rw [inner_sub_right] at h2
      linarith
  have hbdd : BddAbove {r : ℝ | 0 ≤ r ∧ ∃ z, Metric.closedBall z r ⊆ C} := by
    refine ⟨R, fun r' hr' => ?_⟩
    obtain ⟨hr'0, z', hz'⟩ := hr'
    exact radius_le hm hr'0 fun y hy => ((hC y).1 (hz' hy)).1
  have hrρ : r ≤ sSup {r : ℝ | 0 ≤ r ∧ ∃ z, Metric.closedBall z r ⊆ C} :=
    le_csSup hbdd ⟨hr0, zs, hball⟩
  by_cases hz0 : zs = 0 ∧ slack R a β none zs ≤ r
  · -- the ball is active and the centre is `0`: every unit vector is a contact normal
    refine ⟨zs, {e, -e}, (Set.finite_singleton _).insert _, fun ξ hξ => norm_mem_pair he hξ,
      zero_mem_convexHull_pair e, ?_⟩
    intro ξ hξ y hy
    obtain ⟨hz, hact⟩ := hz0
    simp only [slack, hz, norm_zero, sub_zero] at hact
    rw [hz, sub_zero]
    have h1 := inner_le_of_unit (y := y) (norm_mem_pair he hξ)
    have h2 := ((hC y).1 hy).1
    linarith
  -- the active contact normals
  let N : Set (Vec m) := (a '' {i | slack R a β (some i) zs ≤ r}) ∪
    {ξ | slack R a β none zs ≤ r ∧ ξ = ‖zs‖⁻¹ • zs}
  have hNfin : N.Finite :=
    ((Set.toFinite _).image a).union
      ((Set.finite_singleton (‖zs‖⁻¹ • zs)).subset fun ξ hξ => hξ.2)
  have hzne : slack R a β none zs ≤ r → zs ≠ 0 := fun hact h => hz0 ⟨h, hact⟩
  have hNunit : ∀ ξ ∈ N, ‖ξ‖ = 1 := by
    rintro ξ (⟨i, -, rfl⟩ | ⟨hact, rfl⟩)
    · exact ha i
    · exact norm_smul_inv_norm (hzne hact)
  have hNprop : ∀ ξ ∈ N, ∀ y ∈ C, ⟪y - zs, ξ⟫ ≤ r := by
    rintro ξ (⟨i, hact, rfl⟩ | ⟨hact, rfl⟩) y hy
    · have h1 := ((hC y).1 hy).2 i
      simp only [Set.mem_ofPred_eq, slack] at hact
      rw [inner_sub_left, real_inner_comm (a i) y, real_inner_comm (a i) zs]
      linarith
    · have hpos : 0 < ‖zs‖ := norm_pos_iff.2 (hzne hact)
      simp only [slack] at hact
      have h1 := ((hC y).1 hy).1
      have h2 : ⟪y, zs⟫ ≤ ‖y‖ * ‖zs‖ := real_inner_le_norm y zs
      rw [real_inner_smul_right, inner_sub_left, real_inner_self_eq_norm_sq]
      have h3 : ‖zs‖⁻¹ * (⟪y, zs⟫ - ‖zs‖ ^ 2) = ‖zs‖⁻¹ * ⟪y, zs⟫ - ‖zs‖ := by
        rw [mul_sub, sq, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
      have h4 : ‖zs‖⁻¹ * ⟪y, zs⟫ ≤ ‖y‖ := by
        rw [inv_mul_le_iff₀ hpos]
        linarith
      linarith
  refine ⟨zs, N, hNfin, hNunit, ?_, fun ξ hξ y hy => (hNprop ξ hξ y hy).trans hrρ⟩
  -- if `0` were outside the hull of the contact normals, the depth could be increased
  by_contra h0
  obtain ⟨φ, u, hφ0, hφN⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ N)
    (hNfin.isCompact_convexHull (𝕜 := ℝ)).isClosed h0
  rw [map_zero] at hφ0
  set d : Vec m := (InnerProductSpace.toDual ℝ (Vec m)).symm φ with hd_def
  have hd : ∀ ξ ∈ N, 0 < ⟪d, ξ⟫ := fun ξ hξ => by
    rw [hd_def, InnerProductSpace.toDual_symm_apply]
    exact hφ0.trans (hφN ξ (subset_convexHull ℝ N hξ))
  have hev : ∀ o, ∀ᶠ t in 𝓝[>] (0 : ℝ), r < slack R a β o (zs - t • d) := by
    intro o
    by_cases hact : slack R a β o zs ≤ r
    · have hEq : slack R a β o zs = r := le_antisymm hact (depth_le_slack R a β zs o)
      cases o with
      | some i =>
        have hai : 0 < ⟪d, a i⟫ := hd _ (Or.inl ⟨i, hact, rfl⟩)
        refine eventually_nhdsWithin_of_forall fun t ht => ?_
        have ht' : (0 : ℝ) < t := ht
        simp only [slack] at hEq ⊢
        rw [inner_sub_right, real_inner_smul_right, real_inner_comm d (a i)] at *
        have := mul_pos ht' hai
        linarith
      | none =>
        have hpos : 0 < ⟪d, zs⟫ := by
          have h1 := hd _ (Or.inr ⟨hact, rfl⟩)
          rw [real_inner_smul_right] at h1
          have hn : 0 < ‖zs‖ := norm_pos_iff.2 (hzne hact)
          have h2 : 0 < ‖zs‖ * (‖zs‖⁻¹ * ⟪d, zs⟫) := mul_pos hn h1
          rwa [← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul] at h2
        have hδ : 0 < 2 * ⟪d, zs⟫ / (‖d‖ ^ 2 + 1) := by positivity
        filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
        obtain ⟨ht0, htδ⟩ := ht
        simp only [slack] at hEq ⊢
        have h1 : t * (‖d‖ ^ 2 + 1) < 2 * ⟪d, zs⟫ := by
          rwa [lt_div_iff₀ (by positivity)] at htδ
        have hsq : ‖zs - t • d‖ ^ 2 < ‖zs‖ ^ 2 := by
          rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs,
            sq_abs, real_inner_comm d zs]
          nlinarith [sq_nonneg ‖d‖]
        have hlt : ‖zs - t • d‖ < ‖zs‖ := by
          nlinarith [norm_nonneg (zs - t • d), norm_nonneg zs]
        linarith
    · push Not at hact
      have hc : Continuous fun t : ℝ => slack R a β o (zs - t • d) :=
        (continuous_slack R a β o).comp (continuous_const.sub (continuous_id.smul continuous_const))
      have ht := hc.tendsto 0
      simp only [zero_smul, sub_zero] at ht
      exact (ht.eventually_const_lt hact).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ht⟩ := (Filter.eventually_all.2 hev).exists
  have hlt : r < depth R a β (zs - t • d) := (Finset.lt_inf'_iff _).2 fun o _ => ht o
  exact absurd (hmax (zs - t • d)) (not_le.2 hlt)

end FiveZones.Planks

namespace FiveZones

open Real Set SphericalZones
open scoped RealInnerProductSpace BigOperators

/-! ## Lemma 3.3 -/

/-- The core statement with the cells and inradii as explicit data. -/
theorem lemma_3_3_core {m k : ℕ} (hm : 1 ≤ m) (R : ℝ) (f : Fin k → Vec m)
    (hf : ∀ i, ‖f i‖ = 1) (c w : Fin k → ℝ) (hw : ∀ i, 0 ≤ w i)
    (cellClosure : (Fin k → Bool) → Set (Vec m))
    (hcl : ∀ η y, y ∈ cellClosure η ↔
      ‖y‖ ≤ R ∧ ∀ i, w i ≤ (if η i then 1 else -1) * (⟪f i, y⟫ - c i))
    (ρ : (Fin k → Bool) → ℝ)
    (hρ : ∀ η, ρ η = sSup {r : ℝ | 0 ≤ r ∧ ∃ z, Metric.closedBall z r ⊆ cellClosure η}) :
    R ≤ (Finset.univ.sup' Finset.univ_nonempty (fun η : Fin k → Bool =>
        ‖∑ i, ((if η i then 1 else -1) * w i) • f i‖)) + ∑ η, ρ η := by
  classical
  -- contact normals of every cell
  have hcell : ∀ η : Fin k → Bool, ∃ z : Vec m, ∃ N : Set (Vec m), N.Finite ∧
      (∀ ξ ∈ N, ‖ξ‖ = 1) ∧ (0 : Vec m) ∈ convexHull ℝ N ∧
      ∀ ξ ∈ N, ∀ y ∈ cellClosure η, ⟪y - z, ξ⟫ ≤ ρ η := by
    intro η
    rw [hρ η]
    refine Planks.cell_normals hm R (fun i => (-(if η i then (1 : ℝ) else -1)) • f i) ?_
      (fun i => -(if η i then (1 : ℝ) else -1) * c i - w i) (cellClosure η) ?_
    · intro i
      rw [norm_smul, hf i, mul_one]
      split_ifs <;> norm_num
    · intro y
      rw [hcl η y]
      refine and_congr_right fun _ => forall_congr' fun i => ?_
      rw [real_inner_smul_left, mul_sub, neg_mul, neg_mul]
      constructor <;> intro h <;> linarith
  choose zc Nc hNfin hNunit hNhull hNprop using hcell
  have hρ0 : ∀ η, 0 ≤ ρ η := fun η => by
    rw [hρ η]
    exact Real.sSup_nonneg fun r hr => hr.1
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set K : ℝ := (Fintype.card (Fin k → Bool) : ℝ) + k with hK
  have hK0 : 0 ≤ K := by positivity
  set ε := δ / (K + 1) with hε_def
  have hε : 0 < ε := by positivity
  have hKε : K * ε ≤ δ := by
    rw [hε_def, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  -- one set per cell and per plank
  let N : (Fin k → Bool) ⊕ Fin k → Set (Vec m) := Sum.elim Nc fun i => {f i, -f i}
  let z : (Fin k → Bool) ⊕ Fin k → Vec m := Sum.elim zc fun i => c i • f i
  let b : (Fin k → Bool) ⊕ Fin k → ℝ := Sum.elim (fun η => ρ η + ε) fun i => w i + ε
  obtain ⟨ξ, hξN, hξb⟩ := Planks.bang_choice N
    (by
      rintro (η | i)
      · exact hNfin η
      · exact (Set.finite_singleton _).insert _)
    (by
      rintro (η | i) ν hν
      · exact hNunit η ν hν
      · exact Planks.norm_mem_pair (hf i) hν)
    (by
      rintro (η | i)
      · exact hNhull η
      · exact Planks.zero_mem_convexHull_pair (f i))
    z b
    (by
      rintro (η | i)
      · show 0 < ρ η + ε
        linarith [hρ0 η]
      · show 0 < w i + ε
        linarith [hw i])
  set x := ∑ j, b j • ξ j with hx
  -- the sign vector read off from the plank normals
  let ηs : Fin k → Bool := fun i => decide (ξ (Sum.inr i) = f i)
  have hplank : ∀ i, ξ (Sum.inr i) = (if ηs i then (1 : ℝ) else -1) • f i := by
    intro i
    have hmem : ξ (Sum.inr i) ∈ ({f i, -f i} : Set (Vec m)) := hξN (Sum.inr i)
    rcases hmem with h | h
    · simp [ηs, h]
    · rw [Set.mem_singleton_iff] at h
      have hne : ¬ (-f i = f i) := Planks.neg_ne_self_of_unit (hf i)
      simp [ηs, h, hne]
  have hplank_ineq : ∀ i, w i + ε ≤ (if ηs i then 1 else -1) * (⟪f i, x⟫ - c i) := by
    intro i
    have h := hξb (Sum.inr i)
    simp only [b, z, Sum.elim_inr] at h
    rw [hplank i, real_inner_smul_right, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hf i, real_inner_comm (f i) x] at h
    simpa using h
  -- `x` lies outside the ball of radius `R`
  have hxR : R < ‖x‖ := by
    by_contra hle
    push Not at hle
    have hmem : x ∈ cellClosure ηs := (hcl ηs x).2 ⟨hle, fun i => by linarith [hplank_ineq i]⟩
    have h1 := hNprop ηs (ξ (Sum.inl ηs)) (hξN (Sum.inl ηs)) x hmem
    have h2 := hξb (Sum.inl ηs)
    simp only [b, z, Sum.elim_inl] at h2
    linarith
  -- bound `‖x‖`
  have hsplit : x = ∑ η, (ρ η + ε) • ξ (Sum.inl η) + ∑ i, (w i + ε) • ξ (Sum.inr i) := by
    rw [hx, Fintype.sum_sum_type]
    rfl
  have hcells : ‖∑ η, (ρ η + ε) • ξ (Sum.inl η)‖ ≤
      ∑ η, ρ η + (Fintype.card (Fin k → Bool) : ℝ) * ε := by
    refine (norm_sum_le _ _).trans ?_
    have h : ∀ η, ‖(ρ η + ε) • ξ (Sum.inl η)‖ = ρ η + ε := fun η => by
      rw [norm_smul, hNunit η _ (hξN (Sum.inl η)), mul_one, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [hρ0 η])]
    simp only [h, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rfl
  have hplanks : ‖∑ i, (w i + ε) • ξ (Sum.inr i)‖ ≤
      (Finset.univ.sup' Finset.univ_nonempty (fun η : Fin k → Bool =>
        ‖∑ i, ((if η i then 1 else -1) * w i) • f i‖)) + (k : ℝ) * ε := by
    have hrw : ∑ i, (w i + ε) • ξ (Sum.inr i) =
        ∑ i, ((if ηs i then 1 else -1) * w i) • f i + ∑ i, ε • ξ (Sum.inr i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [add_smul, hplank i, smul_smul, mul_comm (w i)]
    rw [hrw]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact Finset.le_sup' (fun η : Fin k → Bool =>
        ‖∑ i, ((if η i then 1 else -1) * w i) • f i‖) (Finset.mem_univ ηs)
    · refine (norm_sum_le _ _).trans ?_
      have h : ∀ i, ‖ε • ξ (Sum.inr i)‖ = ε := fun i => by
        rw [norm_smul, Planks.norm_mem_pair (hf i) (hξN (Sum.inr i)), mul_one, Real.norm_eq_abs,
          abs_of_pos hε]
      simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rfl
  have hxle : ‖x‖ ≤ ‖∑ η, (ρ η + ε) • ξ (Sum.inl η)‖ + ‖∑ i, (w i + ε) • ξ (Sum.inr i)‖ := by
    rw [hsplit]
    exact norm_add_le _ _
  have hKε' : (Fintype.card (Fin k → Bool) : ℝ) * ε + (k : ℝ) * ε = K * ε := by
    rw [hK]
    ring
  linarith

/-- **Lemma 3.3** (Bang's sign choice with inscribed balls). -/
theorem lemma_3_3_proved {m k : ℕ} (hm : 1 ≤ m) (R : ℝ) (hR : 0 < R) (f : Fin k → Vec m)
    (hf : ∀ i, ‖f i‖ = 1)
    (c w : Fin k → ℝ) (hw : ∀ i, 0 ≤ w i) :
    let cellClosure : (Fin k → Bool) → Set (Vec m) := fun η =>
      {y | ‖y‖ ≤ R ∧ ∀ i, w i ≤ (if η i then 1 else -1) * (⟪f i, y⟫ - c i)}
    let ρ : (Fin k → Bool) → ℝ := fun η =>
      sSup {r : ℝ | 0 ≤ r ∧ ∃ z, Metric.closedBall z r ⊆ cellClosure η}
    R ≤ (Finset.univ.sup' Finset.univ_nonempty (fun η : Fin k → Bool =>
        ‖∑ i, ((if η i then 1 else -1) * w i) • f i‖)) + ∑ η, ρ η := by
  intro cellClosure ρ
  exact lemma_3_3_core hm R f hf c w hw cellClosure (fun _ _ => Iff.rfl) ρ (fun _ => rfl)

end FiveZones
