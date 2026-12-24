/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.Definitions
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The nearest point of a convex hull (proof of Lemma 2.1, first paragraph)

For a finite family `w` of vectors, the weak inequalities `1 ≤ ⟪w i, x⟫` have a unit solution exactly
when the convex hull of the family has distance at least one from zero, and the strict inequalities
exactly when that distance exceeds one. A nearest point is written with barycentric weights `l`.
Reversing a vector of weight zero leaves no unit solution of the weak inequalities when the distance
is at most one (the omitted-sign argument). A linear dependence of the family lets one choose a
nearest representation with a zero weight (the Carathéodory step). -/

@[expose] public section
noncomputable section
namespace FiveZones.Class

open Real Set SphericalZones
open scoped RealInnerProductSpace BigOperators

variable {d n : ℕ}

/-- Barycentric weights on `n` points. -/
def Simplex (n : ℕ) : Set (Fin n → ℝ) := {l | (∀ i, 0 ≤ l i) ∧ ∑ i, l i = 1}

/-- The point of the convex hull of `w` with weights `l`. -/
def hullPt (w : Fin n → Vec d) (l : Fin n → ℝ) : Vec d := ∑ i, l i • w i

/-- A unit solution of the weak inequalities `1 ≤ ⟪w i, x⟫`. -/
def WeakSol (w : Fin n → Vec d) : Prop := ∃ x : Vec d, ‖x‖ = 1 ∧ ∀ i, 1 ≤ ⟪w i, x⟫

/-- A unit solution of the strict inequalities `1 < ⟪w i, x⟫`. -/
def StrictSol (w : Fin n → Vec d) : Prop := ∃ x : Vec d, ‖x‖ = 1 ∧ ∀ i, 1 < ⟪w i, x⟫

/-- The weights `l` give a point of the convex hull nearest to zero. -/
def Nearest (w : Fin n → Vec d) (l : Fin n → ℝ) : Prop :=
  l ∈ Simplex n ∧ ∀ m ∈ Simplex n, ‖hullPt w l‖ ≤ ‖hullPt w m‖

theorem simplex_le_one {l : Fin n → ℝ} (hl : l ∈ Simplex n) (i : Fin n) : l i ≤ 1 := by
  calc l i ≤ ∑ j, l j := Finset.single_le_sum (fun j _ => hl.1 j) (Finset.mem_univ i)
    _ = 1 := hl.2

theorem isCompact_simplex : IsCompact (Simplex n) := by
  apply (isCompact_univ_pi fun _ : Fin n => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
  · have h1 : IsClosed {l : Fin n → ℝ | ∀ i, 0 ≤ l i} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed {l : Fin n → ℝ | ∑ i, l i = 1} := isClosed_eq (by fun_prop) continuous_const
    exact h1.inter h2
  · intro l hl
    simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies]
    exact fun i => ⟨hl.1 i, simplex_le_one hl i⟩

theorem single_mem_simplex (j : Fin n) : (Pi.single j 1 : Fin n → ℝ) ∈ Simplex n := by
  refine ⟨fun i => ?_, by simp⟩
  rw [Pi.single_apply]
  split_ifs <;> norm_num

theorem exists_nearest (hn : 0 < n) (w : Fin n → Vec d) : ∃ l, Nearest w l := by
  obtain ⟨l, hl, hmin⟩ := isCompact_simplex.exists_isMinOn ⟨_, single_mem_simplex ⟨0, hn⟩⟩
    (f := fun l => ‖hullPt w l‖) (Continuous.continuousOn (by unfold hullPt; fun_prop))
  exact ⟨l, hl, fun m hm => isMinOn_iff.mp hmin m hm⟩

theorem hullPt_sub_smul (w : Fin n → Vec d) (l c : Fin n → ℝ) (s : ℝ) :
    hullPt w (l - s • c) = hullPt w l - s • ∑ i, c i • w i := by
  simp only [hullPt, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_smul, mul_smul,
    Finset.sum_sub_distrib, Finset.smul_sum]

theorem hullPt_single (w : Fin n → Vec d) (j : Fin n) : hullPt w (Pi.single j 1) = w j := by
  simp [hullPt, Pi.single_apply, ite_smul]

theorem hullPt_comb (w : Fin n → Vec d) (l m : Fin n → ℝ) (a b : ℝ) :
    hullPt w (a • l + b • m) = a • hullPt w l + b • hullPt w m := by
  simp only [hullPt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
    Finset.sum_add_distrib, Finset.smul_sum]

theorem hullPt_mix (w : Fin n → Vec d) (l : Fin n → ℝ) (j : Fin n) (s : ℝ) :
    hullPt w ((1 - s) • l + s • Pi.single j 1) = hullPt w l + s • (w j - hullPt w l) := by
  rw [hullPt_comb, hullPt_single, sub_smul, one_smul, smul_sub]
  abel

theorem mix_mem {l : Fin n → ℝ} (hl : l ∈ Simplex n) (j : Fin n) {s : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) : (1 - s) • l + s • (Pi.single j 1 : Fin n → ℝ) ∈ Simplex n := by
  refine ⟨fun i => ?_, ?_⟩
  · have h1 := hl.1 i
    have h2 := (single_mem_simplex j).1 i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have : 0 ≤ 1 - s := by linarith
    positivity
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hl.2, (single_mem_simplex j).2]
    ring

theorem inner_hullPt (w : Fin n → Vec d) (l : Fin n → ℝ) (x : Vec d) :
    ⟪hullPt w l, x⟫ = ∑ i, l i * ⟪w i, x⟫ := by
  simp only [hullPt, sum_inner, real_inner_smul_left]

/-- `‖y‖²` as the weighted sum of `⟪y, w i⟫`. -/
theorem norm_sq_hullPt (w : Fin n → Vec d) (l : Fin n → ℝ) :
    ‖hullPt w l‖ ^ 2 = ∑ i, l i * ⟪hullPt w l, w i⟫ := by
  rw [← real_inner_self_eq_norm_sq, inner_hullPt]
  exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm]

/-- The variational inequality at a nearest point: `‖y‖² ≤ ⟪y, w j⟫` for every `j`. -/
theorem nearest_inner {w : Fin n → Vec d} {l : Fin n → ℝ} (h : Nearest w l) (j : Fin n) :
    ‖hullPt w l‖ ^ 2 ≤ ⟪hullPt w l, w j⟫ := by
  obtain ⟨y, hy⟩ : ∃ y, y = hullPt w l := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = w j - y := ⟨_, rfl⟩
  have key : ∀ s : ℝ, 0 < s → s ≤ 1 → 0 ≤ 2 * ⟪y, D⟫ + s * ‖D‖ ^ 2 := by
    intro s hs0 hs1
    have hle := h.2 _ (mix_mem h.1 j hs0.le hs1)
    rw [hullPt_mix, ← hy, ← hD] at hle
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
    rw [norm_add_sq_real, norm_smul, real_inner_smul_right, Real.norm_eq_abs,
      abs_of_pos hs0] at hsq
    have : 0 ≤ s * (2 * ⟪y, D⟫ + s * ‖D‖ ^ 2) := by nlinarith
    exact (mul_nonneg_iff_of_pos_left hs0).mp this
  have hpos : 0 ≤ ⟪y, D⟫ := by
    by_contra hneg
    push Not at hneg
    have ha : 0 < -⟪y, D⟫ := by linarith
    have hb := sq_nonneg ‖D‖
    have hs := key ((-⟪y, D⟫) / (-⟪y, D⟫ + ‖D‖ ^ 2)) (by positivity)
      (by rw [div_le_one (by positivity)]; linarith)
    have : (-⟪y, D⟫) / (-⟪y, D⟫ + ‖D‖ ^ 2) * ‖D‖ ^ 2 ≤ -⟪y, D⟫ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  rw [← hy]
  have : ⟪y, D⟫ = ⟪y, w j⟫ - ‖y‖ ^ 2 := by rw [hD, inner_sub_right, real_inner_self_eq_norm_sq]
  linarith

/-- Complementary slackness: a wall of positive weight is tight at the nearest point. -/
theorem nearest_tight {w : Fin n → Vec d} {l : Fin n → ℝ} (h : Nearest w l) {j : Fin n}
    (hj : 0 < l j) : ⟪hullPt w l, w j⟫ = ‖hullPt w l‖ ^ 2 := by
  have hsum : ∑ i, l i * (⟪hullPt w l, w i⟫ - ‖hullPt w l‖ ^ 2) = 0 := by
    have e1 := norm_sq_hullPt w l
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h.1.2, one_mul]
    linarith
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
    mul_nonneg (h.1.1 i) (sub_nonneg.mpr (nearest_inner h i)))).mp hsum j (Finset.mem_univ j)
  rcases mul_eq_zero.mp hz with h0 | h0
  · linarith
  · linarith

theorem exists_pos_weight {l : Fin n → ℝ} (hl : l ∈ Simplex n) : ∃ i, 0 < l i := by
  have : ∑ _i : Fin n, (0 : ℝ) < ∑ i, l i := by simp [hl.2]
  obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt this
  exact ⟨i, hi⟩

theorem one_le_inner_hullPt {w : Fin n → Vec d} {l : Fin n → ℝ} (hl : l ∈ Simplex n) {x : Vec d}
    (hw : ∀ i, 1 ≤ ⟪w i, x⟫) : 1 ≤ ⟪hullPt w l, x⟫ := by
  rw [inner_hullPt]
  calc (1 : ℝ) = ∑ i, l i * 1 := by simp [hl.2]
    _ ≤ ∑ i, l i * ⟪w i, x⟫ :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hw i) (hl.1 i)

theorem weakSol_iff {w : Fin n → Vec d} {l : Fin n → ℝ} (h : Nearest w l) :
    WeakSol w ↔ 1 ≤ ‖hullPt w l‖ := by
  constructor
  · rintro ⟨x, hx, hw⟩
    have h1 := one_le_inner_hullPt h.1 hw
    have h2 := real_inner_le_norm (hullPt w l) x
    rw [hx, mul_one] at h2
    linarith
  · intro hy
    have hy0 : 0 < ‖hullPt w l‖ := by linarith
    refine ⟨‖hullPt w l‖⁻¹ • hullPt w l,
      by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy0.ne'], fun i => ?_⟩
    rw [real_inner_smul_right, real_inner_comm, inv_mul_eq_div, le_div_iff₀ hy0]
    have := nearest_inner h i
    nlinarith

theorem strictSol_iff {w : Fin n → Vec d} {l : Fin n → ℝ} (h : Nearest w l) :
    StrictSol w ↔ 1 < ‖hullPt w l‖ := by
  constructor
  · rintro ⟨x, hx, hw⟩
    have h1 : 1 < ⟪hullPt w l, x⟫ := by
      rw [inner_hullPt]
      obtain ⟨k, hk⟩ := exists_pos_weight h.1
      have : 0 < ∑ i, l i * (⟪w i, x⟫ - 1) :=
        Finset.sum_pos' (fun i _ => mul_nonneg (h.1.1 i) (by linarith [hw i]))
          ⟨k, Finset.mem_univ k, mul_pos hk (by linarith [hw k])⟩
      simp only [mul_sub, Finset.sum_sub_distrib, mul_one, h.1.2] at this
      linarith
    have h2 := real_inner_le_norm (hullPt w l) x
    rw [hx, mul_one] at h2
    linarith
  · intro hy
    have hy0 : 0 < ‖hullPt w l‖ := by linarith
    refine ⟨‖hullPt w l‖⁻¹ • hullPt w l,
      by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy0.ne'], fun i => ?_⟩
    rw [real_inner_smul_right, real_inner_comm, inv_mul_eq_div, lt_div_iff₀ hy0]
    have := nearest_inner h i
    nlinarith

/-- Two unit vectors with `1 ≤ ⟪x, y⟫` are equal. -/
theorem eq_of_one_le_inner {x y : Vec d} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h : 1 ≤ ⟪x, y⟫) :
    x = y := by
  have h2 := real_inner_le_norm x y
  rw [hx, hy, mul_one] at h2
  have h3 : ‖x - y‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, hx, hy]
    linarith
  rw [pow_eq_zero_iff two_ne_zero, norm_eq_zero, sub_eq_zero] at h3
  exact h3

/-- When the nearest distance is at most one, every weak unit solution is the nearest point, whose
norm is then one. -/
theorem weakSol_unique {w : Fin n → Vec d} {l : Fin n → ℝ} (h : Nearest w l)
    (hy : ‖hullPt w l‖ ≤ 1) {x : Vec d} (hx : ‖x‖ = 1) (hw : ∀ i, 1 ≤ ⟪w i, x⟫) :
    x = hullPt w l ∧ ‖hullPt w l‖ = 1 := by
  have hy1 : ‖hullPt w l‖ = 1 := le_antisymm hy ((weakSol_iff h).mp ⟨x, hx, hw⟩)
  have h1 : 1 ≤ ⟪x, hullPt w l⟫ := by
    rw [real_inner_comm]; exact one_le_inner_hullPt h.1 hw
  exact ⟨eq_of_one_le_inner hx hy1 h1, hy1⟩

/-- **The omitted-sign argument.** If the nearest distance is at most one and the wall `j` has weight
zero, reversing that wall leaves no unit solution of the weak inequalities. -/
theorem not_weakSol_flip {w : Fin n → Vec d} {l : Fin n → ℝ} (h : Nearest w l)
    (hy : ‖hullPt w l‖ ≤ 1) {j : Fin n} (hj : l j = 0) :
    ¬ WeakSol (Function.update w j (-w j)) := by
  rintro ⟨x, hx, hw⟩
  have h1 : 1 ≤ ⟪hullPt w l, x⟫ := by
    rw [inner_hullPt]
    calc (1 : ℝ) = ∑ i, l i * 1 := by simp [h.1.2]
      _ ≤ ∑ i, l i * ⟪w i, x⟫ := by
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases hij : i = j
        · subst hij; simp [hj]
        · have := hw i
          rw [Function.update_of_ne hij] at this
          exact mul_le_mul_of_nonneg_left this (h.1.1 i)
  have h2 := real_inner_le_norm (hullPt w l) x
  rw [hx, mul_one] at h2
  have hy1 : ‖hullPt w l‖ = 1 := le_antisymm hy (by linarith)
  have hxy : x = hullPt w l := eq_of_one_le_inner hx hy1 (by rw [real_inner_comm]; exact h1)
  have hj' := hw j
  rw [Function.update_self, inner_neg_left, hxy, real_inner_comm] at hj'
  have := nearest_inner h j
  rw [hy1] at this
  linarith

/-- **The Carathéodory step.** If the nearest point is not zero and the family has a nonzero linear
dependence, some nearest representation of the same point has a zero weight. -/
theorem exists_nearest_zero {w : Fin n → Vec d} {l : Fin n → ℝ} (h : Nearest w l)
    (hy : hullPt w l ≠ 0) {c : Fin n → ℝ} (hc : c ≠ 0) (hdep : ∑ i, c i • w i = 0) :
    ∃ l', Nearest w l' ∧ hullPt w l' = hullPt w l ∧ ∃ j, l' j = 0 := by
  by_cases hz : ∃ j, l j = 0
  · exact ⟨l, h, rfl, hz⟩
  push Not at hz
  have hpos : ∀ i, 0 < l i := fun i => lt_of_le_of_ne (h.1.1 i) (hz i).symm
  have hy2 : 0 < ‖hullPt w l‖ ^ 2 := by
    have := norm_pos_iff.mpr hy
    positivity
  -- every wall is tight, so the dependence has zero coefficient sum
  have hsum : ∑ i, c i = 0 := by
    have e1 : ⟪hullPt w l, ∑ i, c i • w i⟫ = (∑ i, c i) * ‖hullPt w l‖ ^ 2 := by
      rw [inner_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by
        rw [real_inner_smul_right, nearest_tight h (hpos i)]
    rw [hdep, inner_zero_right] at e1
    rcases mul_eq_zero.mp e1.symm with h0 | h0
    · exact h0
    · linarith
  have hcp : ∃ i, 0 < c i := by
    by_contra hne
    push Not at hne
    apply hc
    funext i
    exact (Finset.sum_eq_zero_iff_of_nonpos (fun i _ => hne i)).mp hsum i (Finset.mem_univ i)
  have hP : (Finset.univ.filter (fun i => 0 < c i)).Nonempty := by
    obtain ⟨i, hi⟩ := hcp
    exact ⟨i, by simp [hi]⟩
  obtain ⟨k, hkP, hkmin⟩ := (Finset.univ.filter (fun i => 0 < c i)).exists_min_image
    (fun i => l i / c i) hP
  have hck : 0 < c k := by simpa using hkP
  obtain ⟨s, hs_def⟩ : ∃ s, s = l k / c k := ⟨_, rfl⟩
  have hs : 0 < s := hs_def ▸ div_pos (hpos k) hck
  have hhull : hullPt w (l - s • c) = hullPt w l := by
    rw [hullPt_sub_smul, hdep, smul_zero, sub_zero]
  refine ⟨l - s • c, ⟨⟨fun i => ?_, ?_⟩, fun m hm => ?_⟩, hhull, k, ?_⟩
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hci : 0 < c i
    · have h1 : s ≤ l i / c i := hs_def ▸ hkmin i (by simp [hci])
      have := (le_div_iff₀ hci).mp h1
      linarith
    · push Not at hci
      nlinarith [hpos i]
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hsum, h.1.2]
    ring
  · rw [hhull]
    exact h.2 m hm
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hs_def]
    rw [div_mul_cancel₀ _ hck.ne', sub_self]

end FiveZones.Class
