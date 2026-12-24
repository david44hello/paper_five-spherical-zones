/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Lens.Setup
public import FiveZones.Discussion.Surplus
public import FiveZones.FamilyFacts.Facts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-! # The two lenses of walls `j, k` (Section 5.2), as exact bounds

A ball fitting in the caps about two signed poles `a, b` has `2r ≤ π - β_a - β_b - angle a b`, so
the radius is at most that bound when the bound is nonnegative (`radius_le_of`, `radius_le_lens`).

In the family with `t ≥ 63/64` and `{h, j, k} = {0, 1, 2}`, the cell positive on `h` lies in the
caps about `-u_j, -u_k` and the cell positive on `j` in the caps about `u_j, -u_k`. With
`d = angle u_j u_k` the two bounds are `(π - d - β_j - β_k)/2` and `(d - β_j - β_k)/2`; both are
nonnegative (`lens_nonneg`: `cos d = (1 - z_h c_j c_k)/(N_j N_k)`,
`cos (β_j + β_k) = (c_j c_k - 1)/(N_j N_k)` with `c = 1/(s z)`, and `2 s² z_j z_k ≤ 1 + z_h`). Hence
`radius (onlyPos h) + radius (onlyPos j) ≤ π/2 - β_j - β_k` (`lens_pair`). -/

@[expose] public section
noncomputable section
namespace FiveZones.Coverage.Seq

open Real Set SphericalZones InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

/-- A radius is at most any nonnegative bound of the fitting radii. -/
theorem radius_le_of {n d : ℕ} {u : Fin n → Vec d} {β : Fin n → ℝ} {e : Signs n} {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ x r, 0 < r → Fits u β e x r → r ≤ M) : radius u β e ≤ M := by
  unfold radius
  refine csSup_le ⟨0, Or.inl rfl⟩ ?_
  rintro r (rfl | ⟨hr, x, hx⟩)
  · exact hM
  · exact h x r hr hx

/-- The lens bound for two walls `a, b` of a five-wall arrangement in `ℝ⁴`. -/
theorem radius_le_lens {u : Fin 5 → Vec 4} {β : Fin 5 → ℝ} {e : Signs 5} (a b : Fin 5)
    (hM : 0 ≤ π - β a - β b - angle (oriented u e a) (oriented u e b)) :
    radius u β e ≤ (π - β a - β b - angle (oriented u e a) (oriented u e b)) / 2 := by
  refine radius_le_of (by linarith) fun x r _ hx => ?_
  have := Discussion.angle_bound hx a b
  linarith

theorem onlyPos_hw (j k : Fin 3) : onlyPos j (hw k) = decide (k = j) := by
  fin_cases j <;> fin_cases k <;> rfl

theorem nd_symm (p : Params) (j k : Fin 3) : Lens.nd p j k = Lens.nd p k j := by
  unfold Lens.nd
  ring

/-- `n_j · n_k = -z_h` for `{h, j, k} = {0, 1, 2}`. -/
theorem nd_eq (p : Params) (hsum : p.A 0 + p.A 1 + p.A 2 = π) {h j k : Fin 3} (hhj : h ≠ j)
    (hjk : j ≠ k) (hhk : h ≠ k) : Lens.nd p j k = -p.z h := by
  have e10 := Lens.nd_10 p
  have e01 := Lens.nd_01 p
  have e20 := Lens.nd_20 p
  have e21 := Lens.nd_21 p hsum
  have e02 : Lens.nd p 0 2 = -p.z 1 := by rw [nd_symm]; exact e20
  have e12 : Lens.nd p 1 2 = -p.z 0 := by rw [nd_symm]; exact e21
  fin_cases h <;> fin_cases j <;> fin_cases k <;> simp_all

theorem horizPole_apply0 (p : Params) (k : Fin 3) : p.horizPole k 0 = -(p.α * p.H0) := rfl
theorem horizPole_apply2 (p : Params) (k : Fin 3) : p.horizPole k 2 = p.n₁ k / (p.s * p.z k) := rfl
theorem horizPole_apply3 (p : Params) (k : Fin 3) : p.horizPole k 3 = p.n₂ k / (p.s * p.z k) := rfl

theorem inner_vv (p : Params) (j k : Fin 3) :
    ⟪p.scaledPole (hw j), p.scaledPole (hw k)⟫ =
      (p.α * p.H0) ^ 2 + Lens.nd p j k * (1 / (p.s * p.z j)) * (1 / (p.s * p.z k)) := by
  rw [Lens.scaledPole_hw, Lens.scaledPole_hw, FamilyFacts.inner_horizPole, horizPole_apply0,
    horizPole_apply2, horizPole_apply3]
  unfold Lens.nd
  ring

theorem angle_pole (p : Params) (a b : Fin 5) (ha : 0 < ‖p.scaledPole a‖)
    (hb : 0 < ‖p.scaledPole b‖) :
    angle (p.pole a) (p.pole b) = angle (p.scaledPole a) (p.scaledPole b) := by
  unfold Params.pole
  rw [angle_smul_left_of_pos _ _ (inv_pos.2 ha), angle_smul_right_of_pos _ _ (inv_pos.2 hb)]

section Interior

variable {p : Params} (hp : p.Admissible) (ht : 63 / 64 ≤ p.t)
include hp ht

/-- `cos β = c / N` and `sin β = 1 / N` for a horizontal wall, `c = 1/(s z)`, `N = |v|`. -/
theorem width_cos_sin (h : Fin 3) :
    cos (p.width (hw h)) = (1 / (p.s * p.z h)) / ‖p.scaledPole (hw h)‖ ∧
      sin (p.width (hw h)) = 1 / ‖p.scaledPole (hw h)‖ := by
  have hN := Lens.norm_vh_pos hp ht h
  have hN2 := Lens.normsq_vh' hp ht h
  have hc : 0 < 1 / (p.s * p.z h) := one_div_pos.2 (Lens.sz_pos hp ht h)
  have hN1 : 1 ≤ ‖p.scaledPole (hw h)‖ := by
    by_contra hlt
    push Not at hlt
    nlinarith [sq_nonneg (1 / (p.s * p.z h))]
  exact ⟨Lens.cos_arcsin_inv hN hc hN2, Lens.sin_arcsin_inv hN1⟩

/-- Both lens bounds of walls `j, k` are nonnegative. -/
theorem lens_nonneg {h j k : Fin 3} (hhj : h ≠ j) (hjk : j ≠ k) (hhk : h ≠ k) :
    p.width (hw j) + p.width (hw k) ≤ angle (p.pole (hw j)) (p.pole (hw k)) ∧
      p.width (hw j) + p.width (hw k) ≤ π - angle (p.pole (hw j)) (p.pole (hw k)) := by
  obtain ⟨Nj, hNj⟩ : ∃ x, x = ‖p.scaledPole (hw j)‖ := ⟨_, rfl⟩
  obtain ⟨Nk, hNk⟩ : ∃ x, x = ‖p.scaledPole (hw k)‖ := ⟨_, rfl⟩
  have hNj0 : 0 < Nj := hNj ▸ Lens.norm_vh_pos hp ht j
  have hNk0 : 0 < Nk := hNk ▸ Lens.norm_vh_pos hp ht k
  obtain ⟨cj, hcj⟩ : ∃ x, x = 1 / (p.s * p.z j) := ⟨_, rfl⟩
  obtain ⟨ck, hck⟩ : ∃ x, x = 1 / (p.s * p.z k) := ⟨_, rfl⟩
  have hcj0 : 0 < cj := hcj ▸ one_div_pos.2 (Lens.sz_pos hp ht j)
  have hck0 : 0 < ck := hck ▸ one_div_pos.2 (Lens.sz_pos hp ht k)
  obtain ⟨cosj, sinj⟩ := width_cos_sin hp ht j
  obtain ⟨cosk, sink⟩ := width_cos_sin hp ht k
  rw [← hNj, ← hcj] at cosj
  rw [← hNj] at sinj
  rw [← hNk, ← hck] at cosk
  rw [← hNk] at sink
  have hd : angle (p.pole (hw j)) (p.pole (hw k)) =
      angle (p.scaledPole (hw j)) (p.scaledPole (hw k)) :=
    angle_pole p _ _ (Lens.norm_vh_pos hp ht j) (Lens.norm_vh_pos hp ht k)
  have hcosd : cos (angle (p.pole (hw j)) (p.pole (hw k))) = (1 - p.z h * cj * ck) / (Nj * Nk) := by
    rw [hd, cos_angle, inner_vv, Lens.αH0 hp ht, nd_eq p hp.A_sum hhj hjk hhk, ← hNj, ← hNk, ← hcj, ← hck]
    ring
  have hcosb : cos (p.width (hw j) + p.width (hw k)) = (cj * ck - 1) / (Nj * Nk) := by
    rw [cos_add, cosj, cosk, sinj, sink, div_mul_div_comm, div_mul_div_comm, one_mul, ← sub_div]
  have hz := Lens.z_le_one hp ht h
  have hzh := Lens.z_pos hp ht h
  -- `2 s² z_j z_k ≤ 1 + z_h`, i.e. `2 ≤ c_j c_k (1 + z_h)`
  have htri := Lens.z_tri p hp.A_sum
  have hzj := Lens.z_pos hp ht j
  have hzk := Lens.z_pos hp ht k
  have hs := Lens.s_pos hp ht
  have hs1 := Lens.s_lt hp ht
  have hprod : 2 * (p.s * p.z j) * (p.s * p.z k) ≤ 1 + p.z h := by
    have h2 : 2 * p.z j * p.z k ≤ 1 := by
      have hall : p.z 0 ^ 2 + p.z 1 ^ 2 + p.z 2 ^ 2 ≤ 1 := by
        nlinarith [mul_pos (mul_pos (Lens.z_pos hp ht 1) (Lens.z_pos hp ht 0)) (Lens.z_pos hp ht 2)]
      have hsq : p.z j ^ 2 + p.z k ^ 2 ≤ 1 := by
        have h1 : ∑ i ∈ ({j, k} : Finset (Fin 3)), p.z i ^ 2 ≤ ∑ i, p.z i ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => sq_nonneg _)
        rw [Finset.sum_pair hjk, Fin.sum_univ_three] at h1
        linarith
      nlinarith [sq_nonneg (p.z j - p.z k)]
    have hss : p.s * p.s ≤ 1 := by nlinarith
    have hzz : 0 ≤ p.z j * p.z k := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hss hzz]
  have hcc : 2 ≤ cj * ck * (1 + p.z h) := by
    have hpos : 0 < (p.s * p.z j) * (p.s * p.z k) := by positivity
    rw [hcj, hck, div_mul_div_comm, one_mul, div_mul_eq_mul_div, one_mul, le_div_iff₀ hpos]
    linarith
  have hpi := pi_pos
  have hβj := Lens.width_nonneg hp ht (hw j)
  have hβk := Lens.width_nonneg hp ht (hw k)
  have hβj' := Lens.width_le hp ht (hw j)
  have hβk' := Lens.width_le hp ht (hw k)
  have hd0 := angle_nonneg (p.pole (hw j)) (p.pole (hw k))
  have hdπ := angle_le_pi (p.pole (hw j)) (p.pole (hw k))
  have hNN : 0 < Nj * Nk := mul_pos hNj0 hNk0
  constructor
  · by_contra hlt
    push Not at hlt
    have hc := cos_lt_cos_of_nonneg_of_le_pi hd0 (by linarith) hlt
    rw [hcosd, hcosb, div_lt_div_iff_of_pos_right hNN] at hc
    nlinarith
  · by_contra hlt
    push Not at hlt
    have hc := cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) hlt
    rw [cos_pi_sub, hcosd, hcosb] at hc
    have hsum : (cj * ck - 1) / (Nj * Nk) + (1 - p.z h * cj * ck) / (Nj * Nk) =
        cj * ck * (1 - p.z h) / (Nj * Nk) := by ring
    have : 0 ≤ cj * ck * (1 - p.z h) / (Nj * Nk) := by
      apply div_nonneg _ hNN.le
      have : 0 ≤ 1 - p.z h := by linarith
      positivity
    linarith

/-- **The two lenses.** `radius (onlyPos h) + radius (onlyPos j) ≤ π/2 - β_j - β_k`. -/
theorem lens_pair {h j k : Fin 3} (hhj : h ≠ j) (hjk : j ≠ k) (hhk : h ≠ k) :
    radius p.pole p.width (onlyPos h) + radius p.pole p.width (onlyPos j) ≤
      π / 2 - p.width (hw j) - p.width (hw k) := by
  obtain ⟨hB, hA⟩ := lens_nonneg hp ht hhj hjk hhk
  set d := angle (p.pole (hw j)) (p.pole (hw k)) with hd
  have oh_j : oriented p.pole (onlyPos h) (hw j) = -p.pole (hw j) := by
    unfold oriented; rw [onlyPos_hw]; simp [Ne.symm hhj]
  have oh_k : oriented p.pole (onlyPos h) (hw k) = -p.pole (hw k) := by
    unfold oriented; rw [onlyPos_hw]; simp [Ne.symm hhk]
  have oj_j : oriented p.pole (onlyPos j) (hw j) = p.pole (hw j) := by
    unfold oriented; rw [onlyPos_hw]; simp
  have oj_k : oriented p.pole (onlyPos j) (hw k) = -p.pole (hw k) := by
    unfold oriented; rw [onlyPos_hw]; simp [Ne.symm hjk]
  have r1 := radius_le_lens (u := p.pole) (β := p.width) (e := onlyPos h) (hw j) (hw k)
    (by rw [oh_j, oh_k, angle_neg_neg]; linarith)
  have r2 := radius_le_lens (u := p.pole) (β := p.width) (e := onlyPos j) (hw j) (hw k)
    (by rw [oj_j, oj_k, angle_neg_right]; linarith)
  rw [oh_j, oh_k, angle_neg_neg] at r1
  rw [oj_j, oj_k, angle_neg_right] at r2
  linarith

end Interior

end FiveZones.Coverage.Seq
