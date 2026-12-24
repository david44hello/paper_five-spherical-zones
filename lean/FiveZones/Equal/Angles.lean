/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Equal.Centers

/-! # Section 4.1: the reference triangle seen from its smallest angle

For three distinct horizontal walls `h, j, k` with `A_h ≤ A_j, A_k` (the widest wall `h`), the
cosines `z = cos A` and sines `σ = sin A` satisfy the elementary inequalities used to bound the
transverse readings: `z_j = σ_h σ_k - z_h z_k`, `2 σ_h z_j ≤ σ_k`, `z_h, σ_h ≤ σ_k`,
`σ_h ≤ z_j + z_k`. -/

@[expose] public section
noncomputable section
namespace FiveZones
namespace Equal

open Real SphericalZones
open scoped RealInnerProductSpace BigOperators

theorem pdot_self (p : Params) (i : Fin 3) : pdot p i i = 1 := by
  fin_cases i <;> simp [pdot, Params.n₁, Params.n₂] <;>
    first
    | linear_combination sin_sq_add_cos_sq (p.A 2)
    | linear_combination sin_sq_add_cos_sq (p.A 1)

/-- `n_i · n_l = -cos A_m` for `{i, l, m} = {0, 1, 2}`. -/
theorem pdot_pair (p : Params) (hs : p.A 0 + p.A 1 + p.A 2 = π) :
    ∀ i l m : Fin 3, i ≠ l → i ≠ m → l ≠ m → pdot p i l = -p.z m := by
  intro i l m hil him hlm
  have e12 : cos (p.A 1) * cos (p.A 2) - sin (p.A 1) * sin (p.A 2) = -cos (p.A 0) := by
    rw [← cos_add, show p.A 1 + p.A 2 = π - p.A 0 by linarith, cos_pi_sub]
  fin_cases i <;> fin_cases l <;> fin_cases m <;>
    simp [pdot, Params.n₁, Params.n₂, Params.z] at hil him hlm ⊢ <;>
    linear_combination e12

theorem sum3 (g : Fin 3 → ℝ) :
    ∀ h j k : Fin 3, h ≠ j → h ≠ k → j ≠ k → ∑ i, g i = g h + g j + g k := by
  intro h j k hhj hhk hjk
  have huniv : (Finset.univ : Finset (Fin 3)) = {h, j, k} := by
    revert h j k; decide
  rw [huniv, Finset.sum_insert (by simp [hhj, hhk]), Finset.sum_insert (by simp [hjk]),
    Finset.sum_singleton]
  ring

theorem A_sum_perm (p : Params) (hs : p.A 0 + p.A 1 + p.A 2 = π) :
    ∀ h j k : Fin 3, h ≠ j → h ≠ k → j ≠ k → p.A h + p.A j + p.A k = π := by
  intro h j k hhj hhk hjk
  rw [← sum3 p.A h j k hhj hhk hjk, Fin.sum_univ_three]
  exact hs

/-- Triangle facts for distinct `h, j, k` with `A_h` smallest. -/
structure Tri (p : Params) (h j k : Fin 3) : Prop where
  tr : Triple p h j k
  zh_pos : 0 < p.z h
  zj_pos : 0 < p.z j
  zk_pos : 0 < p.z k
  σh_pos : 0 < sin (p.A h)
  σj_pos : 0 < sin (p.A j)
  σk_pos : 0 < sin (p.A k)
  σh : sin (p.A h) ^ 2 = 1 - p.z h ^ 2
  zj_le : p.z j ≤ p.z h
  zk_le : p.z k ≤ p.z h
  zj_id : p.z j = sin (p.A h) * sin (p.A k) - p.z h * p.z k
  zk_id : p.z k = sin (p.A h) * sin (p.A j) - p.z h * p.z j
  two_j : 2 * sin (p.A h) * p.z j ≤ sin (p.A k)
  two_k : 2 * sin (p.A h) * p.z k ≤ sin (p.A j)
  zh_le_σk : p.z h ≤ sin (p.A k)
  zh_le_σj : p.z h ≤ sin (p.A j)
  σh_le_σk : sin (p.A h) ≤ sin (p.A k)
  σh_le_σj : sin (p.A h) ≤ sin (p.A j)
  sum_ge : sin (p.A h) ≤ p.z j + p.z k

section Trig

variable {a b c : ℝ}

theorem cos_eq_of_sum (habc : a + b + c = π) : cos b = sin a * sin c - cos a * cos c := by
  rw [show b = π - (a + c) by linarith, cos_pi_sub, cos_add]
  ring

theorem sin_eq_of_sum (habc : a + b + c = π) : sin c = sin a * cos b + cos a * sin b := by
  rw [show c = π - (a + b) by linarith, sin_pi_sub, sin_add]

theorem two_le_of_sum (habc : a + b + c = π) (hab : a ≤ b) (hb : b ≤ π / 2) (ha : 0 ≤ a) :
    2 * sin a * cos b ≤ sin c := by
  have h1 := sin_eq_of_sum habc
  have h2 : 0 ≤ sin (b - a) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  rw [sin_sub] at h2
  linarith

theorem cos_le_sin_of_sum (habc : a + b + c = π) (ha : 0 ≤ a) (hb0 : 0 ≤ b) (hc0 : 0 ≤ c)
    (hb : b ≤ π / 2) (hc : c ≤ π / 2) : cos a ≤ sin c := by
  rw [← cos_pi_div_two_sub]
  exact cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos]) (by linarith)

theorem sin_le_sin_of_le' (ha : 0 ≤ a) (hac : a ≤ c) (hc : c ≤ π / 2) : sin a ≤ sin c :=
  sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hc hac

end Trig

/-- Build the triangle facts from the angles: `h, j, k` distinct, `A_h ≤ A_j, A_k`, all angles
acute and positive, summing to `π`. -/
theorem tri_of (p : Params) (hp : p.Admissible) {h j k : Fin 3} (hj : h ≠ j) (hk : h ≠ k)
    (jk : j ≠ k) (hAj : p.A h ≤ p.A j) (hAk : p.A h ≤ p.A k) : Tri p h j k := by
  have hsum := A_sum_perm p hp.A_sum h j k hj hk jk
  have hsum' : p.A h + p.A k + p.A j = π := by linarith
  have pos := hp.A_pos
  have lt := hp.A_lt
  have zpos : ∀ i, 0 < p.z i := fun i => cos_pos_of_mem_Ioo ⟨by linarith [pos i, pi_pos], lt i⟩
  have σpos : ∀ i, 0 < sin (p.A i) := fun i =>
    sin_pos_of_pos_of_lt_pi (pos i) (by linarith [lt i, pi_pos])
  have σsq : ∀ i, sin (p.A i) ^ 2 = 1 - p.z i ^ 2 := fun i => by
    unfold Params.z; linear_combination sin_sq_add_cos_sq (p.A i)
  have dpair := pdot_pair p hp.A_sum
  have zj_id : p.z j = sin (p.A h) * sin (p.A k) - p.z h * p.z k := cos_eq_of_sum hsum
  have zk_id : p.z k = sin (p.A h) * sin (p.A j) - p.z h * p.z j := cos_eq_of_sum hsum'
  refine
    { tr :=
        { hj := hj, hk := hk, jk := jk
          dhh := pdot_self p h, djj := pdot_self p j, dkk := pdot_self p k
          djh := dpair j h k (Ne.symm hj) jk hk
          dkh := dpair k h j (Ne.symm hk) (Ne.symm jk) hj
          dkj := dpair k j h (Ne.symm jk) (Ne.symm hk) (Ne.symm hj)
          σj := σsq j, σk := σsq k
          prod := ?_ }
      zh_pos := zpos h, zj_pos := zpos j, zk_pos := zpos k
      σh_pos := σpos h, σj_pos := σpos j, σk_pos := σpos k
      σh := σsq h
      zj_le := ?_, zk_le := ?_
      zj_id := zj_id, zk_id := zk_id
      two_j := two_le_of_sum hsum hAj (lt j).le (pos h).le
      two_k := two_le_of_sum hsum' hAk (lt k).le (pos h).le
      zh_le_σk := cos_le_sin_of_sum hsum (pos h).le (pos j).le (pos k).le (lt j).le (lt k).le
      zh_le_σj := cos_le_sin_of_sum hsum' (pos h).le (pos k).le (pos j).le (lt k).le (lt j).le
      σh_le_σk := sin_le_sin_of_le' (pos h).le hAk (lt k).le
      σh_le_σj := sin_le_sin_of_le' (pos h).le hAj (lt j).le
      sum_ge := ?_ }
  · -- `z_h + z_j z_k = σ_j σ_k`
    have := cos_eq_of_sum (show p.A j + p.A h + p.A k = π by linarith)
    unfold Params.z at this ⊢
    linarith
  · exact cos_le_cos_of_nonneg_of_le_pi (pos h).le (by linarith [lt j, pi_pos]) hAj
  · exact cos_le_cos_of_nonneg_of_le_pi (pos h).le (by linarith [lt k, pi_pos]) hAk
  · have e := sin_eq_of_sum (show p.A j + p.A k + p.A h = π by linarith)
    have hsj : sin (p.A j) ≤ 1 := sin_le_one _
    have hsk : sin (p.A k) ≤ 1 := sin_le_one _
    have hzj := zpos j
    have hzk := zpos k
    unfold Params.z at hzj hzk ⊢
    nlinarith [mul_le_mul_of_nonneg_right hsj hzk.le, mul_le_mul_of_nonneg_left hsk hzj.le]

end Equal
end FiveZones
