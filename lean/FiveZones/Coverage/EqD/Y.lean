/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Coverage.EqD.Deficit
public import FiveZones.Coverage.EqD.Concave

/-! # Coverage EqD: the endpoint bounds `y₀ = .260`, `y₄₅ = .033`, `y₆₀ = 0` (Section 4.4)

Let `h` be a widest horizontal wall, `θ = A_h`, `x_i = π/2 - A_i` for the other two walls, so that
`x_j + x_k = θ`, `z_i = sin x_i` and (widest) `x_i ≤ π/2 - θ`; in particular `θ ≤ π/3`. With
`β_i = arctan (s z_i)` (here `K = 0`) and `D = U - β₁ < 1.370 s`, the deficit is
`L = D - ∑ β < 1.370 s - ∑ β`.
* For `θ ≤ π/4`: `β_j + β_k ≥ arctan (s sin θ)` (subadditivity).
* For `θ ≥ π/4`: `x ↦ arctan (s sin x)` is concave, so (majorization)
  `β_j + β_k ≥ arctan (s cos θ) + arctan (s sin (2θ - π/2))`.
In both cases the remaining function of `θ` plus `2 arctan (s ℓ(θ))` (with `ℓ` the linear
interpolation of the endpoint values) is concave in `θ`, hence at least its smaller endpoint value,
and the endpoint values exceed `1.370 s` (`N1, N2, N3`, transferred from `s' = √(13/25)`). So
`L < 2 arctan (s ℓ(θ))`, i.e. `tan (L/2)/s < ℓ(θ)`. The first claim, `β_i/s ≥ arctan (s' z_i)/s'`,
is `arctan_scale`. -/

@[expose] public section
noncomputable section
namespace FiveZones
namespace Coverage
namespace EqD

open Real Set SphericalZones Equal
open scoped BigOperators

/-- The interpolation on `[0, π/4]`. -/
def ell1 (θ : ℝ) : ℝ := 260 / 1000 + (33 / 1000 - 260 / 1000) * (4 * θ / π)
/-- The interpolation on `[π/4, π/3]`. -/
def ell2 (θ : ℝ) : ℝ := 33 / 1000 * ((π / 3 - θ) / (π / 12))

/-- The comparison function on `[0, π/4]`. -/
def F1 (s θ : ℝ) : ℝ := arctan (s * cos θ) + arctan (s * sin θ) + 2 * arctan (s * ell1 θ)
/-- The comparison function on `[π/4, π/3]`. -/
def F2 (s θ : ℝ) : ℝ :=
  2 * arctan (s * cos θ) + arctan (s * sin (2 * θ - π / 2)) + 2 * arctan (s * ell2 θ)

theorem ell1_nonneg {θ : ℝ} (hθ : θ ∈ Icc 0 (π / 4)) : 0 ≤ ell1 θ := by
  unfold ell1
  have h1 : 4 * θ / π ≤ 1 := by rw [div_le_one pi_pos]; linarith [hθ.2]
  have h0 : 0 ≤ 4 * θ / π := div_nonneg (by linarith [hθ.1]) pi_pos.le
  linarith

theorem ell2_nonneg {θ : ℝ} (hθ : θ ∈ Icc (π / 4) (π / 3)) : 0 ≤ ell2 θ := by
  unfold ell2
  have : 0 ≤ (π / 3 - θ) / (π / 12) := div_nonneg (by linarith [hθ.2]) (by positivity)
  exact mul_nonneg (by norm_num) this

theorem G_concave {s : ℝ} (hs : 0 ≤ s) : ConcaveOn ℝ (Icc 0 π) (fun x => arctan (s * sin x)) :=
  arctan_comp (concave_mul strictConcaveOn_sin_Icc.concaveOn hs)
    (fun x hx => mul_nonneg hs (sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2))

theorem cos_concave {s : ℝ} (hs : 0 ≤ s) {T : Set ℝ} (hT : Convex ℝ T)
    (hsub : T ⊆ Icc (-(π / 2)) (π / 2)) : ConcaveOn ℝ T (fun x => arctan (s * cos x)) :=
  arctan_comp ((concave_mul strictConcaveOn_cos_Icc.concaveOn hs).subset hsub hT)
    (fun x hx => mul_nonneg hs (cos_nonneg_of_neg_pi_div_two_le_of_le (hsub hx).1 (hsub hx).2))

theorem F1_concave {s : ℝ} (hs : 0 ≤ s) : ConcaveOn ℝ (Icc 0 (π / 4)) (F1 s) := by
  have hπ := pi_pos
  have hsub1 : Icc 0 (π / 4) ⊆ Icc (-(π / 2)) (π / 2) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have hsub2 : Icc 0 (π / 4) ⊆ Icc 0 π := Icc_subset_Icc le_rfl (by linarith)
  have c1 := cos_concave hs (convex_Icc _ _) hsub1
  have c2 : ConcaveOn ℝ (Icc 0 (π / 4)) (fun θ => arctan (s * sin θ)) :=
    (G_concave hs).subset hsub2 (convex_Icc _ _)
  have c3 : ConcaveOn ℝ (Icc 0 (π / 4)) (fun θ => 2 * arctan (s * ell1 θ)) :=
    concave_mul (arctan_comp (concaveOn_of_affine (f := fun θ => s * ell1 θ) (convex_Icc _ _)
      (s * (260 / 1000)) (s * ((33 / 1000 - 260 / 1000) * 4 / π))
      (fun θ => by simp only [ell1]; ring))
      (fun θ hθ => mul_nonneg hs (ell1_nonneg hθ))) (by norm_num)
  have e : F1 s = (fun θ => arctan (s * cos θ)) + (fun θ => arctan (s * sin θ)) +
      (fun θ => 2 * arctan (s * ell1 θ)) := by
    funext θ; rfl
  rw [e]
  exact (c1.add c2).add c3

theorem F2_concave {s : ℝ} (hs : 0 ≤ s) : ConcaveOn ℝ (Icc (π / 4) (π / 3)) (F2 s) := by
  have hπ := pi_pos
  have hπ0 : π ≠ 0 := pi_pos.ne'
  have hsub1 : Icc (π / 4) (π / 3) ⊆ Icc (-(π / 2)) (π / 2) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have c1 : ConcaveOn ℝ (Icc (π / 4) (π / 3)) (fun θ => 2 * arctan (s * cos θ)) :=
    concave_mul (cos_concave hs (convex_Icc _ _) hsub1) (by norm_num)
  have c2 : ConcaveOn ℝ (Icc (π / 4) (π / 3)) (fun θ => arctan (s * sin (2 * θ - π / 2))) :=
    concave_comp_affine (G := fun x => arctan (s * sin x)) (L := fun θ => 2 * θ - π / 2)
      (G_concave hs) 2 (-(π / 2)) (fun θ => by show 2 * θ - π / 2 = 2 * θ + -(π / 2); ring)
      (convex_Icc _ _) (fun θ hθ => ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
  have c3 : ConcaveOn ℝ (Icc (π / 4) (π / 3)) (fun θ => 2 * arctan (s * ell2 θ)) :=
    concave_mul (arctan_comp (concaveOn_of_affine (f := fun θ => s * ell2 θ) (convex_Icc _ _)
      (s * (33 / 1000 * 4)) (s * (-(33 / 1000 * 12) / π))
      (fun θ => by simp only [ell2]; field_simp; ring))
      (fun θ hθ => mul_nonneg hs (ell2_nonneg hθ))) (by norm_num)
  have e : F2 s = (fun θ => 2 * arctan (s * cos θ)) +
      (fun θ => arctan (s * sin (2 * θ - π / 2))) + (fun θ => 2 * arctan (s * ell2 θ)) := by
    funext θ; rfl
  rw [e]
  exact (c1.add c2).add c3

theorem F1_zero {s : ℝ} (hs : 0 < s) (hss : s ≤ √(13 / 25)) : 137 / 100 * s ≤ F1 s 0 := by
  have h0 : ell1 0 = 260 / 1000 := by unfold ell1; ring
  have hN := transfer2 (w1 := 1) (w2 := 2) (c1 := 1) (c2 := 260 / 1000) hs hss (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) N1
  unfold F1
  rw [cos_zero, sin_zero, h0, mul_zero, arctan_zero]
  linarith

theorem F1_pi4 {s : ℝ} (hs : 0 < s) (hss : s ≤ √(13 / 25)) : 137 / 100 * s ≤ F1 s (π / 4) := by
  have h0 : ell1 (π / 4) = 33 / 1000 := by
    unfold ell1
    rw [show 4 * (π / 4) = π by ring, div_self pi_pos.ne']
    norm_num
  have hN := transfer2 (w1 := 2) (w2 := 2) (c1 := √2 / 2) (c2 := 33 / 1000) hs hss (by norm_num)
    (by norm_num) (by positivity) (by norm_num) N2
  unfold F1
  rw [cos_pi_div_four, sin_pi_div_four, h0]
  linarith

theorem F2_pi4 {s : ℝ} (hs : 0 < s) (hss : s ≤ √(13 / 25)) : 137 / 100 * s ≤ F2 s (π / 4) := by
  have h0 : ell2 (π / 4) = 33 / 1000 := by
    unfold ell2
    rw [show π / 3 - π / 4 = π / 12 by ring, div_self (by positivity)]
    norm_num
  have hN := transfer2 (w1 := 2) (w2 := 2) (c1 := √2 / 2) (c2 := 33 / 1000) hs hss (by norm_num)
    (by norm_num) (by positivity) (by norm_num) N2
  unfold F2
  rw [cos_pi_div_four, show 2 * (π / 4) - π / 2 = 0 by ring, sin_zero, mul_zero, arctan_zero, h0]
  linarith

theorem F2_pi3 {s : ℝ} (hs : 0 < s) (hss : s ≤ √(13 / 25)) : 137 / 100 * s ≤ F2 s (π / 3) := by
  have h0 : ell2 (π / 3) = 0 := by unfold ell2; rw [sub_self, zero_div, mul_zero]
  have hN := transfer2 (w1 := 3) (w2 := 0) (c1 := 1 / 2) (c2 := 0) hs hss (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) N3
  unfold F2
  rw [cos_pi_div_three, show 2 * (π / 3) - π / 2 = π / 6 by ring, sin_pi_div_six, h0, mul_zero,
    arctan_zero]
  linarith

theorem F1_ge {s : ℝ} (hs : 0 < s) (hss : s ≤ √(13 / 25)) :
    ∀ θ ∈ Icc 0 (π / 4), 137 / 100 * s ≤ F1 s θ := by
  intro θ hθ
  have hπ4 : (0 : ℝ) ≤ π / 4 := by positivity
  have hc := (F1_concave hs.le).min_le_of_mem_Icc (left_mem_Icc.2 hπ4) (right_mem_Icc.2 hπ4) hθ
  exact (le_min (F1_zero hs hss) (F1_pi4 hs hss)).trans hc

theorem F2_ge {s : ℝ} (hs : 0 < s) (hss : s ≤ √(13 / 25)) :
    ∀ θ ∈ Icc (π / 4) (π / 3), 137 / 100 * s ≤ F2 s θ := by
  intro θ hθ
  have hπ : π / 4 ≤ π / 3 := by linarith [pi_pos]
  have hc := (F2_concave hs.le).min_le_of_mem_Icc (left_mem_Icc.2 hπ) (right_mem_Icc.2 hπ) hθ
  exact (le_min (F2_pi4 hs hss) (F2_pi3 hs hss)).trans hc

/-- From `L < 2 arctan (s ℓ)` to `tan (L/2)/s ≤ ℓ`. -/
theorem tan_half_le {L s ℓ : ℝ} (hs : 0 < s) (hL0 : 0 < L) (h : L < 2 * arctan (s * ℓ)) :
    tan (L / 2) / s ≤ ℓ := by
  have h1 : L / 2 < arctan (s * ℓ) := by linarith
  have h2 : tan (L / 2) < tan (arctan (s * ℓ)) :=
    tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith [pi_pos]) (arctan_lt_pi_div_two _) h1
  rw [tan_arctan] at h2
  rw [div_le_iff₀ hs]
  linarith

theorem other_two : ∀ h : Fin 3, ∃ j k : Fin 3, h ≠ j ∧ h ≠ k ∧ j ≠ k := by decide

namespace S44

variable {p : Params} (W : S44 p)
include W

theorem s_le' : p.s ≤ √(13 / 25) := Real.sqrt_le_sqrt W.h2

/-- `β_i/s ≥ arctan (√.52 z_i)/√.52`. -/
theorem width_scale (m : Fin 3) :
    arctan (√(13 / 25) * p.z m) / √(13 / 25) ≤ p.width (hw m) / p.s := by
  rw [W.width_hw, div_le_div_iff₀ sp_pos W.s_pos]
  have := arctan_scale W.s_pos W.s_le' (W.zpos m).le
  linarith

theorem A_le (h j : Fin 3) (hz : p.z j ≤ p.z h) : p.A h ≤ p.A j := by
  by_contra hlt
  have hlt' := not_le.mp hlt
  have : cos (p.A h) < cos (p.A j) :=
    cos_lt_cos_of_nonneg_of_le_pi (W.hp.A_pos j).le (by linarith [W.hp.A_lt h, pi_pos]) hlt'
  unfold Params.z at hz
  linarith

theorem L_lt (h j k : Fin 3) (hj : h ≠ j) (hk : h ≠ k) (hjk : j ≠ k) :
    π / 2 - ∑ i, p.width i < 137 / 100 * p.s - arctan (p.s * cos (p.A h)) -
      (arctan (p.s * cos (p.A j)) + arctan (p.s * cos (p.A k))) := by
  rw [sum5 p.width h j k hj hk hjk, W.width_hw, W.width_hw, W.width_hw]
  have := W.D_lt
  simp only [Params.z]
  linarith

theorem y_piece1 (h : Fin 3) (hwide : ∀ j, p.z j ≤ p.z h) (hL : 0 < π / 2 - ∑ i, p.width i)
    (hA : p.A h ≤ π / 4) :
    tan ((π / 2 - ∑ i, p.width i) / 2) / p.s ≤
      260 / 1000 + (33 / 1000 - 260 / 1000) * (4 * p.A h / π) := by
  obtain ⟨j, k, hj, hk, hjk⟩ := other_two h
  have R := tri_of p W.hp hj hk hjk (W.A_le h j (hwide j)) (W.A_le h k (hwide k))
  have hLt := W.L_lt h j k hj hk hjk
  have hs := W.s_pos
  have hF := F1_ge hs W.s_le' (p.A h) ⟨(W.hp.A_pos h).le, hA⟩
  unfold F1 ell1 at hF
  have hzj := R.zj_pos
  have hzk := R.zk_pos
  have hsub : arctan (p.s * sin (p.A h)) ≤ arctan (p.s * p.z j) + arctan (p.s * p.z k) := by
    refine (arctan_le_arctan_iff.mpr ?_).trans
      (arctan_add_ge (mul_nonneg hs.le hzj.le) (mul_nonneg hs.le hzk.le))
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left R.sum_ge hs.le
  simp only [Params.z] at hsub
  apply tan_half_le hs hL
  linarith

theorem y_piece2 (h : Fin 3) (hwide : ∀ j, p.z j ≤ p.z h) (hL : 0 < π / 2 - ∑ i, p.width i)
    (hA : π / 4 ≤ p.A h) :
    tan ((π / 2 - ∑ i, p.width i) / 2) / p.s ≤ 33 / 1000 * ((π / 3 - p.A h) / (π / 12)) := by
  obtain ⟨j, k, hj, hk, hjk⟩ := other_two h
  have hAj := W.A_le h j (hwide j)
  have hAk := W.A_le h k (hwide k)
  have hsum := A_sum_perm p W.hp.A_sum h j k hj hk hjk
  have hLt := W.L_lt h j k hj hk hjk
  have hs := W.s_pos
  have hAh := W.hp.A_lt h
  have hAh0 := W.hp.A_pos h
  have hπ := pi_pos
  have hA3 : p.A h ≤ π / 3 := by linarith
  have hF := F2_ge hs W.s_le' (p.A h) ⟨hA, hA3⟩
  unfold F2 ell2 at hF
  have hm : 2 * p.A h - π / 2 ∈ Icc 0 π := ⟨by linarith, by linarith⟩
  have hM : π / 2 - p.A h ∈ Icc 0 π := ⟨by linarith, by linarith⟩
  have hmaj := major (G_concave hs.le) hm hM (a := π / 2 - p.A j) (b := π / 2 - p.A k)
    (by linarith) (by linarith) (by linarith)
  simp only [sin_pi_div_two_sub] at hmaj
  apply tan_half_le hs hL
  linarith

end S44

/-- **Section 4.4, the new endpoint bounds.** -/
theorem cov_eq44_y_proved (p : Params) (hp : p.Admissible) (hα : p.α ≤ 1 / 10) (h1 : 1 / 2 ≤ p.t)
    (h2 : p.t ≤ 13 / 25) :
    (∀ m, arctan (√(13 / 25) * p.z m) / √(13 / 25) ≤ p.width (hw m) / p.s) ∧
    ∀ h, (∀ j, p.z j ≤ p.z h) → 0 < π / 2 - ∑ i, p.width i →
      (p.A h ≤ π / 4 → tan ((π / 2 - ∑ i, p.width i) / 2) / p.s ≤
        260 / 1000 + (33 / 1000 - 260 / 1000) * (4 * p.A h / π)) ∧
      (π / 4 ≤ p.A h → tan ((π / 2 - ∑ i, p.width i) / 2) / p.s ≤
        33 / 1000 * ((π / 3 - p.A h) / (π / 12))) := by
  have W : S44 p := ⟨hp, hα, h1, h2⟩
  exact ⟨W.width_scale, fun h hwide hL => ⟨W.y_piece1 h hwide hL, W.y_piece2 h hwide hL⟩⟩

end EqD
end Coverage
end FiveZones
