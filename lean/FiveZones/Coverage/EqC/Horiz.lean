/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Coverage.EqC.Rows
public import FiveZones.Equal.Main

/-! # Coverage EqC: the horizontal tests of Section 4.3

On `t_j ≤ t ≤ 1/2`: `1/3 ≤ I ≤ √(1 - t)/2 < 0.388`; `V ≥ V_* = 2/√3` and
`I ≤ 1/3 + 0.71 (V - V_*)`, proved by squaring `V ≥ V_* + (I - 1/3)/0.71` into a polynomial
inequality in `(b, E)` that vanishes only at the corner `b = 1, E = 1`; the bound on `1 + W`; and for
a widest wall `h`, with `y = tan (L/2)/s`, `P ≤ (2/3) cos θ + y ≤ cos θ`. The last step needs
`y ≤ cos θ/3`: by (S3) and the subadditivity of `arctan`, `L ≤ arctan K₀ - arctan (s z) - arctan (s σ)`,
and `arctan K₀ ≤ arctan (s(z + σ)) + arctan (2sz/3)` is a polynomial inequality. -/

@[expose] public section
noncomputable section
namespace FiveZones
namespace Coverage
namespace EqC

open Real Set SphericalZones FiveZones.Equal
open scoped RealInnerProductSpace BigOperators

/-- The squared comparison `V² ≥ (V_* + d)²`, cleared of denominators (`P = N K₁ - E F²`). -/
theorem horiz_poly {b E : ℝ} (hb1 : 1 ≤ b) (hb2 : b ≤ 1536 / 1000) (hE1 : 2 / 3 ≤ E)
    (hE2 : E ≤ 1) :
    0 ≤ (213 / 100) ^ 2 * (b ^ 2 + E) * (1 + E) * (b ^ 2 + 1 + E) -
      (4 / 3 * (213 / 100) ^ 2 * E * (b ^ 2 + 1 + E) ^ 2 +
        2 * (11547006 / 10000000) * (213 / 100) * E * (b ^ 2 + 1 + E) *
          (3 * b - (b ^ 2 + 1 + E)) +
        E * (3 * b - (b ^ 2 + 1 + E)) ^ 2) := by
  have hN83 : 8 / 3 ≤ b ^ 2 + 1 + E := by nlinarith
  have hFe : 3 * b - (b ^ 2 + 1 + E) = (b - 1) * (2 - b) + (1 - E) := by ring
  have hF0 : 0 ≤ 3 * b - (b ^ 2 + 1 + E) := by
    rw [hFe]; nlinarith [mul_nonneg (sub_nonneg.2 hb1) (show (0 : ℝ) ≤ 2 - b by linarith)]
  have hS0 : 0 ≤ (b - 1) + (1 - E) := by linarith
  have hFle : 3 * b - (b ^ 2 + 1 + E) ≤ (b - 1) + (1 - E) := by
    rw [hFe]; nlinarith [mul_nonneg (sub_nonneg.2 hb1) (sub_nonneg.2 hb1)]
  have hFmax : 3 * b - (b ^ 2 + 1 + E) ≤ 7 / 12 := by
    rw [hFe]; nlinarith [sq_nonneg (b - 3 / 2)]
  have hQ1 : 0 ≤ 45369 / 30000 * (b + 1) * (3 - E) -
      2 * (11547006 / 10000000) * (213 / 100) * E * (2 - b) - 112 / 100 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hb1) (show (0 : ℝ) ≤ 3 - E by linarith),
      mul_nonneg (show (0 : ℝ) ≤ E by linarith) (sub_nonneg.2 hb1)]
  have hQ2 : 0 ≤ 45369 / 30000 * (3 + E) - 2 * (11547006 / 10000000) * (213 / 100) * E -
      112 / 100 := by
    nlinarith
  have hK1 : 112 / 100 * ((b - 1) + (1 - E)) ≤
      45369 / 30000 * (3 * (b ^ 2 + E) * (1 + E) - 4 * E * (b ^ 2 + 1 + E)) -
        2 * (11547006 / 10000000) * (213 / 100) * E * (3 * b - (b ^ 2 + 1 + E)) := by
    have e : 45369 / 30000 * (3 * (b ^ 2 + E) * (1 + E) - 4 * E * (b ^ 2 + 1 + E)) -
        2 * (11547006 / 10000000) * (213 / 100) * E * (3 * b - (b ^ 2 + 1 + E)) -
        112 / 100 * ((b - 1) + (1 - E)) =
        (b - 1) * (45369 / 30000 * (b + 1) * (3 - E) -
          2 * (11547006 / 10000000) * (213 / 100) * E * (2 - b) - 112 / 100) +
        (1 - E) * (45369 / 30000 * (3 + E) - 2 * (11547006 / 10000000) * (213 / 100) * E -
          112 / 100) := by ring
    nlinarith [mul_nonneg (sub_nonneg.2 hb1) hQ1, mul_nonneg (sub_nonneg.2 hE2) hQ2]
  have hK0 : 0 ≤ 45369 / 30000 * (3 * (b ^ 2 + E) * (1 + E) - 4 * E * (b ^ 2 + 1 + E)) -
      2 * (11547006 / 10000000) * (213 / 100) * E * (3 * b - (b ^ 2 + 1 + E)) := by
    nlinarith
  have eP : (213 / 100) ^ 2 * (b ^ 2 + E) * (1 + E) * (b ^ 2 + 1 + E) -
      (4 / 3 * (213 / 100) ^ 2 * E * (b ^ 2 + 1 + E) ^ 2 +
        2 * (11547006 / 10000000) * (213 / 100) * E * (b ^ 2 + 1 + E) *
          (3 * b - (b ^ 2 + 1 + E)) +
        E * (3 * b - (b ^ 2 + 1 + E)) ^ 2) =
      (b ^ 2 + 1 + E) * (45369 / 30000 * (3 * (b ^ 2 + E) * (1 + E) - 4 * E * (b ^ 2 + 1 + E)) -
        2 * (11547006 / 10000000) * (213 / 100) * E * (3 * b - (b ^ 2 + 1 + E))) -
      E * (3 * b - (b ^ 2 + 1 + E)) ^ 2 := by ring
  rw [eP]
  have h1 := mul_le_mul_of_nonneg_right hN83 hK0
  have h2 := mul_nonneg (sub_nonneg.2 hE2) (sq_nonneg (3 * b - (b ^ 2 + 1 + E)))
  have h3 := mul_nonneg hF0 (sub_nonneg.2 hFmax)
  nlinarith

/-- `arctan K₀ ≤ arctan (s z) + arctan (s σ) + 2 arctan (s z/3)` on the interior branch. -/
theorem arctan_K0_le {s z σ : ℝ} (hs0 : 0 < s) (hs2hi : s ^ 2 ≤ 1 / 2)
    (hz1 : 1 / 2 ≤ z) (hz2 : z ≤ 1) (hσ0 : 0 ≤ σ) (hzσ : z ^ 2 + σ ^ 2 = 1) :
    arctan (s / (1 - s ^ 2)) ≤ arctan (s * z) + arctan (s * σ) + 2 * arctan (s * z / 3) := by
  have hz0 : 0 ≤ z := by linarith
  have hσlo : 173 / 100 * (1 - z) ≤ σ := by
    apply Equal.le_of_sq_le_sq' hσ0
    nlinarith [mul_nonneg (sub_nonneg.2 hz2) (show (0 : ℝ) ≤ 39929 / 10000 * z - 19929 / 10000 by
      linarith)]
  have hu1 : 1 + 73 / 100 * (1 - z) ≤ z + σ := by linarith
  have hu2 : z + σ ≤ 3 / 2 := by nlinarith [sq_nonneg (z - σ)]
  have hX0 : 0 ≤ s * (z + σ) := by positivity
  have hY0 : 0 ≤ 2 * (s * z / 3) := by positivity
  have hXY : s * (z + σ) * (2 * (s * z / 3)) < 1 := by
    have h1 : s ^ 2 * (z * (z + σ)) ≤ 1 / 2 * (1 * (3 / 2)) :=
      mul_le_mul hs2hi (mul_le_mul hz2 hu2 (by positivity) (by norm_num)) (by positivity)
        (by norm_num)
    have e : s * (z + σ) * (2 * (s * z / 3)) = 2 / 3 * (s ^ 2 * (z * (z + σ))) := by ring
    rw [e]; linarith
  have h1 : arctan (s * (z + σ)) ≤ arctan (s * z) + arctan (s * σ) := by
    rw [mul_add]; exact arctan_add_ge (by positivity) (by positivity)
  have h2 : arctan (2 * (s * z / 3)) ≤ 2 * arctan (s * z / 3) := by
    have := arctan_add_ge (x := s * z / 3) (y := s * z / 3) (by positivity) (by positivity)
    rw [show 2 * (s * z / 3) = s * z / 3 + s * z / 3 by ring]; linarith
  have hq : 0 ≤ 173 / 100 - 73 / 60 * z + 73 / 150 * z ^ 2 := by nlinarith
  have hflo : 0 ≤ (1 - s ^ 2) * ((1 + 73 / 100 * (1 - z)) + 2 * z / 3) +
      2 / 3 * s ^ 2 * z * (1 + 73 / 100 * (1 - z)) - 1 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hz1) (sub_nonneg.2 hz2), mul_nonneg (sub_nonneg.2 hs2hi) hq]
  have hf : 0 ≤ (1 - s ^ 2) * ((z + σ) + 2 * z / 3) + 2 / 3 * s ^ 2 * z * (z + σ) - 1 := by
    have hc : 0 ≤ (1 - s ^ 2) + 2 / 3 * s ^ 2 * z := by
      have : 0 ≤ s ^ 2 * z := by positivity
      linarith
    nlinarith [mul_nonneg (sub_nonneg.2 hu1) hc]
  have h3 : arctan (s / (1 - s ^ 2)) ≤ arctan (s * (z + σ)) + arctan (2 * (s * z / 3)) := by
    rw [arctan_add hXY]
    apply arctan_le_arctan_iff.mpr
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have e : (s * (z + σ) + 2 * (s * z / 3)) * (1 - s ^ 2) -
        s * (1 - s * (z + σ) * (2 * (s * z / 3))) =
        s * ((1 - s ^ 2) * ((z + σ) + 2 * z / 3) + 2 / 3 * s ^ 2 * z * (z + σ) - 1) := by ring
    nlinarith [mul_nonneg hs0.le hf]
  linarith

theorem fin3_two : ∀ h : Fin 3, ∃ j k : Fin 3, h ≠ j ∧ h ≠ k ∧ j ≠ k := by decide

namespace InterW

variable {p : Params} (A : InterW p)
include A

theorem I_ge : 1 / 3 ≤ cb p / (cb p ^ 2 + 1 + fE p) := by
  have hb1 := b_ge_one A
  have hb2 := b_lt A
  have hE := E_hi A
  rw [le_div_iff₀ (N_pos A)]
  nlinarith [mul_nonneg (sub_nonneg.2 hb1) (show (0 : ℝ) ≤ 2 - cb p by linarith)]

theorem I_le : cb p / (cb p ^ 2 + 1 + fE p) ≤ √(1 - p.t) / 2 := by
  have ht1 := t1 A
  have hr0 : 0 < √(1 - p.t) := Real.sqrt_pos.2 ht1
  have hr2 : √(1 - p.t) ^ 2 = 1 - p.t := Real.sq_sqrt ht1.le
  have hrE : √(1 - p.t) ^ 2 * (1 + fE p) = 1 := by
    rw [hr2]; unfold fE; field_simp; ring
  rw [div_le_div_iff₀ (N_pos A) (by norm_num)]
  nlinarith [sq_nonneg (√(1 - p.t) * cb p - 1)]

theorem sqrt_lt : √(1 - p.t) / 2 < 388 / 1000 := by
  have := (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 776 / 1000)).2
    (show 1 - p.t < (776 / 1000) ^ 2 by nlinarith [t_lo A])
  linarith

theorem three_b : 2 ≤ 3 * cb p - cb p ^ 2 := by
  have hb1 := b_ge_one A
  have hb2 := b_lt A
  nlinarith [mul_nonneg (sub_nonneg.2 hb1) (show (0 : ℝ) ≤ 2 - cb p by linarith)]

theorem V_sq : (sin (π / 2 - p.width 1) / p.s) ^ 2 =
    (cb p ^ 2 + fE p) * (1 + fE p) / (fE p * (cb p ^ 2 + 1 + fE p)) := by
  have hN := N_pos A
  have hE := E_pos A
  have hteq : p.t = fE p / (1 + fE p) := by
    rw [eq_div_iff (by positivity)]; exact tE A
  rw [sinU A, div_pow, div_pow, Real.sq_sqrt hN.le, c2_sq A, s_sq p (t0 A).le, hteq]
  field_simp

theorem I_comp : cb p / (cb p ^ 2 + 1 + fE p) ≤
      1 / 3 + 71 / 100 * (sin (π / 2 - p.width 1) / p.s - 2 / √3) ∧
    2 / √3 ≤ sin (π / 2 - p.width 1) / p.s := by
  have hN := N_pos A
  have hE := E_pos A
  have hb1 := b_ge_one A
  have hV0 : 0 ≤ sin (π / 2 - p.width 1) / p.s := by
    rw [sinU A]
    exact div_nonneg (div_nonneg (c2_pos A).le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hIge := I_ge A
  have hd0 : 0 ≤ (cb p / (cb p ^ 2 + 1 + fE p) - 1 / 3) / (71 / 100) :=
    div_nonneg (by linarith) (by norm_num)
  have hdiff : (sin (π / 2 - p.width 1) / p.s) ^ 2 -
      (4 / 3 + 2 * (11547006 / 10000000) * ((cb p / (cb p ^ 2 + 1 + fE p) - 1 / 3) / (71 / 100)) +
        ((cb p / (cb p ^ 2 + 1 + fE p) - 1 / 3) / (71 / 100)) ^ 2) =
      ((213 / 100) ^ 2 * (cb p ^ 2 + fE p) * (1 + fE p) * (cb p ^ 2 + 1 + fE p) -
        (4 / 3 * (213 / 100) ^ 2 * fE p * (cb p ^ 2 + 1 + fE p) ^ 2 +
          2 * (11547006 / 10000000) * (213 / 100) * fE p * (cb p ^ 2 + 1 + fE p) *
            (3 * cb p - (cb p ^ 2 + 1 + fE p)) +
          fE p * (3 * cb p - (cb p ^ 2 + 1 + fE p)) ^ 2)) /
        ((213 / 100) ^ 2 * fE p * (cb p ^ 2 + 1 + fE p) ^ 2) := by
    rw [V_sq A]
    field_simp
    ring
  have hP := horiz_poly hb1 (b_lt A).le (E_lo A) (E_hi A)
  have hQ := div_nonneg hP
    (by positivity : (0 : ℝ) ≤ (213 / 100) ^ 2 * fE p * (cb p ^ 2 + 1 + fE p) ^ 2)
  have hId : cb p / (cb p ^ 2 + 1 + fE p) =
      1 / 3 + 71 / 100 * ((cb p / (cb p ^ 2 + 1 + fE p) - 1 / 3) / (71 / 100)) := by ring
  generalize hVdef : sin (π / 2 - p.width 1) / p.s = V at hdiff hV0 ⊢
  generalize hddef : (cb p / (cb p ^ 2 + 1 + fE p) - 1 / 3) / (71 / 100) = d at hdiff hd0 hId
  have hVs2 : (2 / √3 : ℝ) ^ 2 = 4 / 3 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hVsle : 2 / √3 ≤ (11547006 / 10000000 : ℝ) :=
    Equal.le_of_sq_le_sq' (by norm_num) (by rw [hVs2]; norm_num)
  have hVs0 : 0 ≤ 2 / √3 := by positivity
  have hsq : (2 / √3 + d) ^ 2 ≤ V ^ 2 := by
    have e : (2 / √3 + d) ^ 2 = 4 / 3 + 2 * (2 / √3) * d + d ^ 2 := by rw [add_sq, hVs2]
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_right hVsle hd0]
  have hge : 2 / √3 + d ≤ V := Equal.le_of_sq_le_sq' hV0 hsq
  constructor
  · rw [hId]; linarith
  · linarith

theorem W_bound (y : ℝ) (hy : y ∈ Icc (0 : ℝ) (1 / 4))
    (hIc : cb p / (cb p ^ 2 + 1 + fE p) ≤
      1 / 3 + 71 / 100 * (sin (π / 2 - p.width 1) / p.s - 2 / √3))
    (hV : 2 / √3 ≤ sin (π / 2 - p.width 1) / p.s) :
    1 + cb p / (cb p ^ 2 + 1 + fE p) * (1 + p.s * tan (π / 2 - p.width 1) * y) ≤
        (4 + y) / 3 + 10 / 100 * y +
          71 / 100 * (1 + 130 / 100 * y) * (sin (π / 2 - p.width 1) / p.s - 2 / √3) ∧
      71 / 100 * (1 + 130 / 100 * y) < 1 := by
  have hI0 : 0 ≤ cb p / (cb p ^ 2 + 1 + fE p) := by have := I_ge A; linarith
  have hg0 := s_tanU_nonneg A
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hg⟩ := rows_all A
  obtain ⟨hy0, hy1⟩ := hy
  refine ⟨?_, by nlinarith⟩
  have hδ0 : 0 ≤ sin (π / 2 - p.width 1) / p.s - 2 / √3 := by linarith
  have hIg : cb p / (cb p ^ 2 + 1 + fE p) * (p.s * tan (π / 2 - p.width 1)) ≤
      (1 / 3 + 71 / 100 * (sin (π / 2 - p.width 1) / p.s - 2 / √3)) * (130 / 100) :=
    mul_le_mul hIc hg.le hg0 (by positivity)
  have hIgy := mul_le_mul_of_nonneg_right hIg hy0
  nlinarith

theorem wide_wall (hp : p.Admissible) (h : Fin 3) (hh : ∀ j, p.z j ≤ p.z h)
    (hL : 0 < π / 2 - ∑ i, p.width i) :
    0 ≤ tan ((π / 2 - ∑ i, p.width i) / 2) ∧
      tan ((π / 2 - ∑ i, p.width i) / 2) / p.s ≤ cos (p.A h) / 3 := by
  have ht1 := tlt A
  have hs := s_pos p (t0 A)
  obtain ⟨j, k, hj, hk, jk⟩ := fin3_two h
  have hA : ∀ i, p.A h ≤ p.A i := by
    intro i
    by_contra hlt
    replace hlt := not_le.mp hlt
    have h1 := cos_lt_cos_of_nonneg_of_le_pi (hp.A_pos i).le (by linarith [hp.A_lt h, pi_pos]) hlt
    have h2 := hh i
    unfold Params.z at h2
    linarith
  have R : Tri p h j k := tri_of p hp hj hk jk (hA j) (hA k)
  have hsum := A_sum_perm p hp.A_sum h j k hj hk jk
  have hA3 : p.A h ≤ π / 3 := by linarith [hA j, hA k]
  have hA0 := hp.A_pos h
  have hz12 : 1 / 2 ≤ p.z h := by
    have := cos_le_cos_of_nonneg_of_le_pi hA0.le (by linarith [pi_pos]) hA3
    rw [cos_pi_div_three] at this
    exact this
  have hz1 : p.z h ≤ 1 := cos_le_one _
  have hσ0 : 0 ≤ sin (p.A h) := sin_nonneg_of_nonneg_of_le_pi hA0.le (by linarith [pi_pos])
  have hzσ : p.z h ^ 2 + sin (p.A h) ^ 2 = 1 := cos_sq_add_sin_sq (p.A h)
  have hφ : ∀ x, fφ p x = x := by intro x; unfold fφ; rw [K_eq A]; simp
  have hwh : ∀ i, p.width (hw i) = arctan (p.s * p.z i) := by
    intro i; rw [width_hw p hp ht1, hφ]
  rw [sum5 p.width h j k hj hk jk, hwh, hwh, hwh] at hL ⊢
  have hS3 := S3 A
  have hs2 := s_sq p (t0 A).le
  have hK : p.s / (1 - p.t) = p.s / (1 - p.s ^ 2) := by rw [hs2]
  have hjk : arctan (p.s * sin (p.A h)) ≤ arctan (p.s * p.z j) + arctan (p.s * p.z k) := by
    refine (arctan_le_arctan_iff.mpr ?_).trans
      (arctan_add_ge (mul_nonneg hs.le R.zj_pos.le) (mul_nonneg hs.le R.zk_pos.le))
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left R.sum_ge hs.le
  have hmain := arctan_K0_le hs (by rw [hs2]; exact A.th) hz12 hz1 hσ0 hzσ
  rw [← hK] at hmain
  have hL2 : π / 2 - (p.width 0 + p.width 1 + arctan (p.s * p.z h) + arctan (p.s * p.z j) +
      arctan (p.s * p.z k)) ≤ 2 * arctan (p.s * p.z h / 3) := by linarith
  generalize hLdef : π / 2 - (p.width 0 + p.width 1 + arctan (p.s * p.z h) +
    arctan (p.s * p.z j) + arctan (p.s * p.z k)) = L at hL hL2 ⊢
  have hhalf : L / 2 ≤ arctan (p.s * p.z h / 3) := by linarith
  have hLlt : L / 2 < π / 2 := by linarith [arctan_lt_pi_div_two (p.s * p.z h / 3)]
  have htan0 : 0 ≤ tan (L / 2) := tan_nonneg_of_nonneg_of_le_pi_div_two (by linarith) hLlt.le
  have htan : tan (L / 2) ≤ p.s * p.z h / 3 := by
    have := arctan_tan (show -(π / 2) < L / 2 by linarith [pi_pos]) hLlt
    rw [← this] at hhalf
    exact arctan_le_arctan_iff.mp hhalf
  refine ⟨htan0, ?_⟩
  rw [div_le_iff₀ hs]
  unfold Params.z at htan
  linarith

end InterW

/-- Section 4.3, the horizontal tests. -/
theorem cov_eq43_horizontal_proved (p : Params) (hp : p.Admissible) (hα : p.α ≤ 1 / 10)
    (h1 : p.tj ≤ p.t) (h2 : p.t ≤ 1 / 2) :
    let b := (1 / 2 - p.δ) * p.H0
    let E := p.t / (1 - p.t)
    let N := b ^ 2 + 1 + E
    let U := π / 2 - p.width 1
    let I := b / N
    let V := sin U / p.s
    1 / 3 ≤ I ∧ I ≤ √(1 - p.t) / 2 ∧ √(1 - p.t) / 2 < 388 / 1000 ∧ 2 ≤ 3 * b - b ^ 2 ∧
    1 + E ≤ 2 ∧ 2 / √3 ≤ V ∧ I ≤ 1 / 3 + 71 / 100 * (V - 2 / √3) ∧
    (∀ y ∈ Icc (0 : ℝ) (1 / 4),
      1 + I * (1 + p.s * tan U * y) ≤
        (4 + y) / 3 + 10 / 100 * y + 71 / 100 * (1 + 130 / 100 * y) * (V - 2 / √3) ∧
      71 / 100 * (1 + 130 / 100 * y) < 1) ∧
    cos U + 71 / 1000 < 684 / 1000 ∧ 10 / 100 / √2 < (71 / 1000 : ℝ) ∧
    ∀ h, (∀ j, p.z j ≤ p.z h) → 0 < π / 2 - ∑ i, p.width i →
      (1 - I * (1 + p.s * tan U * (tan ((π / 2 - ∑ i, p.width i) / 2) / p.s))) * cos (p.A h) +
          tan ((π / 2 - ∑ i, p.width i) / 2) / p.s ≤
        2 / 3 * cos (p.A h) + tan ((π / 2 - ∑ i, p.width i) / 2) / p.s ∧
      2 / 3 * cos (p.A h) + tan ((π / 2 - ∑ i, p.width i) / 2) / p.s ≤ cos (p.A h) := by
  have A := interW_of p hp hα h1 h2
  intro b E N U I V
  obtain ⟨hIc, hV⟩ := A.I_comp
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hc613, -⟩ := A.rows_all
  have hIge := A.I_ge
  have hg0 := A.s_tanU_nonneg
  refine ⟨hIge, A.I_le, A.sqrt_lt, A.three_b,
    by have := A.E_hi; exact (by linarith : 1 + fE p ≤ 2), hV, hIc,
    fun y hy => A.W_bound y hy hIc hV, by linarith, ?_, ?_⟩
  · rw [div_lt_iff₀ (Real.sqrt_pos.2 (by norm_num))]
    have := (Real.lt_sqrt (by norm_num)).2 (by norm_num : (14142 / 10000 : ℝ) ^ 2 < 2)
    linarith
  · intro h hh hL
    show (1 - cb p / (cb p ^ 2 + 1 + fE p) * (1 + p.s * tan (π / 2 - p.width 1) *
          (tan ((π / 2 - ∑ i, p.width i) / 2) / p.s))) * cos (p.A h) +
          tan ((π / 2 - ∑ i, p.width i) / 2) / p.s ≤
        2 / 3 * cos (p.A h) + tan ((π / 2 - ∑ i, p.width i) / 2) / p.s ∧
      2 / 3 * cos (p.A h) + tan ((π / 2 - ∑ i, p.width i) / 2) / p.s ≤ cos (p.A h)
    obtain ⟨htan0, hle⟩ := A.wide_wall hp h hh hL
    have hcos : 0 ≤ cos (p.A h) :=
      (cos_pos_of_mem_Ioo ⟨by linarith [hp.A_pos h, pi_pos], hp.A_lt h⟩).le
    have hY0 : 0 ≤ tan ((π / 2 - ∑ i, p.width i) / 2) / p.s :=
      div_nonneg htan0 (Real.sqrt_nonneg _)
    have hW : 1 / 3 ≤ cb p / (cb p ^ 2 + 1 + fE p) *
        (1 + p.s * tan (π / 2 - p.width 1) * (tan ((π / 2 - ∑ i, p.width i) / 2) / p.s)) := by
      have h1' : 1 ≤ 1 + p.s * tan (π / 2 - p.width 1) *
          (tan ((π / 2 - ∑ i, p.width i) / 2) / p.s) := by
        have := mul_nonneg hg0 hY0; linarith
      have := mul_le_mul hIge h1' zero_le_one (by linarith)
      linarith
    refine ⟨?_, by linarith⟩
    have := mul_le_mul_of_nonneg_right (show 1 - cb p / (cb p ^ 2 + 1 + fE p) *
        (1 + p.s * tan (π / 2 - p.width 1) * (tan ((π / 2 - ∑ i, p.width i) / 2) / p.s)) ≤ 2 / 3
        by linarith) hcos
    linarith

end EqC
end Coverage
end FiveZones
