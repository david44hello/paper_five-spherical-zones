/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Coverage.EqA.Clip
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-! # Coverage EqA: Section 4.2, the fourth column of Table 2 (the deficit rows)

With `C = (1-2α)(3+2α)`, `U/s = arcsin (2s/√C)/s` and `∂_α (U/s) = (4+8α)/(C√(C-4t))`. The row
bounds use: the derivative bound `≤ 1.51` (first row), convexity of the derivative in `α` as a
product of positive increasing convex factors (second row), convexity of `U/s - 1.4α` in `α`
(third row, its derivative increases), monotonicity of `arcsin y / y`, and certified values of
`arcsin`, `arctan` from the Taylor bounds of `Equal.Trig`. -/

@[expose] public section
noncomputable section
namespace FiveZones
namespace Coverage
namespace EqA

open Real Set SphericalZones Equal

/-- `C(α) = (1-2α)(3+2α)`. -/
def CfF (α : ℝ) : ℝ := (1 - 2 * α) * (3 + 2 * α)
/-- `U/s` as a function of `α, t`. -/
def UsF (α t : ℝ) : ℝ := arcsin (2 * √t / √(CfF α)) / √t
/-- `∂_α (U/s)`. -/
def dUsF (α t : ℝ) : ℝ := (4 + 8 * α) / (CfF α * √(CfF α - 4 * t))

theorem hasDerivAt_Cf (α : ℝ) :
    HasDerivAt (fun x : ℝ => (1 - 2 * x) * (3 + 2 * x)) (-2 * (3 + 2 * α) + (1 - 2 * α) * 2) α := by
  have hA : HasDerivAt (fun x : ℝ => 1 - 2 * x) (-2) α := by
    simpa using ((hasDerivAt_id α).const_mul 2).const_sub 1
  have hB : HasDerivAt (fun x : ℝ => 3 + 2 * x) 2 α := by
    simpa using ((hasDerivAt_id α).const_mul 2).const_add 3
  exact hA.mul hB

theorem two_sqrt (t : ℝ) : 2 * √t = √(4 * t) := by
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

/-! ### (1) The derivative of `U/s` in `α` -/

theorem Us_deriv {α t : ℝ} (ht : 0 < t) (h4 : 4 * t < CfF α) :
    HasDerivAt (fun α => UsF α t) (dUsF α t) α := by
  unfold CfF at h4
  have hC : 0 < (1 - 2 * α) * (3 + 2 * α) := by linarith
  have hsq : HasDerivAt (fun x : ℝ => √((1 - 2 * x) * (3 + 2 * x)))
      ((-2 * (3 + 2 * α) + (1 - 2 * α) * 2) / (2 * √((1 - 2 * α) * (3 + 2 * α)))) α :=
    (hasDerivAt_Cf α).sqrt hC.ne'
  have hc0 : 0 < √((1 - 2 * α) * (3 + 2 * α)) := Real.sqrt_pos.mpr hC
  have hu : HasDerivAt (fun x : ℝ => 2 * √t / √((1 - 2 * x) * (3 + 2 * x)))
      ((0 * √((1 - 2 * α) * (3 + 2 * α)) - 2 * √t *
        ((-2 * (3 + 2 * α) + (1 - 2 * α) * 2) / (2 * √((1 - 2 * α) * (3 + 2 * α))))) /
        √((1 - 2 * α) * (3 + 2 * α)) ^ 2) α :=
    (hasDerivAt_const α (2 * √t)).div hsq hc0.ne'
  have hy0 : 0 < 2 * √t / √((1 - 2 * α) * (3 + 2 * α)) := by
    have := Real.sqrt_pos.mpr ht
    positivity
  have hy1 : 2 * √t / √((1 - 2 * α) * (3 + 2 * α)) < 1 := by
    rw [div_lt_one hc0, two_sqrt]
    exact Real.sqrt_lt_sqrt (by linarith) h4
  have harc := ((hasDerivAt_arcsin (by linarith) hy1.ne).comp α hu).div_const (√t)
  unfold UsF dUsF CfF
  refine harc.congr_deriv ?_
  have e1 : 1 - (2 * √t / √((1 - 2 * α) * (3 + 2 * α))) ^ 2 =
      ((1 - 2 * α) * (3 + 2 * α) - 4 * t) / ((1 - 2 * α) * (3 + 2 * α)) := by
    rw [div_pow, mul_pow, Real.sq_sqrt ht.le, Real.sq_sqrt hC.le, eq_div_iff hC.ne', sub_mul,
      div_mul_cancel₀ _ hC.ne']
    ring
  rw [e1, Real.sqrt_div' _ hC.le]
  have hc2 : √((1 - 2 * α) * (3 + 2 * α)) ^ 2 = (1 - 2 * α) * (3 + 2 * α) := Real.sq_sqrt hC.le
  have hw0 : 0 < √((1 - 2 * α) * (3 + 2 * α) - 4 * t) := Real.sqrt_pos.mpr (by linarith)
  have ha0 : 0 < √t := Real.sqrt_pos.mpr ht
  generalize √((1 - 2 * α) * (3 + 2 * α) - 4 * t) = w at hw0 ⊢
  generalize √t = a at ha0 ⊢
  generalize √((1 - 2 * α) * (3 + 2 * α)) = c at hc2 hc0 ⊢
  rw [← hc2]
  have := hc0.ne'
  have := hw0.ne'
  have := ha0.ne'
  field_simp
  ring

/-! ### Bounds on `C` -/

theorem Cf_ge {α : ℝ} (hα : α ∈ Icc (0 : ℝ) (1 / 10)) : 256 / 100 ≤ CfF α := by
  unfold CfF
  have := mul_le_mul hα.2 hα.2 hα.1 (by norm_num)
  nlinarith [hα.1]

theorem Cf_le {α : ℝ} (hα : 0 ≤ α) : CfF α ≤ 3 := by
  unfold CfF
  nlinarith

theorem Cf_anti {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : CfF b ≤ CfF a := by
  unfold CfF
  nlinarith [mul_nonneg (sub_nonneg.2 hab) (by linarith : (0 : ℝ) ≤ 1 + a + b)]

/-! ### (2) The first row: the derivative is at most `1.51` -/

theorem dUs_le_151 {α t : ℝ} (hα : α ∈ Icc (0 : ℝ) (1 / 10)) (ht : t ∈ Ioc (0 : ℝ) (1 / 4)) :
    dUsF α t ≤ 151 / 100 := by
  have hC := Cf_ge hα
  unfold dUsF
  have hw : 156 / 100 ≤ CfF α - 4 * t := by linarith [ht.2]
  have hs : (12489 / 10000 : ℝ) ≤ √(CfF α - 4 * t) := Real.le_sqrt_of_sq_le (by nlinarith)
  have hprod : 256 / 100 * (12489 / 10000) ≤ CfF α * √(CfF α - 4 * t) :=
    mul_le_mul hC hs (by norm_num) (by linarith)
  rw [div_le_iff₀ (by linarith)]
  linarith [hα.2]

/-! ### (7) The second row: the derivative increases with `t` -/

theorem dUs_mono_t {α : ℝ} (hα : α ∈ Icc (0 : ℝ) (1 / 10)) :
    MonotoneOn (fun t => dUsF α t) (Icc (1 / 4) (2 / 5)) := by
  intro a ha b hb hab
  have hC := Cf_ge hα
  simp only [dUsF]
  have hwb : 0 < CfF α - 4 * b := by linarith [hb.2]
  apply div_le_div_of_nonneg_left (by linarith [hα.1])
    (mul_pos (by linarith) (Real.sqrt_pos.mpr hwb))
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by linarith)

/-! ### (8) The mean of the endpoint values -/

theorem dUs_mean : (dUsF 0 (2 / 5) + dUsF (1 / 10) (2 / 5)) / 2 < 1523 / 1000 := by
  have k1 : dUsF 0 (2 / 5) ≤ 4 / (3 * (11832 / 10000)) := by
    unfold dUsF CfF
    rw [show ((1 : ℝ) - 2 * 0) * (3 + 2 * 0) = 3 by norm_num, show (4 : ℝ) + 8 * 0 = 4 by norm_num,
      show (3 : ℝ) - 4 * (2 / 5) = 7 / 5 by norm_num]
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (by norm_num)) (by norm_num)
  have k2 : dUsF (1 / 10) (2 / 5) ≤ (48 / 10) / (256 / 100 * (9797 / 10000)) := by
    unfold dUsF CfF
    rw [show ((1 : ℝ) - 2 * (1 / 10)) * (3 + 2 * (1 / 10)) = 256 / 100 by norm_num,
      show (4 : ℝ) + 8 * (1 / 10) = 48 / 10 by norm_num,
      show (256 / 100 : ℝ) - 4 * (2 / 5) = 24 / 25 by norm_num]
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (by norm_num)) (by norm_num)
  have k3 : (4 / (3 * (11832 / 10000)) + (48 / 10) / (256 / 100 * (9797 / 10000))) / 2 <
      (1523 / 1000 : ℝ) := by norm_num
  linarith

/-! ### (3) `U/s` at `α = 0` increases with `t` -/

/-- `arcsin y₁ · y₂ ≤ arcsin y₂ · y₁` for `0 < y₁ ≤ y₂ ≤ 1` (concavity of `sin`). -/
theorem arcsin_ratio {y₁ y₂ : ℝ} (h1 : 0 < y₁) (h12 : y₁ ≤ y₂) (h2 : y₂ ≤ 1) :
    arcsin y₁ * y₂ ≤ arcsin y₂ * y₁ := by
  have hpi := pi_pos
  have hy2 : 0 < y₂ := h1.trans_le h12
  set θ := arcsin y₂ with hθ
  have hθ0 : 0 ≤ θ := Real.arcsin_nonneg.mpr hy2.le
  have hθ1 : θ ≤ π / 2 := Real.arcsin_le_pi_div_two y₂
  have hsθ : sin θ = y₂ := sin_arcsin (by linarith) h2
  set l := y₁ / y₂ with hl
  have hl0 : 0 ≤ l := div_nonneg h1.le hy2.le
  have hl1 : l ≤ 1 := (div_le_one hy2).2 h12
  have hconc := strictConcaveOn_sin_Icc.concaveOn.2 (⟨hθ0, by linarith⟩ : θ ∈ Icc 0 π)
    (⟨le_rfl, hpi.le⟩ : (0 : ℝ) ∈ Icc 0 π) hl0 (by linarith : 0 ≤ 1 - l) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, sin_zero] at hconc
  have hly : l * y₂ = y₁ := by rw [hl]; field_simp
  have key : y₁ ≤ sin (l * θ) := by rw [← hly, ← hsθ]; exact hconc
  have harc : arcsin y₁ ≤ l * θ := by
    calc arcsin y₁ ≤ arcsin (sin (l * θ)) := Real.arcsin_le_arcsin key
      _ = l * θ := arcsin_sin (by nlinarith) (by nlinarith)
  calc arcsin y₁ * y₂ ≤ l * θ * y₂ := mul_le_mul_of_nonneg_right harc hy2.le
    _ = θ * y₁ := by rw [mul_comm l θ, mul_assoc, hly]

theorem Cf_zero : CfF 0 = 3 := by unfold CfF; norm_num

theorem Us_zero (t : ℝ) : UsF 0 t = arcsin (2 * √t / √3) / √t := by
  unfold UsF
  rw [Cf_zero]

theorem Us_mono : MonotoneOn (fun t => UsF 0 t) (Ioc 0 (1 / 2)) := by
  intro a ha b hb hab
  simp only [Us_zero]
  have h3 : 0 < √(3 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hsa : 0 < √a := Real.sqrt_pos.mpr ha.1
  have hsb : 0 < √b := Real.sqrt_pos.mpr hb.1
  have hsab : √a ≤ √b := Real.sqrt_le_sqrt hab
  have hyb : 2 * √b / √3 ≤ 1 := by
    rw [div_le_one h3, two_sqrt]
    exact Real.sqrt_le_sqrt (by linarith [hb.2])
  have key := arcsin_ratio (y₁ := 2 * √a / √3) (y₂ := 2 * √b / √3) (by positivity)
    (div_le_div_of_nonneg_right (by linarith) h3.le) hyb
  rw [div_le_div_iff₀ hsa hsb]
  have e1 : arcsin (2 * √a / √3) * (2 * √b / √3) = (2 / √3) * (arcsin (2 * √a / √3) * √b) := by
    ring
  have e2 : arcsin (2 * √b / √3) * (2 * √a / √3) = (2 / √3) * (arcsin (2 * √b / √3) * √a) := by
    ring
  rw [e1, e2] at key
  exact le_of_mul_le_mul_left key (by positivity)

/-! ### (4), (5), (9), (10), (16): values of `U/s` at `α = 0` -/

theorem Us_quarter : UsF 0 (1 / 4) = 2 * arcsin (1 / √3) := by
  rw [Us_zero, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
    show (2 : ℝ) * (1 / 2) = 1 by norm_num]
  ring

theorem arcsin_third : 2 * arcsin (1 / √3) < (1240 / 1000 : ℝ) := by
  have h3 : (17319 / 10000 : ℝ) ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  have hy : 1 / √3 ≤ 10000 / 17319 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hs := sin_ge7 (x := (62 / 100 : ℝ)) (by norm_num)
  have hlt : 1 / √3 < sin (62 / 100) := by
    have : (10000 / 17319 : ℝ) < 62 / 100 - (62 / 100) ^ 3 / 6 + (62 / 100) ^ 5 / 120 -
      (62 / 100) ^ 7 / 5040 := by norm_num
    linarith
  have := (arcsin_lt_iff_lt_sin' (⟨by linarith [pi_pos], by linarith [pi_gt_three]⟩ :
    (62 / 100 : ℝ) ∈ Ioc (-(π / 2)) (π / 2))).2 hlt
  linarith

theorem Us_twofifths : UsF 0 (2 / 5) = arcsin (2 * √((2 / 5) / 3)) / √(2 / 5) := by
  rw [Us_zero, Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 3), mul_div_assoc]

theorem arcsin_twofifths : arcsin (2 * √((2 / 5) / 3)) / √(2 / 5) < (1295 / 1000 : ℝ) := by
  have hc : (632455 / 1000000 : ℝ) ≤ √(2 / 5) := Real.le_sqrt_of_sq_le (by norm_num)
  have hy0 : 0 ≤ 2 * √((2 / 5 : ℝ) / 3) := by positivity
  have hy2 : (2 * √((2 / 5 : ℝ) / 3)) ^ 2 = 8 / 15 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hy : 2 * √((2 / 5 : ℝ) / 3) ≤ 7303 / 10000 := by nlinarith
  have hs := sin_ge7 (x := (819 / 1000 : ℝ)) (by norm_num)
  have hlt : 2 * √((2 / 5 : ℝ) / 3) < sin (819 / 1000) := by
    have : (7303 / 10000 : ℝ) < 819 / 1000 - (819 / 1000) ^ 3 / 6 + (819 / 1000) ^ 5 / 120 -
      (819 / 1000) ^ 7 / 5040 := by norm_num
    linarith
  have harc := (arcsin_lt_iff_lt_sin' (⟨by linarith [pi_pos], by linarith [pi_gt_three]⟩ :
    (819 / 1000 : ℝ) ∈ Ioc (-(π / 2)) (π / 2))).2 hlt
  rw [div_lt_iff₀ (by linarith)]
  linarith

theorem Us_half : UsF 0 (1 / 2) < 1353 / 1000 := by
  rw [Us_zero]
  have ha : (7071 / 10000 : ℝ) ≤ √(1 / 2) := Real.le_sqrt_of_sq_le (by norm_num)
  have hy0 : 0 ≤ 2 * √(1 / 2 : ℝ) / √3 := by positivity
  have hy2 : (2 * √(1 / 2 : ℝ) / √3) ^ 2 = 2 / 3 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  have hy : 2 * √(1 / 2 : ℝ) / √3 ≤ 8165 / 10000 := by nlinarith
  have hs := sin_ge7 (x := (9563 / 10000 : ℝ)) (by norm_num)
  have hlt : 2 * √(1 / 2 : ℝ) / √3 < sin (9563 / 10000) := by
    have : (8165 / 10000 : ℝ) < 9563 / 10000 - (9563 / 10000) ^ 3 / 6 +
      (9563 / 10000) ^ 5 / 120 - (9563 / 10000) ^ 7 / 5040 := by norm_num
    linarith
  have harc := (arcsin_lt_iff_lt_sin' (⟨by linarith [pi_pos], by linarith [pi_gt_three]⟩ :
    (9563 / 10000 : ℝ) ∈ Ioc (-(π / 2)) (π / 2))).2 hlt
  rw [div_lt_iff₀ (by linarith)]
  linarith

/-! ### (14), (15): the junction expression at `t = 0.4, 0.5` -/

theorem junction_end1 :
    arctan (1 / √(1 - 2 / 5)) / √(2 / 5) - 14 / 10 * (1 / 2 - 2 / 5) < (1353 / 1000 : ℝ) := by
  have hc : (6324 / 10000 : ℝ) ≤ √(2 / 5) := Real.le_sqrt_of_sq_le (by norm_num)
  have hd : (7745 / 10000 : ℝ) ≤ √(1 - 2 / 5) := Real.le_sqrt_of_sq_le (by norm_num)
  have hτ : 1 / √(1 - 2 / 5 : ℝ) ≤ 12912 / 10000 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hs := sin_ge7 (x := (92 / 100 : ℝ)) (by norm_num)
  have hco := cos_le8 (x := (92 / 100 : ℝ)) (by norm_num)
  have hcpos : 0 ≤ cos (92 / 100 : ℝ) :=
    (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_gt_three]⟩).le
  have hat : arctan (1 / √(1 - 2 / 5)) ≤ 92 / 100 := by
    apply arctan_le_of (by norm_num) (by linarith [pi_gt_three])
    have h1 : 1 / √(1 - 2 / 5 : ℝ) * cos (92 / 100) ≤ 12912 / 10000 * cos (92 / 100) :=
      mul_le_mul_of_nonneg_right hτ hcpos
    have h2 : (12912 / 10000 : ℝ) * (1 - (92 / 100) ^ 2 / 2 + (92 / 100) ^ 4 / 24 -
        (92 / 100) ^ 6 / 720 + (92 / 100) ^ 8 / 40320) ≤ 92 / 100 - (92 / 100) ^ 3 / 6 +
        (92 / 100) ^ 5 / 120 - (92 / 100) ^ 7 / 5040 := by norm_num
    nlinarith
  have hq : arctan (1 / √(1 - 2 / 5)) / √(2 / 5) ≤ 92 / 100 / (6324 / 10000) :=
    div_le_div₀ (by norm_num) hat (by norm_num) hc
  have : (92 / 100 : ℝ) / (6324 / 10000) - 14 / 10 * (1 / 2 - 2 / 5) < 1353 / 1000 := by norm_num
  linarith

theorem junction_end2 :
    arctan (1 / √(1 - 1 / 2)) / √(1 / 2) - 14 / 10 * (1 / 2 - 1 / 2) < (1353 / 1000 : ℝ) := by
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, show (1 / 2 : ℝ) - 1 / 2 = 0 by norm_num,
    mul_zero, sub_zero]
  have ha : (7071 / 10000 : ℝ) ≤ √(1 / 2) := Real.le_sqrt_of_sq_le (by norm_num)
  have hτ : 1 / √(1 / 2 : ℝ) ≤ 14143 / 10000 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hs := sin_ge7 (x := (9563 / 10000 : ℝ)) (by norm_num)
  have hco := cos_le8 (x := (9563 / 10000 : ℝ)) (by norm_num)
  have hcpos : 0 ≤ cos (9563 / 10000 : ℝ) :=
    (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_gt_three]⟩).le
  have hat : arctan (1 / √(1 / 2)) ≤ 9563 / 10000 := by
    apply arctan_le_of (by norm_num) (by linarith [pi_gt_three])
    have h1 : 1 / √(1 / 2 : ℝ) * cos (9563 / 10000) ≤ 14143 / 10000 * cos (9563 / 10000) :=
      mul_le_mul_of_nonneg_right hτ hcpos
    have h2 : (14143 / 10000 : ℝ) * (1 - (9563 / 10000) ^ 2 / 2 + (9563 / 10000) ^ 4 / 24 -
        (9563 / 10000) ^ 6 / 720 + (9563 / 10000) ^ 8 / 40320) ≤ 9563 / 10000 -
        (9563 / 10000) ^ 3 / 6 + (9563 / 10000) ^ 5 / 120 - (9563 / 10000) ^ 7 / 5040 := by
      norm_num
    nlinarith
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

/-! ### (12): the derivative of `arctan (1/√(1-t))` -/

theorem junction_deriv {t : ℝ} (ht : t < 1) :
    HasDerivAt (fun t => arctan (1 / √(1 - t))) (1 / (2 * (2 - t) * √(1 - t))) t := by
  have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub 1
  have hq : 0 < 1 - t := by linarith
  have hr0 : 0 < √(1 - t) := Real.sqrt_pos.mpr hq
  have h2 := h1.sqrt hq.ne'
  have h3 : HasDerivAt (fun y => 1 / √(1 - y))
      ((0 * √(1 - t) - 1 * (-1 / (2 * √(1 - t)))) / √(1 - t) ^ 2) t :=
    (hasDerivAt_const t (1 : ℝ)).div h2 hr0.ne'
  refine h3.arctan.congr_deriv ?_
  have hr2 : √(1 - t) ^ 2 = 1 - t := Real.sq_sqrt hq.le
  have e : 2 - t = 1 + √(1 - t) ^ 2 := by rw [hr2]; ring
  rw [e]
  generalize √(1 - t) = r at hr0 ⊢
  have := hr0.ne'
  field_simp
  ring

/-! ### (11): convexity of `U/s - 1.4α` in `α` on the third row -/

theorem dUs_mono_α {a b t : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (hab : a ≤ b) (hb : 4 * t < CfF b) :
    dUsF a t ≤ dUsF b t := by
  have hCab := Cf_anti ha hab
  unfold dUsF
  have hwb : 0 < CfF b - 4 * t := by linarith
  apply div_le_div₀ (by linarith) (by linarith)
    (mul_pos (by linarith) (Real.sqrt_pos.mpr hwb))
  exact mul_le_mul hCab (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _) (by linarith)

theorem Cf_gt_third {α t : ℝ} (ht : t ∈ Ico (2 / 5 : ℝ) (1 / 2)) (hα : α ∈ Icc (0 : ℝ) (1 / 2 - t)) :
    4 * t < CfF α := by
  unfold CfF
  have h1 : 0 ≤ (1 - 2 * α - 2 * t) * (3 + 2 * α - 2 * t) :=
    mul_nonneg (by linarith [hα.2]) (by linarith [hα.1, ht.2])
  nlinarith [mul_pos (by linarith [ht.1] : (0 : ℝ) < t) (by linarith [ht.2] : (0 : ℝ) < 1 - t)]

theorem Us_convex {t : ℝ} (ht : t ∈ Ico (2 / 5 : ℝ) (1 / 2)) :
    ConvexOn ℝ (Icc 0 (1 / 2 - t)) (fun α => UsF α t - 14 / 10 * α) := by
  have ht0 : 0 < t := by linarith [ht.1]
  have hd : ∀ α ∈ Icc (0 : ℝ) (1 / 2 - t),
      HasDerivAt (fun α => UsF α t - 14 / 10 * α) (dUsF α t - 14 / 10 * 1) α := by
    intro α hα
    have h1 : HasDerivAt (fun α => UsF α t) (dUsF α t) α := Us_deriv ht0 (Cf_gt_third ht hα)
    exact h1.sub ((hasDerivAt_id α).const_mul (14 / 10))
  apply MonotoneOn.convexOn_of_deriv (convex_Icc _ _)
  · exact fun α hα => (hd α hα).continuousAt.continuousWithinAt
  · rw [interior_Icc]
    exact fun α hα => (hd α (Ioo_subset_Icc_self hα)).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro a ha b hb hab
    rw [(hd a (Ioo_subset_Icc_self ha)).deriv, (hd b (Ioo_subset_Icc_self hb)).deriv]
    have := dUs_mono_α ht0 ha.1.le hab (Cf_gt_third ht (Ioo_subset_Icc_self hb))
    linarith

/-! ### (6): convexity of the derivative in `α` on the second row -/

section Product

variable {t : ℝ} (ht : t ∈ Icc (1 / 4 : ℝ) (2 / 5))
include ht

theorem w_pos {α : ℝ} (hα : α ∈ Icc (0 : ℝ) (1 / 10)) : 0 < CfF α - 4 * t := by
  have := Cf_ge hα
  linarith [ht.2]

omit ht in
theorem f1_convex : ConvexOn ℝ (Icc (0 : ℝ) (1 / 10)) (fun α : ℝ => 4 + 8 * α) :=
  ⟨convex_Icc _ _, fun x _ y _ a b _ _ hab => by
    simp only [smul_eq_mul]
    exact le_of_eq (by linear_combination (-4) * hab)⟩

omit ht in
theorem f2_deriv (α : ℝ) (hα : α ∈ Icc (0 : ℝ) (1 / 10)) :
    HasDerivAt (fun α => (CfF α)⁻¹)
      (-(-2 * (3 + 2 * α) + (1 - 2 * α) * 2) / CfF α ^ 2) α := by
  have hC := Cf_ge hα
  exact (hasDerivAt_Cf α).inv (by unfold CfF at hC; linarith)

omit ht in
theorem f2_convex : ConvexOn ℝ (Icc (0 : ℝ) (1 / 10)) (fun α => (CfF α)⁻¹) := by
  apply MonotoneOn.convexOn_of_deriv (convex_Icc _ _)
  · exact fun α hα => (f2_deriv α hα).continuousAt.continuousWithinAt
  · rw [interior_Icc]
    exact fun α hα => (f2_deriv α (Ioo_subset_Icc_self hα)).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro a ha b hb hab
    rw [(f2_deriv a (Ioo_subset_Icc_self ha)).deriv, (f2_deriv b (Ioo_subset_Icc_self hb)).deriv]
    have hCa := Cf_ge (Ioo_subset_Icc_self ha)
    have hCb := Cf_ge (Ioo_subset_Icc_self hb)
    have hCab := Cf_anti ha.1.le hab
    rw [show -(-2 * (3 + 2 * a) + (1 - 2 * a) * 2) = 4 + 8 * a by ring,
      show -(-2 * (3 + 2 * b) + (1 - 2 * b) * 2) = 4 + 8 * b by ring]
    apply div_le_div₀ (by linarith [hb.1]) (by linarith) (by positivity)
    exact pow_le_pow_left₀ (by linarith) hCab 2

theorem f3_deriv {α : ℝ} (hα : α ∈ Icc (0 : ℝ) (1 / 10)) :
    HasDerivAt (fun α => (√(CfF α - 4 * t))⁻¹)
      (-((-2 * (3 + 2 * α) + (1 - 2 * α) * 2) / (2 * √(CfF α - 4 * t))) /
        √(CfF α - 4 * t) ^ 2) α := by
  have hw := w_pos ht hα
  have h1 : HasDerivAt (fun x : ℝ => CfF x - 4 * t) (-2 * (3 + 2 * α) + (1 - 2 * α) * 2) α :=
    (hasDerivAt_Cf α).sub_const (4 * t)
  exact (h1.sqrt hw.ne').inv (Real.sqrt_pos.mpr hw).ne'

theorem f3_convex : ConvexOn ℝ (Icc (0 : ℝ) (1 / 10)) (fun α => (√(CfF α - 4 * t))⁻¹) := by
  apply MonotoneOn.convexOn_of_deriv (convex_Icc _ _)
  · exact fun α hα => (f3_deriv ht hα).continuousAt.continuousWithinAt
  · rw [interior_Icc]
    exact fun α hα => (f3_deriv ht (Ioo_subset_Icc_self hα)).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro a ha b hb hab
    rw [(f3_deriv ht (Ioo_subset_Icc_self ha)).deriv, (f3_deriv ht (Ioo_subset_Icc_self hb)).deriv]
    have hwa := w_pos ht (Ioo_subset_Icc_self ha)
    have hwb := w_pos ht (Ioo_subset_Icc_self hb)
    have hCab := Cf_anti ha.1.le hab
    have e : ∀ x w : ℝ, 0 < w → -((-2 * (3 + 2 * x) + (1 - 2 * x) * 2) / (2 * √w)) / √w ^ 2 =
        (4 + 8 * x) / (2 * √w * w) := by
      intro x w hw
      rw [Real.sq_sqrt hw.le]
      have := Real.sqrt_pos.mpr hw
      field_simp
      ring
    rw [e a _ hwa, e b _ hwb]
    have hs : √(CfF b - 4 * t) ≤ √(CfF a - 4 * t) := Real.sqrt_le_sqrt (by linarith)
    apply div_le_div₀ (by linarith [hb.1]) (by linarith) (by positivity)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hs (by norm_num)) (by linarith) hwb.le
      (by positivity)

theorem dUs_convex : ConvexOn ℝ (Icc (0 : ℝ) (1 / 10)) (fun α => dUsF α t) := by
  have hS : ∀ α ∈ Icc (0 : ℝ) (1 / 10), 0 < CfF α := fun α hα => by linarith [Cf_ge hα]
  have m1 : MonotoneOn (fun α : ℝ => 4 + 8 * α) (Icc (0 : ℝ) (1 / 10)) :=
    fun a _ b _ hab => by simp only; linarith
  have m2 : MonotoneOn (fun α => (CfF α)⁻¹) (Icc (0 : ℝ) (1 / 10)) := by
    intro a ha b hb hab
    exact inv_anti₀ (hS b hb) (Cf_anti ha.1 hab)
  have m3 : MonotoneOn (fun α => (√(CfF α - 4 * t))⁻¹) (Icc (0 : ℝ) (1 / 10)) := by
    intro a ha b hb hab
    exact inv_anti₀ (Real.sqrt_pos.mpr (w_pos ht hb))
      (Real.sqrt_le_sqrt (by linarith [Cf_anti ha.1 hab]))
  have p1 : ∀ ⦃α⦄, α ∈ Icc (0 : ℝ) (1 / 10) → 0 ≤ 4 + 8 * α := fun α hα => by linarith [hα.1]
  have p2 : ∀ ⦃α⦄, α ∈ Icc (0 : ℝ) (1 / 10) → 0 ≤ (CfF α)⁻¹ :=
    fun α hα => (inv_pos.mpr (hS α hα)).le
  have p3 : ∀ ⦃α⦄, α ∈ Icc (0 : ℝ) (1 / 10) → 0 ≤ (√(CfF α - 4 * t))⁻¹ :=
    fun α _ => inv_nonneg.mpr (Real.sqrt_nonneg _)
  have c12 := f1_convex.mul f2_convex p1 p2 (m1.monovaryOn m2)
  have m12 : MonotoneOn ((fun α : ℝ => 4 + 8 * α) * fun α => (CfF α)⁻¹) (Icc (0 : ℝ) (1 / 10)) := by
    intro a ha b hb hab
    simp only [Pi.mul_apply]
    exact mul_le_mul (m1 ha hb hab) (m2 ha hb hab) (p2 ha) (p1 hb)
  have p12 : ∀ ⦃α⦄, α ∈ Icc (0 : ℝ) (1 / 10) →
      0 ≤ ((fun α : ℝ => 4 + 8 * α) * fun α => (CfF α)⁻¹) α :=
    fun α hα => by simp only [Pi.mul_apply]; exact mul_nonneg (p1 hα) (p2 hα)
  have c123 := c12.mul (f3_convex ht) p12 p3 (m12.monovaryOn m3)
  refine c123.congr (fun α hα => ?_)
  simp only [Pi.mul_apply, dUsF]
  rw [div_eq_mul_inv, mul_inv]
  ring

end Product

end EqA
end Coverage
end FiveZones
