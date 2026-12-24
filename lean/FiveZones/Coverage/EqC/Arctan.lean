/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Equal.Trig
public import Mathlib.Analysis.Convex.Deriv

/-! # Coverage EqC: `arctan (K₀)/s` on the interior branch (Section 4.3)

`f(s) = arctan (s/(1 - s²))` has derivative `(1 + s²)/(1 - s² + s⁴)`, which increases on
`[0, √0.5]`; so `f` is convex there with `f(0) = 0`, and the chord slope `f(s)/s` increases. At
`s = √0.5` it is `arctan √2/√0.5 ≤ 0.956/√0.5 < 1.353`. -/

@[expose] public section
noncomputable section
namespace FiveZones
namespace Coverage
namespace EqC

open Real Set

theorem hasDerivAt_atK {s : ℝ} (hs : 1 - s ^ 2 ≠ 0) :
    HasDerivAt (fun s => arctan (s / (1 - s ^ 2))) ((1 + s ^ 2) / (1 - s ^ 2 + s ^ 4)) s := by
  have h1 : HasDerivAt (fun s : ℝ => 1 - s ^ 2) (-(2 * s)) s :=
    ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_pow 2 s)).congr_deriv (by norm_num)
  have h3 := ((hasDerivAt_id' s).div h1 hs).arctan
  convert h3 using 1
  have hq : 0 < 1 - s ^ 2 + s ^ 4 := by nlinarith [sq_nonneg (s ^ 2 - 1 / 2)]
  have e : 1 + (s / (1 - s ^ 2)) ^ 2 = (1 - s ^ 2 + s ^ 4) / (1 - s ^ 2) ^ 2 := by
    field_simp; ring
  simp only [Pi.div_apply]
  rw [e]
  field_simp
  ring

theorem sq_le_half {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (√(1 / 2))) : s ^ 2 ≤ 1 / 2 := by
  have := pow_le_pow_left₀ hs.1 hs.2 2
  rwa [Real.sq_sqrt (by norm_num)] at this

theorem datK_mono :
    MonotoneOn (fun s => (1 + s ^ 2) / (1 - s ^ 2 + s ^ 4)) (Icc 0 (√(1 / 2))) := by
  intro a ha b hb hab
  have ha2 := sq_le_half ha
  have hb2 := sq_le_half hb
  have hab2 : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha.1 hab 2
  have hqa : 0 < 1 - a ^ 2 + a ^ 4 := by nlinarith [sq_nonneg (a ^ 2 - 1 / 2)]
  have hqb : 0 < 1 - b ^ 2 + b ^ 4 := by nlinarith [sq_nonneg (b ^ 2 - 1 / 2)]
  simp only
  rw [div_le_div_iff₀ hqa hqb]
  have e : (1 + b ^ 2) * (1 - a ^ 2 + a ^ 4) - (1 + a ^ 2) * (1 - b ^ 2 + b ^ 4) =
      (b ^ 2 - a ^ 2) * (2 - a ^ 2 - b ^ 2 - a ^ 2 * b ^ 2) := by ring
  have h0 : 0 ≤ a ^ 2 := sq_nonneg a
  have : 0 ≤ (b ^ 2 - a ^ 2) * (2 - a ^ 2 - b ^ 2 - a ^ 2 * b ^ 2) :=
    mul_nonneg (by linarith) (by nlinarith)
  linarith

theorem atK_convex : ConvexOn ℝ (Icc 0 (√(1 / 2))) (fun s => arctan (s / (1 - s ^ 2))) := by
  have hne : ∀ s ∈ Icc (0 : ℝ) (√(1 / 2)), 1 - s ^ 2 ≠ 0 := fun s hs =>
    (show (0 : ℝ) < 1 - s ^ 2 by linarith [sq_le_half hs]).ne'
  apply MonotoneOn.convexOn_of_deriv (convex_Icc _ _)
  · intro s hs; exact (hasDerivAt_atK (hne s hs)).continuousAt.continuousWithinAt
  · rw [interior_Icc]
    intro s hs
    exact (hasDerivAt_atK (hne s (Ioo_subset_Icc_self hs))).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro a ha b hb hab
    rw [(hasDerivAt_atK (hne a (Ioo_subset_Icc_self ha))).deriv,
      (hasDerivAt_atK (hne b (Ioo_subset_Icc_self hb))).deriv]
    exact datK_mono (Ioo_subset_Icc_self ha) (Ioo_subset_Icc_self hb) hab

theorem atK_div_mono :
    MonotoneOn (fun s => arctan (s / (1 - s ^ 2)) / s) (Ioc 0 (√(1 / 2))) := by
  intro a ha b hb hab
  have ha0 := ha.1
  have hb0 : 0 < b := ha0.trans_le hab
  have hbD : b ∈ Icc (0 : ℝ) (√(1 / 2)) := ⟨hb0.le, hb.2⟩
  have h0D : (0 : ℝ) ∈ Icc (0 : ℝ) (√(1 / 2)) := ⟨le_refl _, Real.sqrt_nonneg _⟩
  have hw1 : 0 ≤ a / b := by positivity
  have hw2 : 0 ≤ 1 - a / b := by rw [sub_nonneg, div_le_one hb0]; exact hab
  have key := atK_convex.2 hbD h0D hw1 hw2 (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, sub_zero, div_one, arctan_zero] at key
  rw [div_mul_cancel₀ a hb0.ne'] at key
  simp only
  rw [div_le_div_iff₀ ha0 hb0]
  calc arctan (a / (1 - a ^ 2)) * b ≤ a / b * arctan (b / (1 - b ^ 2)) * b :=
        mul_le_mul_of_nonneg_right key hb0.le
    _ = arctan (b / (1 - b ^ 2)) * a := by field_simp

/-- `arctan √2 ≤ 0.956`, from `√2 cos 0.956 ≤ sin 0.956` by the Taylor bounds. -/
theorem atK_at_half : arctan (√(1 / 2) / (1 - √(1 / 2) ^ 2)) ≤ 239 / 250 := by
  rw [Real.sq_sqrt (by norm_num)]
  have hsq : √(1 / 2 : ℝ) / (1 - 1 / 2) = 2 * √(1 / 2) := by ring
  rw [hsq]
  apply Equal.arctan_le_of (by norm_num) (by linarith [two_le_pi])
  have hc := Equal.cos_le8 (show (0 : ℝ) ≤ 239 / 250 by norm_num)
  have hs := Equal.sin_ge7 (show (0 : ℝ) ≤ 239 / 250 by norm_num)
  have hτ : 0 ≤ 2 * √(1 / 2 : ℝ) := by positivity
  have hτ2 : (2 * √(1 / 2 : ℝ)) ^ 2 = 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  calc 2 * √(1 / 2) * cos (239 / 250) ≤ 2 * √(1 / 2) *
        (1 - (239 / 250 : ℝ) ^ 2 / 2 + (239 / 250) ^ 4 / 24 - (239 / 250) ^ 6 / 720 +
          (239 / 250) ^ 8 / 40320) := mul_le_mul_of_nonneg_left hc hτ
    _ ≤ (239 / 250 : ℝ) - (239 / 250) ^ 3 / 6 + (239 / 250) ^ 5 / 120 - (239 / 250) ^ 7 / 5040 := by
        apply le_of_pow_le_pow_left₀ two_ne_zero (by norm_num)
        rw [mul_pow, hτ2]
        norm_num
    _ ≤ sin (239 / 250) := hs

theorem atK_div_lt {s : ℝ} (h1 : √(2 / 5) ≤ s) (h2 : s ≤ √(1 / 2)) :
    arctan (s / (1 - s ^ 2)) / s < 1353 / 1000 := by
  have hs0 : 0 < s := lt_of_lt_of_le (Real.sqrt_pos.2 (by norm_num)) h1
  have hh : 0 < √(1 / 2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hm := atK_div_mono ⟨hs0, h2⟩ ⟨hh, le_refl _⟩ h2
  simp only at hm
  have hv : arctan (√(1 / 2) / (1 - √(1 / 2) ^ 2)) / √(1 / 2) ≤ (239 / 250) / √(1 / 2) :=
    div_le_div_of_nonneg_right atK_at_half hh.le
  have hlt : (239 / 250 : ℝ) / √(1 / 2) < 1353 / 1000 := by
    rw [div_lt_iff₀ hh]
    have := (Real.lt_sqrt (by norm_num)).2
      (by norm_num : ((239 / 250 : ℝ) / (1353 / 1000)) ^ 2 < 1 / 2)
    calc (239 / 250 : ℝ) = 1353 / 1000 * ((239 / 250) / (1353 / 1000)) := by norm_num
      _ < 1353 / 1000 * √(1 / 2) := mul_lt_mul_of_pos_left this (by norm_num)
  linarith

/-- Section 4.3: the arctangent bound. -/
theorem cov_eq43_arctan_proved :
    (∀ s ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun s => arctan (s / (1 - s ^ 2))) ((1 + s ^ 2) / (1 - s ^ 2 + s ^ 4)) s) ∧
    MonotoneOn (fun s => (1 + s ^ 2) / (1 - s ^ 2 + s ^ 4)) (Icc 0 (√(1 / 2))) ∧
    MonotoneOn (fun s => arctan (s / (1 - s ^ 2)) / s) (Ioc 0 (√(1 / 2))) ∧
    ∀ s ∈ Icc (√(2 / 5)) (√(1 / 2)), arctan (s / (1 - s ^ 2)) / s < 1353 / 1000 :=
  ⟨fun _ hs => hasDerivAt_atK (show (0 : ℝ) < 1 - _ ^ 2 by nlinarith [hs.1, hs.2]).ne',
    datK_mono, atK_div_mono, fun _ hs => atK_div_lt hs.1 hs.2⟩

end EqC
end Coverage
end FiveZones
