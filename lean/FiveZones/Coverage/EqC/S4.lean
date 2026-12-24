/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Coverage EqC: inequality (S4) of Section 4.3

With `E = s²/(1 - s²)` and `K₀ = s/(1 - s²)`, the gap of (S4) is affine in `α`. At `α = 0` it is
`s(1 - s)(1 - s² - s³)/(1 - s²)³`, and at `α = 1/10`, times `20(1 - s²)³/(1 - s)`, it is
`22s(1 - s² - s³) - (1 + s)(1 + (1 - s²)²)`. On `[√0.4, √0.5]` both are nonnegative. -/

@[expose] public section
noncomputable section
namespace FiveZones
namespace Coverage
namespace EqC

open Real Set

/-- `E = s²/(1 - s²)`. -/
def sE (s : ℝ) : ℝ := s ^ 2 / (1 - s ^ 2)
/-- `K₀ = s/(1 - s²)`. -/
def sK (s : ℝ) : ℝ := s / (1 - s ^ 2)
/-- The right side of (S4) minus its left side... the gap `(1 + α)(1 + K₀²)K₀ - H₁`. -/
def sgap (α s : ℝ) : ℝ :=
  (1 + α) * (1 + sK s ^ 2) * sK s -
    (sK s ^ 2 * (1 + sE s) + α / 2 * ((1 + sE s) ^ 2 + 1 + 2 * sK s ^ 2 * (1 + sE s)))

/-- The reduced left side `22 s (1 - s² - s³)`. -/
def sL (s : ℝ) : ℝ := 22 * s * (1 - s ^ 2 - s ^ 3)

theorem sK_eq {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : sK s = √(sE s * (1 + sE s)) := by
  have hD : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  have e : sE s * (1 + sE s) = sK s ^ 2 := by
    unfold sE sK; field_simp; ring
  rw [e, Real.sqrt_sq]
  unfold sK; exact div_nonneg hs.1.le hD.le

theorem sgap_zero_mul {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    sgap 0 s * (1 - s ^ 2) ^ 3 = s * (1 - s) * (1 - s ^ 2 - s ^ 3) := by
  have hD : (1 - s ^ 2) ≠ 0 := by nlinarith [hs.1, hs.2]
  unfold sgap sK sE; field_simp; ring

theorem sgap_zero_iff {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    0 ≤ sgap 0 s ↔ 0 ≤ 1 - s ^ 2 - s ^ 3 := by
  have hD : 0 < (1 - s ^ 2) ^ 3 := by have : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
                                      positivity
  have hs1 : 0 < s * (1 - s) := mul_pos hs.1 (by linarith [hs.2])
  have e := sgap_zero_mul hs
  constructor
  · intro h
    have : 0 ≤ s * (1 - s) * (1 - s ^ 2 - s ^ 3) := by rw [← e]; positivity
    by_contra hneg
    replace hneg := not_le.mp hneg
    have := mul_neg_of_pos_of_neg hs1 hneg
    linarith
  · intro h
    by_contra hneg
    replace hneg := not_le.mp hneg
    have h1 : sgap 0 s * (1 - s ^ 2) ^ 3 < 0 := mul_neg_of_neg_of_pos hneg hD
    have h2 : 0 ≤ s * (1 - s) * (1 - s ^ 2 - s ^ 3) := mul_nonneg hs1.le h
    linarith

theorem sgap_tenth_mul {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    sgap (1 / 10) s * (20 * (1 - s ^ 2) ^ 3 / (1 - s)) =
      22 * s * (1 - s ^ 2 - s ^ 3) - (1 + s) * (1 + (1 - s ^ 2) ^ 2) := by
  have hD : (1 - s ^ 2) ≠ 0 := by nlinarith [hs.1, hs.2]
  have h1 : (1 - s) ≠ 0 := by linarith [hs.2]
  unfold sgap sK sE; field_simp; ring

theorem sgap_affine (α s : ℝ) :
    sgap α s = (1 - 10 * α) * sgap 0 s + 10 * α * sgap (1 / 10) s := by
  unfold sgap; ring

/-- The bounds of `s` on `[√0.4, √0.5]`. -/
theorem s_bounds {s : ℝ} (h1 : √(2 / 5) ≤ s) (h2 : s ≤ √(1 / 2)) :
    0 < s ∧ 2 / 5 ≤ s ^ 2 ∧ s ^ 2 ≤ 1 / 2 ∧ s < 7072 / 10000 := by
  have hs0 : 0 < s := lt_of_lt_of_le (Real.sqrt_pos.2 (by norm_num)) h1
  have hlo : 2 / 5 ≤ s ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rwa [Real.sq_sqrt (by norm_num)] at this
  have hhi : s ^ 2 ≤ 1 / 2 := by
    have := pow_le_pow_left₀ hs0.le h2 2
    rwa [Real.sq_sqrt (by norm_num)] at this
  exact ⟨hs0, hlo, hhi, by nlinarith⟩

/-- `L(a) - L(b) = 22 (b - a) [(a² + ab + b²) + (a + b)(a² + b²) - 1]`. -/
theorem sL_sub (a b : ℝ) :
    sL a - sL b = 22 * (b - a) * ((a ^ 2 + a * b + b ^ 2) + (a + b) * (a ^ 2 + b ^ 2) - 1) := by
  unfold sL; ring

theorem sL_anti_of {a b : ℝ} (ha : 0 ≤ a) (ha2 : 2 / 5 ≤ a ^ 2) (hab : a ≤ b) : sL b ≤ sL a := by
  have hb : 0 ≤ b := ha.trans hab
  have hab2 : a ^ 2 ≤ a * b := by nlinarith
  have hb2 : a ^ 2 ≤ b ^ 2 := by nlinarith
  have hsum : 0 ≤ (a + b) * (a ^ 2 + b ^ 2) := by positivity
  have := sL_sub a b
  have hbr : 0 ≤ (a ^ 2 + a * b + b ^ 2) + (a + b) * (a ^ 2 + b ^ 2) - 1 := by linarith
  have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 22) (sub_nonneg.2 hab)) hbr
  linarith

theorem sL_anti : AntitoneOn sL (Icc (√(2 / 5)) (√(1 / 2))) := by
  intro a ha b hb hab
  obtain ⟨ha0, ha2, -, -⟩ := s_bounds ha.1 ha.2
  exact sL_anti_of ha0.le ha2 hab

theorem low_part {s : ℝ} (h1 : √(2 / 5) ≤ s) (h2 : s ≤ 70 / 100) :
    257 / 100 < sL s ∧ (1 + s) * (1 + (1 - s ^ 2) ^ 2) < 233 / 100 := by
  have h2' : s ≤ √(1 / 2) := by
    refine h2.trans ?_
    exact (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  obtain ⟨hs0, hlo, hhi, -⟩ := s_bounds h1 h2'
  refine ⟨?_, ?_⟩
  · have := sL_anti_of hs0.le hlo h2
    have hv : sL (70 / 100) = 22 * (70 / 100) * (1 - (70 / 100) ^ 2 - (70 / 100) ^ 3) := rfl
    norm_num at hv
    linarith
  · have hq0 : 0 ≤ 1 - s ^ 2 := by linarith
    have hq : (1 - s ^ 2) ^ 2 ≤ 36 / 100 := by nlinarith
    have : (1 + s) * (1 + (1 - s ^ 2) ^ 2) ≤ (17 / 10) * (136 / 100) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
    linarith

theorem high_part {s : ℝ} (h1 : 70 / 100 ≤ s) (h2 : s ≤ √(1 / 2)) :
    227 / 100 < sL s ∧ (1 + s) * (1 + (1 - s ^ 2) ^ 2) < 216 / 100 := by
  have h1' : √(2 / 5) ≤ s := by
    refine le_trans ?_ h1
    exact (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  obtain ⟨hs0, hlo, hhi, hs7⟩ := s_bounds h1' h2
  refine ⟨?_, ?_⟩
  · have := sL_anti_of hs0.le hlo hs7.le
    have hv : sL (7072 / 10000) = 22 * (7072 / 10000) * (1 - (7072 / 10000) ^ 2 - (7072 / 10000) ^ 3) :=
      rfl
    norm_num at hv
    linarith
  · have hq0 : 0 ≤ 1 - s ^ 2 := by linarith
    have hs2 : 49 / 100 ≤ s ^ 2 := by nlinarith
    have hq : (1 - s ^ 2) ^ 2 ≤ 2601 / 10000 := by nlinarith
    have : (1 + s) * (1 + (1 - s ^ 2) ^ 2) ≤ (17072 / 10000) * (12601 / 10000) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
    linarith

theorem both_parts {s : ℝ} (h1 : √(2 / 5) ≤ s) (h2 : s ≤ √(1 / 2)) :
    0 ≤ 1 - s ^ 2 - s ^ 3 ∧ (1 + s) * (1 + (1 - s ^ 2) ^ 2) ≤ 22 * s * (1 - s ^ 2 - s ^ 3) := by
  obtain ⟨hs0, hlo, hhi, hs7⟩ := s_bounds h1 h2
  refine ⟨?_, ?_⟩
  · have : s ^ 3 ≤ (7072 / 10000) * (1 / 2) := by
      rw [pow_succ]; exact mul_le_mul hhi hs7.le hs0.le (by norm_num) |>.trans_eq' (by ring) |>.trans
        (by nlinarith)
    linarith
  · rcases le_total s (70 / 100) with h | h
    · have := low_part h1 h; unfold sL at this; linarith
    · have := high_part h h2; unfold sL at this; linarith

/-- (S4) on `[√0.4, √0.5] × [0, 1/10]`. -/
theorem sgap_nonneg {s α : ℝ} (h1 : √(2 / 5) ≤ s) (h2 : s ≤ √(1 / 2)) (ha0 : 0 ≤ α)
    (ha1 : α ≤ 1 / 10) : 0 ≤ sgap α s := by
  obtain ⟨hs0, hlo, hhi, hs7⟩ := s_bounds h1 h2
  have hs : s ∈ Ioo (0 : ℝ) 1 := ⟨hs0, by linarith⟩
  obtain ⟨hp, hq⟩ := both_parts h1 h2
  have g0 : 0 ≤ sgap 0 s := (sgap_zero_iff hs).2 hp
  have hX : 0 < 20 * (1 - s ^ 2) ^ 3 / (1 - s) := by
    have : 0 < 1 - s ^ 2 := by linarith
    have : 0 < 1 - s := by linarith
    positivity
  have g1 : 0 ≤ sgap (1 / 10) s := by
    have e := sgap_tenth_mul hs
    by_contra hneg
    replace hneg := not_le.mp hneg
    have := mul_neg_of_neg_of_pos hneg hX
    linarith
  rw [sgap_affine]
  have : 0 ≤ 1 - 10 * α := by linarith
  positivity

/-- Section 4.3, (S4). -/
theorem cov_eq43_S4_proved :
    let E : ℝ → ℝ := fun s => s ^ 2 / (1 - s ^ 2)
    let K₀ : ℝ → ℝ := fun s => s / (1 - s ^ 2)
    let gap : ℝ → ℝ → ℝ := fun α s =>
      (1 + α) * (1 + K₀ s ^ 2) * K₀ s -
        (K₀ s ^ 2 * (1 + E s) + α / 2 * ((1 + E s) ^ 2 + 1 + 2 * K₀ s ^ 2 * (1 + E s)))
    (∀ s ∈ Ioo (0 : ℝ) 1, K₀ s = √(E s * (1 + E s))) ∧
    (∀ s ∈ Icc (√(2 / 5)) (√(1 / 2)), ∀ α ∈ Icc (0 : ℝ) (1 / 10), 0 ≤ gap α s) ∧
    (∀ s ∈ Ioo (0 : ℝ) 1, (0 ≤ gap 0 s ↔ 0 ≤ 1 - s ^ 2 - s ^ 3)) ∧
    (∀ s ∈ Ioo (0 : ℝ) 1, gap (1 / 10) s * (20 * (1 - s ^ 2) ^ 3 / (1 - s)) =
      22 * s * (1 - s ^ 2 - s ^ 3) - (1 + s) * (1 + (1 - s ^ 2) ^ 2)) ∧
    (∀ s ∈ Icc (√(2 / 5)) (√(1 / 2)), 0 ≤ 1 - s ^ 2 - s ^ 3 ∧
      (1 + s) * (1 + (1 - s ^ 2) ^ 2) ≤ 22 * s * (1 - s ^ 2 - s ^ 3)) ∧
    AntitoneOn (fun s => 22 * s * (1 - s ^ 2 - s ^ 3)) (Icc (√(2 / 5)) (√(1 / 2))) ∧
    (∀ s ∈ Icc (√(2 / 5)) (70 / 100), 257 / 100 < 22 * s * (1 - s ^ 2 - s ^ 3) ∧
      (1 + s) * (1 + (1 - s ^ 2) ^ 2) < 233 / 100) ∧
    (∀ s ∈ Icc (70 / 100) (√(1 / 2)), 227 / 100 < 22 * s * (1 - s ^ 2 - s ^ 3) ∧
      (1 + s) * (1 + (1 - s ^ 2) ^ 2) < 216 / 100) :=
  ⟨fun _ hs => sK_eq hs, fun _ hs _ ha => sgap_nonneg hs.1 hs.2 ha.1 ha.2,
    fun _ hs => sgap_zero_iff hs, fun _ hs => sgap_tenth_mul hs,
    fun _ hs => both_parts hs.1 hs.2, sL_anti, fun _ hs => low_part hs.1 hs.2,
    fun _ hs => high_part hs.1 hs.2⟩

end EqC
end Coverage
end FiveZones
