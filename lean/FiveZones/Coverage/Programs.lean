module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Identities used inside the interval programs (Appendix A.1) and the band coordinates (Appendix A.3)

The programs reduce an arctangent by three halvings `y ↦ y / (1 + √(1 + y²))`, use Machin's formula
for `π`, and compute `arcsin` through `arctan`. The band coordinates `(h, k)` divide by `2 (2 - h²)`,
`√(P² + J²)` and `√(b₀² + P² h²)`; these stay positive through `h = 0`.
-/

@[expose] public section

namespace FiveZones.Coverage.Programs

open Real

/-- One halving step stays inside `(-1, 1)`. -/
theorem abs_halve_lt_one (y : ℝ) : |y / (1 + √(1 + y ^ 2))| < 1 := by
  have hs0 : 0 ≤ √(1 + y ^ 2) := sqrt_nonneg _
  have h1s : 0 < 1 + √(1 + y ^ 2) := by linarith
  have hy : |y| ≤ √(1 + y ^ 2) := Real.abs_le_sqrt (by nlinarith)
  rw [abs_div, abs_of_pos h1s, div_lt_one h1s]
  linarith

/-- One halving step at least halves the absolute value. -/
theorem abs_halve_le_half (y : ℝ) : |y / (1 + √(1 + y ^ 2))| ≤ |y| / 2 := by
  have hs1 : 1 ≤ √(1 + y ^ 2) := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + y ^ 2 by nlinarith)
    rwa [Real.sqrt_one] at this
  have h1s : 0 < 1 + √(1 + y ^ 2) := by linarith
  rw [abs_div, abs_of_pos h1s]
  exact div_le_div_of_nonneg_left (abs_nonneg y) (by norm_num) (by linarith)

/-- The half-angle identity behind one halving step. -/
theorem arctan_eq_two_mul_arctan_halve (y : ℝ) :
    arctan y = 2 * arctan (y / (1 + √(1 + y ^ 2))) := by
  have hlt := abs_lt.mp (abs_halve_lt_one y)
  rw [two_mul_arctan hlt.1 hlt.2]
  congr 1
  set s := √(1 + y ^ 2) with hs_def
  have hs2 : s ^ 2 = 1 + y ^ 2 := sq_sqrt (by positivity)
  have hs0 : 0 ≤ s := sqrt_nonneg _
  have h1s : 0 < 1 + s := by linarith
  have hden : 1 - (y / (1 + s)) ^ 2 = 2 / (1 + s) := by
    field_simp
    linear_combination hs2
  rw [hden]
  field_simp

/-- Three halvings: `arctan x = 8 arctan (g (g (g x)))` with the reduced argument below `1/4` in
absolute value, for every real `x`. -/
theorem cov_arctan_reduction_proved (x : ℝ) :
    let g : ℝ → ℝ := fun y => y / (1 + √(1 + y ^ 2))
    arctan x = 8 * arctan (g (g (g x))) ∧ |g (g (g x))| < 1 / 4 := by
  intro g
  have hstep : ∀ y, arctan y = 2 * arctan (g y) := arctan_eq_two_mul_arctan_halve
  refine ⟨?_, ?_⟩
  · rw [hstep x, hstep (g x), hstep (g (g x))]
    ring
  · have h1 : |g x| < 1 := abs_halve_lt_one x
    have h2 : |g (g x)| ≤ |g x| / 2 := abs_halve_le_half (g x)
    have h3 : |g (g (g x))| ≤ |g (g x)| / 2 := abs_halve_le_half (g (g x))
    linarith

/-- Machin's formula in the form the programs use; both arguments are already at most `1/4`. -/
theorem cov_machin_proved :
    π = 16 * arctan (1 / 5) - 4 * arctan (1 / 239) ∧ |(1 : ℝ) / 5| ≤ 1 / 4 ∧
      |(1 : ℝ) / 239| ≤ 1 / 4 := by
  have hm := four_mul_arctan_inv_5_sub_arctan_inv_239
  simp only [one_div]
  refine ⟨by linarith, ?_, ?_⟩ <;> norm_num [abs_of_pos]

/-- `arcsin` through `arctan` on `(-1, 1)` (the programs use `0 ≤ x < 1`), and the value at `1`. -/
theorem cov_arcsin_arctan_proved :
    (∀ x : ℝ, -1 < x → x < 1 → arcsin x = arctan (x / √(1 - x ^ 2))) ∧ arcsin 1 = π / 2 :=
  ⟨fun _ h0 h1 => arcsin_eq_arctan ⟨h0, h1⟩, arcsin_one⟩

/-- The band coordinates: every denominator is positive for `h² < 2` and `0 ≤ k` (the text uses
`0 ≤ k ≤ 1`), in particular at `h = 0`. -/
theorem cov_band_denominators_proved (h k : ℝ) (hh : h ^ 2 < 2) (hk0 : 0 ≤ k) :
    let α := (1 - k ^ 2) * h ^ 2 / (2 * (2 - h ^ 2))
    let P := (1 + k * √(1 + 2 * α)) / 2
    let J := (1 - k ^ 2) * h / (2 * (2 - h ^ 2))
    let b₀ := 1 - (1 + k ^ 2) * h ^ 2 / 2
    0 < 2 * (2 - h ^ 2) ∧ 0 < P ^ 2 + J ^ 2 ∧ 0 < b₀ ^ 2 + P ^ 2 * h ^ 2 := by
  intro α P J b₀
  have hP : 1 / 2 ≤ P := by
    have : 0 ≤ k * √(1 + 2 * α) := mul_nonneg hk0 (sqrt_nonneg _)
    simp only [P]
    linarith
  refine ⟨by linarith, by nlinarith [sq_nonneg J], ?_⟩
  rcases eq_or_ne h 0 with rfl | hne
  · simp [b₀]
  · have : 0 < h ^ 2 := by positivity
    nlinarith [sq_nonneg b₀, mul_pos (by nlinarith : 0 < P ^ 2) this]

end FiveZones.Coverage.Programs
