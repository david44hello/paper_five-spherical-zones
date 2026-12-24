/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Cert.Checker
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Real soundness of the rational enclosures

* `sinLo_le`, `le_sinUp`: `sinLo x ≤ sin x ≤ sinUp x` for rational `0 ≤ x ≤ 2`;
* `cosLo_le`, `le_cosUp`: `cosLo x ≤ cos x ≤ cosUp x` for rational `0 ≤ x ≤ 1`;
* `piLo_lt`, `lt_piHi`: `piLo < π < piHi`;
* `minLin_le`: `minLin a lo hi ≤ a x` for `lo ≤ x ≤ hi`.

The Taylor series of `sin` and `cos` are alternating with decreasing terms on these ranges, so even
partial sums are lower bounds and odd partial sums upper bounds
(`Antitone.alternating_series_le_tendsto`, `Antitone.tendsto_le_alternating_series`). -/

@[expose] public section
namespace FiveZones.Cert

open Real Finset

theorem roundDown_le (x : ℚ) : roundDown x ≤ x := by
  unfold roundDown
  rw [div_le_iff₀ (by norm_num [scale])]
  exact Int.floor_le _

theorem le_roundUp (x : ℚ) : x ≤ roundUp x := by
  unfold roundUp
  rw [le_div_iff₀ (by norm_num [scale])]
  exact Int.le_ceil _

theorem sinPart_cast (x : ℚ) (n : ℕ) :
    ((sinPart x n : ℚ) : ℝ) =
      ∑ k ∈ range n, (-1 : ℝ) ^ k * ((x : ℝ) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) := by
  induction n with
  | zero => simp [sinPart]
  | succ n ih =>
    rw [sum_range_succ, ← ih]
    simp only [sinPart]
    push_cast
    ring

theorem cosPart_cast (x : ℚ) (n : ℕ) :
    ((cosPart x n : ℚ) : ℝ) =
      ∑ k ∈ range n, (-1 : ℝ) ^ k * ((x : ℝ) ^ (2 * k) / ((2 * k).factorial : ℝ)) := by
  induction n with
  | zero => simp [cosPart]
  | succ n ih =>
    rw [sum_range_succ, ← ih]
    simp only [cosPart]
    push_cast
    ring

/-- `x^(m+2)/(m+2)! ≤ x^m/m!` when `x² ≤ (m+1)(m+2)`. -/
theorem term_step {x : ℝ} (m : ℕ) (h0 : 0 ≤ x) (hx : x ^ 2 ≤ ((m : ℝ) + 1) * ((m : ℝ) + 2)) :
    x ^ (m + 2) / ((m + 2).factorial : ℝ) ≤ x ^ m / (m.factorial : ℝ) := by
  have hf : ((m + 2).factorial : ℝ) = ((m : ℝ) + 2) * ((m : ℝ) + 1) * (m.factorial : ℝ) := by
    rw [show m + 2 = (m + 1) + 1 from rfl, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    ring
  have hm : (0 : ℝ) < (m.factorial : ℝ) := by positivity
  have hp : 0 ≤ x ^ m * (m.factorial : ℝ) := by positivity
  rw [hf, pow_add, div_le_div_iff₀ (by positivity) hm]
  have := mul_le_mul_of_nonneg_left hx hp
  nlinarith

theorem sin_terms_anti {x : ℝ} (h0 : 0 ≤ x) (h2 : x ≤ 2) :
    Antitone (fun n : ℕ => x ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)) := by
  refine antitone_nat_of_succ_le fun n => ?_
  have e : 2 * (n + 1) + 1 = (2 * n + 1) + 2 := by ring
  simp only [e]
  apply term_step _ h0
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  push_cast
  nlinarith

theorem cos_terms_anti {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    Antitone (fun n : ℕ => x ^ (2 * n) / ((2 * n).factorial : ℝ)) := by
  refine antitone_nat_of_succ_le fun n => ?_
  have e : 2 * (n + 1) = 2 * n + 2 := by ring
  simp only [e]
  apply term_step _ h0
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  push_cast
  nlinarith

theorem alt_bounds {f : ℕ → ℝ} {l : ℝ} (hs : HasSum (fun n => (-1) ^ n * f n) l)
    (hf : Antitone f) (k : ℕ) :
    ∑ i ∈ range (2 * k), (-1) ^ i * f i ≤ l ∧ l ≤ ∑ i ∈ range (2 * k + 1), (-1) ^ i * f i :=
  ⟨hf.alternating_series_le_tendsto hs.tendsto_sum_nat k,
    hf.tendsto_le_alternating_series hs.tendsto_sum_nat k⟩

theorem sin_bounds {x : ℝ} (h0 : 0 ≤ x) (h2 : x ≤ 2) (k : ℕ) :
    ∑ i ∈ range (2 * k), (-1) ^ i * (x ^ (2 * i + 1) / ((2 * i + 1).factorial : ℝ)) ≤ sin x ∧
    sin x ≤ ∑ i ∈ range (2 * k + 1), (-1) ^ i * (x ^ (2 * i + 1) / ((2 * i + 1).factorial : ℝ)) := by
  have hs := Real.hasSum_sin x
  simp only [mul_div_assoc] at hs
  exact alt_bounds hs (sin_terms_anti h0 h2) k

theorem cos_bounds {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (k : ℕ) :
    ∑ i ∈ range (2 * k), (-1) ^ i * (x ^ (2 * i) / ((2 * i).factorial : ℝ)) ≤ cos x ∧
    cos x ≤ ∑ i ∈ range (2 * k + 1), (-1) ^ i * (x ^ (2 * i) / ((2 * i).factorial : ℝ)) := by
  have hs := Real.hasSum_cos x
  simp only [mul_div_assoc] at hs
  exact alt_bounds hs (cos_terms_anti h0 h1) k

theorem sinLo_le {q : ℚ} (h0 : 0 ≤ q) (h2 : q ≤ 2) : (sinLo q : ℝ) ≤ sin q := by
  have hq0 : (0 : ℝ) ≤ q := by exact_mod_cast h0
  have hq2 : (q : ℝ) ≤ 2 := by exact_mod_cast h2
  calc (sinLo q : ℝ) ≤ (sinPart q 8 : ℝ) := by exact_mod_cast roundDown_le _
    _ = _ := sinPart_cast q 8
    _ ≤ sin q := (sin_bounds hq0 hq2 4).1

theorem le_sinUp {q : ℚ} (h0 : 0 ≤ q) (h2 : q ≤ 2) : sin q ≤ (sinUp q : ℝ) := by
  have hq0 : (0 : ℝ) ≤ q := by exact_mod_cast h0
  have hq2 : (q : ℝ) ≤ 2 := by exact_mod_cast h2
  calc sin q ≤ _ := (sin_bounds hq0 hq2 4).2
    _ = (sinPart q 9 : ℝ) := (sinPart_cast q 9).symm
    _ ≤ (sinUp q : ℝ) := by exact_mod_cast le_roundUp _

theorem cosLo_le {q : ℚ} (h0 : 0 ≤ q) (h1 : q ≤ 1) : (cosLo q : ℝ) ≤ cos q := by
  have hq0 : (0 : ℝ) ≤ q := by exact_mod_cast h0
  have hq1 : (q : ℝ) ≤ 1 := by exact_mod_cast h1
  calc (cosLo q : ℝ) ≤ (cosPart q 10 : ℝ) := by exact_mod_cast roundDown_le _
    _ = _ := cosPart_cast q 10
    _ ≤ cos q := (cos_bounds hq0 hq1 5).1

theorem le_cosUp {q : ℚ} (h0 : 0 ≤ q) (h1 : q ≤ 1) : cos q ≤ (cosUp q : ℝ) := by
  have hq0 : (0 : ℝ) ≤ q := by exact_mod_cast h0
  have hq1 : (q : ℝ) ≤ 1 := by exact_mod_cast h1
  calc cos q ≤ _ := (cos_bounds hq0 hq1 4).2
    _ = (cosPart q 9 : ℝ) := (cosPart_cast q 9).symm
    _ ≤ (cosUp q : ℝ) := by exact_mod_cast le_roundUp _

theorem piLo_lt : (piLo : ℝ) < π := by
  have h := pi_gt_d20
  unfold piLo
  push_cast
  norm_num at h ⊢
  linarith

theorem lt_piHi : π < (piHi : ℝ) := by
  have h := pi_lt_d20
  unfold piHi
  push_cast
  norm_num at h ⊢
  linarith

theorem minLin_le {a lo hi : ℚ} {x : ℝ} (h1 : (lo : ℝ) ≤ x) (h2 : x ≤ hi) :
    ((minLin a lo hi : ℚ) : ℝ) ≤ a * x := by
  unfold minLin
  split_ifs with ha
  · have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
    push_cast
    exact mul_le_mul_of_nonneg_left h1 ha'
  · have ha' : (a : ℝ) ≤ 0 := by exact_mod_cast (le_of_lt (not_le.1 ha))
    push_cast
    exact mul_le_mul_of_nonpos_left h2 ha'

end FiveZones.Cert
