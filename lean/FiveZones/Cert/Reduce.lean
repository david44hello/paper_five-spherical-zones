/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Real reductions behind the checker of A.4

* `wall_real`: `r + arctan z ≤ arcsin q` follows from `(sin r + z cos r)/√(1 + z²) ≤ q`, since
  `sin (r + arctan z) = (sin r + z cos r)/√(1 + z²)` and `r + arctan z ∈ (0, π/2]`.
* `dist_real`: the distinguished bound from `4033 ((63 sin r + cos r) M)² ≤ 3970 (63 y₀)²`, since
  `sin (r + arctan (1/63)) = (63 sin r + cos r)/√3970`.
* `total_real`: `π/2 < Σ arctan z_i + R` from a test at a lower corner `l ≤ z`, since
  `cos (Σ arctan z_i) √Π(1 + z_i²) = 1 - z₀z₁ - z₁z₂ - z₀z₂`. -/

@[expose] public section
namespace FiveZones.Cert

open Real Set

theorem sin_add_arctan (r z : ℝ) :
    sin (r + arctan z) = (sin r + z * cos r) / √(1 + z ^ 2) := by
  rw [sin_add, sin_arctan, cos_arctan]
  ring

theorem arctan_le_quarter {z : ℝ} (h : z ≤ 1) : arctan z ≤ π / 4 :=
  arctan_one ▸ arctan_mono h

/-- `r + arctan z` lies in `(-π/2, π/2]` for `0 < r < 3/4`, `0 ≤ z ≤ 1`. -/
theorem angle_mem {r z : ℝ} (hr0 : 0 < r) (hr1 : r < 3 / 4) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    r + arctan z ∈ Ioc (-(π / 2)) (π / 2) := by
  have h1 := arctan_nonneg.2 hz0
  have h2 := arctan_le_quarter hz1
  have h3 := pi_gt_three
  constructor <;> linarith

theorem wall_real {r z q : ℝ} (hr0 : 0 < r) (hr1 : r < 3 / 4) (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (h : (sin r + z * cos r) / √(1 + z ^ 2) ≤ q) : r + arctan z ≤ arcsin q := by
  rw [le_arcsin_iff_sin_le' (angle_mem hr0 hr1 hz0 hz1), sin_add_arctan]
  exact h

theorem sin_nonneg_small {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 3 / 4) : 0 ≤ sin r :=
  sin_nonneg_of_nonneg_of_le_pi hr0 (by linarith [pi_gt_three])

theorem cos_nonneg_small {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 3 / 4) : 0 ≤ cos r :=
  cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [pi_pos]) (by linarith [pi_gt_three])

theorem sqrt_one_add_inv63 : √(1 + (1 / 63 : ℝ) ^ 2) = √3970 / 63 := by
  rw [show (1 : ℝ) + (1 / 63) ^ 2 = 3970 / 63 ^ 2 by norm_num, Real.sqrt_div' _ (by norm_num),
    Real.sqrt_sq (by norm_num)]

theorem dist_real {r y0 M : ℝ} (hr0 : 0 < r) (hr1 : r < 3 / 4) (hy : 0 < y0) (hM : 0 < M)
    (h : 4033 * ((63 * sin r + cos r) * M) ^ 2 ≤ 3970 * (63 * y0) ^ 2) :
    r + arctan (1 / 63) ≤ arcsin (63 / √4033 * y0 / M) := by
  rw [le_arcsin_iff_sin_le' (angle_mem hr0 hr1 (by norm_num) (by norm_num)), sin_add_arctan,
    sqrt_one_add_inv63]
  have hA : 0 < √(3970 : ℝ) := by positivity
  have hB : 0 < √(4033 : ℝ) := by positivity
  have hA2 : √(3970 : ℝ) ^ 2 = 3970 := Real.sq_sqrt (by norm_num)
  have hB2 : √(4033 : ℝ) ^ 2 = 4033 := Real.sq_sqrt (by norm_num)
  have hp : 0 ≤ 63 * sin r + cos r := by
    have := sin_nonneg_small hr0.le hr1
    have := cos_nonneg_small hr0.le hr1
    linarith
  have key : (63 * sin r + cos r) * (√4033 * M) ≤ 63 * y0 * √3970 := by
    have h2 : ((63 * sin r + cos r) * (√4033 * M)) ^ 2 ≤ (63 * y0 * √3970) ^ 2 := by
      have e1 : ((63 * sin r + cos r) * (√4033 * M)) ^ 2 =
          4033 * ((63 * sin r + cos r) * M) ^ 2 := by
        calc ((63 * sin r + cos r) * (√4033 * M)) ^ 2
            = √(4033 : ℝ) ^ 2 * ((63 * sin r + cos r) * M) ^ 2 := by ring
          _ = 4033 * ((63 * sin r + cos r) * M) ^ 2 := by rw [hB2]
      have e2 : (63 * y0 * √3970) ^ 2 = 3970 * (63 * y0) ^ 2 := by
        calc (63 * y0 * √3970) ^ 2 = √(3970 : ℝ) ^ 2 * (63 * y0) ^ 2 := by ring
          _ = 3970 * (63 * y0) ^ 2 := by rw [hA2]
      rw [e1, e2]
      exact h
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h2
  have lhs : (sin r + 1 / 63 * cos r) / (√3970 / 63) = (63 * sin r + cos r) / √3970 := by
    field_simp
  have rhs : 63 / √4033 * y0 / M = 63 * y0 / (√4033 * M) := by
    field_simp
  rw [lhs, rhs, div_le_div_iff₀ hA (by positivity)]
  exact key

/-- `cos (arctan a + arctan b + arctan c) · √(1+a²) √(1+b²) √(1+c²) = 1 - ab - bc - ac`. -/
theorem cos_arctan3 (a b c : ℝ) :
    cos (arctan a + arctan b + arctan c) * (√(1 + a ^ 2) * √(1 + b ^ 2) * √(1 + c ^ 2)) =
      1 - a * b - b * c - a * c := by
  have ha : √(1 + a ^ 2) ≠ 0 := by positivity
  have hb : √(1 + b ^ 2) ≠ 0 := by positivity
  have hc : √(1 + c ^ 2) ≠ 0 := by positivity
  rw [cos_add, cos_add, sin_add]
  simp only [cos_arctan, sin_arctan]
  field_simp
  ring

theorem sqrt_one_add_sq_le {l z : ℝ} (hl : 0 ≤ l) (hz : l ≤ z) : √(1 + l ^ 2) ≤ √(1 + z ^ 2) :=
  Real.sqrt_le_sqrt (by nlinarith)

theorem total_real {z0 z1 z2 l0 l1 l2 R s : ℝ}
    (h0 : 0 ≤ l0) (h1 : 0 ≤ l1) (h2 : 0 ≤ l2) (hz0 : l0 ≤ z0) (hz1 : l1 ≤ z1) (hz2 : l2 ≤ z2)
    (hR0 : 0 < R) (hR1 : R < 3 / 2) (hs : s ≤ sin R) (hs0 : 0 ≤ s)
    (h : 1 - l0 * l1 - l1 * l2 - l0 * l2 ≤ 0 ∨
      (1 - l0 * l1 - l1 * l2 - l0 * l2) ^ 2 < s ^ 2 * ((1 + l0 ^ 2) * (1 + l1 ^ 2) * (1 + l2 ^ 2))) :
    π / 2 < arctan z0 + arctan z1 + arctan z2 + R := by
  obtain ⟨A, hAdef⟩ : ∃ A, A = arctan z0 + arctan z1 + arctan z2 := ⟨_, rfl⟩
  obtain ⟨D, hDdef⟩ : ∃ D, D = √(1 + z0 ^ 2) * √(1 + z1 ^ 2) * √(1 + z2 ^ 2) := ⟨_, rfl⟩
  obtain ⟨Dl, hDldef⟩ : ∃ Dl, Dl = √(1 + l0 ^ 2) * √(1 + l1 ^ 2) * √(1 + l2 ^ 2) := ⟨_, rfl⟩
  have hD : 0 < D := by rw [hDdef]; positivity
  have hDl : 0 ≤ Dl := by rw [hDldef]; positivity
  have hDlD : Dl ≤ D := by
    have e0 := sqrt_one_add_sq_le h0 hz0
    have e1 := sqrt_one_add_sq_le h1 hz1
    have e2 := sqrt_one_add_sq_le h2 hz2
    have p0 : 0 ≤ √(1 + l0 ^ 2) := Real.sqrt_nonneg _
    have p1 : 0 ≤ √(1 + l1 ^ 2) := Real.sqrt_nonneg _
    have p2 : 0 ≤ √(1 + l2 ^ 2) := Real.sqrt_nonneg _
    have q1 : 0 ≤ √(1 + z1 ^ 2) := Real.sqrt_nonneg _
    have q0 : 0 ≤ √(1 + z0 ^ 2) := Real.sqrt_nonneg _
    rw [hDldef, hDdef]
    calc √(1 + l0 ^ 2) * √(1 + l1 ^ 2) * √(1 + l2 ^ 2) ≤ √(1 + z0 ^ 2) * √(1 + z1 ^ 2) * √(1 + l2 ^ 2) := by
          apply mul_le_mul_of_nonneg_right _ p2
          exact mul_le_mul e0 e1 p1 q0
      _ ≤ √(1 + z0 ^ 2) * √(1 + z1 ^ 2) * √(1 + z2 ^ 2) :=
          mul_le_mul_of_nonneg_left e2 (mul_nonneg q0 q1)
  have hsinR : 0 < sin R := sin_pos_of_pos_of_lt_pi hR0 (by linarith [pi_gt_three])
  have hcos : cos A * D = 1 - z0 * z1 - z1 * z2 - z0 * z2 := by
    rw [hAdef, hDdef, cos_arctan3]
  have hnum : 1 - z0 * z1 - z1 * z2 - z0 * z2 ≤ 1 - l0 * l1 - l1 * l2 - l0 * l2 := by
    have a01 : l0 * l1 ≤ z0 * z1 := mul_le_mul hz0 hz1 h1 (h0.trans hz0)
    have a12 : l1 * l2 ≤ z1 * z2 := mul_le_mul hz1 hz2 h2 (h1.trans hz1)
    have a02 : l0 * l2 ≤ z0 * z2 := mul_le_mul hz0 hz2 h2 (h0.trans hz0)
    linarith
  have hlt : cos A * D < sin R * D := by
    rcases h with hneg | hsq
    · nlinarith
    · have hDl2 : Dl ^ 2 = (1 + l0 ^ 2) * (1 + l1 ^ 2) * (1 + l2 ^ 2) := by
        rw [hDldef, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
          Real.sq_sqrt (by positivity)]
      have hb : (1 - l0 * l1 - l1 * l2 - l0 * l2) < s * Dl := by
        have hsq' : (1 - l0 * l1 - l1 * l2 - l0 * l2) ^ 2 < (s * Dl) ^ 2 := by
          rw [mul_pow, hDl2]; exact hsq
        exact lt_of_abs_lt (abs_lt_of_sq_lt_sq hsq' (mul_nonneg hs0 hDl))
      have hc1 : s * Dl ≤ s * D := mul_le_mul_of_nonneg_left hDlD hs0
      have hc2 : s * D ≤ sin R * D := mul_le_mul_of_nonneg_right hs hD.le
      linarith
  have hcosR : cos A < sin R := lt_of_mul_lt_mul_right hlt hD.le
  by_contra hle
  have hle' : A ≤ π / 2 - R := by rw [hAdef]; linarith [not_lt.1 hle]
  have hA0 : 0 ≤ A := by
    have := arctan_nonneg.2 (h0.trans hz0)
    have := arctan_nonneg.2 (h1.trans hz1)
    have := arctan_nonneg.2 (h2.trans hz2)
    rw [hAdef]; linarith
  have := cos_le_cos_of_nonneg_of_le_pi hA0 (by linarith [pi_pos]) hle'
  rw [cos_pi_div_two_sub] at this
  linarith

end FiveZones.Cert
