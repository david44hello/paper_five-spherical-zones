/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Discussion.Common

/-! # Section 6, when two equal radii fail: the arithmetic of the exclusion

Pure real-number lemmas behind the weighted Cauchy–Schwarz exclusion of a ball of radius
`arctan (9/200)`. In coordinates scaled by `W = √(1 + (9/200)²)` the centre is
`(P, Y, Q₂, Q₃)` with `P² + Y² + Q₂² + Q₃² = W²`; the three wall readings are

* `1 + (9/200) g ≤ b P - H Y` (the distinguished wall `1`),
* `f₁ (1 + τ P) + 9/200 ≤ σ Q₂` and `f₂ (1 - τ P) + 9/200 ≤ σ (c Q₂ + s Q₃)` (the two horizontal
  walls, `c = cos A₂` small, `s = sin A₂`).

Squaring the last two and rotating gives `P² + Y² + m₁² + m₂² - 2 c W² ≤ W²`; Cauchy–Schwarz on the
first reading bounds `(1 + f₁² + f₂²) P² + Y²` from below, which contradicts it. Each step is a
separate lemma with a small context, so that no `nlinarith` call sees a large hypothesis set. -/

@[expose] public section
noncomputable section
namespace FiveZones
namespace Discussion

/-- `|q| ≤ 1.0011` from `q² ≤ 1 + (9/200)²`. -/
theorem xq_bounds {q : ℝ} (h : q ^ 2 ≤ 1 + (9 / 200) ^ 2) :
    -(10011 / 10000) ≤ q ∧ q ≤ 10011 / 10000 :=
  abs_le_of_sq_le_sq' (le_trans h (by norm_num)) (by norm_num)

theorem xm_nonneg {f q : ℝ} (hf : 0 ≤ f) (hf' : f ≤ 5479 / 10000) (hq : -(10011 / 10000) ≤ q) :
    0 ≤ f * (1 + q) + 9 / 200 := by
  have := mul_le_mul_of_nonneg_left hq hf
  linarith

theorem xm_nonneg' {f q : ℝ} (hf : 0 ≤ f) (hf' : f ≤ 5479 / 10000) (hq : q ≤ 10011 / 10000) :
    0 ≤ f * (1 - q) + 9 / 200 := by
  have := mul_le_mul_of_nonneg_left hq hf
  linarith

theorem sq_le_of_le_mul {m Q σ : ℝ} (hσ : σ ^ 2 = 1) (hm : 0 ≤ m) (h : m ≤ σ * Q) :
    m ^ 2 ≤ Q ^ 2 := by
  have h2 := pow_le_pow_left₀ hm h 2
  rwa [mul_pow, hσ, one_mul] at h2

/-- The rotation step: `c Q₂ + s Q₃` is nearly `Q₃` when `c = cos A₂` is small. -/
theorem rot_bound {Q2 Q3 cA sA N : ℝ} (hcA : 0 ≤ cA) (hcs : cA ^ 2 + sA ^ 2 = 1)
    (hN : Q2 ^ 2 + Q3 ^ 2 ≤ N) :
    (cA * Q2 + sA * Q3) ^ 2 - 2 * cA * N ≤ Q3 ^ 2 := by
  have hid : Q3 ^ 2 = (cA * Q2 + sA * Q3) ^ 2 - 2 * cA * (Q2 * (cA * Q2 + sA * Q3)) +
      cA ^ 2 * (Q2 ^ 2 + Q3 ^ 2) := by
    linear_combination (-Q3 ^ 2) * hcs
  have hrot : (cA * Q2 + sA * Q3) ^ 2 + (cA * Q3 - sA * Q2) ^ 2 = Q2 ^ 2 + Q3 ^ 2 := by
    linear_combination (Q2 ^ 2 + Q3 ^ 2) * hcs
  have hR : (cA * Q2 + sA * Q3) ^ 2 ≤ N := by linarith [sq_nonneg (cA * Q3 - sA * Q2)]
  have hQ2 : Q2 ^ 2 ≤ N := by linarith [sq_nonneg Q3]
  have hQR : Q2 * (cA * Q2 + sA * Q3) ≤ N := by
    linarith [sq_nonneg (Q2 - (cA * Q2 + sA * Q3))]
  have h3 : cA * (Q2 * (cA * Q2 + sA * Q3)) ≤ cA * N := mul_le_mul_of_nonneg_left hQR hcA
  have h4 : 0 ≤ cA ^ 2 * (Q2 ^ 2 + Q3 ^ 2) := by positivity
  linarith

theorem xQ_sum {P Y Q2 Q3 m1 m2 R c N : ℝ} (hA1 : m1 ^ 2 ≤ Q2 ^ 2) (hA2 : m2 ^ 2 ≤ R ^ 2)
    (hrot : R ^ 2 - c ≤ Q3 ^ 2) (hN : P ^ 2 + Y ^ 2 + Q2 ^ 2 + Q3 ^ 2 = N) :
    P ^ 2 + Y ^ 2 + m1 ^ 2 + m2 ^ 2 - c ≤ N := by
  linarith

/-- Two-variable weighted Cauchy–Schwarz. -/
theorem cs_weighted (k b H P Y : ℝ) :
    k * (b * P - H * Y) ^ 2 ≤ (k * P ^ 2 + Y ^ 2) * (b ^ 2 + H ^ 2 * k) := by
  linarith [sq_nonneg (k * H * P + b * Y)]

theorem xF_bound {f1 f2 : ℝ} (hf1 : 5476 / 10000 ≤ f1) (hf2 : 5476 / 10000 ≤ f2) :
    159973 / 100000 ≤ 1 + (f1 ^ 2 + f2 ^ 2) := by
  have a1 := pow_le_pow_left₀ (by norm_num) hf1 2
  have a2 := pow_le_pow_left₀ (by norm_num) hf2 2
  linarith

/-- The Cauchy–Schwarz lower bound `(1 + F) P² + Y² ≥ 0.3023`. -/
theorem xS_bound {P Y b H F : ℝ} (hb : 3 / 2 ≤ b) (hb' : b ≤ 1501 / 1000) (hH : H ^ 2 = 5 / 2)
    (hF : 159973 / 100000 ≤ 1 + F) (hK : 1087138 / 1000000 ≤ b * P - H * Y) :
    3023 / 10000 ≤ (1 + F) * P ^ 2 + Y ^ 2 := by
  have hCS := cs_weighted (1 + F) b H P Y
  obtain ⟨S, hS⟩ : ∃ S, (1 + F) * P ^ 2 + Y ^ 2 = S := ⟨_, rfl⟩
  obtain ⟨K, hKd⟩ : ∃ K, b * P - H * Y = K := ⟨_, rfl⟩
  rw [hS, hKd] at hCS
  rw [hKd] at hK
  rw [hS]
  have hK2 : (1087138 / 1000000 : ℝ) ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (by norm_num) hK 2
  have hb2 : b ^ 2 ≤ (1501 / 1000 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hb' 2
  have hS0 : 0 ≤ S := by
    rw [← hS]; exact add_nonneg (mul_nonneg (by linarith) (sq_nonneg P)) (sq_nonneg Y)
  have hD : b ^ 2 + H ^ 2 * (1 + F) ≤ 2253001 / 1000000 + 5 / 2 * (1 + F) := by
    rw [hH]; linarith
  have h1 := mul_le_mul_of_nonneg_left hK2 (by linarith : (0 : ℝ) ≤ 1 + F)
  have h2 := mul_le_mul_of_nonneg_left hD hS0
  by_contra hc
  rw [not_le] at hc
  have h3 := mul_lt_mul_of_pos_right hc
    (by linarith : (0 : ℝ) < 2253001 / 1000000 + 5 / 2 * (1 + F))
  linarith

/-- The cross term `2 q (f₁ (f₁ + ρ) - f₂ (f₂ + ρ))` is tiny. -/
theorem x_cross {q f1 f2 : ℝ} (hq : -(10011 / 10000) ≤ q ∧ q ≤ 10011 / 10000)
    (hf1 : 5476 / 10000 ≤ f1) (hf1' : f1 ≤ 5479 / 10000)
    (hf2 : 5476 / 10000 ≤ f2) (hf2' : f2 ≤ 5479 / 10000) :
    -(687 / 1000000) ≤ 2 * q * (f1 * (f1 + 9 / 200) - f2 * (f2 + 9 / 200)) := by
  have a1 : f1 ^ 2 ≤ (5479 / 10000) ^ 2 := pow_le_pow_left₀ (by linarith) hf1' 2
  have a2 : (5476 / 10000) ^ 2 ≤ f2 ^ 2 := pow_le_pow_left₀ (by norm_num) hf2 2
  have a3 : f2 ^ 2 ≤ (5479 / 10000) ^ 2 := pow_le_pow_left₀ (by linarith) hf2' 2
  have a4 : (5476 / 10000) ^ 2 ≤ f1 ^ 2 := pow_le_pow_left₀ (by norm_num) hf1 2
  obtain ⟨D, hD⟩ : ∃ D, f1 * (f1 + 9 / 200) - f2 * (f2 + 9 / 200) = D := ⟨_, rfl⟩
  have hD1 : D ≤ 343 / 1000000 := by rw [← hD]; linarith
  have hD2 : -(343 / 1000000) ≤ D := by rw [← hD]; linarith
  rw [hD]
  have m1 := mul_nonneg (by linarith : (0 : ℝ) ≤ q + 10011 / 10000)
    (by linarith : (0 : ℝ) ≤ D + 343 / 1000000)
  have m2 := mul_nonneg (by linarith : (0 : ℝ) ≤ 10011 / 10000 - q)
    (by linarith : (0 : ℝ) ≤ 343 / 1000000 - D)
  linarith

/-- The final contradiction of the exclusion. -/
theorem x_final {P Y q f1 f2 cA : ℝ} (hq2 : q ^ 2 = P ^ 2)
    (hq : -(10011 / 10000) ≤ q ∧ q ≤ 10011 / 10000)
    (hf1 : 5476 / 10000 ≤ f1) (hf1' : f1 ≤ 5479 / 10000)
    (hf2 : 5476 / 10000 ≤ f2) (hf2' : f2 ≤ 5479 / 10000) (hcA : cA ≤ 1 / 10000)
    (hS : 3023 / 10000 ≤ (1 + (f1 ^ 2 + f2 ^ 2)) * P ^ 2 + Y ^ 2)
    (hQ : P ^ 2 + Y ^ 2 + (f1 * (1 + q) + 9 / 200) ^ 2 + (f2 * (1 - q) + 9 / 200) ^ 2
      - 2 * cA * (1 + (9 / 200) ^ 2) ≤ 1 + (9 / 200) ^ 2) : False := by
  have hD := x_cross hq hf1 hf1' hf2 hf2'
  have e1 : f1 ^ 2 * q ^ 2 = f1 ^ 2 * P ^ 2 := by rw [hq2]
  have e2 : f2 ^ 2 * q ^ 2 = f2 ^ 2 * P ^ 2 := by rw [hq2]
  have s1 : (5926 / 10000 : ℝ) ^ 2 ≤ (f1 + 9 / 200) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 2
  have s2 : (5926 / 10000 : ℝ) ^ 2 ≤ (f2 + 9 / 200) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 2
  linarith

end Discussion
end FiveZones
