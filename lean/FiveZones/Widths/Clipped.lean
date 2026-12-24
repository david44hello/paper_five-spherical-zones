/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Widths.Trig

/-! # Section 3.1, clipped branch

On the clipped branch of (2.2), with `e = 1 - 2a`, `C = e (4 - e)`, the squared cotangents of the
two distinguished half-widths and `1 + κ` have the closed forms
`k₁² = (e - t)(e - 4a²t)/(a² t D)`, `k₂² = 4t/D`, `1 + κ = 4(1 - t)(e - t)/D`, with `D = C - 4t`
kept as an atom (`field_simp` normalizes `C - 4 * t` and then misses the hypothesis `C - 4 * t ≠ 0`).
In the paper's variables `u = t/(e - t)`, `P = 1 - e(1 + u)/4`, `g = √(1 + e(1 + b₀)u)`,
`r = √(1 + b₀ u)`, `q = √e`, `b₀ = 1 - e = 2a`, these give `k₁ k₂ = g/(b₀ P)`,
`k₁ tan F = q g/(b₀ r)` and `k₂ tan F = u q / r`, and `clipped_core` closes the estimate. -/

@[expose] public section
noncomputable section
namespace FiveZones.Widths

open Real

theorem clip_X1 {a t e D : ℝ} (he : e = 1 - 2 * a) (hD : D = e * (4 - e) - 4 * t) (ha : a ≠ 0)
    (ht : t ≠ 0) (he0 : e ≠ 0) (h1t : 1 - t ≠ 0) (hCt : D ≠ 0) :
    (1 / 2 + (1 / 2 - a * (1 + 2 * a) * t / (e * (1 - t)))) ^ 2
        * (1 / (a ^ 2 * t * D / (e ^ 2 * (1 - t)))) + 1 / (1 - t) - 1
      = (e - t) * (e - 4 * a ^ 2 * t) / (a ^ 2 * t * D) := by
  field_simp
  subst hD he
  ring

theorem clip_X2 {a t e D : ℝ} (he : e = 1 - 2 * a) (hD : D = e * (4 - e) - 4 * t) (ha : a ≠ 0)
    (ht : t ≠ 0) (he0 : e ≠ 0) (h1t : 1 - t ≠ 0) (hCt : D ≠ 0) :
    (1 / 2 - (1 / 2 - a * (1 + 2 * a) * t / (e * (1 - t)))) ^ 2
        * (1 / (a ^ 2 * t * D / (e ^ 2 * (1 - t)))) + 1 / (1 - t) - 1
      = 4 * t / D := by
  field_simp
  subst hD he
  ring

theorem clip_K {a t e D : ℝ} (he : e = 1 - 2 * a) (hD : D = e * (4 - e) - 4 * t) (ha : a ≠ 0)
    (ht : t ≠ 0) (he0 : e ≠ 0) (_h1t : 1 - t ≠ 0) (hCt : D ≠ 0) :
    1 + (t * (a ^ 2 * (1 / (a ^ 2 * t * D / (e ^ 2 * (1 - t))))) - t)
      = 4 * (1 - t) * (e - t) / D := by
  field_simp
  subst hD he
  ring

/-- `x = y²` with `y ≥ 0` gives `√x = y`. -/
theorem sqrt_eq_of_eq_sq {x y : ℝ} (hy : 0 ≤ y) (h : x = y ^ 2) : √x = y := by
  rw [h, Real.sqrt_sq hy]

/-- From `r (g - b₀ P) ≤ q P (g + b₀ u)` to `J - 1 ≤ ρ₁ + ρ₂` with `J = g/(b₀ P)`,
`ρ₁ = q g/(b₀ r)`, `ρ₂ = u q / r`. -/
theorem clipped_final {b₀ P r q g u : ℝ} (hb : 0 < b₀) (hP : 0 < P) (hr : 0 < r)
    (core : r * (g - b₀ * P) ≤ q * P * (g + b₀ * u)) :
    g / (b₀ * P) - 1 ≤ q * g / (b₀ * r) + u * q / r := by
  rw [← sub_nonneg]
  have e : q * g / (b₀ * r) + u * q / r - (g / (b₀ * P) - 1)
      = (q * P * (g + b₀ * u) - r * (g - b₀ * P)) / (b₀ * P * r) := by
    field_simp
  rw [e]
  exact div_nonneg (by linarith) (by positivity)

/-- The clipped-branch estimate `k₁ k₂ - 1 ≤ tan F · (k₁ + k₂)` in closed form, for
`7/20 ≤ a < 1/2` and `0 < t ≤ e/2`. -/
theorem clipped_tan {a t e D : ℝ} (he : e = 1 - 2 * a) (hD : D = e * (4 - e) - 4 * t)
    (ha : 7 / 20 ≤ a) (ha' : a < 1 / 2) (ht : 0 < t) (htj : t ≤ e / 2) :
    √((e - t) * (e - 4 * a ^ 2 * t) / (a ^ 2 * t * D)) * √(4 * t / D) - 1
      ≤ √t / √(4 * (1 - t) * (e - t) / D)
        * (√((e - t) * (e - 4 * a ^ 2 * t) / (a ^ 2 * t * D))
          + √(4 * t / D)) := by
  have ha0 : 0 < a := by linarith
  have he0 : 0 < e := by rw [he]; linarith
  have he3 : e ≤ 3 / 10 := by rw [he]; linarith
  have het : 0 < e - t := by linarith
  have h1t : 0 < 1 - t := by linarith
  have hCt : 0 < D := by
    rw [hD]
    nlinarith [mul_pos he0 (by linarith : (0 : ℝ) < 2 - e)]
  have h4a : 4 * a ^ 2 < 1 := by nlinarith
  have h4 : 0 < e - 4 * a ^ 2 * t := by nlinarith [mul_lt_mul_of_pos_right h4a ht]
  have h1e : 0 < 1 - e := by rw [he]; linarith
  have ha0' : a ≠ 0 := ha0.ne'
  have ht' : t ≠ 0 := ht.ne'
  have he0' : e ≠ 0 := he0.ne'
  have het' : e - t ≠ 0 := het.ne'
  have h1t' : 1 - t ≠ 0 := h1t.ne'
  have hCt' : D ≠ 0 := hCt.ne'
  have h1e' : 1 - e ≠ 0 := h1e.ne'
  have hX1 : 0 ≤ (e - t) * (e - 4 * a ^ 2 * t) / (a ^ 2 * t * D) := by positivity
  have hX2 : 0 ≤ 4 * t / D := by positivity
  have hK : 0 ≤ 4 * (1 - t) * (e - t) / D := by positivity
  -- the paper's variables
  obtain ⟨u, hu⟩ : ∃ u, u = t / (e - t) := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have hu1 : u ≤ 1 := by rw [hu, div_le_one het]; linarith
  have hPc : 1 - e * (1 + u) / 4 = D / (4 * (e - t)) := by
    rw [hu]
    field_simp
    subst hD
    ring
  have hg2c : 1 + e * (2 - e) * u = (e - 4 * a ^ 2 * t) / (e - t) := by
    rw [hu]
    field_simp
    subst he
    ring
  have hr2c : 1 + (1 - e) * u = e * (1 - t) / (e - t) := by
    rw [hu]
    field_simp
    ring
  have hP0 : 0 < 1 - e * (1 + u) / 4 := by rw [hPc]; positivity
  obtain ⟨g, hg⟩ : ∃ g, g = √(1 + e * (2 - e) * u) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = √(1 + (1 - e) * u) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = √e := ⟨_, rfl⟩
  have hg2 : 0 ≤ 1 + e * (2 - e) * u := by rw [hg2c]; positivity
  have hr2 : 0 < 1 + (1 - e) * u := by rw [hr2c]; positivity
  have hg0 : 0 ≤ g := by rw [hg]; exact Real.sqrt_nonneg _
  have hgsq : g ^ 2 = 1 + e * (2 - e) * u := by rw [hg]; exact Real.sq_sqrt hg2
  have hr0 : 0 < r := by rw [hr]; exact Real.sqrt_pos.mpr hr2
  have hrsq : r ^ 2 = 1 + (1 - e) * u := by rw [hr]; exact Real.sq_sqrt hr2.le
  have hq0 : 0 ≤ q := by rw [hq]; exact Real.sqrt_nonneg _
  have hqsq : q ^ 2 = e := by rw [hq]; exact Real.sq_sqrt he0.le
  have core := clipped_core he0 he3 hu0 hu1 hg0 hgsq hr0.le hrsq hq0 hqsq
  have final := clipped_final h1e hP0 hr0 core
  -- the three products
  have hJ : √((e - t) * (e - 4 * a ^ 2 * t) / (a ^ 2 * t * D)) * √(4 * t / D)
      = g / ((1 - e) * (1 - e * (1 + u) / 4)) := by
    rw [← Real.sqrt_mul hX1]
    apply sqrt_eq_of_eq_sq (div_nonneg hg0 (mul_pos h1e hP0).le)
    rw [div_pow, hgsq, hg2c, hPc]
    field_simp
    subst hD he
    ring
  have hρ1 : √t / √(4 * (1 - t) * (e - t) / D)
        * √((e - t) * (e - 4 * a ^ 2 * t) / (a ^ 2 * t * D))
      = q * g / ((1 - e) * r) := by
    rw [← Real.sqrt_div' _ hK, ← Real.sqrt_mul (div_nonneg ht.le hK)]
    apply sqrt_eq_of_eq_sq (div_nonneg (mul_nonneg hq0 hg0) (mul_pos h1e hr0).le)
    rw [div_pow, mul_pow, mul_pow, hqsq, hgsq, hrsq, hg2c, hr2c]
    field_simp
    subst hD he
    ring
  have hρ2 : √t / √(4 * (1 - t) * (e - t) / D) * √(4 * t / D)
      = u * q / r := by
    rw [← Real.sqrt_div' _ hK, ← Real.sqrt_mul (div_nonneg ht.le hK)]
    apply sqrt_eq_of_eq_sq (div_nonneg (mul_nonneg hu0 hq0) hr0.le)
    rw [div_pow, mul_pow, hqsq, hrsq, hr2c, hu]
    field_simp
  rw [mul_add, hJ, hρ1, hρ2]
  exact final

end FiveZones.Widths
