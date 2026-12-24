/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Section 3 opening and Section 3.1: real-variable lemmas

The half-width of a zone with scaled pole of squared length `N > 1` is
`arcsin (1 / √N) = arctan (1 / √(N - 1))`. Three such half-widths with cotangents `k₁, k₂` and
tangent `R` sum to at least `π / 2` as soon as `k₁ k₂ - 1 ≤ R (k₁ + k₂)`; the two branch estimates
of Section 3.1 (`interior_core`, `clipped_core`) prove that inequality. -/

@[expose] public section
noncomputable section
namespace FiveZones.Widths

open Real Set

/-- For `N > 1`, `arcsin (1 / √N) = arctan (1 / √(N - 1))`. -/
theorem arcsin_inv_sqrt {N : ℝ} (hN : 1 < N) :
    arcsin (1 / √N) = arctan (1 / √(N - 1)) := by
  have hN0 : 0 < N := by linarith
  have hs : 0 < √N := Real.sqrt_pos.mpr hN0
  have hlt : 1 < √N := by
    have := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) hN
    rwa [Real.sqrt_one] at this
  have hx : 1 / √N ∈ Ioo (-1 : ℝ) 1 := by
    have hp : 0 < 1 / √N := by positivity
    refine ⟨by linarith, ?_⟩
    rw [div_lt_one hs]
    exact hlt
  rw [arcsin_eq_arctan hx]
  congr 1
  have h1 : 1 - (1 / √N) ^ 2 = (N - 1) / N := by
    rw [div_pow, Real.sq_sqrt hN0.le]
    field_simp
  rw [h1, Real.sqrt_div' _ hN0.le]
  have hs1 : 0 < √(N - 1) := Real.sqrt_pos.mpr (by linarith)
  field_simp

/-- Three half-widths `arctan (1 / k₁)`, `arctan (1 / k₂)`, `arctan R` sum to at least `π / 2`
when `k₁ k₂ - 1 ≤ R (k₁ + k₂)`: the tangent of `π / 2 - β₁ - β₂` is `(k₁ k₂ - 1) / (k₁ + k₂)`. -/
theorem half_pi_le_arctan_add {k₁ k₂ R : ℝ} (h1 : 0 < k₁) (h2 : 0 < k₂) (hR : 0 ≤ R)
    (h : k₁ * k₂ - 1 ≤ R * (k₁ + k₂)) :
    π / 2 ≤ arctan (1 / k₁) + arctan (1 / k₂) + arctan R := by
  have e1 : arctan (1 / k₁) = π / 2 - arctan k₁ := by rw [one_div, arctan_inv_of_pos h1]
  have e2 : arctan (1 / k₂) = π / 2 - arctan k₂ := by rw [one_div, arctan_inv_of_pos h2]
  rcases lt_or_ge R k₁ with hlt | hge
  · have hprod : 1 / k₁ * R < 1 := by
      rw [one_div_mul_eq_div, div_lt_one h1]
      exact hlt
    have hadd := arctan_add hprod
    have hden : 0 < k₁ - R := by linarith
    have hq : (1 / k₁ + R) / (1 - 1 / k₁ * R) = (1 + R * k₁) / (k₁ - R) := by
      rw [div_eq_div_iff (sub_pos.mpr hprod).ne' hden.ne']
      field_simp
    have hk : k₂ ≤ (1 / k₁ + R) / (1 - 1 / k₁ * R) := by
      rw [hq, le_div_iff₀ hden]
      nlinarith
    have hm := arctan_strictMono.monotone hk
    rw [← hadd] at hm
    linarith
  · have hm : arctan k₁ ≤ arctan R := arctan_strictMono.monotone hge
    have hp : 0 < arctan (1 / k₂) := arctan_pos.mpr (by positivity)
    linarith

/-- `arctan` is concave on `[0, ∞)`. -/
theorem arctan_concaveOn : ConcaveOn ℝ (Ici 0) arctan := by
  apply AntitoneOn.concaveOn_of_deriv (convex_Ici 0) Real.continuous_arctan.continuousOn
    Real.differentiable_arctan.differentiableOn
  rw [interior_Ici, Real.deriv_arctan]
  intro x hx y hy hxy
  simp only [mem_Ioi] at hx hy
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith

/-- The chord bound for `arctan` from the origin: `λ arctan y ≤ arctan (λ y)` for `λ ∈ [0, 1]`,
`y ≥ 0`. -/
theorem mul_arctan_le {lam y : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (hy : 0 ≤ y) :
    lam * arctan y ≤ arctan (lam * y) := by
  have := arctan_concaveOn.2 (mem_Ici.mpr hy) (mem_Ici.mpr le_rfl) hl0 (sub_nonneg.mpr hl1)
    (by ring)
  simpa [smul_eq_mul] using this

/-- The interior-branch argument of Section 3.1: with `k_i² = x_i² + w`,
`J = k₁ k₂ ≥ x₁ x₂ + w` and `k₁ + k₂ ≥ √((x₁ + x₂)² + 4 w)`; rationalizing `J - 1` reduces
`J - 1 ≤ s (k₁ + k₂)` to the squared inequality `H`. -/
theorem interior_core {x₁ x₂ w s : ℝ} (hw : 0 ≤ w) (hs : 0 ≤ s) (hP : 0 ≤ x₁ * x₂ + w)
    (H : ((x₁ ^ 2 + w) * (x₂ ^ 2 + w) - 1) ^ 2
      ≤ s ^ 2 * ((x₁ + x₂) ^ 2 + 4 * w) * (x₁ * x₂ + w + 1) ^ 2) :
    √(x₁ ^ 2 + w) * √(x₂ ^ 2 + w) - 1 ≤ s * (√(x₁ ^ 2 + w) + √(x₂ ^ 2 + w)) := by
  have k₁0 : 0 ≤ √(x₁ ^ 2 + w) := Real.sqrt_nonneg _
  have k₂0 : 0 ≤ √(x₂ ^ 2 + w) := Real.sqrt_nonneg _
  have k₁sq : √(x₁ ^ 2 + w) ^ 2 = x₁ ^ 2 + w := Real.sq_sqrt (by positivity)
  have k₂sq : √(x₂ ^ 2 + w) ^ 2 = x₂ ^ 2 + w := Real.sq_sqrt (by positivity)
  generalize √(x₁ ^ 2 + w) = k₁ at k₁0 k₁sq ⊢
  generalize √(x₂ ^ 2 + w) = k₂ at k₂0 k₂sq ⊢
  have hJsq : (k₁ * k₂) ^ 2 = (x₁ ^ 2 + w) * (x₂ ^ 2 + w) := by rw [mul_pow, k₁sq, k₂sq]
  have hJ0 : 0 ≤ k₁ * k₂ := mul_nonneg k₁0 k₂0
  have hJ : x₁ * x₂ + w ≤ k₁ * k₂ := by
    apply (sq_le_sq₀ hP hJ0).mp
    rw [hJsq]
    nlinarith [sq_nonneg (x₁ - x₂)]
  have m0 : 0 ≤ √((x₁ + x₂) ^ 2 + 4 * w) := Real.sqrt_nonneg _
  have msq : √((x₁ + x₂) ^ 2 + 4 * w) ^ 2 = (x₁ + x₂) ^ 2 + 4 * w := Real.sq_sqrt (by positivity)
  generalize √((x₁ + x₂) ^ 2 + 4 * w) = m at m0 msq
  have hmK : m ≤ k₁ + k₂ := by
    apply (sq_le_sq₀ m0 (add_nonneg k₁0 k₂0)).mp
    rw [msq]
    nlinarith
  rcases le_or_gt (k₁ * k₂) 1 with hle | hgt
  · nlinarith [mul_nonneg hs (add_nonneg k₁0 k₂0)]
  · have hA : 0 ≤ (x₁ ^ 2 + w) * (x₂ ^ 2 + w) - 1 := by
      rw [← hJsq]
      nlinarith
    have hB : (x₁ ^ 2 + w) * (x₂ ^ 2 + w) - 1 ≤ s * m * (x₁ * x₂ + w + 1) := by
      apply (sq_le_sq₀ hA (by positivity)).mp
      have : (s * m * (x₁ * x₂ + w + 1)) ^ 2
          = s ^ 2 * ((x₁ + x₂) ^ 2 + 4 * w) * (x₁ * x₂ + w + 1) ^ 2 := by
        rw [← msq]
        ring
      rw [this]
      exact H
    have h1 : (k₁ * k₂ - 1) * (x₁ * x₂ + w + 1) ≤ (k₁ * k₂ - 1) * (k₁ * k₂ + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h2 : (k₁ * k₂ - 1) * (k₁ * k₂ + 1) = (x₁ ^ 2 + w) * (x₂ ^ 2 + w) - 1 := by
      rw [← hJsq]
      ring
    have hpos : 0 < x₁ * x₂ + w + 1 := by linarith
    have hC : (k₁ * k₂ - 1) * (x₁ * x₂ + w + 1) ≤ s * m * (x₁ * x₂ + w + 1) := by linarith
    have hD : k₁ * k₂ - 1 ≤ s * m := le_of_mul_le_mul_right hC hpos
    nlinarith [mul_le_mul_of_nonneg_left hmK hs]

/-- The polynomial inequality behind the interior-branch bound (Section 3.1): for
`7/20 ≤ a ≤ 1/2` and `0 ≤ t ≤ (1 - 2a)/(1 + 2a)`,
`t (2a² + 2a + 1 - a² t)² ≤ (1 - t)(1 - (1 - 4a²) t)(2a + (1 + a) t)²`.
Proof by an explicit Handelman certificate in the four constraints. -/
theorem interior_G_nonneg {a t : ℝ} (ha : 7 / 20 ≤ a) (ha' : a ≤ 1 / 2) (ht : 0 ≤ t)
    (htm : t * (1 + 2 * a) ≤ 1 - 2 * a) :
    0 ≤ (1 - t) * (1 - (1 - 4 * a ^ 2) * t) * (2 * a + (1 + a) * t) ^ 2
      - t * (1 + 2 * a + 2 * a ^ 2 - a ^ 2 * t) ^ 2 := by
  have g1 : 0 ≤ a - 7 / 20 := by linarith
  have g2 : 0 ≤ 1 / 2 - a := by linarith
  have g3 : 0 ≤ t := ht
  have g4 : 0 ≤ (1 - 2 * a) - (1 + 2 * a) * t := by linarith
  linarith [g4,
      (mul_nonneg g3 g4),
      (mul_nonneg g3 (pow_nonneg g4 3)),
      (mul_nonneg (pow_nonneg g3 2) g4),
      (pow_nonneg g3 4),
      (mul_nonneg g2 (pow_nonneg g4 3)),
      (mul_nonneg (mul_nonneg g2 g3) g4),
      (mul_nonneg (mul_nonneg g2 (pow_nonneg g3 2)) (pow_nonneg g4 2)),
      g1,
      (mul_nonneg g1 g4),
      (mul_nonneg g1 (pow_nonneg g4 2)),
      (mul_nonneg (mul_nonneg g1 g3) (pow_nonneg g4 3)),
      (mul_nonneg g1 (pow_nonneg g3 2)),
      (mul_nonneg (mul_nonneg g1 (pow_nonneg g3 2)) g4),
      (mul_nonneg (mul_nonneg g1 (pow_nonneg g3 3)) g4),
      (mul_nonneg g1 (pow_nonneg g3 4)),
      (mul_nonneg (mul_nonneg (mul_nonneg g1 g2) g3) (pow_nonneg g4 2)),
      (mul_nonneg (mul_nonneg g1 (pow_nonneg g2 2)) (pow_nonneg g3 2)),
      (pow_nonneg g1 2),
      (mul_nonneg (pow_nonneg g1 2) g4),
      (mul_nonneg (pow_nonneg g1 2) (pow_nonneg g4 2)),
      (pow_nonneg g1 3),
      (mul_nonneg (pow_nonneg g1 3) g4),
      (pow_nonneg g1 4)]

/-- The interior-branch squared inequality in the coordinates of the family: `S = x₁ + x₂ = 1/a`,
`P = x₁ x₂ = (a + t + a t)/(a (1 - t))`, `w = t/(1 - t)`, `s² = t`. -/
theorem interior_ineq {a t : ℝ} (ha : 7 / 20 ≤ a) (ha' : a < 1 / 2) (ht : 0 < t)
    (htm : t ≤ (1 - 2 * a) / (1 + 2 * a)) :
    (((a + t + a * t) / (a * (1 - t)) - t / (1 - t)) ^ 2 + t / (1 - t) * (1 / a) ^ 2 - 1) ^ 2
      ≤ t * ((1 / a) ^ 2 + 4 * (t / (1 - t)))
        * ((a + t + a * t) / (a * (1 - t)) + t / (1 - t) + 1) ^ 2 := by
  have ha0 : 0 < a := by linarith
  have h12 : 0 < 1 + 2 * a := by linarith
  have htm' : t * (1 + 2 * a) ≤ 1 - 2 * a := by rwa [le_div_iff₀ h12] at htm
  have ht1 : t < 1 := by nlinarith
  have ht1' : 0 < 1 - t := by linarith
  have hG := interior_G_nonneg ha ha'.le ht.le htm'
  have ha0' : a ≠ 0 := ha0.ne'
  have ht1'' : 1 - t ≠ 0 := ht1'.ne'
  rw [← sub_nonneg]
  have key : t * ((1 / a) ^ 2 + 4 * (t / (1 - t)))
        * ((a + t + a * t) / (a * (1 - t)) + t / (1 - t) + 1) ^ 2
      - (((a + t + a * t) / (a * (1 - t)) - t / (1 - t)) ^ 2 + t / (1 - t) * (1 / a) ^ 2 - 1) ^ 2
      = t * ((1 - t) * (1 - (1 - 4 * a ^ 2) * t) * (2 * a + (1 + a) * t) ^ 2
      - t * (1 + 2 * a + 2 * a ^ 2 - a ^ 2 * t) ^ 2) / (a ^ 4 * (1 - t) ^ 4) := by
    field_simp
    ring
  rw [key]
  exact div_nonneg (mul_nonneg ht.le hG) (by positivity)

/-- The clipped-branch argument of Section 3.1 in the paper's variables
`e`, `u`, `b₀ = 1 - e`, `P = 1 - e (1 + u)/4`, `g = √(1 + e (1 + b₀) u)`, `r = √(1 + b₀ u)`,
`q = √e`: `r (g - b₀ P) ≤ q P (g + b₀ u)`, i.e. `tan D ≤ tan F`. -/
theorem clipped_core {e u g r q : ℝ} (he : 0 < e) (he' : e ≤ 3 / 10) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hg0 : 0 ≤ g) (hg : g ^ 2 = 1 + e * (2 - e) * u) (hr0 : 0 ≤ r)
    (hr : r ^ 2 = 1 + (1 - e) * u) (hq0 : 0 ≤ q) (hq : q ^ 2 = e) :
    r * (g - (1 - e) * (1 - e * (1 + u) / 4))
      ≤ q * (1 - e * (1 + u) / 4) * (g + (1 - e) * u) := by
  have hG : g ≤ 1 + e * (2 - e) * u / 2 := by
    have h0 : 0 ≤ 1 + e * (2 - e) * u / 2 := by
      have : 0 ≤ e * (2 - e) * u := mul_nonneg (mul_nonneg he.le (by linarith)) hu
      linarith
    apply (sq_le_sq₀ hg0 h0).mp
    rw [hg]
    nlinarith [sq_nonneg (e * (2 - e) * u)]
  have h1eA : 0 ≤ 1 - e * ((5 - e) / 4) := by nlinarith
  have hstep1 : g - (1 - e) * (1 - e * (1 + u) / 4) ≤ e * ((5 - e) / 4) * (g + (1 - e) * u) := by
    nlinarith [mul_le_mul_of_nonneg_right hG h1eA,
      mul_nonneg (mul_nonneg (sq_nonneg e) hu)
        (mul_nonneg (by linarith : (0 : ℝ) ≤ 4 - e) (by linarith : (0 : ℝ) ≤ 1 - e))]
  have hP0 : 0 ≤ 1 - e * (1 + u) / 4 := by nlinarith
  have f1 : 0 ≤ e := he.le
  have f2 : 0 ≤ 3 / 10 - e := by linarith
  have f3 : 0 ≤ u := hu
  have f4 : 0 ≤ 1 - u := by linarith
  have key : 0 ≤ (1 - e * (1 + u) / 4) ^ 2 - (1 + (1 - e) * u) * e * ((5 - e) / 4) ^ 2 := by
    nlinarith [f4, f2, mul_nonneg f2 f3, pow_nonneg f2 2, mul_nonneg (pow_nonneg f2 2) f3,
      pow_nonneg f2 3, mul_nonneg (pow_nonneg f2 3) f3, mul_nonneg (pow_nonneg f2 4) f3,
      mul_nonneg (pow_nonneg f1 2) (pow_nonneg f4 3), mul_nonneg (pow_nonneg f1 2) (pow_nonneg f3 3)]
  have hstep2 : r * (e * ((5 - e) / 4)) ≤ q * (1 - e * (1 + u) / 4) := by
    have hl0 : 0 ≤ r * (e * ((5 - e) / 4)) :=
      mul_nonneg hr0 (mul_nonneg he.le (by linarith))
    apply (sq_le_sq₀ hl0 (mul_nonneg hq0 hP0)).mp
    have el : (r * (e * ((5 - e) / 4))) ^ 2 = (1 + (1 - e) * u) * (e * ((5 - e) / 4)) ^ 2 := by
      rw [← hr]
      ring
    have er : (q * (1 - e * (1 + u) / 4)) ^ 2 = e * (1 - e * (1 + u) / 4) ^ 2 := by
      rw [← hq]
      ring
    rw [el, er]
    nlinarith [mul_nonneg f1 key]
  have hgb : 0 ≤ g + (1 - e) * u := by nlinarith
  calc r * (g - (1 - e) * (1 - e * (1 + u) / 4))
      ≤ r * (e * ((5 - e) / 4) * (g + (1 - e) * u)) := mul_le_mul_of_nonneg_left hstep1 hr0
    _ = r * (e * ((5 - e) / 4)) * (g + (1 - e) * u) := by ring
    _ ≤ q * (1 - e * (1 + u) / 4) * (g + (1 - e) * u) := mul_le_mul_of_nonneg_right hstep2 hgb

end FiveZones.Widths
