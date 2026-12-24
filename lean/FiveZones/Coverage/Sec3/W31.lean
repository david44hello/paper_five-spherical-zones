/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Order.Monotone.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Section 3.1: the two branch estimates as printed

* `cov_w31_clipped_proved` (clipped branch). The quotient `(γ - c)/(γ + d)` increases
  in `γ` when `c + d ≥ 0`; `g ≤ g₁` by `√(1 + E) ≤ 1 + E/2`; the value at `g₁` is a polynomial
  identity; `A h - B₀ = e (1 - e)(4 - e)/8 ≥ 0` gives the bound `e A`; and the final bound reduces,
  with `A = (5 - e)/4`, to `(1 + b₀ u)(2 - e) ≤ 4 P²`, whose difference is
  `(2 - e)(1 - u) + e² (1 - u)²/4`. Monotonicity in `e`: `(5 - e)² e` increases and `1/(2 - e)`
  increases; at `e = 3/10` the bound is `(47/20) √(3/17) < 1`, as `√(3/17) < 20/47`.
* `cov_w31_interior_proved` (interior branch). Each factor is monotone by a direct
  cross-multiplication (no derivative needed): with `x = √t₁ ≤ y = √t₂` the first difference is
  `(y - x)(2 - k x y)`, `k = 1 + 1/a ≤ 27/7`, `t ≤ 3/17`; with `p = √(1 - t₁) ≥ q = √(1 - t₂)` the
  second is `(p - q)(a + 2 + 1/a - a p q)`. At `t_m` one has `2 + (1 + 1/a) t_m = (2a² + a + 1)/(a(1 + 2a))`,
  `2a + 2 + 1/a - a t_m = (1 + 3a)` times that, and `(1 - t_m)(1 - (1 - 4a²) t_m) = (4a)² (1 - a)/(1 + 2a)`. -/

@[expose] public section
noncomputable section
namespace FiveZones.Coverage.Sec3

open Real Set

/-! ## The clipped branch -/

/-- `(γ - c)/(γ + d)` increases on `γ > 0` when `d ≥ 0` and `c + d ≥ 0`. -/
theorem quot_mono {c d : ℝ} (hd : 0 ≤ d) (hcd : 0 ≤ c + d) :
    MonotoneOn (fun γ => (γ - c) / (γ + d)) (Ioi 0) := by
  intro x hx y hy hxy
  simp only [mem_Ioi] at hx hy
  show (x - c) / (x + d) ≤ (y - c) / (y + d)
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.2 hxy) hcd]

/-- The final clipped-branch bound: given the quotient bound `Q ≤ e A`, the printed ratio is at most
`(5 - e) √(e/(2 - e))/2`. -/
theorem clip_tan_bound {e u b₀ A P Q : ℝ} (he : 0 < e) (he' : e ≤ 3 / 10) (hu : 0 ≤ u)
    (hu' : u ≤ 1) (hb : b₀ = 1 - e) (hA : A = 1 + b₀ / 4) (hP : P = 1 - e * (1 + u) / 4)
    (hPpos : 0 < P) (hQ : Q ≤ e * A) :
    √(1 + b₀ * u) / (√e * P) * Q ≤ (5 - e) * √(e / (2 - e)) / 2 := by
  have hq0 : 0 < √e := Real.sqrt_pos.2 he
  have hq2 : √e ^ 2 = e := Real.sq_sqrt he.le
  have hr0 : 0 ≤ √(1 + b₀ * u) := Real.sqrt_nonneg _
  have hr2 : √(1 + b₀ * u) ^ 2 = 1 + b₀ * u := Real.sq_sqrt (by rw [hb]; nlinarith)
  have hw0 : 0 < √(2 - e) := Real.sqrt_pos.2 (by linarith)
  have hw2 : √(2 - e) ^ 2 = 2 - e := Real.sq_sqrt (by linarith)
  rw [Real.sqrt_div' e (by linarith : (0 : ℝ) ≤ 2 - e)]
  generalize √(1 + b₀ * u) = r at hr0 hr2 ⊢
  generalize √e = q at hq0 hq2 ⊢
  generalize √(2 - e) = w at hw0 hw2 ⊢
  have hrw : r * w ≤ 2 * P := by
    apply (sq_le_sq₀ (mul_nonneg hr0 hw0.le) (by linarith)).mp
    rw [mul_pow, hr2, hw2, hb, hP]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 - e) (by linarith : (0 : ℝ) ≤ 1 - u),
      sq_nonneg (e * (1 - u))]
  have h5q : 0 ≤ (5 - e) * q := mul_nonneg (by linarith) hq0.le
  have hq0' : q ≠ 0 := hq0.ne'
  have hw0' : w ≠ 0 := hw0.ne'
  have hP0' : P ≠ 0 := hPpos.ne'
  calc r / (q * P) * Q ≤ r / (q * P) * (e * A) :=
        mul_le_mul_of_nonneg_left hQ (div_nonneg hr0 (mul_pos hq0 hPpos).le)
    _ = (5 - e) * q * (r * w) / (4 * P * w) := by
        rw [hA, hb, ← hq2]
        field_simp
        ring
    _ ≤ (5 - e) * q * (2 * P) / (4 * P * w) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrw h5q) (by positivity)
    _ = (5 - e) * (q / w) / 2 := by
        field_simp
        ring

/-- `e ↦ (5 - e) √(e/(2 - e))/2` increases on `[0, 3/10]`. -/
theorem clip_bound_mono : MonotoneOn (fun e => (5 - e) * √(e / (2 - e)) / 2) (Icc 0 (3 / 10)) := by
  intro x hx y hy hxy
  obtain ⟨hx0, hx1⟩ := hx
  obtain ⟨hy0, hy1⟩ := hy
  show (5 - x) * √(x / (2 - x)) / 2 ≤ (5 - y) * √(y / (2 - y)) / 2
  have ex : (5 - x) * √(x / (2 - x)) = √((5 - x) ^ 2 * (x / (2 - x))) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
  have ey : (5 - y) * √(y / (2 - y)) = √((5 - y) ^ 2 * (y / (2 - y))) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
  rw [ex, ey]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Real.sqrt_le_sqrt
  rw [mul_div_assoc', mul_div_assoc', div_le_div_iff₀ (by linarith) (by linarith)]
  have hh : (5 - x) ^ 2 * x ≤ (5 - y) ^ 2 * y := by
    have : 0 ≤ (y - x) * (25 - 10 * (x + y) + x ^ 2 + x * y + y ^ 2) :=
      mul_nonneg (by linarith) (by nlinarith)
    nlinarith [this]
  have hx2 : 0 ≤ (5 - x) ^ 2 * x := mul_nonneg (sq_nonneg _) hx0
  nlinarith [mul_le_mul_of_nonneg_left (by linarith : 2 - y ≤ 2 - x) hx2,
    mul_le_mul_of_nonneg_right hh (by linarith : (0 : ℝ) ≤ 2 - x)]

/-- Section 3.1, the clipped branch: the quotient increases in `g`; `g ≤ g₁`; at `g₁` it
equals `e (A + B₀ u)/(1 + h u)`; `A h - B₀ = b₀(1 - b₀)(3 + b₀)/8`, so the quotient is at most
`e A`; hence `tan D / tan F ≤ (5 - e)√(e/(2 - e))/2`, which increases with `e` and is below one at
`e = 3/10`. -/
theorem cov_w31_clipped_proved {e u : ℝ} (he : 0 < e) (he' : e ≤ 3 / 10) (hu : 0 ≤ u)
    (hu' : u ≤ 1) :
    let b₀ := 1 - e
    let A := 1 + b₀ / 4
    let B₀ := 1 / 2 + 3 * b₀ / 4
    let hh := b₀ + e * (1 + b₀) / 2
    let P := 1 - e * (1 + u) / 4
    let g := √(1 + e * (1 + b₀) * u)
    let g₁ := 1 + e * (1 + b₀) * u / 2
    MonotoneOn (fun γ => (γ - b₀ * P) / (γ + b₀ * u)) (Ioi 0) ∧ g ≤ g₁ ∧
    (g₁ - b₀ * P) / (g₁ + b₀ * u) = e * (A + B₀ * u) / (1 + hh * u) ∧
    A * hh - B₀ = b₀ * (1 - b₀) * (3 + b₀) / 8 ∧
    e * (A + B₀ * u) / (1 + hh * u) ≤ e * A ∧
    √(1 + b₀ * u) / (√e * P) * ((g - b₀ * P) / (g + b₀ * u)) ≤ (5 - e) * √(e / (2 - e)) / 2 ∧
    MonotoneOn (fun e => (5 - e) * √(e / (2 - e)) / 2) (Icc 0 (3 / 10)) ∧
    (5 - 3 / 10) * √((3 / 10) / (2 - 3 / 10)) / 2 < (1 : ℝ) := by
  intro b₀ A B₀ hh P g g₁
  have hb : b₀ = 1 - e := rfl
  have hA : A = 1 + b₀ / 4 := rfl
  have hB : B₀ = 1 / 2 + 3 * b₀ / 4 := rfl
  have hhh : hh = b₀ + e * (1 + b₀) / 2 := rfl
  have hP : P = 1 - e * (1 + u) / 4 := rfl
  have hg : g = √(1 + e * (1 + b₀) * u) := rfl
  have hg₁ : g₁ = 1 + e * (1 + b₀) * u / 2 := rfl
  clear_value b₀ A B₀ hh P g g₁
  have hb0 : 0 < b₀ := by rw [hb]; linarith
  have hb1 : b₀ < 1 := by rw [hb]; linarith
  have hPpos : 0 < P := by rw [hP]; nlinarith
  have hE : 0 ≤ e * (1 + b₀) * u := mul_nonneg (mul_nonneg he.le (by linarith)) hu
  have hg0 : 0 < g := by rw [hg]; exact Real.sqrt_pos.2 (by linarith)
  have hg2 : g ^ 2 = 1 + e * (1 + b₀) * u := by rw [hg]; exact Real.sq_sqrt (by linarith)
  have hg₁0 : 0 < g₁ := by rw [hg₁]; linarith
  have hgg₁ : g ≤ g₁ := by
    apply (sq_le_sq₀ hg0.le hg₁0.le).mp
    rw [hg2, hg₁]
    nlinarith [sq_nonneg (e * (1 + b₀) * u)]
  have hmono : MonotoneOn (fun γ => (γ - b₀ * P) / (γ + b₀ * u)) (Ioi 0) :=
    quot_mono (mul_nonneg hb0.le hu) (by nlinarith)
  have hhpos : 0 < hh := by rw [hhh]; nlinarith
  have hhh0 : 0 < 1 + hh * u := by nlinarith
  have hden : 0 < g₁ + b₀ * u := by nlinarith
  have h3 : (g₁ - b₀ * P) / (g₁ + b₀ * u) = e * (A + B₀ * u) / (1 + hh * u) := by
    rw [div_eq_div_iff hden.ne' hhh0.ne', hg₁, hA, hB, hhh, hP, hb]
    ring
  have h4 : A * hh - B₀ = b₀ * (1 - b₀) * (3 + b₀) / 8 := by
    rw [hA, hhh, hB, hb]
    ring
  have h5 : e * (A + B₀ * u) / (1 + hh * u) ≤ e * A := by
    rw [div_le_iff₀ hhh0]
    have hk : 0 ≤ e * u * (A * hh - B₀) := by
      rw [h4]
      exact mul_nonneg (mul_nonneg he.le hu)
        (div_nonneg (mul_nonneg (mul_nonneg hb0.le (by linarith)) (by linarith)) (by norm_num))
    nlinarith [hk]
  have hQ : (g - b₀ * P) / (g + b₀ * u) ≤ e * A := by
    have h : (g - b₀ * P) / (g + b₀ * u) ≤ (g₁ - b₀ * P) / (g₁ + b₀ * u) :=
      hmono (show g ∈ Ioi 0 from hg0) (show g₁ ∈ Ioi 0 from hg₁0) hgg₁
    rw [h3] at h
    linarith
  refine ⟨hmono, hgg₁, h3, h4, h5, clip_tan_bound he he' hu hu' hb hA hP hPpos hQ,
    clip_bound_mono, ?_⟩
  have hs : √((3 / 10 : ℝ) / (2 - 3 / 10)) < 20 / 47 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

/-! ## The interior branch -/

/-- `t ↦ √t / (2 + k t)` increases on `[0, T]` when `0 ≤ k` and `k T ≤ 2`. -/
theorem sqrt_div_lin_mono {k T : ℝ} (hk : 0 ≤ k) (hkT : k * T ≤ 2) :
    MonotoneOn (fun t => √t / (2 + k * t)) (Icc 0 T) := by
  intro x hx y hy hxy
  obtain ⟨hx0, hx1⟩ := hx
  obtain ⟨hy0, hy1⟩ := hy
  show √x / (2 + k * x) ≤ √y / (2 + k * y)
  rw [div_le_div_iff₀ (by nlinarith) (by nlinarith)]
  have hsx0 : 0 ≤ √x := Real.sqrt_nonneg _
  have hsx2 : √x ^ 2 = x := Real.sq_sqrt hx0
  have hsy2 : √y ^ 2 = y := Real.sq_sqrt hy0
  have hsxy : √x ≤ √y := Real.sqrt_le_sqrt hxy
  generalize √x = sx at hsx0 hsx2 hsxy ⊢
  generalize √y = sy at hsy2 hsxy ⊢
  rw [← hsx2, ← hsy2]
  have hprod : sx * sy ≤ sy ^ 2 := by nlinarith
  have hkp : k * (sx * sy) ≤ 2 := by
    have : k * (sx * sy) ≤ k * T := mul_le_mul_of_nonneg_left (by nlinarith) hk
    linarith
  nlinarith [mul_nonneg (sub_nonneg.2 hsxy) (by linarith : (0 : ℝ) ≤ 2 - k * (sx * sy))]

/-- `t ↦ (c - a t)/√(1 - t)` increases on `[0, T]` when `0 < a`, `T < 1` and `c - a ≥ a`. -/
theorem lin_div_sqrt_mono {a c T : ℝ} (ha : 0 < a) (hT : T < 1) (hc : a ≤ c - a) :
    MonotoneOn (fun t => (c - a * t) / √(1 - t)) (Icc 0 T) := by
  intro x hx y hy hxy
  obtain ⟨hx0, hx1⟩ := hx
  obtain ⟨hy0, hy1⟩ := hy
  show (c - a * x) / √(1 - x) ≤ (c - a * y) / √(1 - y)
  have hp0 : 0 < √(1 - x) := Real.sqrt_pos.2 (by linarith)
  have hq0 : 0 < √(1 - y) := Real.sqrt_pos.2 (by linarith)
  rw [div_le_div_iff₀ hp0 hq0]
  have hp2 : √(1 - x) ^ 2 = 1 - x := Real.sq_sqrt (by linarith)
  have hq2 : √(1 - y) ^ 2 = 1 - y := Real.sq_sqrt (by linarith)
  have hpq : √(1 - y) ≤ √(1 - x) := Real.sqrt_le_sqrt (by linarith)
  generalize √(1 - x) = p at hp0 hp2 hpq ⊢
  generalize √(1 - y) = q at hq0 hq2 hpq ⊢
  have ex : x = 1 - p ^ 2 := by linarith
  have ey : y = 1 - q ^ 2 := by linarith
  rw [ex, ey]
  have hp1 : p ≤ 1 := by nlinarith
  have hpq1 : p * q ≤ 1 := by nlinarith
  have hapq : a * (p * q) ≤ a := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 hpq) (by linarith : (0 : ℝ) ≤ c - a - a * (p * q))]

/-- The interior-branch value at `t = t_m`. -/
theorem interior_at_tm {a : ℝ} (ha : 7 / 20 ≤ a) (ha' : a < 1 / 2) :
    √((1 - 2 * a) / (1 + 2 * a)) * (2 * a + 2 + 1 / a - a * ((1 - 2 * a) / (1 + 2 * a))) /
        ((2 + (1 + 1 / a) * ((1 - 2 * a) / (1 + 2 * a))) *
          √((1 - (1 - 2 * a) / (1 + 2 * a)) * (1 - (1 - 4 * a ^ 2) * ((1 - 2 * a) / (1 + 2 * a)))))
      = (1 + 3 * a) * √((1 - 2 * a) / (1 - a)) / (4 * a) := by
  have ha0 : 0 < a := by linarith
  have h12 : 0 < 1 + 2 * a := by linarith
  have h1a : 0 < 1 - a := by linarith
  have h2a : 0 < 1 - 2 * a := by linarith
  have ha0' : a ≠ 0 := ha0.ne'
  have h12' : 1 + 2 * a ≠ 0 := h12.ne'
  have h1a' : 1 - a ≠ 0 := h1a.ne'
  have hq : 0 < 2 * a ^ 2 + a + 1 := by positivity
  have hq' : 2 * a ^ 2 + a + 1 ≠ 0 := hq.ne'
  have hD : 2 + (1 + 1 / a) * ((1 - 2 * a) / (1 + 2 * a))
      = (2 * a ^ 2 + a + 1) / (a * (1 + 2 * a)) := by
    field_simp
    ring
  have hN : 2 * a + 2 + 1 / a - a * ((1 - 2 * a) / (1 + 2 * a))
      = (1 + 3 * a) * (2 * a ^ 2 + a + 1) / (a * (1 + 2 * a)) := by
    field_simp
    ring
  have hX : (1 - (1 - 2 * a) / (1 + 2 * a)) * (1 - (1 - 4 * a ^ 2) * ((1 - 2 * a) / (1 + 2 * a)))
      = (4 * a) ^ 2 * ((1 - a) / (1 + 2 * a)) := by
    field_simp
    ring
  have hT : (1 - 2 * a) / (1 + 2 * a) = (1 - 2 * a) / (1 - a) * ((1 - a) / (1 + 2 * a)) := by
    field_simp
  rw [hD, hN, hX, hT, Real.sqrt_mul (div_nonneg h2a.le h1a.le),
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
  have hY : 0 < √((1 - a) / (1 + 2 * a)) := Real.sqrt_pos.2 (div_pos h1a h12)
  have hY' : √((1 - a) / (1 + 2 * a)) ≠ 0 := hY.ne'
  field_simp

/-- Section 3.1, the interior branch: for `a ≥ 7/20`, `t_m ≤ 3/17`; the three factors
increase in `t` on `[0, t_m]`; at `t = t_m` the bound equals `(1 + 3a)√((1 - 2a)/(1 - a))/(4a)`;
this ratio decreases in `a` and is below one at `7/20`, since `1 + 4a - 19a² - 2a³ < 0` there. -/
theorem cov_w31_interior_proved {a : ℝ} (ha : 7 / 20 ≤ a) (ha' : a < 1 / 2) :
    let tm := (1 - 2 * a) / (1 + 2 * a)
    tm ≤ 3 / 17 ∧
    MonotoneOn (fun t => √t / (2 + (1 + 1 / a) * t)) (Icc 0 tm) ∧
    MonotoneOn (fun t => (2 * a + 2 + 1 / a - a * t) / √(1 - t)) (Icc 0 tm) ∧
    MonotoneOn (fun t => 1 / √(1 - (1 - 4 * a ^ 2) * t)) (Icc 0 tm) ∧
    √tm * (2 * a + 2 + 1 / a - a * tm) /
        ((2 + (1 + 1 / a) * tm) * √((1 - tm) * (1 - (1 - 4 * a ^ 2) * tm)))
      = (1 + 3 * a) * √((1 - 2 * a) / (1 - a)) / (4 * a) ∧
    AntitoneOn (fun a => (1 + 3 * a) * √((1 - 2 * a) / (1 - a)) / (4 * a)) (Icc (7 / 20) (1 / 2)) ∧
    1 + 4 * (7 / 20 : ℝ) - 19 * (7 / 20) ^ 2 - 2 * (7 / 20) ^ 3 < 0 ∧
    (1 + 3 * (7 / 20 : ℝ)) * √((1 - 2 * (7 / 20)) / (1 - 7 / 20)) / (4 * (7 / 20)) < 1 := by
  intro tm
  have htm : tm = (1 - 2 * a) / (1 + 2 * a) := rfl
  have ha0 : 0 < a := by linarith
  have h12 : 0 < 1 + 2 * a := by linarith
  have htm317 : tm ≤ 3 / 17 := by
    rw [htm, div_le_iff₀ h12]
    linarith
  have hinv : 1 / a ≤ 20 / 7 := by
    rw [div_le_iff₀ ha0]
    linarith
  have hinv0 : 0 < 1 / a := one_div_pos.2 ha0
  refine ⟨htm317, ?_, ?_, ?_, ?_, ?_, by norm_num, ?_⟩
  · apply sqrt_div_lin_mono (by linarith)
    have htm0 : 0 ≤ tm := by rw [htm]; exact div_nonneg (by linarith) h12.le
    nlinarith [mul_le_mul_of_nonneg_right (by linarith : 1 + 1 / a ≤ 27 / 7) htm0]
  · exact lin_div_sqrt_mono ha0 (by linarith) (by linarith)
  · intro x hx y hy hxy
    obtain ⟨hx0, hx1⟩ := hx
    obtain ⟨hy0, hy1⟩ := hy
    show 1 / √(1 - (1 - 4 * a ^ 2) * x) ≤ 1 / √(1 - (1 - 4 * a ^ 2) * y)
    have hc0 : 0 ≤ 1 - 4 * a ^ 2 := by nlinarith
    have hc1 : 1 - 4 * a ^ 2 ≤ 1 := by nlinarith
    have hcy : (1 - 4 * a ^ 2) * y ≤ 3 / 17 := by nlinarith
    apply one_div_le_one_div_of_le (Real.sqrt_pos.2 (by linarith))
    apply Real.sqrt_le_sqrt
    nlinarith [mul_le_mul_of_nonneg_left hxy hc0]
  · rw [htm]
    exact interior_at_tm ha ha'
  · intro x hx y hy hxy
    obtain ⟨hx0, hx1⟩ := hx
    obtain ⟨hy0, hy1⟩ := hy
    show (1 + 3 * y) * √((1 - 2 * y) / (1 - y)) / (4 * y)
      ≤ (1 + 3 * x) * √((1 - 2 * x) / (1 - x)) / (4 * x)
    have hsx : √((1 - 2 * y) / (1 - y)) ≤ √((1 - 2 * x) / (1 - x)) := by
      apply Real.sqrt_le_sqrt
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have hsy0 : 0 ≤ √((1 - 2 * y) / (1 - y)) := Real.sqrt_nonneg _
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have h1 : (1 + 3 * y) * (4 * x) ≤ (1 + 3 * x) * (4 * y) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h1 hsy0,
      mul_le_mul_of_nonneg_left hsx
        (mul_nonneg (by linarith) (by linarith) : (0 : ℝ) ≤ (1 + 3 * x) * (4 * y))]
  · have hs : √((1 - 2 * (7 / 20 : ℝ)) / (1 - 7 / 20)) < 28 / 41 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    rw [div_lt_one (by norm_num)]
    linarith
