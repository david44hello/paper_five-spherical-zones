/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Coverage.EqD.Y

/-! # Coverage EqD: the three strict tests on `1/2 ≤ t ≤ 13/25` (Section 4.4)

* (S5): `b(1 - αb) = E + α(1 + 2E) ≤ 1.3 E` and `αb < .1684`, so `b/E < 1.3/(1 - .1684) < 1.565`;
  then `N/E < 4.66`, `s tan U ≥ 1`, the bilinear check, and `√((1 - αb)² + α²E) ≤ 1`.
* Horizontal tests: with `N_E = E² + 1 + E`, `I_b = E/N_E` and `V_b² = (E² + E)/(t N_E)`;
  `(V - V_b)(V + V_b) t N N_E = b² - E²`, `(I - I_b) N N_E = (b - E)(1 + E - bE)` and
  `(V + V_b) s ≤ 2` give `I ≤ I_b + .722 (V - V_b)` (as `2(1 + E - bE) ≤ b + E`, `s < .722`).
  `I ≥ .332` by convexity of `.332 N - b` in `b`. Finally `P ≤ .668 cos θ + y ≤ cos θ` from the
  endpoint bounds of `Y.lean`. -/

@[expose] public section
noncomputable section
namespace FiveZones
namespace Coverage
namespace EqD

open Real Set SphericalZones Equal
open scoped BigOperators

namespace S44

variable {p : Params} (W : S44 p)
include W

theorem αb_lt : p.α * cb p < 1684 / 10000 := by
  have hb := W.b_hi; have hb1 := W.b_lo; have hα := W.hα; have ha := W.α0
  nlinarith

/-- `b (1 - 0.1684) < 1.3 E`. -/
theorem bE_lt : cb p * (1 - 1684 / 10000) < 13 / 10 * fE p := by
  have hid := W.inter.b_id
  have hab := W.αb_lt
  have hb1 := W.b_lo; have hE := W.E_lo; have hα := W.hα; have ha := W.α0
  have h1 : cb p * (1 - 1684 / 10000) < cb p * (1 - p.α * cb p) := by nlinarith
  have h2 : p.α * (1 + 2 * fE p) ≤ 1 / 10 * (1 + 2 * fE p) :=
    mul_le_mul_of_nonneg_right hα (by linarith)
  nlinarith

theorem NE_lt : cb p ^ 2 + 1 + fE p < 466 / 100 * fE p := by
  have h := W.bE_lt
  have hb1 := W.b_lo; have hE := W.E_lo; have hE2 := W.E_hi
  have hb : cb p < 15633 / 10000 * fE p := by nlinarith
  have hb2 : cb p ^ 2 < (15633 / 10000) ^ 2 * fE p ^ 2 := by nlinarith
  have hE3 : fE p ^ 2 ≤ 13 / 12 * fE p := by nlinarith
  nlinarith

theorem sq_le_one : √((1 - p.α * cb p) ^ 2 + p.α ^ 2 * fE p) ≤ 1 := by
  have hab := W.inter.αb_le
  have hb1 := W.b_lo; have hE := W.E_hi; have hE1 := W.E_lo; have hα := W.hα; have ha := W.α0
  have h : (1 - p.α * cb p) ^ 2 + p.α ^ 2 * fE p ≤ 1 := by
    have h1 : p.α * cb p ^ 2 ≤ cb p / 2 := by nlinarith
    have h2 : p.α * fE p ≤ 1 / 10 * (13 / 12) := by nlinarith
    have h3 : p.α * (cb p ^ 2 + fE p) ≤ 2 * cb p := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h3 ha.le]
  calc √((1 - p.α * cb p) ^ 2 + p.α ^ 2 * fE p) ≤ √1 := Real.sqrt_le_sqrt h
    _ = 1 := Real.sqrt_one

end S44

/-- **Section 4.4, (S5).** -/
theorem cov_eq44_S5_proved (p : Params) (hp : p.Admissible) (hα : p.α ≤ 1 / 10) (h1 : 1 / 2 ≤ p.t)
    (h2 : p.t ≤ 13 / 25) :
    let b := (1 / 2 - p.δ) * p.H0
    let E := p.t / (1 - p.t)
    let N := b ^ 2 + 1 + E
    let U := π / 2 - p.width 1
    let M₁ := (1 + p.α) * E / N
    let sq := √((1 - p.α * b) ^ 2 + p.α ^ 2 * E)
    b / E < 13 / 10 / (1 - 1684 / 10000) ∧ (13 / 10 : ℝ) / (1 - 1684 / 10000) < 1565 / 1000 ∧
    N / E < 466 / 100 ∧ 1 ≤ p.s * tan U ∧
    (∀ α ∈ Icc (0 : ℝ) (1 / 10), ∀ y ∈ Icc (0 : ℝ) (26 / 100),
      α + 722 / 1000 * y < (1 + α) * (1 + y) / (466 / 100)) ∧
    ∀ y ∈ Icc (0 : ℝ) (26 / 100), p.α + y * p.s * sq < M₁ * (1 + y * p.s * tan U) := by
  intro b E N U M₁ sq
  have W : S44 p := ⟨hp, hα, h1, h2⟩
  have hb : b = cb p := rfl
  have hE : E = fE p := rfl
  have hN : N = cb p ^ 2 + 1 + fE p := rfl
  have hM : M₁ = (1 + p.α) * fE p / (cb p ^ 2 + 1 + fE p) := rfl
  have hsq : sq = √((1 - p.α * cb p) ^ 2 + p.α ^ 2 * fE p) := rfl
  have hU : U = π / 2 - p.width 1 := rfl
  clear_value b E N U M₁ sq
  subst hb hE hN hM hsq hU
  have hE0 := W.E_pos
  have hE1 := W.E_lo
  have hNE := W.NE_lt
  have hN0 : 0 < cb p ^ 2 + 1 + fE p := by nlinarith
  have hbil : ∀ α ∈ Icc (0 : ℝ) (1 / 10), ∀ y ∈ Icc (0 : ℝ) (26 / 100),
      α + 722 / 1000 * y < (1 + α) * (1 + y) / (466 / 100) := by
    intro α hα y hy
    rw [lt_div_iff₀ (by norm_num)]
    nlinarith [mul_nonneg hα.1 hy.1, hα.2, hy.2]
  refine ⟨?_, by norm_num, ?_, W.sTanU_ge, hbil, ?_⟩
  · rw [div_lt_div_iff₀ hE0 (by norm_num)]
    linarith [W.bE_lt]
  · rw [div_lt_iff₀ hE0]; linarith
  · intro y hy
    have hy0 := hy.1
    have hg := W.sTanU_ge
    have hs := W.s_pos
    have hs1 := W.s_hi
    have hsq1 := W.sq_le_one
    have ha := W.α0
    have hM1 : (1 + p.α) / (466 / 100) < (1 + p.α) * fE p / (cb p ^ 2 + 1 + fE p) := by
      rw [div_lt_div_iff₀ (by norm_num) hN0]
      nlinarith [mul_pos (show 0 < 1 + p.α by linarith)
        (show 0 < 466 / 100 * fE p - (cb p ^ 2 + 1 + fE p) by linarith)]
    have hM0 : 0 ≤ (1 + p.α) * fE p / (cb p ^ 2 + 1 + fE p) :=
      div_nonneg (mul_nonneg (by linarith) hE0.le) hN0.le
    have k1 := mul_le_mul_of_nonneg_left (show 1 + y ≤ 1 + y * (p.s * tan (π / 2 - p.width 1))
      by nlinarith) hM0
    have k2 := mul_lt_mul_of_pos_right hM1 (show (0 : ℝ) < 1 + y by linarith)
    have k3 := hbil p.α ⟨ha.le, W.hα⟩ y hy
    have k4 := mul_le_mul_of_nonneg_left hsq1 (mul_nonneg hy0 hs.le)
    have k5 := mul_le_mul_of_nonneg_left hs1 hy0
    have e1 : (1 + p.α) / (466 / 100) * (1 + y) = (1 + p.α) * (1 + y) / (466 / 100) := by ring
    have e2 : y * p.s * tan (π / 2 - p.width 1) = y * (p.s * tan (π / 2 - p.width 1)) := by ring
    rw [e2]
    nlinarith

/-- The algebra behind `I ≤ I_b + .722 (V - V_b)`. -/
theorem I_le_alg {b E t s V Vb : ℝ} (hs : 0 < s) (hs2 : s ^ 2 = t) (hs1 : s ≤ 722 / 1000)
    (hbE : E ≤ b) (hE1 : 1 ≤ E) (hV0 : 0 ≤ V) (hVb0 : 0 < Vb) (hVs : V * s ≤ 1)
    (hVbs : Vb * s ≤ 1)
    (hd : (V ^ 2 - Vb ^ 2) * (t * (b ^ 2 + 1 + E) * (E ^ 2 + 1 + E)) = b ^ 2 - E ^ 2) :
    b / (b ^ 2 + 1 + E) ≤ E / (E ^ 2 + 1 + E) + 722 / 1000 * (V - Vb) := by
  have hN0 : 0 < b ^ 2 + 1 + E := by nlinarith
  have hNE0 : 0 < E ^ 2 + 1 + E := by nlinarith
  have ht : 0 < t := by rw [← hs2]; positivity
  have hI : (b / (b ^ 2 + 1 + E) - E / (E ^ 2 + 1 + E)) * ((b ^ 2 + 1 + E) * (E ^ 2 + 1 + E)) =
      (b - E) * (1 + E - b * E) := by
    have h1 := hN0.ne'; have h2 := hNE0.ne'
    field_simp
    ring
  have hP2 : 2 * (1 + E - b * E) ≤ b + E := by
    nlinarith [mul_nonneg (sub_nonneg.2 hbE) (show (0 : ℝ) ≤ 1 + 2 * E by linarith),
      mul_nonneg (sub_nonneg.2 hE1) (show (0 : ℝ) ≤ E + 1 by linarith)]
  have hVt : (V + Vb) * t ≤ 2 * s := by
    rw [← hs2]
    nlinarith [mul_le_mul_of_nonneg_right hVs hs.le, mul_le_mul_of_nonneg_right hVbs hs.le]
  have key : (b - E) * (1 + E - b * E) * ((V + Vb) * t) ≤ 722 / 1000 * ((b - E) * (b + E)) := by
    rcases le_or_gt (1 + E - b * E) 0 with hP | hP
    · have h1 : (b - E) * (1 + E - b * E) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hP
      have h2 : 0 ≤ (V + Vb) * t := mul_nonneg (by linarith) ht.le
      have h3 : 0 ≤ (b - E) * (b + E) := mul_nonneg (by linarith) (by linarith)
      nlinarith [mul_nonpos_of_nonpos_of_nonneg h1 h2]
    · have hBP : 0 ≤ (b - E) * (1 + E - b * E) := mul_nonneg (by linarith) hP.le
      have h1 := mul_le_mul_of_nonneg_left hVt hBP
      have h2 : (b - E) * (1 + E - b * E) * (2 * s) ≤
          (b - E) * (1 + E - b * E) * (2 * (722 / 1000)) :=
        mul_le_mul_of_nonneg_left (by linarith) hBP
      have h3 := mul_le_mul_of_nonneg_left hP2 (show 0 ≤ b - E by linarith)
      nlinarith
  have hpos : 0 < (V + Vb) * (t * (b ^ 2 + 1 + E) * (E ^ 2 + 1 + E)) :=
    mul_pos (by linarith) (mul_pos (mul_pos ht hN0) hNE0)
  have lhs : (b / (b ^ 2 + 1 + E) - E / (E ^ 2 + 1 + E)) *
      ((V + Vb) * (t * (b ^ 2 + 1 + E) * (E ^ 2 + 1 + E))) =
      (b - E) * (1 + E - b * E) * ((V + Vb) * t) := by
    rw [← hI]; ring
  have rhs : 722 / 1000 * (V - Vb) * ((V + Vb) * (t * (b ^ 2 + 1 + E) * (E ^ 2 + 1 + E))) =
      722 / 1000 * ((b - E) * (b + E)) := by
    linear_combination (722 / 1000 : ℝ) * hd
  have hmul : (b / (b ^ 2 + 1 + E) - E / (E ^ 2 + 1 + E)) *
      ((V + Vb) * (t * (b ^ 2 + 1 + E) * (E ^ 2 + 1 + E))) ≤
      722 / 1000 * (V - Vb) * ((V + Vb) * (t * (b ^ 2 + 1 + E) * (E ^ 2 + 1 + E))) := by
    rw [lhs, rhs]; exact key
  have := le_of_mul_le_mul_right hmul hpos
  linarith

namespace S44

variable {p : Params} (W : S44 p)
include W

theorem Q_pos : 0 < 1 - p.t + p.t ^ 2 := by nlinarith [sq_nonneg (p.t - 1 / 2)]

theorem NE_pos : 0 < fE p ^ 2 + 1 + fE p := by have := W.E_pos; positivity

theorem N_pos : 0 < cb p ^ 2 + 1 + fE p := by have := W.E_pos; positivity

theorem ratio_eq : (fE p ^ 2 + fE p) / (fE p ^ 2 + 1 + fE p) = p.t / (1 - p.t + p.t ^ 2) := by
  rw [div_eq_div_iff W.NE_pos.ne' W.Q_pos.ne']
  have ht : 1 - p.t ≠ 0 := W.t1'.ne'
  unfold fE
  field_simp
  ring

theorem Ib_eq : fE p / (fE p ^ 2 + 1 + fE p) = p.t * (1 - p.t) / (1 - p.t + p.t ^ 2) := by
  rw [div_eq_div_iff W.NE_pos.ne' W.Q_pos.ne']
  have ht : 1 - p.t ≠ 0 := W.t1'.ne'
  unfold fE
  field_simp
  ring

theorem Vb_eq : √((fE p ^ 2 + fE p) / (fE p ^ 2 + 1 + fE p)) / p.s = 1 / √(1 - p.t + p.t ^ 2) := by
  rw [W.ratio_eq, Real.sqrt_div W.t0.le]
  have h1 : √p.t ≠ 0 := (Real.sqrt_pos.mpr W.t0).ne'
  have h2 : √(1 - p.t + p.t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr W.Q_pos).ne'
  unfold Params.s
  field_simp

/-- `V = √((b² + E)/(N t))`. -/
theorem V_eq : sin (π / 2 - p.width 1) / p.s = √((cb p ^ 2 + fE p) / ((cb p ^ 2 + 1 + fE p) * p.t)) := by
  rw [W.sinU, Real.sqrt_div (by have := W.E_pos; positivity), Real.sqrt_mul W.N_pos.le]
  unfold fc2 Params.s
  rw [div_div]

theorem Vb_sq_eq : (1 / √(1 - p.t + p.t ^ 2)) ^ 2 = 1 / (1 - p.t + p.t ^ 2) := by
  rw [div_pow, Real.sq_sqrt W.Q_pos.le, one_pow]

theorem V_sq_eq : (sin (π / 2 - p.width 1) / p.s) ^ 2 =
    (cb p ^ 2 + fE p) / ((cb p ^ 2 + 1 + fE p) * p.t) := by
  rw [W.V_eq, Real.sq_sqrt (by have := W.E_pos; have := W.N_pos; have := W.t0; positivity)]

/-- `(V² - V_b²) t N N_E = b² - E²`. -/
theorem V_diff : ((sin (π / 2 - p.width 1) / p.s) ^ 2 - (1 / √(1 - p.t + p.t ^ 2)) ^ 2) *
    (p.t * (cb p ^ 2 + 1 + fE p) * (fE p ^ 2 + 1 + fE p)) = cb p ^ 2 - fE p ^ 2 := by
  rw [W.V_sq_eq, W.Vb_sq_eq]
  have hr := W.ratio_eq
  have hN := W.N_pos; have hNE := W.NE_pos; have hQ := W.Q_pos; have ht := W.t0
  rw [div_eq_div_iff hNE.ne' hQ.ne'] at hr
  have e1 : (cb p ^ 2 + fE p) / ((cb p ^ 2 + 1 + fE p) * p.t) *
      (p.t * (cb p ^ 2 + 1 + fE p) * (fE p ^ 2 + 1 + fE p)) =
      (cb p ^ 2 + fE p) * (fE p ^ 2 + 1 + fE p) := by
    rw [div_mul_eq_mul_div, div_eq_iff (mul_pos hN ht).ne']; ring
  have e2 : 1 / (1 - p.t + p.t ^ 2) * (p.t * (cb p ^ 2 + 1 + fE p) * (fE p ^ 2 + 1 + fE p)) =
      (cb p ^ 2 + 1 + fE p) * (fE p ^ 2 + fE p) := by
    rw [div_mul_eq_mul_div, one_mul, div_eq_iff hQ.ne']
    linear_combination (-(cb p ^ 2 + 1 + fE p)) * hr
  rw [sub_mul, e1, e2]
  ring

theorem Vb_nonneg : 0 ≤ 1 / √(1 - p.t + p.t ^ 2) := by positivity

theorem V_nonneg : 0 ≤ sin (π / 2 - p.width 1) / p.s := by rw [W.V_eq]; positivity

theorem Vb_s_le : 1 / √(1 - p.t + p.t ^ 2) * p.s ≤ 1 := by
  have hQ := W.Q_pos
  have h1 : 0 < √(1 - p.t + p.t ^ 2) := Real.sqrt_pos.mpr hQ
  rw [div_mul_eq_mul_div, one_mul, div_le_one h1]
  unfold Params.s
  apply Real.sqrt_le_sqrt
  nlinarith [sq_nonneg (1 - p.t)]

theorem V_s_le : sin (π / 2 - p.width 1) / p.s * p.s ≤ 1 := by
  rw [div_mul_cancel₀ _ W.s_pos.ne']
  exact sin_le_one _

theorem Vb_le_V : 1 / √(1 - p.t + p.t ^ 2) ≤ sin (π / 2 - p.width 1) / p.s := by
  have hd := W.V_diff
  have hb := W.E_le_b
  have hE := W.E_pos
  have hpos : 0 < p.t * (cb p ^ 2 + 1 + fE p) * (fE p ^ 2 + 1 + fE p) := by
    exact mul_pos (mul_pos W.t0 W.N_pos) W.NE_pos
  have h2 : 0 ≤ cb p ^ 2 - fE p ^ 2 := by nlinarith
  have h3 : (1 / √(1 - p.t + p.t ^ 2)) ^ 2 ≤ (sin (π / 2 - p.width 1) / p.s) ^ 2 := by
    by_contra hc
    have hc' := not_le.mp hc
    have : ((sin (π / 2 - p.width 1) / p.s) ^ 2 - (1 / √(1 - p.t + p.t ^ 2)) ^ 2) *
        (p.t * (cb p ^ 2 + 1 + fE p) * (fE p ^ 2 + 1 + fE p)) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) hpos
    linarith
  by_contra hc
  have hlt := not_le.mp hc
  have := mul_self_lt_mul_self W.V_nonneg hlt
  nlinarith

theorem Ib_le : p.t * (1 - p.t) / (1 - p.t + p.t ^ 2) ≤ 1 / 3 := by
  rw [div_le_iff₀ W.Q_pos]
  nlinarith [sq_nonneg (2 * p.t - 1)]

theorem I_diff : (cb p / (cb p ^ 2 + 1 + fE p) - fE p / (fE p ^ 2 + 1 + fE p)) *
    ((cb p ^ 2 + 1 + fE p) * (fE p ^ 2 + 1 + fE p)) =
    (cb p - fE p) * (1 + fE p - cb p * fE p) := by
  have hN := W.N_pos.ne'; have hNE := W.NE_pos.ne'
  field_simp
  ring

/-- `I ≤ I_b + .722 (V - V_b)`. -/
theorem I_le : cb p / (cb p ^ 2 + 1 + fE p) ≤
    p.t * (1 - p.t) / (1 - p.t + p.t ^ 2) +
      722 / 1000 * (sin (π / 2 - p.width 1) / p.s - 1 / √(1 - p.t + p.t ^ 2)) := by
  rw [← W.Ib_eq]
  exact I_le_alg W.s_pos W.s_sq (by linarith [W.s_hi]) W.E_le_b W.E_lo W.V_nonneg
    (div_pos one_pos (Real.sqrt_pos.mpr W.Q_pos)) W.V_s_le W.Vb_s_le W.V_diff

theorem I_ge : 332 / 1000 ≤ cb p / (cb p ^ 2 + 1 + fE p) := by
  rw [le_div_iff₀ W.N_pos]
  have hb := W.b_hi; have hbE := W.E_le_b; have hE1 := W.E_lo; have hE2 := W.E_hi
  nlinarith [mul_nonneg (sub_nonneg.2 hbE) (show (0 : ℝ) ≤ 1684 / 1000 - cb p by linarith),
    mul_nonneg (sub_nonneg.2 hbE) (show (0 : ℝ) ≤ 4409 / 10000 - 332 / 1000 * fE p by linarith),
    mul_nonneg (sub_nonneg.2 hE1) (show (0 : ℝ) ≤ 13 / 12 - fE p by linarith)]

theorem I_nonneg : 0 ≤ cb p / (cb p ^ 2 + 1 + fE p) :=
  div_nonneg (by linarith [W.b_lo]) W.N_pos.le

theorem width_nonneg (i : Fin 5) : 0 ≤ p.width i := by
  unfold Params.width
  exact Real.arcsin_nonneg.mpr (by positivity)

theorem Y_nonneg (hL : 0 < π / 2 - ∑ i, p.width i) :
    0 ≤ tan ((π / 2 - ∑ i, p.width i) / 2) / p.s := by
  have hsum : 0 ≤ ∑ i, p.width i := Finset.sum_nonneg (fun i _ => W.width_nonneg i)
  refine div_nonneg ?_ W.s_pos.le
  exact tan_nonneg_of_nonneg_of_le_pi_div_two (by linarith) (by linarith [pi_pos])

end S44

/-- **Section 4.4, the horizontal tests.** -/
theorem cov_eq44_horizontal_proved (p : Params) (hp : p.Admissible) (hα : p.α ≤ 1 / 10)
    (h1 : 1 / 2 ≤ p.t) (h2 : p.t ≤ 13 / 25) :
    let b := (1 / 2 - p.δ) * p.H0
    let E := p.t / (1 - p.t)
    let N := b ^ 2 + 1 + E
    let U := π / 2 - p.width 1
    let I := b / N
    let V := sin U / p.s
    let Vb := 1 / √(1 - p.t + p.t ^ 2)
    let Ib := p.t * (1 - p.t) / (1 - p.t + p.t ^ 2)
    √((E ^ 2 + E) / (E ^ 2 + 1 + E)) / p.s = Vb ∧ E / (E ^ 2 + 1 + E) = Ib ∧
    1154 / 1000 < Vb ∧ Ib ≤ 1 / 3 ∧ Vb ≤ V ∧ I ≤ Ib + 722 / 1000 * (V - Vb) ∧
    332 / 1000 ≤ I ∧ √p.t < 722 / 1000 ∧
    (∀ y ∈ Icc (0 : ℝ) (26 / 100),
      I * (1 + p.s * tan U * y) ≤
        (1 + 143 / 100 * y) / 3 + 722 / 1000 * (1 + 143 / 100 * y) * (V - Vb) ∧
      722 / 1000 * (1 + 143 / 100 * y) < 1) ∧
    ∀ h, (∀ j, p.z j ≤ p.z h) → 0 < π / 2 - ∑ i, p.width i →
      (1 - I * (1 + p.s * tan U * (tan ((π / 2 - ∑ i, p.width i) / 2) / p.s))) * cos (p.A h) +
          tan ((π / 2 - ∑ i, p.width i) / 2) / p.s ≤
        668 / 1000 * cos (p.A h) + tan ((π / 2 - ∑ i, p.width i) / 2) / p.s ∧
      668 / 1000 * cos (p.A h) + tan ((π / 2 - ∑ i, p.width i) / 2) / p.s ≤ cos (p.A h) := by
  intro b E N U I V Vb Ib
  have W : S44 p := ⟨hp, hα, h1, h2⟩
  have hb : b = cb p := rfl
  have hE : E = fE p := rfl
  have hN : N = cb p ^ 2 + 1 + fE p := rfl
  have hU : U = π / 2 - p.width 1 := rfl
  have hI : I = cb p / (cb p ^ 2 + 1 + fE p) := rfl
  have hV : V = sin (π / 2 - p.width 1) / p.s := rfl
  have hVb : Vb = 1 / √(1 - p.t + p.t ^ 2) := rfl
  have hIb : Ib = p.t * (1 - p.t) / (1 - p.t + p.t ^ 2) := rfl
  clear_value b E N U I V Vb Ib
  subst hb hE hN hU hI hV hVb hIb
  have hIle := W.I_le
  have hIge := W.I_ge
  have hI0 := W.I_nonneg
  have hIb3 := W.Ib_le
  have hVV := W.Vb_le_V
  have hg := W.sTanU_lt
  have hg0 := W.sTanU_nonneg
  refine ⟨W.Vb_eq, W.Ib_eq, ?_, hIb3, hVV, hIle, hIge, ?_, ?_, ?_⟩
  · -- `V_b > 1.154`
    have hQ := W.Q_pos
    have hQ1 : 1 - p.t + p.t ^ 2 ≤ 7504 / 10000 := by nlinarith [W.h1, W.h2]
    have hsQ : √(1 - p.t + p.t ^ 2) < 8663 / 10000 := by
      rw [Real.sqrt_lt' (by norm_num)]; linarith
    have h0 : 0 < √(1 - p.t + p.t ^ 2) := Real.sqrt_pos.mpr hQ
    rw [lt_div_iff₀ h0]
    linarith
  · rw [Real.sqrt_lt' (by norm_num)]; linarith [W.h2]
  · intro y hy
    have hy0 := hy.1
    refine ⟨?_, by nlinarith [hy.2]⟩
    have k1 := mul_le_mul_of_nonneg_left (show p.s * tan (π / 2 - p.width 1) * y ≤ 143 / 100 * y
      from mul_le_mul_of_nonneg_right hg.le hy0) hI0
    have k2 := mul_le_mul_of_nonneg_right (show cb p / (cb p ^ 2 + 1 + fE p) ≤ 1 / 3 +
      722 / 1000 * (sin (π / 2 - p.width 1) / p.s - 1 / √(1 - p.t + p.t ^ 2)) by linarith)
      (show (0 : ℝ) ≤ 1 + 143 / 100 * y by linarith)
    nlinarith
  · intro h hwide hL
    have hY0 := W.Y_nonneg hL
    have hc : 0 < cos (p.A h) := W.zpos h
    set Y := tan ((π / 2 - ∑ i, p.width i) / 2) / p.s with hYdef
    constructor
    · have hgY : 0 ≤ p.s * tan (π / 2 - p.width 1) * Y := mul_nonneg hg0 hY0
      have k1 : cb p / (cb p ^ 2 + 1 + fE p) ≤
          cb p / (cb p ^ 2 + 1 + fE p) * (1 + p.s * tan (π / 2 - p.width 1) * Y) := by
        nlinarith [mul_nonneg hI0 hgY]
      have k2 : 1 - cb p / (cb p ^ 2 + 1 + fE p) * (1 + p.s * tan (π / 2 - p.width 1) * Y) ≤
          668 / 1000 := by linarith
      nlinarith [mul_le_mul_of_nonneg_right k2 hc.le]
    · -- `Y ≤ .332 cos θ`
      have hπ := pi_pos
      have hAh0 := W.hp.A_pos h
      obtain ⟨j, k, hj, hk, hjk⟩ := other_two h
      have hAj := W.A_le h j (hwide j)
      have hAk := W.A_le h k (hwide k)
      have hsum := A_sum_perm p W.hp.A_sum h j k hj hk hjk
      have hA3 : p.A h ≤ π / 3 := by linarith
      suffices hY : Y ≤ 332 / 1000 * cos (p.A h) by linarith
      rcases le_or_gt (p.A h) (π / 4) with hA | hA
      · have hy := W.y_piece1 h hwide hL hA
        rw [← hYdef] at hy
        have hcos := one_sub_sq_div_two_le_cos (x := p.A h)
        have hx : 4 * p.A h / (31416 / 10000) ≤ 4 * p.A h / π :=
          div_le_div_of_nonneg_left (by linarith) hπ (by linarith [pi_lt_d4])
        have hsq : p.A h * p.A h ≤ p.A h * (π / 4) := mul_le_mul_of_nonneg_left hA hAh0.le
        have hπA : p.A h * π ≤ p.A h * (31416 / 10000) :=
          mul_le_mul_of_nonneg_left (by linarith [pi_lt_d4]) hAh0.le
        nlinarith
      · have hy := W.y_piece2 h hwide hL hA.le
        rw [← hYdef] at hy
        have hq : (π / 3 - p.A h) / (π / 12) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith
        have hcos : cos (π / 3) ≤ cos (p.A h) :=
          cos_le_cos_of_nonneg_of_le_pi hAh0.le (by linarith) hA3
        rw [cos_pi_div_three] at hcos
        nlinarith

end EqD
end Coverage
end FiveZones
