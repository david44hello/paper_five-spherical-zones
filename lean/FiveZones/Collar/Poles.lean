/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Family
public import FiveZones.Checks
public import FiveZones.Collar.Real

/-! # Section 5.5: the five poles of the family for `63/64 ≤ t`, compared with `t = 1`

For `63/64 ≤ t` the interior formula of (2.2) applies: `α H₀ = 1`. Writing `A = (1/2 + δ) H₀` and
`B = (1/2 - δ) H₀` for the longitudinal coefficients (the paper's `a ≥ b`), we show
`63 ≤ B ≤ A` and `63 H ≤ 8 B`, which give the distinguished bounds of Section 5.5, and
`1 - t ≤ 1/A + 1/B`, which bounds the distinguished half-widths from below (Section 5.5).
The horizontal unit pole `hw c` is `cos θ · n_c - sin θ · e₀` with `θ = arctan (s z_c)`, its
half-width (Section 5.5). -/

@[expose] public section
noncomputable section
namespace FiveZones.Collar

open Real SphericalZones FiveZones
open scoped RealInnerProductSpace BigOperators

/-! ## Coordinates -/

theorem inner4 (a0 a1 a2 a3 b0 b1 b2 b3 : ℝ) :
    ⟪(!₂[a0, a1, a2, a3] : Vec 4), !₂[b0, b1, b2, b3]⟫ =
      a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_succ]
  ring

theorem inner3 (x y : Vec 3) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_succ]
  ring

theorem norm_sq3 (Y : Vec 3) : ‖Y‖ ^ 2 = Y 0 ^ 2 + Y 1 ^ 2 + Y 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner3]
  ring

theorem norm_pos3 (Y : Vec 3) (hY0 : 0 < Y 0) : 0 < ‖Y‖ := by
  have h := norm_sq3 Y
  have hsq : 0 < ‖Y‖ ^ 2 := by nlinarith [sq_nonneg (Y 1), sq_nonneg (Y 2)]
  rcases (norm_nonneg Y).lt_or_eq with hlt | heq
  · exact hlt
  · rw [← heq] at hsq
    norm_num at hsq

/-- The endpoint program's coordinates `(e₀, V₁, V₂)` inside `(e₀, e₁, V₁, V₂)`. -/
def embed (Y : Vec 3) : Vec 4 := !₂[Y 0, 0, Y 1, Y 2]

theorem norm_embed (Y : Vec 3) : ‖embed Y‖ = ‖Y‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, embed, inner4, inner3]
  congr 1
  ring

theorem norm_dist (A K : ℝ) : ‖(!₂[A, K, 0, 0] : Vec 4)‖ = √(A ^ 2 + K ^ 2) := by
  rw [norm_eq_sqrt_real_inner, inner4]
  congr 1
  ring

theorem norm_horiz {y n1 n2 : ℝ} (hy : 0 < y) (hn : n1 ^ 2 + n2 ^ 2 = 1) :
    ‖(!₂[-1, 0, n1 / y, n2 / y] : Vec 4)‖ = √(1 + y ^ 2) / y := by
  have hy2 : y ^ 2 ≠ 0 := by positivity
  have h1 : (-1 : ℝ) * -1 + 0 * 0 + n1 / y * (n1 / y) + n2 / y * (n2 / y) =
      (√(1 + y ^ 2) / y) ^ 2 := by
    rw [div_pow, sq_sqrt (by positivity), add_div, div_self hy2]
    have h2 : (-1 : ℝ) * -1 + 0 * 0 + n1 / y * (n1 / y) + n2 / y * (n2 / y) =
        1 + (n1 ^ 2 + n2 ^ 2) / y ^ 2 := by ring
    rw [h2, hn]
    ring
  rw [norm_eq_sqrt_real_inner, inner4, h1, sqrt_sq (by positivity)]

/-! ## Facts about the family that need no parameter bounds -/

section Plain

variable (p : Params)

theorem n_sq (c : Fin 3) : p.n₁ c ^ 2 + p.n₂ c ^ 2 = 1 := by
  fin_cases c <;> simp [Params.n₁, Params.n₂, cos_sq_add_sin_sq]

theorem scaledPole_hw (c : Fin 3) : p.scaledPole (hw c) = p.horizPole c := by
  fin_cases c <;> rfl

theorem width_zero : p.width 0 = arcsin (1 / √(((1 / 2 + p.δ) * p.H0) ^ 2 + p.H ^ 2)) := by
  rw [Params.width, show p.scaledPole 0 = !₂[(1 / 2 + p.δ) * p.H0, p.H, 0, 0] from rfl,
    norm_dist]

theorem width_one : p.width 1 = arcsin (1 / √(((1 / 2 - p.δ) * p.H0) ^ 2 + p.H ^ 2)) := by
  rw [Params.width, show p.scaledPole 1 = !₂[(1 / 2 - p.δ) * p.H0, -p.H, 0, 0] from rfl,
    norm_dist, neg_sq]

end Plain

/-! ## The interior branch near `t = 1` -/

section Family

variable (p : Params) (hp : p.Admissible) (ht : 63 / 64 ≤ p.t)
include hp

theorem tm_bound : p.t * (1 + 2 * p.α) ≤ 1 - 2 * p.α := by
  have h := hp.t_le
  unfold Params.tm at h
  rwa [le_div_iff₀ (by linarith [hp.α_pos])] at h

theorem t_lt_one : p.t < 1 := by
  have h := tm_bound p hp
  nlinarith [hp.α_pos]

theorem X_nonneg : 0 ≤ 1 - 4 * p.α ^ 2 - (1 + 2 * p.α) ^ 2 * p.t := by
  have h := tm_bound p hp
  nlinarith [mul_nonneg (by linarith [hp.α_pos] : (0 : ℝ) ≤ 1 + 2 * p.α)
    (by linarith : (0 : ℝ) ≤ 1 - 2 * p.α - p.t * (1 + 2 * p.α))]

theorem z_pos (c : Fin 3) : 0 < p.z c :=
  cos_pos_of_mem_Ioo ⟨by linarith [hp.A_pos c, pi_pos], hp.A_lt c⟩

include ht

theorem s_bounds : 0 < p.s ∧ p.s ^ 2 = p.t ∧ p.s ≤ 1 ∧ 9 / 10 ≤ p.s := by
  have ht1 := t_lt_one p hp
  have hs : 0 < p.s := sqrt_pos.mpr hp.t_pos
  have hs2 : p.s ^ 2 = p.t := sq_sqrt hp.t_pos.le
  exact ⟨hs, hs2, by nlinarith, by nlinarith⟩

theorem not_le_tj : ¬ p.t ≤ p.tj := by
  unfold Params.tj Params.e
  intro h
  linarith [hp.α_pos]

theorem H0_eq : p.H0 = 1 / p.α := by
  unfold Params.H0 Params.invH0sq
  rw [ite_eq_right (not_le_tj p hp ht), sqrt_sq hp.α_pos.le]

theorem αH0 : p.α * p.H0 = 1 := by
  rw [H0_eq p hp ht, mul_one_div_cancel hp.α_pos.ne']

theorem δ_eq : p.δ = 1 / 2 * √((1 - 4 * p.α ^ 2 - (1 + 2 * p.α) ^ 2 * p.t) / (1 - p.t)) := by
  unfold Params.δ
  rw [ite_eq_right (not_le_tj p hp ht)]

theorem δ_nonneg : 0 ≤ p.δ := by
  rw [δ_eq p hp ht]
  positivity

theorem δ_sq : p.δ ^ 2 = (1 - 4 * p.α ^ 2 - (1 + 2 * p.α) ^ 2 * p.t) / (4 * (1 - p.t)) := by
  have hw : 0 < 1 - p.t := by linarith [t_lt_one p hp]
  rw [δ_eq p hp ht, mul_pow, sq_sqrt (div_nonneg (X_nonneg p hp) hw.le),
    show (4 : ℝ) * (1 - p.t) = (1 - p.t) * 4 by ring, ← div_div]
  ring

/-- `b ≥ E`: `α E ≤ 1/2 - δ` with `E = t / (1 - t)` (Section 5.2). -/
theorem half_sub_δ_ge : p.α * (p.t / (1 - p.t)) ≤ 1 / 2 - p.δ := by
  have hα := hp.α_pos
  have hw : 0 < 1 - p.t := by linarith [t_lt_one p hp]
  have hw' : 1 - p.t ≠ 0 := hw.ne'
  have htm := tm_bound p hp
  have hm0 : 0 ≤ 1 / 2 - p.α * (p.t / (1 - p.t)) := by
    rw [mul_div_assoc', sub_nonneg, div_le_iff₀ hw]
    nlinarith [hp.t_pos]
  have hsq : (1 / 2 - p.α * (p.t / (1 - p.t))) ^ 2 = p.δ ^ 2 + (p.α / (1 - p.t)) ^ 2 := by
    rw [δ_sq p hp ht]
    field_simp
    ring
  have hle : p.δ ≤ 1 / 2 - p.α * (p.t / (1 - p.t)) :=
    (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (p.α / (1 - p.t))]) hm0).trans' (le_abs_self _)
  linarith

/-- `(1 - t)(1/4 - δ²) ≤ α`, i.e. `ab/(a + b) = E + α(1 + 2E) ≤ E + 1/2 ≤ 1/(1 - t)`. -/
theorem prod_bound : (1 - p.t) * (1 / 4 - p.δ ^ 2) ≤ p.α := by
  have hα := hp.α_pos
  have hw : 0 < 1 - p.t := by linarith [t_lt_one p hp]
  have hw' : 1 - p.t ≠ 0 := hw.ne'
  have htm := tm_bound p hp
  have he : (1 - p.t) * (1 / 4 - p.δ ^ 2) = p.α * (p.α + p.t + p.α * p.t) := by
    rw [δ_sq p hp ht]
    field_simp
    ring
  rw [he]
  have h1 : 0 ≤ 1 - p.α - p.t - p.α * p.t := by nlinarith [mul_nonneg hα.le hp.t_pos.le]
  nlinarith [mul_nonneg hα.le h1]

/-- The distinguished longitudinal coefficients: `63 H ≤ 8 B`, `63 ≤ B ≤ A`, `1 ≤ H`. -/
theorem dist_bounds : 63 * p.H ≤ 8 * ((1 / 2 - p.δ) * p.H0) ∧ 63 ≤ (1 / 2 - p.δ) * p.H0 ∧
    (1 / 2 - p.δ) * p.H0 ≤ (1 / 2 + p.δ) * p.H0 ∧ 1 ≤ p.H := by
  have hα := hp.α_pos
  have hw : 0 < 1 - p.t := by linarith [t_lt_one p hp]
  have hB : p.t / (1 - p.t) ≤ (1 / 2 - p.δ) * p.H0 := by
    rw [H0_eq p hp ht, mul_one_div, le_div_iff₀ hα]
    have := half_sub_δ_ge p hp ht
    linarith
  obtain ⟨σ, hσ, hσsq, hH⟩ : ∃ σ : ℝ, 0 < σ ∧ σ ^ 2 = 1 - p.t ∧ p.H = 1 / σ :=
    ⟨√(1 - p.t), sqrt_pos.mpr hw, sq_sqrt hw.le, rfl⟩
  have hσ8 : σ ≤ 1 / 8 := by nlinarith
  have hE63 : 63 ≤ p.t / (1 - p.t) := by
    rw [le_div_iff₀ hw]
    linarith
  have hHE : 63 * p.H ≤ 8 * (p.t / (1 - p.t)) := by
    rw [hH, ← hσsq, mul_one_div, mul_div_assoc', div_le_div_iff₀ hσ (by positivity)]
    nlinarith [mul_nonneg hσ.le (by linarith : (0 : ℝ) ≤ 8 * p.t - 63 * σ)]
  have hδ := δ_nonneg p hp ht
  have hH0 : 0 < p.H0 := by
    rw [H0_eq p hp ht]
    positivity
  refine ⟨by linarith, by linarith, by nlinarith [mul_nonneg hδ hH0.le], ?_⟩
  rw [hH, le_div_iff₀ hσ]
  linarith

/-- `1 - t ≤ 1/A + 1/B`. -/
theorem recip_sum : 1 - p.t ≤ 1 / ((1 / 2 + p.δ) * p.H0) + 1 / ((1 / 2 - p.δ) * p.H0) := by
  have hα := hp.α_pos
  have hw : 0 < 1 - p.t := by linarith [t_lt_one p hp]
  have hδ := δ_nonneg p hp ht
  have hpos1 : 0 < 1 / 2 + p.δ := by linarith
  have hpos2 : 0 < 1 / 2 - p.δ := by
    have h1 := half_sub_δ_ge p hp ht
    have h2 : 0 < p.α * (p.t / (1 - p.t)) := mul_pos hα (div_pos hp.t_pos hw)
    linarith
  rw [H0_eq p hp ht, mul_one_div, mul_one_div, one_div_div, one_div_div,
    div_add_div _ _ hpos1.ne' hpos2.ne', le_div_iff₀ (mul_pos hpos1 hpos2)]
  nlinarith [prod_bound p hp ht]

/-! ## The distinguished poles -/

/-- The two distinguished half-widths are at least `(63/71)(1 - t)` together (Section 5.5). -/
theorem dist_width_sum : 63 / 71 * (1 - p.t) ≤ p.width 0 + p.width 1 := by
  obtain ⟨hK, hB63, hBA, hH1⟩ := dist_bounds p hp ht
  have g0 := arcsin_ge (A := (1 / 2 + p.δ) * p.H0) (H := p.H) (by linarith) hH1 (by linarith)
  have g1 := arcsin_ge (A := (1 / 2 - p.δ) * p.H0) (H := p.H) (by linarith) hH1 hK
  have hrec := recip_sum p hp ht
  rw [width_zero p, width_one p]
  have he : 63 / 71 / ((1 / 2 + p.δ) * p.H0) + 63 / 71 / ((1 / 2 - p.δ) * p.H0) =
      63 / 71 * (1 / ((1 / 2 + p.δ) * p.H0) + 1 / ((1 / 2 - p.δ) * p.H0)) := by ring
  linarith

/-! ## The horizontal poles -/

theorem horizPole_eq (c : Fin 3) :
    p.horizPole c = !₂[-1, 0, p.n₁ c / (p.s * p.z c), p.n₂ c / (p.s * p.z c)] := by
  rw [Params.horizPole, αH0 p hp ht]

theorem norm_horizPole (c : Fin 3) :
    ‖p.horizPole c‖ = √(1 + (p.s * p.z c) ^ 2) / (p.s * p.z c) := by
  rw [horizPole_eq p hp ht]
  exact norm_horiz (mul_pos (s_bounds p hp ht).1 (z_pos p hp c)) (n_sq p c)

/-- The horizontal half-width at `t` is `arctan (s z_c)`. -/
theorem width_hw (c : Fin 3) : p.width (hw c) = arctan (p.s * p.z c) := by
  rw [Params.width, scaledPole_hw, norm_horizPole p hp ht c, one_div_div, arctan_eq_arcsin]

/-- The horizontal unit pole is `cos θ · n_c - sin θ · e₀` with `θ = arctan (s z_c)`. -/
theorem inner_pole_hw (c : Fin 3) (Y : Vec 3) :
    ⟪p.pole (hw c), embed Y⟫ = (p.n₁ c * Y 1 + p.n₂ c * Y 2) * cos (arctan (p.s * p.z c)) -
      Y 0 * sin (arctan (p.s * p.z c)) := by
  have hs := (s_bounds p hp ht).1
  have hz := z_pos p hp c
  have hy : 0 < p.s * p.z c := mul_pos hs hz
  have hs' : p.s ≠ 0 := hs.ne'
  have hz' : p.z c ≠ 0 := hz.ne'
  have hsq : √(1 + (p.s * p.z c) ^ 2) ≠ 0 := by positivity
  rw [Params.pole, scaledPole_hw, real_inner_smul_left, norm_horizPole p hp ht c,
    horizPole_eq p hp ht c, embed, inner4, sin_arctan, cos_arctan]
  field_simp
  ring

/-- The three horizontal widths lose at most `(63/71)(1 - t)` between `t` and `t = 1`
(Section 5.5). -/
theorem three_loss : 3 * ((1 - p.s) / (1 + p.s)) ≤ 63 / 71 * (1 - p.t) := by
  obtain ⟨hs, hs2, hs1, hs9⟩ := s_bounds p hp ht
  rw [← hs2, mul_div_assoc', div_le_iff₀ (by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.2 hs1) (by nlinarith : (0 : ℝ) ≤ 63 / 71 * (1 + p.s) ^ 2 - 3)]

end Family

/-! ## The endpoint program's data -/

section Endpoint

variable (p : Params) {u v : ℝ} (hy : ∀ c, π / 2 - p.A c = Checks.yAngle u v c)
include hy

theorem sin_yAngle (c : Fin 3) : sin (Checks.yAngle u v c) = p.z c := by
  rw [← hy c, sin_pi_div_two_sub, Params.z]

theorem normal_eq (c : Fin 3) : Checks.normal u v c = (p.n₁ c, p.n₂ c) := by
  have h1 := hy 1
  have h2 := hy 2
  fin_cases c <;>
    simp [Checks.normal, Params.n₁, Params.n₂, ← h1, ← h2, sin_pi_div_two_sub, cos_pi_div_two_sub]

/-- The endpoint pole is `cos θ · n_c - sin θ · e₀` with `θ = arctan z_c`. -/
theorem inner_endPole (c : Fin 3) (Y : Vec 3) :
    ⟪Checks.endPole u v c, Y⟫ = (p.n₁ c * Y 1 + p.n₂ c * Y 2) * cos (arctan (p.z c)) -
      Y 0 * sin (arctan (p.z c)) := by
  have hsq : √(1 + p.z c ^ 2) ≠ 0 := by positivity
  rw [sin_arctan, cos_arctan, inner3]
  simp only [Checks.endPole, sin_yAngle p hy c, normal_eq p hy c]
  simp
  field_simp
  ring

end Endpoint

end FiveZones.Collar
