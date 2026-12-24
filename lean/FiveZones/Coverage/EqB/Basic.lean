/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Equal.Main
public import FiveZones.Coverage.EqB.Comparisons
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! # Section 4.2, clipped branch: the printed quantities in terms of the scalars of `Equal`

With `v₁, v₂` the scaled poles: `sin β_i = 1/|v_i|`, `U = π/2 - β₂ = arctan c₂`, so
`cos U = 1/|v₂| = c`, `sin U / s = V`, `s tan U = g`; the paper's `I = m ξ c` is `α H₀ b / |v₂|²`,
and `g = u₁ · u₂ = (ab - H²)/(|v₁| |v₂|)`. The `α` allowance `cov_eq42_allowance_proved` and the
first-wall theorem `cov_eq42_wall1_proved` follow. -/

@[expose] public section
noncomputable section
namespace FiveZones.Coverage.EqB

open Real Set SphericalZones Equal
open scoped RealInnerProductSpace BigOperators

section Family

variable {p : Params}

theorem t_lt_one (hp : p.Admissible) : p.t < 1 := by
  have h1 := hp.t_le
  have h2 := hp.α_pos
  unfold Params.tm at h1
  have : (1 - 2 * p.α) / (1 + 2 * p.α) < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  linarith

theorem z_pos (hp : p.Admissible) (i : Fin 3) : 0 < p.z i :=
  cos_pos_of_mem_Ioo ⟨by linarith [hp.A_pos i, pi_pos], hp.A_lt i⟩

theorem one_lt_v (hp : p.Admissible) (i : Fin 5) : 1 < ‖p.scaledPole i‖ :=
  one_lt_norm p hp.t_pos (t_lt_one hp) (z_pos hp) i

theorem sin_width (hp : p.Admissible) (i : Fin 5) : sin (p.width i) = 1 / ‖p.scaledPole i‖ := by
  have h := one_lt_v hp i
  have h0 : 0 < 1 / ‖p.scaledPole i‖ := div_pos one_pos (by linarith)
  have h1 : 1 / ‖p.scaledPole i‖ ≤ 1 := (div_le_one (by linarith)).mpr h.le
  show sin (arcsin (1 / ‖p.scaledPole i‖)) = _
  exact sin_arcsin (by linarith) h1

theorem width_nonneg (_hp : p.Admissible) (i : Fin 5) : 0 ≤ p.width i := by
  show 0 ≤ arcsin (1 / ‖p.scaledPole i‖)
  exact arcsin_nonneg.mpr (by positivity)

theorem width_lt (hp : p.Admissible) (i : Fin 5) : p.width i < π / 2 := by
  have h := one_lt_v hp i
  show arcsin (1 / ‖p.scaledPole i‖) < π / 2
  exact arcsin_lt_pi_div_two.mpr ((div_lt_one (by linarith)).mpr h)

/-- `U = π/2 - β₂ = arctan c₂`. -/
theorem U_eq (hp : p.Admissible) : π / 2 - p.width 1 = arctan (fc2 p) := by
  have h := arcsin_inv_eq (one_lt_v hp 1)
  rw [normsq1 p (t_lt_one hp)] at h
  show π / 2 - arcsin (1 / ‖p.scaledPole 1‖) = _
  rw [h]
  unfold fc2
  ring

theorem N2_eq' (hp : p.Admissible) : fN2 p = 1 + fc2 p ^ 2 :=
  N2_eq p hp.t_pos (t_lt_one hp)

theorem cos_U (hp : p.Admissible) : cos (π / 2 - p.width 1) = fcc p := by
  rw [U_eq hp, cos_arctan, fcc, N2_eq' hp]

theorem sin_U (hp : p.Admissible) : sin (π / 2 - p.width 1) = fc2 p / √(fN2 p) := by
  rw [U_eq hp, sin_arctan, N2_eq' hp]

theorem tan_U (hp : p.Admissible) : tan (π / 2 - p.width 1) = fc2 p := by
  rw [U_eq hp, tan_arctan]

theorem V_eq (hp : p.Admissible) : sin (π / 2 - p.width 1) / p.s = fV p := by
  rw [sin_U hp, fV]
  ring

theorem sTanU (hp : p.Admissible) : p.s * tan (π / 2 - p.width 1) = fg p := by
  rw [tan_U hp, fg]

theorem normv2_sq : ‖p.scaledPole 1‖ ^ 2 = fN2 p := by
  rw [norm_sq_scaledPole_one]; rfl

theorem pole_one_zero : p.pole 1 0 = ‖p.scaledPole 1‖⁻¹ * cb p := by
  show (‖p.scaledPole 1‖⁻¹ • p.scaledPole 1) 0 = _
  rw [PiLp.smul_apply, smul_eq_mul]
  rfl

theorem fcc_eq (hp : p.Admissible) : fcc p = 1 / ‖p.scaledPole 1‖ := by
  have h := one_lt_v hp 1
  rw [fcc, ← normv2_sq, Real.sqrt_sq (by linarith)]

theorem cos_U' (hp : p.Admissible) : cos (π / 2 - p.width 1) = 1 / ‖p.scaledPole 1‖ := by
  rw [cos_U hp, fcc_eq hp]

/-- The paper's `I = m ξ c` is the scalar `fI = α H₀ b / N₂`. -/
theorem I_eq' (hp : p.Admissible) :
    (p.s * p.α * p.H0) * (p.pole 1 0 / p.s) * cos (π / 2 - p.width 1) = fI p := by
  have hs := s_pos p hp.t_pos
  have h := one_lt_v hp 1
  have hN : ‖p.scaledPole 1‖ ≠ 0 := by positivity
  have hsn : p.s ≠ 0 := hs.ne'
  rw [cos_U' hp, pole_one_zero, fI, ← normv2_sq]
  field_simp

theorem inner_v1_v2 : ⟪p.scaledPole 0, p.scaledPole 1⟫ = ca p * cb p - p.H ^ 2 := by
  rw [scaledPole_zero, scaledPole_one, inner_vec4]; ring

theorem g_eq : ⟪p.pole 0, p.pole 1⟫ =
    (ca p * cb p - p.H ^ 2) / (‖p.scaledPole 0‖ * ‖p.scaledPole 1‖) := by
  rw [Params.pole, Params.pole, real_inner_smul_left, real_inner_smul_right, inner_v1_v2]
  ring

theorem inner_v1_u2 : ⟪p.scaledPole 0, p.pole 1⟫ = (ca p * cb p - p.H ^ 2) / ‖p.scaledPole 1‖ := by
  rw [Params.pole, real_inner_smul_right, inner_v1_v2]
  ring

/-- `a + b = H₀`. -/
theorem ca_add_cb : ca p + cb p = p.H0 := by unfold ca cb; ring

/-- `(ab - H²)/N₂² = I/α - 1` (from `a + b = H₀` and `N₂² = b² + H²`). -/
theorem key_id (hp : p.Admissible) :
    (ca p * cb p - p.H ^ 2) / ‖p.scaledPole 1‖ ^ 2 = fI p / p.α - 1 := by
  have h := one_lt_v hp 1
  have hα : p.α ≠ 0 := hp.α_pos.ne'
  have hN2 : fN2 p ≠ 0 := by rw [← normv2_sq]; positivity
  rw [fI, normv2_sq, ← ca_add_cb]
  unfold fN2 at hN2 ⊢
  field_simp
  ring

end Family

/-! ### Clipped-branch bounds -/

section Clipped

variable {p : Params}

theorem clipA (hp : p.Admissible) (hα : p.α ≤ 1 / 10) (ht : p.t ≤ p.tj) : ClipA p :=
  ⟨hp.α_pos, hα, hp.t_pos, ht⟩

theorem K_nonneg (A : ClipA p) : 0 ≤ fK p := by
  rw [A.K_eq]; have := A.om_pos; positivity

theorem I_lo (A : ClipA p) : 1 / 3 ≤ fI p := by
  have := A.α0
  rw [A.I_eq, div_le_div_iff₀ (by norm_num) (by linarith)]
  linarith

theorem I_hi (A : ClipA p) : fI p ≤ 1 / 3 + 4 * p.α / 9 := by
  have := A.α0
  rw [A.I_eq, div_le_iff₀ (by linarith)]
  nlinarith

theorem g_le_one (A : ClipA p) : fg p ≤ 1 := by
  have h0 := A.g_nonneg
  have h2t := A.two_t
  have ht0 := A.t0
  have hα0 := A.α0
  have hsq : fg p ^ 2 ≤ 1 := by
    rw [A.g_sq, div_le_one A.om_pos, A.C_eq]
    nlinarith [mul_self_le_mul_self (by positivity : (0 : ℝ) ≤ 2 * p.t) h2t]
  nlinarith

/-- `m² = t (α H₀)² = e²(1 - t)/(C - 4t)`. -/
theorem m2_eq (A : ClipA p) :
    p.t * (p.α * p.H0) ^ 2 = p.e ^ 2 * (1 - p.t) / (p.C - 4 * p.t) := by
  rw [mul_pow, A.H0_sq]
  have := A.α0; have := A.t0; have := A.om_pos
  field_simp

/-- `m² ≤ e/2 = 1/2 - α` on the clipped branch. -/
theorem m2_le (A : ClipA p) : p.t * (p.α * p.H0) ^ 2 ≤ 1 / 2 - p.α := by
  rw [m2_eq A, div_le_iff₀ A.om_pos]
  have hC : p.C = p.e * (4 - p.e) := rfl
  have he : p.e = 1 - 2 * p.α := rfl
  have h2t := A.two_t
  have hα0 := A.α0
  have hα1 := A.α1
  have hprod : 0 ≤ (1 - 2 * p.α) * (1 + 2 * p.α) * (1 - 2 * p.α - 2 * p.t) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  rw [hC, he]
  nlinarith

theorem V_lo (A : ClipA p) : 2 / √3 + 4 * p.α / (3 * √3) ≤ fV p := by
  have hV := A.V_nonneg
  have hV2 := A.V_sq
  have hα0 := A.α0
  have hα1 := A.α1
  have h3 : (0 : ℝ) < √3 := by positivity
  have h33 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have e : 2 / √3 + 4 * p.α / (3 * √3) = (2 + 4 * p.α / 3) / √3 := by ring
  rw [e, div_le_iff₀ h3]
  apply le_of_sq_le_sq' (mul_nonneg hV h3.le)
  have hC := A.C_pos
  rw [A.C_eq] at hC
  rw [mul_pow, h33, hV2, A.C_eq, div_mul_eq_mul_div, le_div_iff₀ hC]
  have h2 : 0 ≤ p.α ^ 2 := sq_nonneg _
  have h3' : 0 ≤ p.α ^ 3 := by positivity
  have h4 : 0 ≤ p.α ^ 4 := by positivity
  nlinarith

end Clipped

/-! ### The `α` allowance -/

/-- Section 4.2, the remaining horizontal walls, the `α` allowance:
`1 + W ≤ (4 + y)/3 + (4α/9)(1 + y)`, the `α` term is at most `5α/9 < V - 2/√3`, and increasing one
component increases the Euclidean norm by at most the same amount. -/
theorem cov_eq42_allowance_proved (p : Params) (hp : p.Admissible) (hα : p.α ≤ 1 / 10)
    (ht : p.t ≤ p.tj) :
    let U := π / 2 - p.width 1
    let I := (p.s * p.α * p.H0) * (p.pole 1 0 / p.s) * cos U
    (∀ y ∈ Icc (0 : ℝ) (1 / 4), 1 + I * (1 + p.s * tan U * y) ≤ (4 + y) / 3 + 4 * p.α / 9 * (1 + y) ∧
      4 * p.α / 9 * (1 + y) ≤ 5 * p.α / 9) ∧
    5 * p.α / 9 < sin U / p.s - 2 / √3 ∧
    ∀ a b δ : ℝ, 0 ≤ δ → √(a ^ 2 + (b + δ) ^ 2) ≤ √(a ^ 2 + b ^ 2) + δ := by
  intro U I
  have A := clipA hp hα ht
  have hI : I = fI p := I_eq' hp
  have hg : p.s * tan U = fg p := sTanU hp
  have hα0 := A.α0
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    rw [hI, hg]
    have h1 := I_hi A
    have h2 := I_lo A
    have h3 := g_le_one A
    have h4 := A.g_nonneg
    have hy0 := hy.1
    have hy1 := hy.2
    constructor
    · have h5 : fg p * y ≤ y := by nlinarith
      have h6 : fI p * (fg p * y) ≤ (1 / 3 + 4 * p.α / 9) * y := by
        have := mul_le_mul_of_nonneg_left h5 (by linarith : (0 : ℝ) ≤ fI p)
        nlinarith
      nlinarith
    · nlinarith
  · have hV : sin U / p.s = fV p := V_eq hp
    rw [hV]
    have := V_lo A
    have h3 : (0 : ℝ) < √3 := by positivity
    have h3u : √3 ≤ 17321 / 10000 := sqrt_le_of (by norm_num) (by norm_num)
    have : 5 * p.α / 9 < 4 * p.α / (3 * √3) := by
      rw [lt_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left h3u hα0.le]
    linarith
  · intro a b δ hδ
    have h0 : 0 ≤ √(a ^ 2 + b ^ 2) := Real.sqrt_nonneg _
    apply sqrt_le_of (add_nonneg h0 hδ)
    have hb : b ≤ √(a ^ 2 + b ^ 2) := by
      calc b ≤ |b| := le_abs_self b
        _ = √(b ^ 2) := (Real.sqrt_sq_eq_abs b).symm
        _ ≤ √(a ^ 2 + b ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg a])
    have hs : √(a ^ 2 + b ^ 2) ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hb hδ]

/-! ### The first distinguished wall -/

set_option maxHeartbeats 2000000 in
/-- Section 4.2, the first distinguished wall: the margin identity
`(g cos U - sin β₁)/s = (sin β₁/s)(I/α - 2)` with `ν I/α + H² cos² U = 1` (from
`C = 4 - (1 + 2α)²`) and `(v₁ · u₂) cos U = a s ξ c - H² c² = I/α - 1`; the case bounds; the
gain exceeds `0.26`; `g > 0`; and for `y = tan r/s ≤ 1/4` the gain exceeds
`y (cos β₁ - g sin U)`, so wall 1 is strictly cleared at radius `r`. -/
theorem cov_eq42_wall1_proved (p : Params) (hp : p.Admissible) (hα : p.α ≤ 1 / 10)
    (ht : p.t ≤ p.tj) :
    let U := π / 2 - p.width 1
    let c := cos U
    let m := p.s * p.α * p.H0
    let ξ := p.pole 1 0 / p.s
    let I := m * ξ * c
    let ν := p.α * (1 + 2 * p.α) * p.t / ((1 - 2 * p.α) * (1 - p.t))
    let a := (1 / 2 + p.δ) * p.H0
    let g := ⟪p.pole 0, p.pole 1⟫
    let gain := sin (p.width 0) / p.s * (I / p.α - 2)
    (g * cos U - sin (p.width 0)) / p.s = gain ∧ p.C = 4 - (1 + 2 * p.α) ^ 2 ∧
    ν * I / p.α + p.H ^ 2 * c ^ 2 = 1 ∧
    ⟪p.scaledPole 0, p.pole 1⟫ * c = a * p.s * ξ * c - p.H ^ 2 * c ^ 2 ∧
    a * p.s * ξ * c - p.H ^ 2 * c ^ 2 = I / p.α - 1 ∧
    (p.α ≤ 8 / 100 → 206 / 1000 < I - 2 * p.α ∧ m ^ 2 + p.α ^ 2 * p.t / (1 - p.t) ≤ 51 / 100) ∧
    (8 / 100 ≤ p.α → 175 / 1000 ≤ I - 2 * p.α ∧ m ^ 2 ≤ 42 / 100 ∧
      p.α ^ 2 * p.t / (1 - p.t) < 8 / 1000) ∧
    26 / 100 < gain ∧ 0 < g ∧
    ∀ r, 0 ≤ r → r < π / 2 → tan r / p.s ≤ 1 / 4 →
      tan r / p.s * (cos (p.width 0) - g * sin U) < gain ∧
        sin (p.width 0 + r) < g * cos (U - r) := by
  intro U c m ξ I ν a g gain
  have A := clipA hp hα ht
  have hα0 := A.α0
  have ht0 := A.t0
  have ht1 := A.t1
  have hs := s_pos p ht0
  have hsn : p.s ≠ 0 := hs.ne'
  have hs2 := s_sq p ht0.le
  have hv1 := one_lt_v hp 0
  have hv2 := one_lt_v hp 1
  have hN1p : 0 < ‖p.scaledPole 0‖ := by linarith
  have hN2p : 0 < ‖p.scaledPole 1‖ := by linarith
  have hN1n : ‖p.scaledPole 0‖ ≠ 0 := hN1p.ne'
  have hN2n : ‖p.scaledPole 1‖ ≠ 0 := hN2p.ne'
  have hαn : p.α ≠ 0 := hα0.ne'
  have hN1sq : ‖p.scaledPole 0‖ ^ 2 = ca p ^ 2 + p.H ^ 2 := norm_sq_scaledPole_zero p
  -- the printed quantities
  have hI : I = fI p := I_eq' hp
  have hcU : cos U = 1 / ‖p.scaledPole 1‖ := cos_U' hp
  have hc : c = 1 / ‖p.scaledPole 1‖ := cos_U' hp
  have hξ : ξ = cb p / (‖p.scaledPole 1‖ * p.s) := by
    show p.pole 1 0 / p.s = _
    rw [pole_one_zero]
    ring
  have hsb : sin (p.width 0) = 1 / ‖p.scaledPole 0‖ := sin_width hp 0
  have hgg : g = (ca p * cb p - p.H ^ 2) / (‖p.scaledPole 0‖ * ‖p.scaledPole 1‖) := g_eq
  have ha : a = ca p := rfl
  have hkey := key_id hp
  have hIval := A.I_eq
  -- `m² = e²(1-t)/(C-4t) ≤ 1/2 - α`
  have hm2 : m ^ 2 = p.t * (p.α * p.H0) ^ 2 := by
    show (p.s * p.α * p.H0) ^ 2 = _
    rw [show p.s * p.α * p.H0 = p.s * (p.α * p.H0) by ring, mul_pow, hs2]
  have hm2le : m ^ 2 ≤ 1 / 2 - p.α := hm2 ▸ m2_le A
  have ht2 : p.t ≤ 1 / 2 - p.α := by linarith [A.two_t]
  -- the margin identity
  have hmargin : g * cos U - sin (p.width 0) = 1 / ‖p.scaledPole 0‖ * (I / p.α - 2) := by
    rw [hcU, hgg, hsb, hI]
    have e : (ca p * cb p - p.H ^ 2) / (‖p.scaledPole 0‖ * ‖p.scaledPole 1‖) *
        (1 / ‖p.scaledPole 1‖) =
        1 / ‖p.scaledPole 0‖ * ((ca p * cb p - p.H ^ 2) / ‖p.scaledPole 1‖ ^ 2) := by ring
    rw [e, hkey]
    ring
  have e1 : (g * cos U - sin (p.width 0)) / p.s = gain := by
    show _ = sin (p.width 0) / p.s * (I / p.α - 2)
    rw [hmargin, hsb]
    ring
  -- case bounds on `I - 2α`
  have hI2a : p.α ≤ 8 / 100 → 206 / 1000 < I - 2 * p.α := by
    intro h8
    rw [hI, hIval, lt_sub_iff_add_lt, lt_div_iff₀ (by linarith)]
    nlinarith
  have hI2b : 175 / 1000 ≤ I - 2 * p.α := by
    rw [hI, hIval, le_sub_iff_add_le, le_div_iff₀ (by linarith)]
    nlinarith
  have hE : p.α ^ 2 * p.t / (1 - p.t) ≤ p.α ^ 2 := by
    rw [div_le_iff₀ ht1]
    nlinarith [mul_le_mul_of_nonneg_left (show 2 * p.t ≤ 1 by linarith) (sq_nonneg p.α)]
  have hQa : p.α ≤ 8 / 100 → m ^ 2 + p.α ^ 2 * p.t / (1 - p.t) ≤ 51 / 100 := by
    intro _
    nlinarith [mul_le_mul_of_nonneg_left hα hα0.le]
  have hQb : 8 / 100 ≤ p.α → p.α ^ 2 * p.t / (1 - p.t) < 8 / 1000 := by
    intro h8
    rw [div_lt_iff₀ ht1]
    have h1 : p.α ^ 2 ≤ 1 / 100 := by nlinarith
    have h2 := mul_le_mul_of_nonneg_right h1 ht0.le
    nlinarith
  -- `α² N₁² t ≤ m² + α² t/(1-t)` (the paper's bound on `sin β₁ / s`)
  have hδ : p.δ = 1 / 2 - p.α * (1 + 2 * p.α) * p.t / (p.e * (1 - p.t)) := by
    unfold Params.δ; rw [if_pos A.tj]
  have hw0 : 0 ≤ p.α * (1 + 2 * p.α) * p.t / (p.e * (1 - p.t)) :=
    div_nonneg (mul_nonneg (mul_nonneg hα0.le (by linarith)) ht0.le) (mul_pos A.e_pos ht1).le
  have hw1 : p.α * (1 + 2 * p.α) * p.t / (p.e * (1 - p.t)) ≤ 1 := by
    rw [div_le_one (mul_pos A.e_pos ht1), A.e_eq]
    have h1 : p.α ^ 2 ≤ 1 / 100 := by nlinarith
    have h2 := mul_le_mul_of_nonneg_right h1 ht0.le
    nlinarith [mul_nonneg hα0.le ht0.le]
  have hca2 : ca p ^ 2 ≤ p.H0 ^ 2 := by
    have e : ca p = (1 - p.α * (1 + 2 * p.α) * p.t / (p.e * (1 - p.t))) * p.H0 := by
      unfold ca; rw [hδ]; ring
    rw [e, mul_pow]
    have : (1 - p.α * (1 + 2 * p.α) * p.t / (p.e * (1 - p.t))) ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg p.H0]
  have hHsq : p.H ^ 2 = 1 / (1 - p.t) := A.H_sq
  have hQ : p.α ^ 2 * (‖p.scaledPole 0‖ ^ 2 * p.t) ≤ m ^ 2 + p.α ^ 2 * p.t / (1 - p.t) := by
    rw [hN1sq, hm2, hHsq]
    have h1 : p.α ^ 2 * (ca p ^ 2 * p.t) ≤ p.t * (p.α * p.H0) ^ 2 := by
      rw [mul_pow]
      nlinarith [mul_le_mul_of_nonneg_left hca2 (mul_nonneg (sq_nonneg p.α) ht0.le)]
    have e : p.α ^ 2 * ((ca p ^ 2 + 1 / (1 - p.t)) * p.t) =
        p.α ^ 2 * (ca p ^ 2 * p.t) + p.α ^ 2 * p.t / (1 - p.t) := by
      field_simp
    rw [e]; linarith
  -- the gain
  have hgain_eq : gain = (I - 2 * p.α) / (p.α * ‖p.scaledPole 0‖ * p.s) := by
    show sin (p.width 0) / p.s * (I / p.α - 2) = _
    rw [hsb]
    field_simp
  have hgain : 26 / 100 < gain := by
    have hpos : 0 < I - 2 * p.α := by linarith
    have hsq : (26 / 100 * (p.α * ‖p.scaledPole 0‖ * p.s)) ^ 2 < (I - 2 * p.α) ^ 2 := by
      have e : (26 / 100 * (p.α * ‖p.scaledPole 0‖ * p.s)) ^ 2 =
          676 / 10000 * (p.α ^ 2 * (‖p.scaledPole 0‖ ^ 2 * p.t)) := by
        rw [← hs2]; ring
      rw [e]
      rcases le_or_gt p.α (8 / 100) with h8 | h8
      · have h9 := hI2a h8
        have h10 := hQa h8
        nlinarith
      · have h9 := hQb h8.le
        nlinarith
    have hlt : 26 / 100 * (p.α * ‖p.scaledPole 0‖ * p.s) < I - 2 * p.α := by
      have h0 : 0 ≤ 26 / 100 * (p.α * ‖p.scaledPole 0‖ * p.s) := by positivity
      nlinarith
    rw [hgain_eq, lt_div_iff₀ (mul_pos (mul_pos hα0 hN1p) hs)]
    linarith
  -- `g > 0`
  have hg0 : 0 < g := by
    rw [hgg]
    apply div_pos _ (mul_pos hN1p hN2p)
    rw [A.cacb]
    exact div_pos (mul_pos (by linarith) (pow_pos A.e_pos 2)) (mul_pos hα0 A.om_pos)
  refine ⟨e1, ?_, ?_, ?_, ?_, ?_, ?_, hgain, hg0, ?_⟩
  · show p.e * (4 - p.e) = _
    rw [A.e_eq]; ring
  · -- `ν I/α + H² c² = 1`
    have hc2 : c ^ 2 = (p.C - 4 * p.t) / p.C := by
      rw [hc, div_pow, one_pow, normv2_sq, A.N2_eq]
      have := A.om_pos; have := A.C_pos
      field_simp
    rw [hI, hIval, hc2, hHsq]
    show p.α * (1 + 2 * p.α) * p.t / ((1 - 2 * p.α) * (1 - p.t)) *
      ((1 + 2 * p.α) / (3 + 2 * p.α)) / p.α + 1 / (1 - p.t) * ((p.C - 4 * p.t) / p.C) = 1
    have hC := A.C_pos
    rw [A.C_eq] at hC ⊢
    have h3 : (3 + 2 * p.α) ≠ 0 := by linarith
    have h12 : (1 - 2 * p.α) ≠ 0 := by linarith
    have ht1n : (1 - p.t) ≠ 0 := ht1.ne'
    generalize he : 1 - 2 * p.α = e at hC h12 ⊢
    have hCn : e * (3 + 2 * p.α) ≠ 0 := hC.ne'
    field_simp
    subst he
    ring
  · -- `(v₁ · u₂) c = a s ξ c - H² c²`
    rw [inner_v1_u2, ha, hξ, hc]
    field_simp
  · -- `= I/α - 1`
    rw [ha, hξ, hc, hI, ← hkey]
    field_simp
  · intro h8
    exact ⟨hI2a h8, hQa h8⟩
  · intro h8
    exact ⟨hI2b, by linarith, hQb h8⟩
  · intro r hr0 hr1 hy
    have hcr : 0 < cos r := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hr1⟩
    have htr : 0 ≤ tan r := tan_nonneg_of_nonneg_of_le_pi_div_two hr0 hr1.le
    have hT0 : 0 ≤ tan r / p.s := div_nonneg htr hs.le
    have hU0 : 0 ≤ sin U := by
      show 0 ≤ sin (π / 2 - p.width 1)
      rw [sin_pi_div_two_sub]
      exact cos_nonneg_of_mem_Icc ⟨by linarith [width_nonneg hp 1, pi_pos],
        by linarith [width_lt hp 1]⟩
    have hcb1 : cos (p.width 0) ≤ 1 := cos_le_one _
    have hgU : 0 ≤ g * sin U := mul_nonneg hg0.le hU0
    have first : tan r / p.s * (cos (p.width 0) - g * sin U) < gain := by
      rcases le_or_gt (cos (p.width 0) - g * sin U) 0 with hXn | hXp
      · have := mul_le_mul_of_nonneg_left hXn hT0
        linarith
      · have := mul_le_mul_of_nonneg_right hy hXp.le
        linarith
    refine ⟨first, ?_⟩
    have hsr : sin r = tan r * cos r := by
      rw [tan_eq_sin_div_cos]; exact (div_mul_cancel₀ _ hcr.ne').symm
    have hgs : g * cos U - sin (p.width 0) = p.s * gain := by
      rw [← e1]; field_simp
    have hTX : tan r * (cos (p.width 0) - g * sin U) < p.s * gain := by
      have := mul_lt_mul_of_pos_left first hs
      have e : p.s * (tan r / p.s * (cos (p.width 0) - g * sin U)) =
          tan r * (cos (p.width 0) - g * sin U) := by field_simp
      linarith
    have hX' : 0 < (g * cos U - sin (p.width 0)) - tan r * (cos (p.width 0) - g * sin U) := by
      linarith
    rw [sin_add, cos_sub, hsr]
    have key : g * (cos U * cos r + sin U * (tan r * cos r)) -
        (sin (p.width 0) * cos r + cos (p.width 0) * (tan r * cos r)) =
        cos r * ((g * cos U - sin (p.width 0)) - tan r * (cos (p.width 0) - g * sin U)) := by ring
    have := mul_pos hcr hX'
    linarith

end FiveZones.Coverage.EqB
