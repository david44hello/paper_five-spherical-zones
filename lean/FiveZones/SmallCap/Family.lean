/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Family
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Section 3.4: the family in the small-cap regime

For `1/10 ≤ α ≤ 7/20` and `0 < t ≤ 1/1600` the arrangement is on the clipped branch. With
`X = H₀²`, `a = 1/2 - δ`, `Y = H² = 1/(1-t)` the scaled poles have
`|v₁|² = (1-a)² X + Y`, `|v₂|² = a² X + Y`, `|v_h|² = α² X + 1/(t z_h²)`, and
`v₁·v₂ = (1-a) a X - Y`, `v₁·v_h = -(1-a) α X`, `v_h·v₂ = -α a X` (paper walls; Lean indices
`0, 1, hw h`). This file proves the estimates of Section 3.4 for this regime: the cap radius
`U = π/2 - β₂ ≤ 2 s`, `g_i² ≤ 1/100` for the four plank walls, `sin β ≥ s/7` for wall 1 and for a
horizontal wall with `z_h ≥ 1/2`, and `(u₁·u_h)² ≤ 2/7`. -/

@[expose] public section
noncomputable section
namespace FiveZones.SmallCap

open Real SphericalZones
open scoped RealInnerProductSpace

theorem inner_vec4_sc (a0 a1 a2 a3 b0 b1 b2 b3 : ℝ) :
    ⟪(!₂[a0, a1, a2, a3] : Vec 4), !₂[b0, b1, b2, b3]⟫ =
      a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_succ]
  ring

/-! ### Generic formulas -/

section Generic

variable (p : Params)

theorem sp0 : p.scaledPole 0 = !₂[(1 / 2 + p.δ) * p.H0, p.H, 0, 0] := rfl

theorem sp1 : p.scaledPole 1 = !₂[(1 / 2 - p.δ) * p.H0, -p.H, 0, 0] := rfl

theorem sph (h : Fin 3) : p.scaledPole (hw h) = p.horizPole h := by
  fin_cases h <;> rfl

theorem n_sq (h : Fin 3) : p.n₁ h ^ 2 + p.n₂ h ^ 2 = 1 := by
  fin_cases h <;> simp [Params.n₁, Params.n₂]

theorem nsq0 : ‖p.scaledPole 0‖ ^ 2 = ((1 / 2 + p.δ) * p.H0) ^ 2 + p.H ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sp0, inner_vec4_sc]; ring

theorem nsq1 : ‖p.scaledPole 1‖ ^ 2 = ((1 / 2 - p.δ) * p.H0) ^ 2 + p.H ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sp1, inner_vec4_sc]; ring

theorem nsqh (h : Fin 3) :
    ‖p.scaledPole (hw h)‖ ^ 2 = (p.α * p.H0) ^ 2 + 1 / (p.s * p.z h) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sph, Params.horizPole, inner_vec4_sc]
  have hn := n_sq p h
  calc _ = (p.α * p.H0) ^ 2 + (p.n₁ h ^ 2 + p.n₂ h ^ 2) / (p.s * p.z h) ^ 2 := by ring
    _ = _ := by rw [hn]

theorem i01 : ⟪p.scaledPole 0, p.scaledPole 1⟫ =
    (1 / 2 + p.δ) * p.H0 * ((1 / 2 - p.δ) * p.H0) - p.H ^ 2 := by
  rw [sp0, sp1, inner_vec4_sc]; ring

theorem i0h (h : Fin 3) : ⟪p.scaledPole 0, p.scaledPole (hw h)⟫ =
    -((1 / 2 + p.δ) * p.H0 * (p.α * p.H0)) := by
  rw [sp0, sph, Params.horizPole, inner_vec4_sc]; ring

theorem ih1 (h : Fin 3) : ⟪p.scaledPole (hw h), p.scaledPole 1⟫ =
    -(p.α * p.H0 * ((1 / 2 - p.δ) * p.H0)) := by
  rw [sph, sp1, Params.horizPole, inner_vec4_sc]; ring

theorem inner_pole (i j : Fin 5) : ⟪p.pole i, p.pole j⟫ =
    ⟪p.scaledPole i, p.scaledPole j⟫ / (‖p.scaledPole i‖ * ‖p.scaledPole j‖) := by
  simp only [Params.pole, real_inner_smul_left, real_inner_smul_right]
  ring

theorem norm_pole {i : Fin 5} (hv : 1 ≤ ‖p.scaledPole i‖) : ‖p.pole i‖ = 1 := by
  rw [Params.pole, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (ne_of_gt (by linarith))]

theorem sin_width {i : Fin 5} (hv : 1 ≤ ‖p.scaledPole i‖) :
    sin (p.width i) = 1 / ‖p.scaledPole i‖ := by
  have h0 : 0 < ‖p.scaledPole i‖ := by linarith
  have h1 : 0 ≤ 1 / ‖p.scaledPole i‖ := by positivity
  have h2 : 1 / ‖p.scaledPole i‖ ≤ 1 := (div_le_iff₀ h0).mpr (by linarith)
  rw [Params.width, sin_arcsin (by linarith) h2]

theorem width_nonneg (i : Fin 5) : 0 ≤ p.width i := by
  rw [Params.width, arcsin_nonneg]; positivity

theorem width_le (i : Fin 5) : p.width i ≤ π / 2 := arcsin_le_pi_div_two _

/-- Some angle of the acute triangle is at most `π/3`, so its cosine is at least `1/2`. -/
theorem exists_wide (hp : p.Admissible) : ∃ h : Fin 3, 1 / 2 ≤ p.z h := by
  by_contra hcon
  push_neg at hcon
  have hbig : ∀ h, π / 3 < p.A h := by
    intro h
    by_contra hle
    push_neg at hle
    have := cos_le_cos_of_nonneg_of_le_pi (hp.A_pos h).le (by linarith [pi_pos]) hle
    rw [cos_pi_div_three] at this
    exact (not_le.mpr (hcon h)) this
  have := hp.A_sum
  linarith [hbig 0, hbig 1, hbig 2]

end Generic

/-! ### Closed forms in `α, t` -/

def Dq (α t : ℝ) : ℝ := (1 - 2 * α) * (3 + 2 * α) - 4 * t

def Xq (α t : ℝ) : ℝ := (1 - 2 * α) ^ 2 * (1 - t) / (α ^ 2 * t * Dq α t)

def aq (α t : ℝ) : ℝ := α * (1 + 2 * α) * t / ((1 - 2 * α) * (1 - t))

section Scalars

variable {α t : ℝ} (hα : 1 / 10 ≤ α) (hα' : α ≤ 7 / 20) (ht0 : 0 < t) (ht : t ≤ 1 / 1600)
include hα hα' ht0 ht

theorem α_sq_le : α * α ≤ 7 / 20 * α := mul_le_mul_of_nonneg_right hα' (by linarith)

theorem Dq_ge : 11 / 10 ≤ Dq α t := by
  have := α_sq_le hα hα' ht0 ht
  unfold Dq; nlinarith

theorem aq_nonneg : 0 ≤ aq α t := by
  unfold aq
  apply div_nonneg
  · have : 0 ≤ α * (1 + 2 * α) := mul_nonneg (by linarith) (by linarith)
    exact mul_nonneg this ht0.le
  · exact mul_nonneg (by linarith) (by linarith)

theorem aq_le : aq α t ≤ 1 / 100 := by
  have hsq := α_sq_le hα hα' ht0 ht
  unfold aq
  rw [div_le_iff₀ (mul_pos (by linarith) (by linarith))]
  have h1 : α * (1 + 2 * α) ≤ 119 / 200 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h1 ht0.le,
    mul_le_mul_of_nonneg_right (show (3 : ℝ) / 10 ≤ 1 - 2 * α by linarith)
      (show (0 : ℝ) ≤ 1 - t by linarith)]

theorem a2X : aq α t ^ 2 * Xq α t = (1 + 2 * α) ^ 2 * t / ((1 - t) * Dq α t) := by
  have hD := Dq_ge hα hα' ht0 ht
  have h1 : (1 - 2 * α) ≠ 0 := by intro h; linarith
  have h2 : (1 - t) ≠ 0 := by intro h; linarith
  have h3 : α ≠ 0 := by intro h; linarith
  have h4 : t ≠ 0 := ht0.ne'
  have h5 : Dq α t ≠ 0 := by intro h; linarith
  unfold aq Xq
  rw [div_pow, div_mul_div_comm, div_eq_div_iff
    (mul_ne_zero (pow_ne_zero 2 (mul_ne_zero h1 h2)) (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h3) h4) h5))
    (mul_ne_zero h2 h5)]
  ring

theorem a2X_le : aq α t ^ 2 * Xq α t ≤ 1 / 400 := by
  have hD := Dq_ge hα hα' ht0 ht
  have hsq := α_sq_le hα hα' ht0 ht
  rw [a2X hα hα' ht0 ht, div_le_iff₀ (mul_pos (by linarith) (by linarith))]
  have h289 : (1 + 2 * α) ^ 2 ≤ 289 / 100 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h289 ht0.le,
    mul_le_mul_of_nonneg_left hD (show (0 : ℝ) ≤ 1 - t by linarith)]

theorem tX : t * Xq α t = (1 - 2 * α) ^ 2 * (1 - t) / (α ^ 2 * Dq α t) := by
  have hD := Dq_ge hα hα' ht0 ht
  have h3 : α ≠ 0 := by intro h; linarith
  have h4 : t ≠ 0 := ht0.ne'
  have h5 : Dq α t ≠ 0 := by intro h; linarith
  unfold Xq
  field_simp
  try ring

theorem tX_ge : 1 / 2 ≤ t * Xq α t := by
  have hD := Dq_ge hα hα' ht0 ht
  have hsq := α_sq_le hα hα' ht0 ht
  rw [tX hα hα' ht0 ht, le_div_iff₀ (mul_pos (pow_pos (by linarith) 2) (by linarith))]
  have hP : α ^ 2 * (3 + 2 * α) ≤ 1813 / 4000 := by
    have h1 : α ^ 2 ≤ 49 / 400 := by nlinarith
    have h2 : 3 + 2 * α ≤ 37 / 10 := by linarith
    nlinarith [mul_le_mul h1 h2 (by linarith) (by norm_num)]
  have hQ : 1499 / 5000 ≤ (1 - 2 * α) * (1 - t) := by
    nlinarith [mul_le_mul (show (3 : ℝ) / 10 ≤ 1 - 2 * α by linarith)
      (show 1 - 1 / 1600 ≤ 1 - t by linarith) (by norm_num) (by linarith)]
  have hPQ : (1 - 2 * α) * (α ^ 2 * (3 + 2 * α) / 2) ≤ (1 - 2 * α) * ((1 - 2 * α) * (1 - t)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hat : 0 ≤ α ^ 2 * t := mul_nonneg (sq_nonneg α) ht0.le
  unfold Dq
  nlinarith

theorem tαX : t * (α ^ 2 * Xq α t) = (1 - 2 * α) ^ 2 * (1 - t) / Dq α t := by
  have hD := Dq_ge hα hα' ht0 ht
  have h3 : α ≠ 0 := by intro h; linarith
  have h4 : t ≠ 0 := ht0.ne'
  have h5 : Dq α t ≠ 0 := by intro h; linarith
  unfold Xq
  field_simp
  try ring

theorem tαX_le : t * (α ^ 2 * Xq α t) ≤ 2 / 5 := by
  have hD := Dq_ge hα hα' ht0 ht
  have hsq := α_sq_le hα hα' ht0 ht
  rw [tαX hα hα' ht0 ht, div_le_iff₀ (by linarith)]
  have h1 : 0 ≤ (1 - 2 * α) ^ 2 * t := mul_nonneg (sq_nonneg _) ht0.le
  unfold Dq at hD ⊢
  nlinarith

theorem N1_le : aq α t ^ 2 * Xq α t + 1 / (1 - t) ≤ 1 + 4 * t := by
  have hD := Dq_ge hα hα' ht0 ht
  have h2 : (1 - t) ≠ 0 := by intro h; linarith
  have h5 : Dq α t ≠ 0 := by intro h; linarith
  have key : (1 + 2 * α) ^ 2 * t / ((1 - t) * Dq α t) + 1 / (1 - t) =
      ((1 + 2 * α) ^ 2 * t + Dq α t) / ((1 - t) * Dq α t) := by
    field_simp
    try ring
  rw [a2X hα hα' ht0 ht, key, div_le_iff₀ (mul_pos (by linarith) (by linarith))]
  have hpos : 0 ≤ t * (1 - t) * (Dq α t - 1) :=
    mul_nonneg (mul_nonneg ht0.le (by linarith)) (by linarith)
  unfold Dq at hpos ⊢
  nlinarith

theorem X_ge : 800 ≤ Xq α t := by
  have h := tX_ge hα hα' ht0 ht
  by_contra hlt
  push_neg at hlt
  nlinarith [mul_lt_mul_of_pos_left hlt ht0]

theorem tX_le : t * Xq α t ≤ 40 := by
  have h := tαX_le hα hα' ht0 ht
  have hX := X_ge hα hα' ht0 ht
  have hα2 : 1 / 100 ≤ α ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hα2 (mul_nonneg ht0.le (by linarith : (0 : ℝ) ≤ Xq α t))]

end Scalars

/-! ### Pure inequalities for the inner products -/

theorem g0_bound {aa X Y : ℝ} (ha0 : 0 ≤ aa) (ha1 : aa ≤ 1 / 100) (hB : aa ^ 2 * X ≤ 1 / 400)
    (hX : 800 ≤ X) (hY1 : 1 ≤ Y) (hY2 : Y ≤ 2) :
    100 * ((1 - aa) * aa * X - Y) ^ 2 ≤ ((1 - aa) ^ 2 * X + Y) * (aa ^ 2 * X + Y) := by
  have hA0 : 400 ≤ (1 - aa) ^ 2 * X := by
    have : (99 / 100) ^ 2 ≤ (1 - aa) ^ 2 := by
      apply pow_le_pow_left₀ (by norm_num) (by linarith)
    nlinarith
  have hB0 : 0 ≤ aa ^ 2 * X := mul_nonneg (sq_nonneg _) (by linarith)
  have hc : 0 ≤ (1 - aa) * aa * X * Y :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) ha0) (by linarith)) (by linarith)
  have h1 : (1 - aa) ^ 2 * X * (aa ^ 2 * X) ≤ (1 - aa) ^ 2 * X * (1 / 400) :=
    mul_le_mul_of_nonneg_left hB (by linarith)
  have h2 : Y * Y ≤ 2 * Y := mul_le_mul_of_nonneg_right hY2 (by linarith)
  have h3 : 400 * Y ≤ (1 - aa) ^ 2 * X * Y := mul_le_mul_of_nonneg_right hA0 (by linarith)
  have h4 : (1 - aa) ^ 2 * X * 1 ≤ (1 - aa) ^ 2 * X * Y :=
    mul_le_mul_of_nonneg_left hY1 (by linarith)
  have h5 : 0 ≤ aa ^ 2 * X * Y := mul_nonneg hB0 (by linarith)
  nlinarith

theorem gh_bound {aa X Y αα K : ℝ} (hB : aa ^ 2 * X ≤ 1 / 400) (hαX : 0 ≤ αα ^ 2 * X)
    (hY1 : 1 ≤ Y) (hK : 0 ≤ K) (hB0 : 0 ≤ aa ^ 2 * X) :
    100 * (-(αα * aa * X)) ^ 2 ≤ (αα ^ 2 * X + K) * (aa ^ 2 * X + Y) := by
  have h1 : αα ^ 2 * X * (aa ^ 2 * X) ≤ αα ^ 2 * X * (1 / 400) :=
    mul_le_mul_of_nonneg_left hB hαX
  have h2 : αα ^ 2 * X * 1 ≤ αα ^ 2 * X * Y := mul_le_mul_of_nonneg_left hY1 hαX
  have h3 : 0 ≤ K * (aa ^ 2 * X + Y) := mul_nonneg hK (by linarith)
  have h4 : 0 ≤ αα ^ 2 * X * (aa ^ 2 * X) := mul_nonneg hαX hB0
  nlinarith

theorem f0h_bound {aa X Y αα K : ℝ} (hA0 : 0 ≤ (1 - aa) ^ 2 * X) (hαX : 0 ≤ αα ^ 2 * X)
    (hY : 0 ≤ Y) (hK : 0 ≤ K) (h52 : 5 * (αα ^ 2 * X) ≤ 2 * K) :
    7 * (-((1 - aa) * αα * X)) ^ 2 ≤ 2 * (((1 - aa) ^ 2 * X + Y) * (αα ^ 2 * X + K)) := by
  have h1 := mul_le_mul_of_nonneg_left h52 hA0
  have h2 : 0 ≤ Y * (αα ^ 2 * X + K) := mul_nonneg hY (by linarith)
  nlinarith

theorem one_le_of_sq {x : ℝ} (hx : 0 ≤ x) (h : 1 ≤ x ^ 2) : 1 ≤ x := by
  by_contra hlt; push_neg at hlt; nlinarith

/-! ### The family in the regime -/

/-- The small-cap regime of Section 3.4. -/
structure Regime (p : Params) : Prop where
  adm : p.Admissible
  α_ge : 1 / 10 ≤ p.α
  α_le : p.α ≤ 7 / 20
  t_le : p.t ≤ 1 / 1600

namespace Regime

variable {p : Params} (R : Regime p)
include R

theorem t_pos : 0 < p.t := R.adm.t_pos

theorem clipped : p.t ≤ p.tj := by
  unfold Params.tj Params.e; linarith [R.t_le, R.α_le]

theorem Dq_ge' : 11 / 10 ≤ Dq p.α p.t := Dq_ge R.α_ge R.α_le R.t_pos R.t_le

theorem C_sub : p.C - 4 * p.t = Dq p.α p.t := by
  unfold Params.C Params.e Dq; ring

theorem invH0sq_eq :
    p.invH0sq = p.α ^ 2 * p.t * Dq p.α p.t / ((1 - 2 * p.α) ^ 2 * (1 - p.t)) := by
  rw [Params.invH0sq, if_pos R.clipped, R.C_sub, show p.e = 1 - 2 * p.α from rfl]

theorem H0sq : p.H0 ^ 2 = Xq p.α p.t := by
  have hD := R.Dq_ge'
  have ht := R.t_pos
  have hα := R.α_ge
  have hQ : 0 < p.invH0sq := by
    rw [R.invH0sq_eq]
    have h1 : 0 < 1 - 2 * p.α := by linarith [R.α_le]
    have h2 : 0 < 1 - p.t := by linarith [R.t_le]
    exact div_pos (mul_pos (mul_pos (pow_pos (by linarith) 2) ht) (by linarith))
      (mul_pos (pow_pos h1 2) h2)
  rw [Params.H0, div_pow, one_pow, Real.sq_sqrt hQ.le, R.invH0sq_eq, one_div_div]
  unfold Xq
  rfl

theorem half_sub_δ : 1 / 2 - p.δ = aq p.α p.t := by
  rw [Params.δ, if_pos R.clipped, sub_sub_cancel, show p.e = 1 - 2 * p.α from rfl]
  unfold aq
  rfl

theorem half_add_δ : 1 / 2 + p.δ = 1 - aq p.α p.t := by
  rw [← R.half_sub_δ]; ring

theorem Hsq : p.H ^ 2 = 1 / (1 - p.t) := by
  rw [Params.H, div_pow, one_pow, Real.sq_sqrt (by linarith [R.t_le])]

theorem ssq : p.s ^ 2 = p.t := by
  rw [Params.s, Real.sq_sqrt R.t_pos.le]

theorem s_pos : 0 < p.s := by
  rw [Params.s]; exact Real.sqrt_pos.mpr R.t_pos

theorem s_le : p.s ≤ 1 / 40 := by
  have h := R.ssq
  have h0 := R.s_pos
  nlinarith [R.t_le]

theorem Y_ge : 1 ≤ 1 / (1 - p.t) := by
  rw [le_div_iff₀ (by linarith [R.t_le])]; linarith [R.t_pos]

theorem Y_gt : 1 < 1 / (1 - p.t) := by
  rw [lt_div_iff₀ (by linarith [R.t_le])]; linarith [R.t_pos]

theorem Y_le : 1 / (1 - p.t) ≤ 2 := by
  rw [div_le_iff₀ (by linarith [R.t_le])]; linarith [R.t_le]

theorem z_pos (h : Fin 3) : 0 < p.z h :=
  cos_pos_of_mem_Ioo ⟨by linarith [R.adm.A_pos h, pi_pos], R.adm.A_lt h⟩

theorem z_le (h : Fin 3) : p.z h ≤ 1 := cos_le_one _

/-- `|v₂|² = a² X + Y`. -/
theorem N1sq : ‖p.scaledPole 1‖ ^ 2 = aq p.α p.t ^ 2 * Xq p.α p.t + 1 / (1 - p.t) := by
  rw [nsq1, R.half_sub_δ, mul_pow, R.H0sq, R.Hsq]

theorem N0sq : ‖p.scaledPole 0‖ ^ 2 = (1 - aq p.α p.t) ^ 2 * Xq p.α p.t + 1 / (1 - p.t) := by
  rw [nsq0, R.half_add_δ, mul_pow, R.H0sq, R.Hsq]

theorem Nhsq (h : Fin 3) : ‖p.scaledPole (hw h)‖ ^ 2 =
    p.α ^ 2 * Xq p.α p.t + 1 / (p.t * p.z h ^ 2) := by
  rw [nsqh, mul_pow, mul_pow, R.H0sq, R.ssq]

theorem I01 : ⟪p.scaledPole 0, p.scaledPole 1⟫ =
    (1 - aq p.α p.t) * aq p.α p.t * Xq p.α p.t - 1 / (1 - p.t) := by
  rw [i01, R.half_add_δ, R.half_sub_δ, R.Hsq, ← R.H0sq]; ring

theorem I0h (h : Fin 3) : ⟪p.scaledPole 0, p.scaledPole (hw h)⟫ =
    -((1 - aq p.α p.t) * p.α * Xq p.α p.t) := by
  rw [i0h, R.half_add_δ, ← R.H0sq]; ring

theorem Ih1 (h : Fin 3) : ⟪p.scaledPole (hw h), p.scaledPole 1⟫ =
    -(p.α * aq p.α p.t * Xq p.α p.t) := by
  rw [ih1, R.half_sub_δ, ← R.H0sq]; ring

theorem K_ge (h : Fin 3) : 1 / p.t ≤ 1 / (p.t * p.z h ^ 2) := by
  have hz := R.z_pos h
  have hz1 := R.z_le h
  apply one_div_le_one_div_of_le (mul_pos R.t_pos (pow_pos hz 2))
  have : p.z h ^ 2 ≤ 1 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left this R.t_pos.le]

theorem N0_ge : 1 ≤ ‖p.scaledPole 0‖ := by
  apply one_le_of_sq (norm_nonneg _)
  rw [R.N0sq]
  have := R.Y_ge
  have : 0 ≤ (1 - aq p.α p.t) ^ 2 * Xq p.α p.t :=
    mul_nonneg (sq_nonneg _) (by linarith [X_ge R.α_ge R.α_le R.t_pos R.t_le])
  linarith

theorem N1_ge : 1 ≤ ‖p.scaledPole 1‖ := by
  apply one_le_of_sq (norm_nonneg _)
  rw [R.N1sq]
  have := R.Y_ge
  have : 0 ≤ aq p.α p.t ^ 2 * Xq p.α p.t :=
    mul_nonneg (sq_nonneg _) (by linarith [X_ge R.α_ge R.α_le R.t_pos R.t_le])
  linarith

theorem N1_gt : 1 < ‖p.scaledPole 1‖ := by
  have h0 := norm_nonneg (p.scaledPole 1)
  have h : 1 < ‖p.scaledPole 1‖ ^ 2 := by
    rw [R.N1sq]
    have := R.Y_gt
    have : 0 ≤ aq p.α p.t ^ 2 * Xq p.α p.t :=
      mul_nonneg (sq_nonneg _) (by linarith [X_ge R.α_ge R.α_le R.t_pos R.t_le])
    linarith
  by_contra hle; push_neg at hle; nlinarith

theorem Nh_ge (h : Fin 3) : 1 ≤ ‖p.scaledPole (hw h)‖ := by
  apply one_le_of_sq (norm_nonneg _)
  rw [R.Nhsq]
  have h1 := R.K_ge h
  have h2 : 1 ≤ 1 / p.t := by
    rw [le_div_iff₀ R.t_pos]; linarith [R.t_le]
  have : 0 ≤ p.α ^ 2 * Xq p.α p.t :=
    mul_nonneg (sq_nonneg _) (by linarith [X_ge R.α_ge R.α_le R.t_pos R.t_le])
  linarith

theorem N_ge (i : Fin 5) : 1 ≤ ‖p.scaledPole i‖ := by
  fin_cases i
  · exact R.N0_ge
  · exact R.N1_ge
  · exact R.Nh_ge 0
  · exact R.Nh_ge 1
  · exact R.Nh_ge 2

theorem g0_sq : ⟪p.pole 0, p.pole 1⟫ ^ 2 ≤ 1 / 100 := by
  have h0 := R.N0_ge
  have h1 := R.N1_ge
  rw [inner_pole, div_pow, div_le_iff₀ (pow_pos (mul_pos (by linarith) (by linarith)) 2), mul_pow,
    R.N0sq, R.N1sq, R.I01]
  have := g0_bound (aq_nonneg R.α_ge R.α_le R.t_pos R.t_le) (aq_le R.α_ge R.α_le R.t_pos R.t_le)
    (a2X_le R.α_ge R.α_le R.t_pos R.t_le) (X_ge R.α_ge R.α_le R.t_pos R.t_le) R.Y_ge R.Y_le
  linarith

theorem gh_sq (h : Fin 3) : ⟪p.pole (hw h), p.pole 1⟫ ^ 2 ≤ 1 / 100 := by
  have h0 := R.Nh_ge h
  have h1 := R.N1_ge
  rw [inner_pole, div_pow, div_le_iff₀ (pow_pos (mul_pos (by linarith) (by linarith)) 2), mul_pow,
    R.Nhsq, R.N1sq, R.Ih1]
  have hX := X_ge R.α_ge R.α_le R.t_pos R.t_le
  have hK : 0 ≤ 1 / (p.t * p.z h ^ 2) :=
    div_nonneg zero_le_one (mul_nonneg R.t_pos.le (sq_nonneg _))
  have := gh_bound (αα := p.α) (a2X_le R.α_ge R.α_le R.t_pos R.t_le)
    (mul_nonneg (sq_nonneg _) (by linarith)) R.Y_ge hK (mul_nonneg (sq_nonneg _) (by linarith))
  linarith

theorem f0h_sq (h : Fin 3) : ⟪p.pole 0, p.pole (hw h)⟫ ^ 2 ≤ 2 / 7 := by
  have h0 := R.N0_ge
  have h1 := R.Nh_ge h
  rw [inner_pole, div_pow, div_le_iff₀ (pow_pos (mul_pos (by linarith) (by linarith)) 2), mul_pow,
    R.N0sq, R.Nhsq, R.I0h]
  have hX := X_ge R.α_ge R.α_le R.t_pos R.t_le
  have hK : 0 ≤ 1 / (p.t * p.z h ^ 2) :=
    div_nonneg zero_le_one (mul_nonneg R.t_pos.le (sq_nonneg _))
  have hKt := R.K_ge h
  have h52 : 5 * (p.α ^ 2 * Xq p.α p.t) ≤ 2 * (1 / (p.t * p.z h ^ 2)) := by
    have hM := tαX_le R.α_ge R.α_le R.t_pos R.t_le
    have ht := R.t_pos
    have : 5 * (p.α ^ 2 * Xq p.α p.t) ≤ 2 * (1 / p.t) := by
      rw [show 2 * (1 / p.t) = 2 / p.t by ring, le_div_iff₀ ht]
      linarith
    linarith
  have := f0h_bound (aa := aq p.α p.t) (X := Xq p.α p.t) (Y := 1 / (1 - p.t)) (αα := p.α)
    (K := 1 / (p.t * p.z h ^ 2)) (mul_nonneg (sq_nonneg _) (by linarith))
    (mul_nonneg (sq_nonneg _) (by linarith)) (by linarith [R.Y_ge]) hK h52
  linarith

theorem s_N_le {N : ℝ} (hN : 0 ≤ N) (h : p.t * N ^ 2 ≤ 49) : p.s * N ≤ 7 := by
  have hs := R.s_pos
  have h2 : (p.s * N) ^ 2 ≤ 7 ^ 2 := by rw [mul_pow, R.ssq]; linarith
  exact (pow_le_pow_iff_left₀ (mul_nonneg hs.le hN) (by norm_num) two_ne_zero).mp h2

theorem sin0 : p.s / 7 ≤ sin (p.width 0) := by
  have hN := R.N0_ge
  rw [sin_width p hN, le_div_iff₀ (by linarith)]
  have hb : p.t * ‖p.scaledPole 0‖ ^ 2 ≤ 49 := by
    rw [R.N0sq]
    have ha0 := aq_nonneg R.α_ge R.α_le R.t_pos R.t_le
    have ha1 := aq_le R.α_ge R.α_le R.t_pos R.t_le
    have hX := X_ge R.α_ge R.α_le R.t_pos R.t_le
    have htX := tX_le R.α_ge R.α_le R.t_pos R.t_le
    have hY := R.Y_le
    have ht := R.t_pos
    have ht1 := R.t_le
    have h1 : (1 - aq p.α p.t) ^ 2 ≤ 1 := by nlinarith
    have h2' : (1 - aq p.α p.t) ^ 2 * Xq p.α p.t ≤ Xq p.α p.t := by
      have := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ Xq p.α p.t)
      linarith
    have h2 := mul_le_mul_of_nonneg_left h2' ht.le
    have h3 : p.t * (1 / (1 - p.t)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by linarith)]; linarith
    nlinarith
  have := R.s_N_le (norm_nonneg _) hb
  linarith

theorem sinh (h : Fin 3) (hz : 1 / 2 ≤ p.z h) : p.s / 7 ≤ sin (p.width (hw h)) := by
  have hN := R.Nh_ge h
  rw [sin_width p hN, le_div_iff₀ (by linarith)]
  have hb : p.t * ‖p.scaledPole (hw h)‖ ^ 2 ≤ 49 := by
    rw [R.Nhsq]
    have hM := tαX_le R.α_ge R.α_le R.t_pos R.t_le
    have ht := R.t_pos
    have hzp := R.z_pos h
    have h1 : p.t * (1 / (p.t * p.z h ^ 2)) = 1 / p.z h ^ 2 := by
      rw [one_div, one_div, mul_inv, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
    have h2 : 1 / p.z h ^ 2 ≤ 4 := by
      rw [div_le_iff₀ (pow_pos hzp 2)]; nlinarith
    have : p.t * (p.α ^ 2 * Xq p.α p.t + 1 / (p.t * p.z h ^ 2)) =
        p.t * (p.α ^ 2 * Xq p.α p.t) + 1 / p.z h ^ 2 := by rw [mul_add, h1]
    rw [this]; linarith
  have := R.s_N_le (norm_nonneg _) hb
  linarith

/-- The cap radius: `0 < U = π/2 - β₂ ≤ 2 s`. -/
theorem U_pos : 0 < π / 2 - p.width 1 := by
  have hN := R.N1_gt
  have : p.width 1 < π / 2 := by
    rw [Params.width, arcsin_lt_pi_div_two, div_lt_one (by linarith)]; exact hN
  linarith

theorem U_le : π / 2 - p.width 1 ≤ 2 * p.s := by
  have hN := R.N1_gt
  have hN0 : 0 < ‖p.scaledPole 1‖ := by linarith
  have hb0 : 0 < p.width 1 := by
    rw [Params.width, arcsin_pos]; exact div_pos one_pos hN0
  have hU := R.U_pos
  have hsinb : sin (p.width 1) = 1 / ‖p.scaledPole 1‖ := sin_width p R.N1_ge
  have hsinpos : 0 < sin (p.width 1) := by rw [hsinb]; exact div_pos one_pos hN0
  have hcos0 : 0 ≤ cos (p.width 1) :=
    cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], width_le p 1⟩
  have htan : π / 2 - p.width 1 ≤ tan (π / 2 - p.width 1) := le_tan hU.le (by linarith)
  have htanU : tan (π / 2 - p.width 1) = cos (p.width 1) / sin (p.width 1) := by
    rw [tan_eq_sin_div_cos, sin_pi_div_two_sub, cos_pi_div_two_sub]
  have hcs : cos (p.width 1) ≤ 2 * p.s * sin (p.width 1) := by
    have hs := R.s_pos
    have hN1 := N1_le R.α_ge R.α_le R.t_pos R.t_le
    rw [← R.N1sq] at hN1
    have hNsq : 0 < ‖p.scaledPole 1‖ ^ 2 := pow_pos hN0 2
    have hsin2 : sin (p.width 1) ^ 2 * ‖p.scaledPole 1‖ ^ 2 = 1 := by
      rw [hsinb, div_pow, one_pow, div_mul_cancel₀ _ hNsq.ne']
    have hsq : cos (p.width 1) ^ 2 ≤ (2 * p.s * sin (p.width 1)) ^ 2 := by
      have hc2 : cos (p.width 1) ^ 2 = 1 - sin (p.width 1) ^ 2 := by
        rw [← sin_sq_add_cos_sq (p.width 1)]; ring
      rw [hc2, mul_pow, mul_pow, R.ssq]
      nlinarith [mul_le_mul_of_nonneg_left hN1 (sq_nonneg (sin (p.width 1)))]
    exact (pow_le_pow_iff_left₀ hcos0
      (mul_nonneg (mul_nonneg (by norm_num) hs.le) hsinpos.le) two_ne_zero).mp hsq
  have h1 : cos (p.width 1) / sin (p.width 1) ≤ 2 * p.s := by
    rw [div_le_iff₀ hsinpos]; exact hcs
  rw [htanU] at htan
  linarith

end Regime

end FiveZones.SmallCap
