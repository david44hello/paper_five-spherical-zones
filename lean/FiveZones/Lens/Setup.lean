/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Family
public import FiveZones.Lens.Wall

/-! # The family on the interior branch near `t = 1` (Section 5.2)

For `t ≥ 63/64` the branch is interior (`t > 1/2 > t_j`), so `H₀ = 1/α`, `α H₀ = 1`, the
distinguished scaled poles are `(a, H)`, `(b, -H)` with `a, b ≥ E = t / (1 - t)`, and the horizontal
scaled poles are `-e₀ + n_h / (s z_h)` with half-width `arctan (s z_h)`. The lens centers are
vectors `(Y₀, 0, λ_j n_j + λ_k n_k)` with `j = 1`, `k = 0` (paper letters `x`, `V`). -/

@[expose] public section
noncomputable section
namespace FiveZones.Lens

open Real Set SphericalZones InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

theorem inner4 (y z : Vec 4) : ⟪y, z⟫ = y 0 * z 0 + y 1 * z 1 + y 2 * z 2 + y 3 * z 3 := by
  simp [PiLp.inner_apply, Fin.sum_univ_four]
  ring

theorem normsq4 (y : Vec 4) : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner4]
  ring

theorem fin5_cases (i : Fin 5) : i = 0 ∨ i = 1 ∨ ∃ h : Fin 3, i = hw h := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr ⟨0, rfl⟩)
  · exact Or.inr (Or.inr ⟨1, rfl⟩)
  · exact Or.inr (Or.inr ⟨2, rfl⟩)

/-- The scalar product of two horizontal normals. -/
def nd (p : Params) (h k : Fin 3) : ℝ := p.n₁ h * p.n₁ k + p.n₂ h * p.n₂ k

/-- A lens center `(Y₀, 0, λ_j n_j + λ_k n_k)` with `j = 1`, `k = 0`. -/
def lensVec (p : Params) (Y0 lj lk : ℝ) : Vec 4 :=
  !₂[Y0, 0, lj * p.n₁ 1 + lk * p.n₁ 0, lj * p.n₂ 1 + lk * p.n₂ 0]

/-- The distinguished longitudinal coefficients `a = (1/2 + δ) H₀`, `b = (1/2 - δ) H₀`. -/
def la (p : Params) : ℝ := (1 / 2 + p.δ) * p.H0
def lb (p : Params) : ℝ := (1 / 2 - p.δ) * p.H0

section Family

variable (p : Params)

theorem scaledPole_hw (h : Fin 3) : p.scaledPole (hw h) = p.horizPole h := by
  fin_cases h <;> rfl

theorem nd_self (h : Fin 3) : nd p h h = 1 := by
  fin_cases h
  · show (-1 : ℝ) * (-1) + 0 * 0 = 1
    norm_num
  · show cos (p.A 2) * cos (p.A 2) + sin (p.A 2) * sin (p.A 2) = 1
    linear_combination cos_sq_add_sin_sq (p.A 2)
  · show cos (p.A 1) * cos (p.A 1) + (-sin (p.A 1)) * (-sin (p.A 1)) = 1
    linear_combination cos_sq_add_sin_sq (p.A 1)

theorem nd_10 : nd p 1 0 = -p.z 2 := by
  show cos (p.A 2) * (-1) + sin (p.A 2) * 0 = -cos (p.A 2)
  ring

theorem nd_01 : nd p 0 1 = -p.z 2 := by
  show (-1) * cos (p.A 2) + 0 * sin (p.A 2) = -cos (p.A 2)
  ring

theorem nd_20 : nd p 2 0 = -p.z 1 := by
  show cos (p.A 1) * (-1) + (-sin (p.A 1)) * 0 = -cos (p.A 1)
  ring

theorem nd_21 (hsum : p.A 0 + p.A 1 + p.A 2 = π) : nd p 2 1 = -p.z 0 := by
  show cos (p.A 1) * cos (p.A 2) + (-sin (p.A 1)) * sin (p.A 2) = -cos (p.A 0)
  have : p.A 0 = π - (p.A 1 + p.A 2) := by linarith
  rw [this, Real.cos_pi_sub, Real.cos_add]
  ring

/-- The triangle identity `V² + x² + z² + 2 x V z = 1` for the cosines of an angle sum `π`. -/
theorem z_tri (hsum : p.A 0 + p.A 1 + p.A 2 = π) :
    p.z 0 ^ 2 + p.z 1 ^ 2 + p.z 2 ^ 2 + 2 * p.z 1 * p.z 0 * p.z 2 = 1 := by
  have h0 : p.z 0 = sin (p.A 1) * sin (p.A 2) - cos (p.A 1) * cos (p.A 2) := by
    show cos (p.A 0) = _
    have : p.A 0 = π - (p.A 1 + p.A 2) := by linarith
    rw [this, Real.cos_pi_sub, Real.cos_add]
    ring
  rw [h0]
  show (sin (p.A 1) * sin (p.A 2) - cos (p.A 1) * cos (p.A 2)) ^ 2 + cos (p.A 1) ^ 2 +
      cos (p.A 2) ^ 2 + 2 * cos (p.A 1) * (sin (p.A 1) * sin (p.A 2) -
        cos (p.A 1) * cos (p.A 2)) * cos (p.A 2) = 1
  linear_combination (sin (p.A 2) ^ 2) * sin_sq_add_cos_sq (p.A 1) +
    (1 - cos (p.A 1) ^ 2) * sin_sq_add_cos_sq (p.A 2)

theorem lensVec_normsq (Y0 lj lk : ℝ) :
    ‖lensVec p Y0 lj lk‖ ^ 2 = Y0 ^ 2 + lj ^ 2 + lk ^ 2 - 2 * p.z 2 * lj * lk := by
  rw [normsq4]
  show Y0 ^ 2 + 0 ^ 2 + (lj * p.n₁ 1 + lk * p.n₁ 0) ^ 2 + (lj * p.n₂ 1 + lk * p.n₂ 0) ^ 2 = _
  have h11 := nd_self p 1
  have h00 := nd_self p 0
  have h10 := nd_10 p
  unfold nd at h11 h00 h10
  linear_combination lj ^ 2 * h11 + lk ^ 2 * h00 + 2 * lj * lk * h10

theorem inner_v0 (Y0 lj lk : ℝ) : ⟪p.scaledPole 0, lensVec p Y0 lj lk⟫ = la p * Y0 := by
  rw [inner4]
  show (1 / 2 + p.δ) * p.H0 * Y0 + p.H * 0 + 0 * (lj * p.n₁ 1 + lk * p.n₁ 0) +
      0 * (lj * p.n₂ 1 + lk * p.n₂ 0) = (1 / 2 + p.δ) * p.H0 * Y0
  ring

theorem inner_v1 (Y0 lj lk : ℝ) : ⟪p.scaledPole 1, lensVec p Y0 lj lk⟫ = lb p * Y0 := by
  rw [inner4]
  show (1 / 2 - p.δ) * p.H0 * Y0 + (-p.H) * 0 + 0 * (lj * p.n₁ 1 + lk * p.n₁ 0) +
      0 * (lj * p.n₂ 1 + lk * p.n₂ 0) = (1 / 2 - p.δ) * p.H0 * Y0
  ring

theorem inner_vh (h : Fin 3) (Y0 lj lk : ℝ) :
    ⟪p.scaledPole (hw h), lensVec p Y0 lj lk⟫ =
      -(p.α * p.H0) * Y0 + (lj * nd p h 1 + lk * nd p h 0) / (p.s * p.z h) := by
  rw [scaledPole_hw, inner4]
  show -(p.α * p.H0) * Y0 + 0 * 0 + p.n₁ h / (p.s * p.z h) * (lj * p.n₁ 1 + lk * p.n₁ 0) +
      p.n₂ h / (p.s * p.z h) * (lj * p.n₂ 1 + lk * p.n₂ 0) = _
  unfold nd
  ring

theorem normsq_v0 : ‖p.scaledPole 0‖ ^ 2 = la p ^ 2 + p.H ^ 2 := by
  rw [normsq4]
  show ((1 / 2 + p.δ) * p.H0) ^ 2 + p.H ^ 2 + 0 ^ 2 + 0 ^ 2 = ((1 / 2 + p.δ) * p.H0) ^ 2 + p.H ^ 2
  ring

theorem normsq_v1 : ‖p.scaledPole 1‖ ^ 2 = lb p ^ 2 + p.H ^ 2 := by
  rw [normsq4]
  show ((1 / 2 - p.δ) * p.H0) ^ 2 + (-p.H) ^ 2 + 0 ^ 2 + 0 ^ 2 =
    ((1 / 2 - p.δ) * p.H0) ^ 2 + p.H ^ 2
  ring

theorem normsq_vh (h : Fin 3) :
    ‖p.scaledPole (hw h)‖ ^ 2 = (p.α * p.H0) ^ 2 + 1 / (p.s * p.z h) ^ 2 := by
  rw [scaledPole_hw, normsq4]
  show (-(p.α * p.H0)) ^ 2 + 0 ^ 2 + (p.n₁ h / (p.s * p.z h)) ^ 2 +
      (p.n₂ h / (p.s * p.z h)) ^ 2 = _
  have h1 := nd_self p h
  unfold nd at h1
  have h2 : (p.n₁ h / (p.s * p.z h)) ^ 2 + (p.n₂ h / (p.s * p.z h)) ^ 2 = 1 / (p.s * p.z h) ^ 2 := by
    rw [div_pow, div_pow, ← add_div, show p.n₁ h ^ 2 + p.n₂ h ^ 2 = 1 by linear_combination h1]
  linear_combination h2

/-- Writing an oriented unit pole through its oriented scaled pole. -/
theorem oriented_pole (e : Signs 5) (i : Fin 5) :
    oriented p.pole e i =
      ‖(if e i then p.scaledPole i else -p.scaledPole i)‖⁻¹ •
        (if e i then p.scaledPole i else -p.scaledPole i) := by
  unfold oriented Params.pole
  split_ifs <;> simp [norm_neg, smul_neg]

/-- One wall of the family, full radius, in scaled form. -/
theorem fam_wall (e : Signs 5) (i : Fin 5) (Y : Vec 4) {N c K T : ℝ}
    (hN : ‖p.scaledPole i‖ = N) (hc : 0 < c) (hNc : N ^ 2 = 1 + c ^ 2) (hK : 0 < K) (hT : 0 ≤ T)
    (hTc : T ≤ c) (hY : ‖Y‖ ^ 2 ≤ K ^ 2 * (1 + T ^ 2))
    (h : (1 + c * T) * K ≤ (if e i then 1 else -1) * ⟪p.scaledPole i, Y⟫) :
    angle (‖Y‖⁻¹ • Y) (oriented p.pole e i) + p.width i + arctan T ≤ L := by
  rw [oriented_pole]
  have hw : ‖(if e i then p.scaledPole i else -p.scaledPole i)‖ = N := by
    split_ifs <;> simp [norm_neg, hN]
  have hin : ⟪(if e i then p.scaledPole i else -p.scaledPole i), Y⟫ =
      (if e i then 1 else -1) * ⟪p.scaledPole i, Y⟫ := by
    split_ifs <;> simp [inner_neg_left]
  have hwid : p.width i = arcsin (1 / N) := by unfold Params.width; rw [hN]
  rw [hwid]
  exact wall_full hw hc hNc hK hT hTc hY (by rw [hin]; exact h)

/-- One wall of the family, radius shrunk by half its half-width, in scaled form. -/
theorem fam_wall_half (e : Signs 5) (i : Fin 5) (Y : Vec 4) {N c K T : ℝ}
    (hN : ‖p.scaledPole i‖ = N) (hc : 0 < c) (hNc : N ^ 2 = 1 + c ^ 2) (hK : 0 < K) (hT : 0 ≤ T)
    (hTc : T ≤ c) (hY : ‖Y‖ ^ 2 ≤ K ^ 2 * (1 + T ^ 2))
    (h : (1 / (2 * c) + T) * N * K ≤ (if e i then 1 else -1) * ⟪p.scaledPole i, Y⟫) :
    angle (‖Y‖⁻¹ • Y) (oriented p.pole e i) + p.width i + (arctan T - p.width i / 2) ≤ L := by
  rw [oriented_pole]
  have hw : ‖(if e i then p.scaledPole i else -p.scaledPole i)‖ = N := by
    split_ifs <;> simp [norm_neg, hN]
  have hin : ⟪(if e i then p.scaledPole i else -p.scaledPole i), Y⟫ =
      (if e i then 1 else -1) * ⟪p.scaledPole i, Y⟫ := by
    split_ifs <;> simp [inner_neg_left]
  have hwid : p.width i = arcsin (1 / N) := by unfold Params.width; rw [hN]
  rw [hwid]
  exact wall_half hw hc hNc hK hT hTc hY (by rw [hin]; exact h)

end Family

/-- The real inequality behind a distinguished wall: with `c² = a² + E`, `E = t / (1 - t) ≤ a`,
`(1 + c T) D ≤ a Y₀` follows from `D (w + s T) ≤ t Y₀`; also `c ≥ 1`. -/
theorem dist_real {a t s c T D Y0 : ℝ} (ht0 : 63 / 64 ≤ t) (ht1 : t < 1) (hs : 0 < s)
    (hs2 : s ^ 2 = t) (ha : t ≤ a * (1 - t)) (hc0 : 0 ≤ c) (hc2 : c ^ 2 = a ^ 2 + t / (1 - t))
    (hD : 0 < D) (hT0 : 0 ≤ T) (hdist : D * (1 - s ^ 2 + s * T) ≤ s ^ 2 * Y0) :
    (1 + c * T) * D ≤ a * Y0 ∧ 1 ≤ c := by
  have hw0 : 0 < 1 - t := by linarith
  have ha0 : 0 < a := by nlinarith
  have ha1 : 1 ≤ a := by nlinarith
  have hE0 : 0 ≤ t / (1 - t) := div_nonneg (by linarith) hw0.le
  have hca : 1 ≤ c := by nlinarith
  have k1 : t * t ≤ (a * (1 - t)) * (a * (1 - t)) := mul_self_le_mul_self (by linarith) ha
  have k2 : t ^ 2 / (1 - t) ≤ a ^ 2 * (1 - t) := by
    rw [div_le_iff₀ hw0]; nlinarith [k1]
  have k3 : (s * c) ^ 2 ≤ a ^ 2 := by
    rw [mul_pow, hs2, hc2]
    have e : t * (a ^ 2 + t / (1 - t)) = t * a ^ 2 + t ^ 2 / (1 - t) := by ring
    rw [e]; nlinarith [k2]
  have hsc0 : 0 ≤ s * c := mul_nonneg hs.le hc0
  have hsc : s * c ≤ a := by nlinarith
  have q1 : a * (D * (1 - s ^ 2 + s * T)) ≤ a * (s ^ 2 * Y0) :=
    mul_le_mul_of_nonneg_left hdist ha0.le
  have q2 : s ^ 2 * c * (T * D) ≤ a * s * (T * D) := by
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg hT0 hD.le)
    have := mul_le_mul_of_nonneg_left hsc hs.le
    linarith
  have q3 : t * D ≤ a * (1 - t) * D := mul_le_mul_of_nonneg_right ha hD.le
  have m1 : s ^ 2 * ((1 + c * T) * D) ≤ s ^ 2 * (a * Y0) := by
    rw [hs2] at q1 q2 ⊢
    linarith
  exact ⟨le_of_mul_le_mul_left m1 (pow_pos hs 2), hca⟩

/-! ## The interior branch for `t ≥ 63/64` -/

section Interior

variable {p : Params} (hp : p.Admissible) (ht : 63 / 64 ≤ p.t)
include hp ht

theorem t_lt_one : p.t < 1 := by
  have h := hp.t_le
  have hα := hp.α_pos
  unfold Params.tm at h
  have : (1 - 2 * p.α) / (1 + 2 * p.α) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  linarith

/-- `t ≤ t_m` is `2 α (1 + t) ≤ 1 - t`. -/
theorem two_alpha : 2 * p.α * (1 + p.t) ≤ 1 - p.t := by
  have h := hp.t_le
  have hα := hp.α_pos
  unfold Params.tm at h
  rw [le_div_iff₀ (by linarith)] at h
  linarith

theorem not_clipped : ¬ p.t ≤ p.tj := by
  have hα := hp.α_pos
  unfold Params.tj Params.e
  intro h
  linarith

theorem H0_eq : p.H0 = 1 / p.α := by
  have hα := hp.α_pos
  unfold Params.H0 Params.invH0sq
  rw [if_neg (not_clipped hp ht), Real.sqrt_sq hα.le]

theorem αH0 : p.α * p.H0 = 1 := by
  rw [H0_eq hp ht]
  field_simp [hp.α_pos.ne']

theorem s_sq : p.s ^ 2 = p.t := by
  unfold Params.s
  exact Real.sq_sqrt hp.t_pos.le

theorem s_pos : 0 < p.s := Real.sqrt_pos.mpr hp.t_pos

theorem s_lt : p.s < 1 := by
  have := s_sq hp ht
  have := t_lt_one hp ht
  have := s_pos hp ht
  nlinarith

theorem s_ge : 124 / 125 ≤ p.s := by
  have := s_sq hp ht
  have := s_pos hp ht
  nlinarith

theorem H_sq : p.H ^ 2 = 1 / (1 - p.t) := by
  have h1 := t_lt_one hp ht
  unfold Params.H
  rw [div_pow, Real.sq_sqrt (by linarith), one_pow]

theorem δ_eq : p.δ = (1 / 2) * √((1 - 4 * p.α ^ 2 - (1 + 2 * p.α) ^ 2 * p.t) / (1 - p.t)) := by
  unfold Params.δ
  rw [if_neg (not_clipped hp ht)]

theorem radicand_nonneg : 0 ≤ (1 - 4 * p.α ^ 2 - (1 + 2 * p.α) ^ 2 * p.t) / (1 - p.t) := by
  have h1 := t_lt_one hp ht
  have h2 := two_alpha hp ht
  have hα := hp.α_pos
  apply div_nonneg _ (by linarith)
  nlinarith

theorem δ_nonneg : 0 ≤ p.δ := by
  rw [δ_eq hp ht]
  positivity

theorem δ_sq : 4 * (1 - p.t) * p.δ ^ 2 = 1 - 4 * p.α ^ 2 - (1 + 2 * p.α) ^ 2 * p.t := by
  have h1 := t_lt_one hp ht
  have hw : 1 - p.t ≠ 0 := by linarith
  rw [δ_eq hp ht, mul_pow, Real.sq_sqrt (radicand_nonneg hp ht)]
  first | (field_simp; ring) | field_simp

/-- `b ≥ E`, i.e. `t ≤ b (1 - t)`. -/
theorem lb_ge : p.t ≤ lb p * (1 - p.t) := by
  have h1 := t_lt_one hp ht
  have h2 := two_alpha hp ht
  have hα := hp.α_pos
  have hd := δ_sq hp ht
  have hd0 := δ_nonneg hp ht
  -- `δ (1 - t) ≤ (1 - t) / 2 - α t`
  have hM : 0 ≤ (1 - p.t) / 2 - p.α * p.t := by nlinarith
  have hsq : (p.δ * (1 - p.t)) ^ 2 ≤ ((1 - p.t) / 2 - p.α * p.t) ^ 2 := by
    have : (p.δ * (1 - p.t)) ^ 2 = (1 - p.t) * (1 - 4 * p.α ^ 2 - (1 + 2 * p.α) ^ 2 * p.t) / 4 := by
      rw [← hd]; ring
    rw [this]
    nlinarith [sq_nonneg p.α]
  have hX0 : 0 ≤ p.δ * (1 - p.t) := mul_nonneg hd0 (by linarith)
  have hle : p.δ * (1 - p.t) ≤ (1 - p.t) / 2 - p.α * p.t := by nlinarith
  unfold lb
  rw [H0_eq hp ht]
  rw [show (1 / 2 - p.δ) * (1 / p.α) * (1 - p.t) = ((1 - p.t) / 2 - p.δ * (1 - p.t)) / p.α by
    have := hα.ne'
    first | (field_simp; ring) | field_simp]
  rw [le_div_iff₀ hα]
  nlinarith

theorem la_ge : p.t ≤ la p * (1 - p.t) := by
  have h := lb_ge hp ht
  have hd0 := δ_nonneg hp ht
  have h1 := t_lt_one hp ht
  have hH : 0 < p.H0 := by rw [H0_eq hp ht]; exact one_div_pos.mpr hp.α_pos
  unfold la
  unfold lb at h
  have : (1 / 2 - p.δ) * p.H0 * (1 - p.t) ≤ (1 / 2 + p.δ) * p.H0 * (1 - p.t) := by
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    apply mul_le_mul_of_nonneg_right _ hH.le
    linarith
  linarith

/-- `(1 - t) a b ≤ a + b`, i.e. `1/a + 1/b ≥ w` (Section 5.4). -/
theorem recip_sum : (1 - p.t) * (la p * lb p) ≤ la p + lb p := by
  have h1 := t_lt_one hp ht
  have h2 := two_alpha hp ht
  have hα := hp.α_pos
  have hd := δ_sq hp ht
  unfold la lb
  rw [H0_eq hp ht]
  have e1 : (1 / 2 + p.δ) * (1 / p.α) + (1 / 2 - p.δ) * (1 / p.α) = 1 / p.α := by ring
  have e3 : (1 - p.t) * (1 / 4 - p.δ ^ 2) = p.α ^ 2 + p.α * p.t + p.α ^ 2 * p.t := by
    linear_combination (-1 / 4 : ℝ) * hd
  have e2 : (1 - p.t) * ((1 / 2 + p.δ) * (1 / p.α) * ((1 / 2 - p.δ) * (1 / p.α))) =
      (1 - p.t) * (1 / 4 - p.δ ^ 2) / p.α ^ 2 := by
    have := hα.ne'
    first | (field_simp; ring) | field_simp
  rw [e1, e2, e3, div_le_div_iff₀ (by positivity) hα]
  have k1 : p.α + p.t + p.α * p.t ≤ 1 := by nlinarith
  have k2 := mul_le_mul_of_nonneg_left k1 (sq_nonneg p.α)
  nlinarith

theorem z_pos (h : Fin 3) : 0 < p.z h :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [hp.A_pos h, Real.pi_pos], hp.A_lt h⟩

theorem z_le_one (h : Fin 3) : p.z h ≤ 1 := Real.cos_le_one _

theorem sz_pos (h : Fin 3) : 0 < p.s * p.z h := mul_pos (s_pos hp ht) (z_pos hp ht h)

theorem sz_lt (h : Fin 3) : p.s * p.z h < 1 := by
  have := s_lt hp ht
  have := s_pos hp ht
  have := z_le_one hp ht h
  have := z_pos hp ht h
  nlinarith

theorem normsq_vh' (h : Fin 3) :
    ‖p.scaledPole (hw h)‖ ^ 2 = 1 + (1 / (p.s * p.z h)) ^ 2 := by
  rw [normsq_vh, αH0 hp ht]
  ring

theorem norm_vh_pos (h : Fin 3) : 0 < ‖p.scaledPole (hw h)‖ := by
  have h1 := normsq_vh' hp ht h
  have : 0 < ‖p.scaledPole (hw h)‖ ^ 2 := by rw [h1]; positivity
  nlinarith [norm_nonneg (p.scaledPole (hw h))]

/-- The horizontal half-width is `arctan (s z_h)`. -/
theorem width_hw (h : Fin 3) : p.width (hw h) = arctan (p.s * p.z h) := by
  have hc : 0 < 1 / (p.s * p.z h) := one_div_pos.mpr (sz_pos hp ht h)
  unfold Params.width
  rw [arcsin_inv_eq_arctan (norm_vh_pos hp ht h) hc (normsq_vh' hp ht h), one_div_one_div]

theorem norm_v0_pos : 0 < ‖p.scaledPole 0‖ := by
  have h1 := normsq_v0 p
  have h2 := H_sq hp ht
  have h3 := t_lt_one hp ht
  have : 0 < ‖p.scaledPole 0‖ ^ 2 := by
    rw [h1, h2]; have : 0 < 1 / (1 - p.t) := one_div_pos.mpr (by linarith)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) this
  nlinarith [norm_nonneg (p.scaledPole 0)]

theorem norm_v1_pos : 0 < ‖p.scaledPole 1‖ := by
  have h1 := normsq_v1 p
  have h2 := H_sq hp ht
  have h3 := t_lt_one hp ht
  have : 0 < ‖p.scaledPole 1‖ ^ 2 := by
    rw [h1, h2]; have : 0 < 1 / (1 - p.t) := one_div_pos.mpr (by linarith)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) this
  nlinarith [norm_nonneg (p.scaledPole 1)]

theorem norm_pos_all (i : Fin 5) : 0 < ‖p.scaledPole i‖ := by
  rcases fin5_cases i with rfl | rfl | ⟨h, rfl⟩
  · exact norm_v0_pos hp ht
  · exact norm_v1_pos hp ht
  · exact norm_vh_pos hp ht h

theorem pole_unit (i : Fin 5) : ‖p.pole i‖ = 1 := by
  unfold Params.pole
  exact unit_of_ne (norm_pos_iff.mp (norm_pos_all hp ht i))

theorem width_nonneg (i : Fin 5) : 0 ≤ p.width i := by
  unfold Params.width
  exact Real.arcsin_nonneg.mpr (by positivity)

theorem width_le (i : Fin 5) : p.width i ≤ π / 2 := by
  unfold Params.width
  exact Real.arcsin_le_pi_div_two _

/-- A distinguished wall with positive sign: `D (w + s T) ≤ t Y₀` suffices, because `a ≥ E`
(Section 5.2: the right side is at most `w/t + T/s`). -/
theorem dist_wall (i : Fin 5) (a : ℝ) (hv : ‖p.scaledPole i‖ ^ 2 = a ^ 2 + p.H ^ 2)
    (ha : p.t ≤ a * (1 - p.t)) (e : Signs 5) (hei : e i = true) (Y : Vec 4) (Y0 : ℝ)
    (hin : ⟪p.scaledPole i, Y⟫ = a * Y0) {D T : ℝ} (hD : 0 < D) (hT0 : 0 ≤ T) (hT1 : T ≤ 1)
    (hY : ‖Y‖ ^ 2 ≤ D ^ 2 * (1 + T ^ 2))
    (hdist : D * (1 - p.s ^ 2 + p.s * T) ≤ p.s ^ 2 * Y0) :
    angle (‖Y‖⁻¹ • Y) (oriented p.pole e i) + p.width i + arctan T ≤ L := by
  have h1 := t_lt_one hp ht
  have hH := H_sq hp ht
  have hw0 : 0 < 1 - p.t := by linarith
  have hw0' : 1 - p.t ≠ 0 := hw0.ne'
  have hE : p.H ^ 2 - 1 = p.t / (1 - p.t) := by
    rw [hH]; first | (field_simp; ring) | field_simp
  have hN2 : ‖p.scaledPole i‖ ^ 2 - 1 = a ^ 2 + p.t / (1 - p.t) := by rw [hv]; linarith
  have hEpos : 0 ≤ p.t / (1 - p.t) := div_nonneg hp.t_pos.le hw0.le
  have hc2 : √(‖p.scaledPole i‖ ^ 2 - 1) ^ 2 = a ^ 2 + p.t / (1 - p.t) := by
    rw [Real.sq_sqrt (show (0 : ℝ) ≤ ‖p.scaledPole i‖ ^ 2 - 1 by rw [hN2]; positivity), hN2]
  obtain ⟨hmain, hc1⟩ := dist_real ht h1 (s_pos hp ht) (s_sq hp ht) ha (Real.sqrt_nonneg _) hc2
    hD hT0 hdist
  have hNc : ‖p.scaledPole i‖ ^ 2 = 1 + √(‖p.scaledPole i‖ ^ 2 - 1) ^ 2 := by
    rw [hc2, ← hN2]; ring
  apply fam_wall p e i Y rfl (by linarith) hNc hD hT0 (by linarith) hY
  rw [hei, if_pos rfl, one_mul, hin]
  exact hmain

theorem horiz_N (h : Fin 3) (σ : ℝ) (Y0 lj lk : ℝ) :
    σ * ⟪p.scaledPole (hw h), lensVec p Y0 lj lk⟫ =
      σ * (lj * nd p h 1 + lk * nd p h 0 - p.s * p.z h * Y0) / (p.s * p.z h) := by
  have hsz := (sz_pos hp ht h).ne'
  have hs0 := (s_pos hp ht).ne'
  have hz0 := (z_pos hp ht h).ne'
  rw [inner_vh, αH0 hp ht]
  first | (field_simp; ring) | field_simp

/-- A horizontal wall at a lens center, full radius: `(s z_h + T) D ≤ σ C`. -/
theorem horiz_wall (e : Signs 5) (h : Fin 3) (σ : ℝ) (hσ : (if e (hw h) then (1 : ℝ) else -1) = σ)
    (Y0 lj lk : ℝ) {D T : ℝ} (hD : 0 < D) (hT0 : 0 ≤ T)
    (hT1 : T ≤ 1) (hY : ‖lensVec p Y0 lj lk‖ ^ 2 ≤ D ^ 2 * (1 + T ^ 2))
    (hcond : (p.s * p.z h + T) * D ≤ σ * (lj * nd p h 1 + lk * nd p h 0 - p.s * p.z h * Y0)) :
    angle (‖lensVec p Y0 lj lk‖⁻¹ • lensVec p Y0 lj lk) (oriented p.pole e (hw h)) +
      p.width (hw h) + arctan T ≤ L := by
  have hsz := sz_pos hp ht h
  have hsz' : p.s * p.z h ≠ 0 := hsz.ne'
  have hs0 := (s_pos hp ht).ne'
  have hz0 := (z_pos hp ht h).ne'
  have hsz1 := sz_lt hp ht h
  have hc1 : 1 ≤ 1 / (p.s * p.z h) := by rw [le_div_iff₀ hsz]; linarith
  apply fam_wall p e (hw h) _ rfl (one_div_pos.mpr hsz) (normsq_vh' hp ht h) hD hT0
    (by linarith) hY
  rw [hσ, horiz_N hp ht h σ Y0 lj lk]
  have key : (1 + 1 / (p.s * p.z h) * T) * D = ((p.s * p.z h + T) * D) / (p.s * p.z h) := by
    field_simp
  rw [key]
  exact div_le_div_of_nonneg_right hcond hsz.le

/-- A horizontal wall at a lens center, radius shrunk by half the half-width:
`(s z_h / 2 + T) d_h D ≤ σ C` with `d_h = √(1 + t z_h²)`. -/
theorem horiz_wall_half (e : Signs 5) (h : Fin 3) (σ : ℝ)
    (hσ : (if e (hw h) then (1 : ℝ) else -1) = σ)
    (Y0 lj lk : ℝ) {D T : ℝ} (hD : 0 < D) (hT0 : 0 ≤ T)
    (hT1 : T ≤ 1) (hY : ‖lensVec p Y0 lj lk‖ ^ 2 ≤ D ^ 2 * (1 + T ^ 2))
    (hcond : (p.s * p.z h / 2 + T) * √(1 + p.s ^ 2 * p.z h ^ 2) * D ≤
      σ * (lj * nd p h 1 + lk * nd p h 0 - p.s * p.z h * Y0)) :
    angle (‖lensVec p Y0 lj lk‖⁻¹ • lensVec p Y0 lj lk) (oriented p.pole e (hw h)) +
      p.width (hw h) + (arctan T - p.width (hw h) / 2) ≤ L := by
  have hsz := sz_pos hp ht h
  have hsz' : p.s * p.z h ≠ 0 := hsz.ne'
  have hs0 := (s_pos hp ht).ne'
  have hz0 := (z_pos hp ht h).ne'
  have hsz1 := sz_lt hp ht h
  have hc1 : 1 ≤ 1 / (p.s * p.z h) := by rw [le_div_iff₀ hsz]; linarith
  set dh := √(1 + p.s ^ 2 * p.z h ^ 2) with hdh
  have hdh0 : 0 ≤ dh := Real.sqrt_nonneg _
  have hdh2 : dh ^ 2 = 1 + p.s ^ 2 * p.z h ^ 2 := Real.sq_sqrt (by positivity)
  have hN : ‖p.scaledPole (hw h)‖ = dh / (p.s * p.z h) := by
    rw [← Real.sqrt_sq (norm_nonneg _), normsq_vh' hp ht h,
      show 1 + (1 / (p.s * p.z h)) ^ 2 = (dh / (p.s * p.z h)) ^ 2 by
        rw [div_pow, div_pow, hdh2]; first | (field_simp; ring) | field_simp,
      Real.sqrt_sq (div_nonneg hdh0 hsz.le)]
  have hNc : (dh / (p.s * p.z h)) ^ 2 = 1 + (1 / (p.s * p.z h)) ^ 2 := by
    rw [← hN]; exact normsq_vh' hp ht h
  apply fam_wall_half p e (hw h) _ hN (one_div_pos.mpr hsz) hNc hD hT0 (by linarith) hY
  rw [hσ, horiz_N hp ht h σ Y0 lj lk]
  have key : (1 / (2 * (1 / (p.s * p.z h))) + T) * (dh / (p.s * p.z h)) * D =
      ((p.s * p.z h / 2 + T) * dh * D) / (p.s * p.z h) := by
    first | (field_simp; ring) | field_simp
  rw [key]
  exact div_le_div_of_nonneg_right hcond hsz.le

end Interior

end FiveZones.Lens
