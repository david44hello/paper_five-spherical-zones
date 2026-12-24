/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Direction.Branch

/-! # Both branches: the program's data are the family's, and the bound of Section 3.3

`clipped_branch` and `interior_branch` produce the program parameter (`x` or `h`) whose data equal
the family's `u₁·e₀, u₂·e₀, u₁·u₂, β₁, β₂, M, F`, together with `κ ≥ 0`, `X₁, X₂ > 0`, and a
bound `σ` on `sin (2 ψ)` with `M σ √(1 + κ) ≤ s` (the monotonicity condition of Section 3.3). -/

@[expose] public section
noncomputable section
namespace FiveZones.Direction

open Real SphericalZones FiveZones
open scoped RealInnerProductSpace BigOperators

variable {p : Params}

/-- What the assembly needs from a branch. -/
def BranchOK (p : Params) (D : Checks.SliceData) : Prop :=
  D.u1e0 = X1 p / N1 p ∧ D.u2e0 = X2 p / N2 p ∧
  D.u12 = X1 p / N1 p * (X2 p / N2 p) + p.H / N1 p * (-(p.H / N2 p)) ∧
  D.b1 = p.width 0 ∧ D.b2 = p.width 1 ∧ D.M = Mf p ∧ D.F = Ff p

/-- The bound on `sin (2 ψ)` along the trial interval and the condition `M σ √(1 + κ) ≤ s`. -/
def SigmaOK (p : Params) : Prop :=
  ∃ σ : ℝ, (∀ ψ, 0 ≤ ψ → ψ ≤ π / 2 - p.width 0 - p.width 1 → sin (2 * ψ) ≤ σ) ∧
    Mf p * σ * √(1 + (Mf p - p.s ^ 2)) ≤ p.s

theorem width_nonneg0 (hp : p.Admissible) : 0 ≤ p.width 0 := by
  rw [width0]
  exact arcsin_nonneg.mpr (div_nonneg zero_le_one (N1_pos hp).le)

theorem width_nonneg1 (hp : p.Admissible) : 0 ≤ p.width 1 := by
  rw [width1]
  exact arcsin_nonneg.mpr (div_nonneg zero_le_one (N2_pos hp).le)

/-- `sin (2 ψ) ≤ 1`. -/
theorem sigma_one : ∀ ψ : ℝ, sin (2 * ψ) ≤ 1 := fun ψ => sin_le_one _

/-! ## The clipped branch -/

section clipped

variable (hp : p.Admissible) (ha1 : 1 / 10 ≤ p.α) (ha2 : p.α ≤ 7 / 20) (htj : p.t ≤ p.tj)

include hp ha1 ha2 htj

theorem clip_Q_pos : 0 < (1 - 2 * p.α) * (4 - (1 - 2 * p.α)) - 4 * p.t := by
  have h : p.t ≤ (1 - 2 * p.α) / 2 := htj
  have he : 0 < (1 - 2 * p.α) * (2 - (1 - 2 * p.α)) := mul_pos (by linarith) (by linarith)
  nlinarith

theorem clip_delta :
    p.δ = 1 / 2 - p.α * (1 + 2 * p.α) * p.t / ((1 - 2 * p.α) * (1 - p.t)) := if_pos htj

theorem clip_H0sq : p.H0 ^ 2 = (1 - 2 * p.α) ^ 2 * (1 - p.t) /
    (p.α ^ 2 * p.t * ((1 - 2 * p.α) * (4 - (1 - 2 * p.α)) - 4 * p.t)) := by
  have hinv : p.invH0sq = p.α ^ 2 * p.t * ((1 - 2 * p.α) * (4 - (1 - 2 * p.α)) - 4 * p.t) /
      ((1 - 2 * p.α) ^ 2 * (1 - p.t)) := if_pos htj
  have hQ := clip_Q_pos hp ha1 ha2 htj
  have ht := t_lt_one hp
  have hpos : 0 < p.invH0sq := by
    rw [hinv]
    have ha0 := hp.α_pos
    have ht0 := hp.t_pos
    have he0 : 0 < 1 - 2 * p.α := by linarith [hp.α_lt]
    exact div_pos (mul_pos (mul_pos (pow_pos ha0 2) ht0) hQ) (mul_pos (pow_pos he0 2) (by linarith))
  show (1 / √p.invH0sq) ^ 2 = _
  rw [div_pow, one_pow, sq_sqrt hpos.le, hinv, one_div_div]

theorem clip_H0_pos : 0 < p.H0 := by
  have hQ := clip_Q_pos hp ha1 ha2 htj
  have hpos : 0 < p.invH0sq := by
    have hinv : p.invH0sq = p.α ^ 2 * p.t * ((1 - 2 * p.α) * (4 - (1 - 2 * p.α)) - 4 * p.t) /
        ((1 - 2 * p.α) ^ 2 * (1 - p.t)) := if_pos htj
    rw [hinv]
    have ha0 := hp.α_pos
    have ht0 := hp.t_pos
    have := t_lt_one hp
    have he0 : 0 < 1 - 2 * p.α := by linarith [hp.α_lt]
    exact div_pos (mul_pos (mul_pos (pow_pos ha0 2) ht0) hQ) (mul_pos (pow_pos he0 2) (by linarith))
  exact one_div_pos.mpr (sqrt_pos.mpr hpos)

theorem clip_X1 : X1 p = (1 - chm p.α p.t) * p.H0 := by
  unfold X1 chm
  rw [clip_delta hp ha1 ha2 htj]
  ring

theorem clip_X2 : X2 p = chm p.α p.t * p.H0 := by
  unfold X2 chm
  rw [clip_delta hp ha1 ha2 htj]
  ring

theorem clip_chm_pos : 0 < chm p.α p.t := by
  unfold chm
  have ha0 := hp.α_pos
  have ht0 := hp.t_pos
  have := t_lt_one hp
  have := hp.α_lt
  exact div_pos (mul_pos (mul_pos ha0 (by linarith)) ht0) (mul_pos (by linarith) (by linarith))

theorem clip_chm_le : chm p.α p.t ≤ p.α := by
  unfold chm
  have := hp.α_pos
  have := hp.t_pos
  have := t_lt_one hp
  have h : p.t ≤ (1 - 2 * p.α) / 2 := htj
  have := hp.α_lt
  rw [div_le_iff₀ (mul_pos (by linarith) (by linarith))]
  nlinarith [mul_nonneg hp.α_pos.le (by linarith : (0 : ℝ) ≤ (1 - 2 * p.α) - 2 * p.t)]

theorem clip_X_pos : 0 < X1 p ∧ 0 < X2 p := by
  rw [clip_X1 hp ha1 ha2 htj, clip_X2 hp ha1 ha2 htj]
  have h1 := clip_chm_pos hp ha1 ha2 htj
  have h2 := clip_chm_le hp ha1 ha2 htj
  have h3 := clip_H0_pos hp ha1 ha2 htj
  have := hp.α_lt
  exact ⟨mul_pos (by linarith) h3, mul_pos h1 h3⟩

theorem clip_Mf : Mf p = (1 - 2 * p.α) ^ 2 * (1 - p.t) /
    ((1 - 2 * p.α) * (4 - (1 - 2 * p.α)) - 4 * p.t) := by
  have hQ := clip_Q_pos hp ha1 ha2 htj
  have := hp.α_pos
  have := hp.t_pos
  unfold Mf
  rw [mul_pow, clip_H0sq hp ha1 ha2 htj]
  exact alg_Mf p.α p.t (1 - 2 * p.α) (1 - p.t) _ hp.α_pos.ne' hp.t_pos.ne' hQ.ne'

theorem clip_t_le_Mf : p.t ≤ Mf p := by
  have hQ := clip_Q_pos hp ha1 ha2 htj
  rw [clip_Mf hp ha1 ha2 htj, le_div_iff₀ hQ]
  nlinarith [sq_nonneg (1 - 2 * p.α - 2 * p.t)]

theorem clip_N2sq : N2 p ^ 2 = (1 - 2 * p.α) * (4 - (1 - 2 * p.α)) /
    ((1 - 2 * p.α) * (4 - (1 - 2 * p.α)) - 4 * p.t) := by
  have hQ := clip_Q_pos hp ha1 ha2 htj
  have ha0 := hp.α_pos
  have ht0 := hp.t_pos
  have ht := t_lt_one hp
  have hal := hp.α_lt
  have he : (1 - 2 * p.α) ≠ 0 := by linarith
  have h1t : (1 - p.t) ≠ 0 := by linarith
  have hQ' := hQ.ne'
  rw [N2_sq hp, clip_X2 hp ha1 ha2 htj, H_sq hp, mul_pow, clip_H0sq hp ha1 ha2 htj]
  unfold chm
  exact alg_N2sq p.α p.t (1 - 2 * p.α) (1 - p.t) _ rfl rfl rfl ha0.ne' ht0.ne' he h1t hQ'

/-- The data identification on the clipped branch. -/
theorem clipped_branch (ht1 : 1 / 1600 ≤ p.t) :
    ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ BranchOK p (Checks.clippedData p.α x) := by
  have ha0 := hp.α_pos
  have ht0 := hp.t_pos
  have ht := t_lt_one hp
  have hte : p.t ≤ (1 - 2 * p.α) / 2 := htj
  have hQ := clip_Q_pos hp ha1 ha2 htj
  have he : (1 - 2 * p.α) ≠ 0 := by linarith
  have h1t : (1 - p.t) ≠ 0 := by linarith
  have hQ' := hQ.ne'
  have hα' := ha0.ne'
  have ht' := ht0.ne'
  have hden : 0 < (1 - 2 * p.α) / 2 - 1 / 1600 := by linarith
  refine ⟨(p.t - 1 / 1600) / ((1 - 2 * p.α) / 2 - 1 / 1600), div_nonneg (by linarith) hden.le,
    (div_le_one hden).mpr (by linarith), ?_⟩
  set x := (p.t - 1 / 1600) / ((1 - 2 * p.α) / 2 - 1 / 1600) with hx
  have hcT : cT p.α x = p.t := by
    unfold cT
    rw [hx, div_mul_cancel₀ _ hden.ne']
    ring
  have hcR : cR p.α p.t = ((1 - 2 * p.α) * (4 - (1 - 2 * p.α)) - 4 * p.t) / (1 - 2 * p.α) := by
    unfold cR
    rw [eq_div_iff he]
    field_simp
    try ring
  have hcRpos : 0 < cR p.α p.t := by
    rw [hcR]
    exact div_pos hQ (by linarith)
  have hcH0 : cH0 p.α p.t = p.H0 := by
    apply eq_of_sq_eq_sq_of_nonneg
    · unfold cH0
      exact div_nonneg (sqrt_nonneg _) ha0.le
    · exact (clip_H0_pos hp ha1 ha2 htj).le
    rw [clip_H0sq hp ha1 ha2 htj]
    unfold cH0
    rw [div_pow, sq_sqrt (div_nonneg (mul_nonneg (by linarith) (by linarith))
      (mul_nonneg ht0.le hcRpos.le)), hcR]
    field_simp
    try ring
  have hcV1 : cV1 p.α x = X1 p := by
    unfold cV1
    rw [hcT, hcH0, clip_X1 hp ha1 ha2 htj]
  have hcV2 : cV2 p.α x = X2 p := by
    unfold cV2
    rw [hcT, hcH0, clip_X2 hp ha1 ha2 htj]
  have hcD : cD p.α x = p.H := by
    show 1 / √(1 - cT p.α x) = 1 / √(1 - p.t)
    rw [hcT]
  have hcN1 : cN1 p.α x = N1 p := by
    unfold cN1 N1
    rw [hcV1, hcD]
  have hcN2 : cN2 p.α x = N2 p := by
    unfold cN2 N2
    rw [hcV2, hcD]
  have hN1 := N1_pos hp
  have hN2 := N2_pos hp
  have hN1' := hN1.ne'
  have hN2' := hN2.ne'
  have h32 : (3 + 2 * p.α) ≠ 0 := by linarith
  have hMf := clip_Mf hp ha1 ha2 htj
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [clipped_u1e0, hcV1, hcN1]
  · rw [clipped_u2e0, hcV2, hcN2]
  · rw [clipped_u12, hcN1, hcN2]
    have key0 : (chm p.α p.t ^ 2 * ((1 - 2 * p.α) ^ 2 * (1 - p.t) /
          (p.α ^ 2 * p.t * ((1 - 2 * p.α) * (4 - (1 - 2 * p.α)) - 4 * p.t))) + 1 / (1 - p.t)) *
          ((1 - 2 * p.α) * (1 + p.α) / (p.α * (3 + 2 * p.α))) =
        (1 - chm p.α p.t) * chm p.α p.t * ((1 - 2 * p.α) ^ 2 * (1 - p.t) /
          (p.α ^ 2 * p.t * ((1 - 2 * p.α) * (4 - (1 - 2 * p.α)) - 4 * p.t))) - 1 / (1 - p.t) := by
      unfold chm
      exact alg_key0 p.α p.t (1 - 2 * p.α) (1 - p.t) _ (3 + 2 * p.α) rfl rfl rfl rfl hα' ht' he
        h1t hQ' h32
    have key : (X2 p ^ 2 + p.H ^ 2) * ((1 - 2 * p.α) * (1 + p.α) / (p.α * (3 + 2 * p.α))) =
        X1 p * X2 p - p.H ^ 2 := by
      rw [clip_X1 hp ha1 ha2 htj, clip_X2 hp ha1 ha2 htj, H_sq hp]
      have e1 : (chm p.α p.t * p.H0) ^ 2 = chm p.α p.t ^ 2 * p.H0 ^ 2 := by ring
      have e2 : (1 - chm p.α p.t) * p.H0 * (chm p.α p.t * p.H0) =
          (1 - chm p.α p.t) * chm p.α p.t * p.H0 ^ 2 := by ring
      rw [e1, e2, clip_H0sq hp ha1 ha2 htj]
      exact key0
    calc 1 / N1 p / (1 / N2 p) * ((1 - 2 * p.α) * (1 + p.α)) / (p.α * (3 + 2 * p.α))
        = N2 p * ((1 - 2 * p.α) * (1 + p.α) / (p.α * (3 + 2 * p.α))) / N1 p := by
          rw [div_div_eq_mul_div]
          ring
      _ = N2 p ^ 2 * ((1 - 2 * p.α) * (1 + p.α) / (p.α * (3 + 2 * p.α))) / (N1 p * N2 p) :=
          alg_frac _ _ _ hN1' hN2'
      _ = (X2 p ^ 2 + p.H ^ 2) * ((1 - 2 * p.α) * (1 + p.α) / (p.α * (3 + 2 * p.α))) /
          (N1 p * N2 p) := by rw [N2_sq hp]
      _ = (X1 p * X2 p - p.H ^ 2) / (N1 p * N2 p) := by rw [key]
      _ = X1 p / N1 p * (X2 p / N2 p) + p.H / N1 p * (-(p.H / N2 p)) := by ring
  · rw [clipped_b1, hcN1, width0]
  · rw [clipped_b2, hcN2, width1]
  · rw [clipped_M, hcT, hMf, hcR]
    exact alg_M _ _ _ he hQ'
  · rw [clipped_F, hcT]
    have hsM : p.s ^ 2 ≤ Mf p := by rw [s_sq hp]; exact clip_t_le_Mf hp ha1 ha2 htj
    have hMpos : 0 < 1 + Mf p := by have := Mf_nonneg hp; linarith
    have hrad : 0 ≤ p.t * cR p.α p.t / (4 * (1 - p.t) * (1 - p.t / (1 - 2 * p.α))) := by
      apply div_nonneg (mul_nonneg ht0.le hcRpos.le)
      apply mul_nonneg (by linarith)
      rw [sub_nonneg, div_le_one (by linarith)]
      linarith
    unfold Ff bz
    apply arctan_eq_arcsin_of (sqrt_nonneg _) (bz_arg_nonneg (s_pos hp) zero_le_one)
      (bz_arg_lt_one (s_pos hp) hsM zero_le_one)
    simp only [one_pow, mul_one]
    rw [sq_sqrt hrad, div_pow, s_sq hp, sq_sqrt hMpos.le, hMf, hcR]
    have hg0 : (1 - 2 * p.α) - p.t ≠ 0 := by linarith
    have hh0 : ((1 - 2 * p.α) * (4 - (1 - 2 * p.α)) - 4 * p.t) +
        (1 - 2 * p.α) ^ 2 * (1 - p.t) ≠ 0 := by
      have := mul_nonneg (sq_nonneg (1 - 2 * p.α)) (by linarith : (0 : ℝ) ≤ 1 - p.t)
      linarith
    have e1 : 1 - p.t / (1 - 2 * p.α) = ((1 - 2 * p.α) - p.t) / (1 - 2 * p.α) := one_sub_div he
    have e2 : 1 + (1 - 2 * p.α) ^ 2 * (1 - p.t) / ((1 - 2 * p.α) * (4 - (1 - 2 * p.α)) - 4 * p.t) =
        (((1 - 2 * p.α) * (4 - (1 - 2 * p.α)) - 4 * p.t) + (1 - 2 * p.α) ^ 2 * (1 - p.t)) /
          ((1 - 2 * p.α) * (4 - (1 - 2 * p.α)) - 4 * p.t) := one_add_div hQ'
    rw [e1, e2]
    exact alg_F p.t (1 - 2 * p.α) (1 - p.t) _ _ _ rfl rfl rfl rfl ht' he h1t hQ' hg0 hh0

/-- The bound of Section 3.3 on the clipped branch. -/
theorem clipped_sigma : SigmaOK p := by
  have ha0 := hp.α_pos
  have ht0 := hp.t_pos
  have ht := t_lt_one hp
  have hte : p.t ≤ (1 - 2 * p.α) / 2 := htj
  have hQ := clip_Q_pos hp ha1 ha2 htj
  have hMf := clip_Mf hp ha1 ha2 htj
  have hMnn := Mf_nonneg hp
  have htM := clip_t_le_Mf hp ha1 ha2 htj
  have hs := s_pos hp
  have hs2 := s_sq hp
  -- `M ≤ e / 2` and `(1 + κ) (4 - e) ≤ 4`
  have hM1 : Mf p ≤ (1 - 2 * p.α) / 2 := by
    rw [hMf, div_le_iff₀ hQ]
    have := mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - 2 * p.α)
      (by linarith : (0 : ℝ) ≤ (1 - 2 * p.α) - 2 * p.t)) (by linarith : (0 : ℝ) ≤ 2 - (1 - 2 * p.α))
    nlinarith
  have hQ' := hQ.ne'
  have he0 : 0 < 1 - 2 * p.α := by linarith
  have h3e : 0 < 3 - (1 - 2 * p.α) := by linarith
  have h4e : 0 < 4 - (1 - 2 * p.α) := by linarith
  have hC : 0 < (1 - 2 * p.α) * (4 - (1 - 2 * p.α)) := mul_pos he0 h4e
  have hκQ : (1 + (Mf p - p.t)) * ((1 - 2 * p.α) * (4 - (1 - 2 * p.α)) - 4 * p.t) =
      4 * ((1 - 2 * p.α) - p.t) * (1 - p.t) := by
    rw [hMf]
    exact alg_kQ p.t (1 - 2 * p.α) (1 - p.t) _ rfl rfl hQ'
  have hK1 : (1 + (Mf p - p.t)) * (4 - (1 - 2 * p.α)) ≤ 4 := by
    have h1 : (1 + (Mf p - p.t)) * (4 - (1 - 2 * p.α)) * ((1 - 2 * p.α) * (4 - (1 - 2 * p.α)) -
        4 * p.t) ≤ 4 * ((1 - 2 * p.α) * (4 - (1 - 2 * p.α)) - 4 * p.t) := by
      have e : (1 + (Mf p - p.t)) * (4 - (1 - 2 * p.α)) * ((1 - 2 * p.α) * (4 - (1 - 2 * p.α)) -
          4 * p.t) = 4 * ((1 - 2 * p.α) - p.t) * (1 - p.t) * (4 - (1 - 2 * p.α)) := by
        rw [← hκQ]
        ring
      rw [e]
      have : 0 ≤ p.t * ((1 - 2 * p.α) * (3 - (1 - 2 * p.α)) - p.t * (4 - (1 - 2 * p.α))) := by
        apply mul_nonneg ht0.le
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (1 - 2 * p.α) / 2 - p.t) h4e.le]
      nlinarith
    exact le_of_mul_le_mul_right h1 hQ
  have hκ0 : 0 ≤ 1 + (Mf p - p.t) := by linarith
  have hsq : √(1 + (Mf p - p.s ^ 2)) ^ 2 = 1 + (Mf p - p.t) := by
    rw [hs2]
    exact sq_sqrt hκ0
  by_cases hcase : (1 - 2 * p.α) / 4 ≤ p.t
  · refine ⟨1, fun ψ _ _ => sin_le_one _, ?_⟩
    apply le_of_sq_le_sq_of_nonneg (by positivity) hs.le
    rw [mul_one, mul_pow, hsq, hs2]
    have hMM : Mf p ^ 2 * (4 - (1 - 2 * p.α)) * (1 + (Mf p - p.t)) ≤ (1 - 2 * p.α) ^ 2 := by
      have i1 : Mf p ^ 2 ≤ ((1 - 2 * p.α) / 2) ^ 2 := pow_le_pow_left₀ hMnn hM1 2
      have i2 : Mf p ^ 2 * ((1 + (Mf p - p.t)) * (4 - (1 - 2 * p.α))) ≤ Mf p ^ 2 * 4 :=
        mul_le_mul_of_nonneg_left hK1 (sq_nonneg _)
      nlinarith
    have : (1 - 2 * p.α) ^ 2 ≤ (4 - (1 - 2 * p.α)) * p.t := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hcase) h4e.le,
        mul_nonneg he0.le (by linarith : (0 : ℝ) ≤ 4 - 5 * (1 - 2 * p.α))]
    nlinarith
  · replace hcase : p.t < (1 - 2 * p.α) / 4 := lt_of_not_ge hcase
    refine ⟨2 * cos (p.width 1), ?_, ?_⟩
    · intro ψ hψ0 hψ1
      have hb0 := width_nonneg0 hp
      have hb1 := width_nonneg1 hp
      have hψ2 : ψ ≤ π / 2 - p.width 1 := by linarith
      have hsinψ : 0 ≤ sin ψ := sin_nonneg_of_nonneg_of_le_pi hψ0 (by linarith [pi_pos])
      have hcosψ : cos ψ ≤ 1 := cos_le_one ψ
      have hmono : sin ψ ≤ sin (π / 2 - p.width 1) :=
        sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith) hψ2
      rw [sin_pi_div_two_sub] at hmono
      rw [sin_two_mul]
      nlinarith
    · -- `cos² β₂ = 4 t / C`
      have hC : 0 < (1 - 2 * p.α) * (4 - (1 - 2 * p.α)) := mul_pos (by linarith) (by linarith)
      have hcos2 : cos (p.width 1) ^ 2 = 4 * p.t / ((1 - 2 * p.α) * (4 - (1 - 2 * p.α))) := by
        have hN2 := N2_pos hp
        have hN2sq := clip_N2sq hp ha1 ha2 htj
        have hC' := hC.ne'
        rw [width1, cos_arcsin, sq_sqrt]
        · rw [div_pow, one_pow, hN2sq]
          field_simp
          try ring
        · rw [div_pow, one_pow, hN2sq, sub_nonneg, div_le_one (div_pos hC hQ), le_div_iff₀ hQ]
          linarith
      have hcos0 : 0 ≤ cos (p.width 1) := by
        rw [width1, cos_arcsin]
        exact sqrt_nonneg _
      apply le_of_sq_le_sq_of_nonneg (by positivity) hs.le
      have e : (Mf p * (2 * cos (p.width 1)) * √(1 + (Mf p - p.s ^ 2))) ^ 2 =
          4 * Mf p ^ 2 * cos (p.width 1) ^ 2 * (1 + (Mf p - p.t)) := by
        simp only [mul_pow]
        rw [hsq]
        ring
      rw [e, hcos2, hs2]
      -- `16 M² (1 + κ) ≤ C` for `t ≤ e/4`
      have hMb : Mf p * (4 * (3 - (1 - 2 * p.α))) ≤ (1 - 2 * p.α) * (4 - (1 - 2 * p.α)) := by
        rw [hMf, div_mul_eq_mul_div, div_le_iff₀ hQ]
        have : 0 ≤ (1 - 2 * p.α) * ((2 - (1 - 2 * p.α)) ^ 2 * ((1 - 2 * p.α) - 4 * p.t)) :=
          mul_nonneg he0.le (mul_nonneg (sq_nonneg _) (by linarith))
        nlinarith
      have hsq3 : 4 * (1 - 2 * p.α) ≤ (3 - (1 - 2 * p.α)) ^ 2 := by nlinarith
      have hM2 : 16 * Mf p ^ 2 * (3 - (1 - 2 * p.α)) ^ 2 ≤
          ((1 - 2 * p.α) * (4 - (1 - 2 * p.α))) ^ 2 := by
        have h0 : 0 ≤ Mf p * (4 * (3 - (1 - 2 * p.α))) := mul_nonneg hMnn (by linarith)
        have hsq := pow_le_pow_left₀ h0 hMb 2
        have e3 : (Mf p * (4 * (3 - (1 - 2 * p.α)))) ^ 2 =
            16 * Mf p ^ 2 * (3 - (1 - 2 * p.α)) ^ 2 := by ring
        linarith
      have hM3 : 64 * Mf p ^ 2 * (1 - 2 * p.α) ≤ ((1 - 2 * p.α) * (4 - (1 - 2 * p.α))) ^ 2 := by
        have h16 : (0 : ℝ) ≤ 16 * Mf p ^ 2 := by positivity
        have hmul := mul_le_mul_of_nonneg_left hsq3 h16
        linarith
      have hM4 : 16 * Mf p ^ 2 * (1 + (Mf p - p.t)) ≤ (1 - 2 * p.α) * (4 - (1 - 2 * p.α)) := by
        have i2 : Mf p ^ 2 * ((1 + (Mf p - p.t)) * (4 - (1 - 2 * p.α))) ≤ Mf p ^ 2 * 4 :=
          mul_le_mul_of_nonneg_left hK1 (sq_nonneg _)
        have h64 : 64 * Mf p ^ 2 ≤ (1 - 2 * p.α) * (4 - (1 - 2 * p.α)) ^ 2 := by
          have h' : (1 - 2 * p.α) * (64 * Mf p ^ 2) ≤
              (1 - 2 * p.α) * ((1 - 2 * p.α) * (4 - (1 - 2 * p.α)) ^ 2) := by linarith
          exact le_of_mul_le_mul_left h' he0
        have : 16 * Mf p ^ 2 * (1 + (Mf p - p.t)) * (4 - (1 - 2 * p.α)) ≤
            (1 - 2 * p.α) * (4 - (1 - 2 * p.α)) * (4 - (1 - 2 * p.α)) := by linarith
        exact le_of_mul_le_mul_right this h4e
      rw [div_eq_mul_inv]
      have hCinv : 0 < ((1 - 2 * p.α) * (4 - (1 - 2 * p.α)))⁻¹ := inv_pos.mpr hC
      have : 4 * Mf p ^ 2 * (4 * p.t * ((1 - 2 * p.α) * (4 - (1 - 2 * p.α)))⁻¹) *
          (1 + (Mf p - p.t)) = (16 * Mf p ^ 2 * (1 + (Mf p - p.t))) * p.t *
            ((1 - 2 * p.α) * (4 - (1 - 2 * p.α)))⁻¹ := by ring
      rw [this]
      calc (16 * Mf p ^ 2 * (1 + (Mf p - p.t))) * p.t * ((1 - 2 * p.α) * (4 - (1 - 2 * p.α)))⁻¹
          ≤ ((1 - 2 * p.α) * (4 - (1 - 2 * p.α))) * p.t *
              ((1 - 2 * p.α) * (4 - (1 - 2 * p.α)))⁻¹ := by
            apply mul_le_mul_of_nonneg_right _ hCinv.le
            exact mul_le_mul_of_nonneg_right hM4 ht0.le
        _ = p.t := by
            have hC' := hC.ne'
            field_simp
            try ring

end clipped

/-! ## The interior branch -/

section interior

variable (hp : p.Admissible) (ha1 : 1 / 10 ≤ p.α) (ha2 : p.α ≤ 7 / 20) (htj : p.tj < p.t)

include hp ha1 ha2 htj

theorem int_H0 : p.H0 = 1 / p.α := by
  have hinv : p.invH0sq = p.α ^ 2 := if_neg (not_le.mpr htj)
  show 1 / √p.invH0sq = _
  rw [hinv, sqrt_sq hp.α_pos.le]

theorem int_rad_nonneg : 0 ≤ 1 - 4 * p.α ^ 2 - (1 + 2 * p.α) ^ 2 * p.t := by
  have h := hp.t_le
  have ha0 := hp.α_pos
  unfold Params.tm at h
  rw [le_div_iff₀ (by linarith)] at h
  nlinarith

theorem int_delta :
    p.δ = (1 / 2) * √((1 - 4 * p.α ^ 2 - (1 + 2 * p.α) ^ 2 * p.t) / (1 - p.t)) :=
  if_neg (not_le.mpr htj)

theorem int_delta_nonneg : 0 ≤ p.δ := by
  rw [int_delta hp ha1 ha2 htj]
  positivity

theorem int_delta_lt : p.δ < 1 / 2 := by
  rw [int_delta hp ha1 ha2 htj]
  have ht := t_lt_one hp
  have ha0 := hp.α_pos
  have ht0 := hp.t_pos
  have h1 : (1 - 4 * p.α ^ 2 - (1 + 2 * p.α) ^ 2 * p.t) / (1 - p.t) < 1 := by
    rw [div_lt_one (by linarith)]
    nlinarith
  have h2 : √((1 - 4 * p.α ^ 2 - (1 + 2 * p.α) ^ 2 * p.t) / (1 - p.t)) < 1 := by
    rw [sqrt_lt' one_pos]
    linarith
  linarith

theorem int_delta_sq : p.δ ^ 2 = (1 - 4 * p.α ^ 2 - (1 + 2 * p.α) ^ 2 * p.t) / (4 * (1 - p.t)) := by
  rw [int_delta hp ha1 ha2 htj, mul_pow, sq_sqrt (div_nonneg (int_rad_nonneg hp ha1 ha2 htj)
    (by linarith [t_lt_one hp]))]
  have := t_lt_one hp
  have h1 : (1 - p.t) ≠ 0 := by linarith
  field_simp
  try ring

theorem int_X_pos : 0 < X1 p ∧ 0 < X2 p := by
  have h1 := int_delta_nonneg hp ha1 ha2 htj
  have h2 := int_delta_lt hp ha1 ha2 htj
  have ha0 := hp.α_pos
  unfold X1 X2
  rw [int_H0 hp ha1 ha2 htj]
  exact ⟨mul_pos (by linarith) (by positivity), mul_pos (by linarith) (by positivity)⟩

theorem int_Mf : Mf p = p.t := by
  unfold Mf
  rw [int_H0 hp ha1 ha2 htj]
  have := hp.α_pos.ne'
  field_simp
  try ring

/-- The data identification on the interior branch. -/
theorem interior_branch :
    ∃ h : ℝ, 0 ≤ h ∧ h ≤ 1 ∧ BranchOK p (Checks.interiorData p.α h) := by
  have ha0 := hp.α_pos
  have ht0 := hp.t_pos
  have ht := t_lt_one hp
  have htm := hp.t_le
  have hα' := ha0.ne'
  have h1t : (1 - p.t) ≠ 0 := by linarith
  have h12 : (1 + 2 * p.α) ≠ 0 := by linarith
  have he : (1 - 2 * p.α) ≠ 0 := by linarith
  -- `t_m - t_j = e² / (2 (1 + 2α)) > 0`
  have he0 : 0 < 1 - 2 * p.α := by linarith
  have htmj_eq : (1 - 2 * p.α) / (1 + 2 * p.α) - (1 - 2 * p.α) / 2 =
      (1 - 2 * p.α) ^ 2 / (2 * (1 + 2 * p.α)) := by
    field_simp
    try ring
  have htmj : 0 < (1 - 2 * p.α) / (1 + 2 * p.α) - (1 - 2 * p.α) / 2 := by
    rw [htmj_eq]
    exact div_pos (pow_pos he0 2) (by linarith)
  have htm' : p.t ≤ (1 - 2 * p.α) / (1 + 2 * p.α) := htm
  have htj' : (1 - 2 * p.α) / 2 < p.t := htj
  set k := ((1 - 2 * p.α) / (1 + 2 * p.α) - p.t) /
    ((1 - 2 * p.α) / (1 + 2 * p.α) - (1 - 2 * p.α) / 2) with hk
  have hk0 : 0 ≤ k := div_nonneg (by linarith) htmj.le
  have hk1 : k ≤ 1 := (div_le_one htmj).mpr (by linarith)
  refine ⟨√k, sqrt_nonneg _, sqrt_le_one.mpr hk1, ?_⟩
  have hiT : iT p.α (√k) = p.t := by
    unfold iT
    rw [sq_sqrt hk0, hk, div_mul_cancel₀ _ htmj.ne']
    ring
  have hiδ : iδ p.α (√k) = p.δ := by
    apply eq_of_sq_eq_sq_of_nonneg
    · unfold iδ
      apply mul_nonneg (mul_nonneg (by linarith) (sqrt_nonneg _)) (sqrt_nonneg _)
    · exact int_delta_nonneg hp ha1 ha2 htj
    rw [int_delta_sq hp ha1 ha2 htj]
    unfold iδ
    rw [hiT, mul_pow, mul_pow, sq_sqrt hk0, sq_sqrt (div_nonneg (by linarith) (by linarith)), hk,
      htmj_eq]
    field_simp
    try ring
  have hiV1 : iV1 p.α (√k) = X1 p := by
    unfold iV1 X1
    rw [hiδ, int_H0 hp ha1 ha2 htj]
  have hiV2 : iV2 p.α (√k) = X2 p := by
    unfold iV2 X2
    rw [hiδ, int_H0 hp ha1 ha2 htj]
  have hiD : iD p.α (√k) = p.H := by
    unfold iD
    rw [hiT]
    rfl
  have hiN1 : iN1 p.α (√k) = N1 p := by
    unfold iN1 N1
    rw [hiV1, hiD]
  have hiN2 : iN2 p.α (√k) = N2 p := by
    unfold iN2 N2
    rw [hiV2, hiD]
  have hN1 := N1_pos hp
  have hN2 := N2_pos hp
  have hN1' := hN1.ne'
  have hN2' := hN2.ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [interior_u1e0, hiV1, hiN1]
  · rw [interior_u2e0, hiV2, hiN2]
  · rw [interior_u12, hiN1, hiN2, hiT]
    have key : X1 p * X2 p - p.H ^ 2 = (1 + 1 / p.α) * (p.t / (1 - p.t)) := by
      have e1 : X1 p * X2 p = (1 / 4 - p.δ ^ 2) * p.H0 ^ 2 := by
        unfold X1 X2
        ring
      rw [e1, int_delta_sq hp ha1 ha2 htj, int_H0 hp ha1 ha2 htj, H_sq hp]
      field_simp
      try ring
    calc 1 / N1 p * (1 / N2 p) * (1 + 1 / p.α) * (p.t / (1 - p.t))
        = ((1 + 1 / p.α) * (p.t / (1 - p.t))) / (N1 p * N2 p) := by ring
      _ = (X1 p * X2 p - p.H ^ 2) / (N1 p * N2 p) := by rw [key]
      _ = X1 p / N1 p * (X2 p / N2 p) + p.H / N1 p * (-(p.H / N2 p)) := by ring
  · rw [interior_b1, hiN1, width0]
  · rw [interior_b2, hiN2, width1]
  · rw [interior_M, hiT, int_Mf hp ha1 ha2 htj]
  · rw [interior_F, hiT]
    unfold Ff bz
    rw [int_Mf hp ha1 ha2 htj]
    have hsM : p.s ^ 2 ≤ p.t := by rw [s_sq hp]
    apply arctan_eq_arcsin_of (sqrt_nonneg _) (bz_arg_nonneg (s_pos hp) zero_le_one)
      (bz_arg_lt_one (s_pos hp) hsM zero_le_one)
    simp only [one_pow, mul_one]
    rw [sq_sqrt ht0.le, div_pow, s_sq hp, sq_sqrt (by linarith : (0 : ℝ) ≤ 1 + p.t)]
    field_simp
    try ring

theorem interior_sigma : SigmaOK p := by
  refine ⟨1, fun ψ _ _ => sin_le_one _, ?_⟩
  rw [int_Mf hp ha1 ha2 htj, s_sq hp, sub_self, add_zero, sqrt_one, mul_one, mul_one]
  have ht0 := hp.t_pos
  have ht := t_lt_one hp
  have : p.t = p.s ^ 2 := (s_sq hp).symm
  have hs := s_pos hp
  have hs1 : p.s ≤ 1 := by nlinarith
  nlinarith

end interior

end FiveZones.Direction
