/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Equal.Certs
public import FiveZones.Equal.Data

/-! # Section 4.2: the clipped branch `t ≤ t_j`

With `e = 1 - 2α`, `C = e(4 - e) = (1-2α)(3+2α)` and `ω = C - 4t`, the clipped formulas give
`K = (e - 2t)²/ω`, `N₂ = C/ω`, `V² = 4/C`, `cos² U = ω/C`, `I = (1+2α)/(3+2α)`, `g² = 4t²/ω`, and
`(a b - H²)/N₂ = (1+α)e²/(αC)`. The deficit bound `U - β₁ ≤ arcsin (2s/√3)` follows from the
mean-value inequality for `sin` and the certificate `cert_pc1`; the first wall from `cert_pc2`. -/

@[expose] public section
noncomputable section
namespace FiveZones
namespace Equal

open Real SphericalZones

/-- Standing assumptions of the clipped branch. -/
structure ClipA (p : Params) : Prop where
  α0 : 0 < p.α
  α1 : p.α ≤ 1 / 10
  t0 : 0 < p.t
  tj : p.t ≤ p.tj

namespace ClipA

variable {p : Params} (A : ClipA p)
include A

theorem e_eq : p.e = 1 - 2 * p.α := rfl
theorem C_eq : p.C = (1 - 2 * p.α) * (3 + 2 * p.α) := by
  show p.e * (4 - p.e) = _
  rw [e_eq A]; ring
theorem two_t : 2 * p.t ≤ 1 - 2 * p.α := by
  have := A.tj
  simp only [Params.tj, Params.e] at this
  linarith
theorem t1 : 0 < 1 - p.t := by linarith [two_t A, A.α0]
theorem e_pos : 0 < p.e := by rw [e_eq A]; linarith [A.α1]
theorem om_pos : 0 < p.C - 4 * p.t := by
  rw [C_eq A]; nlinarith [two_t A, A.α0, A.α1]
theorem C_pos : 0 < p.C := by linarith [om_pos A, A.t0]
theorem α_ne : p.α ≠ 0 := A.α0.ne'
theorem t_ne : p.t ≠ 0 := A.t0.ne'
theorem t1_ne : 1 - p.t ≠ 0 := (t1 A).ne'
theorem e_ne : p.e ≠ 0 := (e_pos A).ne'
theorem om_ne : p.C - 4 * p.t ≠ 0 := (om_pos A).ne'
theorem C_ne : p.C ≠ 0 := (C_pos A).ne'

/-- `H₀⁻²` on the clipped branch. -/
theorem inv_eq : p.invH0sq = p.α ^ 2 * p.t * (p.C - 4 * p.t) / (p.e ^ 2 * (1 - p.t)) := by
  unfold Params.invH0sq
  rw [if_pos A.tj]

theorem inv_pos : 0 < p.invH0sq := by
  rw [inv_eq A]
  have := A.α0; have := A.t0; have := om_pos A; have := e_pos A; have := t1 A
  positivity

theorem H0_sq : p.H0 ^ 2 = p.e ^ 2 * (1 - p.t) / (p.α ^ 2 * p.t * (p.C - 4 * p.t)) := by
  unfold Params.H0
  rw [div_pow, one_pow, Real.sq_sqrt (inv_pos A).le, inv_eq A]
  have := A.α0; have := A.t0; have := om_pos A; have := e_pos A; have := t1 A
  field_simp

theorem H0_pos : 0 < p.H0 := by
  unfold Params.H0
  exact one_div_pos.mpr (Real.sqrt_pos.mpr (inv_pos A))

/-- `ν = α(1+2α)t/(e(1-t))`. -/
def ν (p : Params) : ℝ := p.α * (1 + 2 * p.α) * p.t / (p.e * (1 - p.t))

theorem δ_eq : p.δ = 1 / 2 - ν p := by
  unfold Params.δ
  rw [if_pos A.tj]; rfl

theorem cb_eq : cb p = ν p * p.H0 := by
  unfold cb; rw [δ_eq A]; ring
theorem ca_eq : ca p = (1 - ν p) * p.H0 := by
  unfold ca; rw [δ_eq A]; ring

theorem ν_pos : 0 ≤ ν p := by
  unfold ν
  have := A.α0; have := A.t0; have := e_pos A; have := t1 A
  positivity

theorem H_sq : p.H ^ 2 = 1 / (1 - p.t) := by
  unfold Params.H
  rw [div_pow, one_pow, Real.sq_sqrt (t1 A).le]

/-- `b² = (1+2α)² t / ((1-t) ω)`. -/
theorem cb_sq : cb p ^ 2 = (1 + 2 * p.α) ^ 2 * p.t / ((1 - p.t) * (p.C - 4 * p.t)) := by
  rw [cb_eq A, mul_pow, H0_sq A]
  unfold ν
  have := A.α0; have := A.t0; have := om_pos A; have := e_pos A; have := t1 A
  field_simp

theorem cb2E : cb p ^ 2 + fE p = 4 * p.t / (p.C - 4 * p.t) := by
  rw [cb_sq A]
  unfold fE
  rw [div_add_div _ _ (mul_ne_zero (t1_ne A) (om_ne A)) (t1_ne A),
    div_eq_div_iff (mul_ne_zero (mul_ne_zero (t1_ne A) (om_ne A)) (t1_ne A)) (om_ne A), C_eq A]
  ring

theorem N2_eq : fN2 p = p.C / (p.C - 4 * p.t) := by
  have h1 : fN2 p = cb p ^ 2 + fE p + 1 := by
    unfold fN2 fE; rw [H_sq A]
    have := t1 A
    field_simp; ring
  rw [h1, cb2E A]
  have := om_pos A
  field_simp; ring

theorem K_eq : fK p = (p.e - 2 * p.t) ^ 2 / (p.C - 4 * p.t) := by
  unfold fK
  rw [mul_pow, H0_sq A]
  have h1 := α_ne A; have h2 := t_ne A; have h3 := om_ne A; have h4 := e_ne A
  have h5 := t1_ne A
  have hC : p.C = p.e * (4 - p.e) := rfl
  generalize hω : p.C - 4 * p.t = ω at *
  have hω' : ω = p.e * (4 - p.e) - 4 * p.t := by rw [← hω, hC]
  field_simp
  rw [hω']
  ring

theorem c2_sq : fc2 p ^ 2 = 4 * p.t / (p.C - 4 * p.t) := by
  unfold fc2
  have h1 := sq_nonneg (cb p)
  have h2 := (fE_pos p A.t0 (by linarith [t1 A])).le
  rw [Real.sq_sqrt (by positivity), cb2E A]

theorem c2_pos : 0 < fc2 p := by
  unfold fc2
  apply Real.sqrt_pos.mpr
  have := sq_nonneg (cb p); have := fE_pos p A.t0 (by linarith [t1 A])
  positivity

theorem V_sq : fV p ^ 2 = 4 / p.C := by
  unfold fV
  have hN := N2_pos p A.t0 (by linarith [t1 A])
  rw [div_pow, mul_pow, Real.sq_sqrt hN.le, s_sq p A.t0.le, c2_sq A, N2_eq A]
  have := A.t0; have := om_pos A; have := C_pos A
  field_simp

theorem V_nonneg : 0 ≤ fV p := by
  unfold fV
  have := c2_pos A; have := s_pos p A.t0
  positivity

theorem cc_sq : fcc p ^ 2 = (p.C - 4 * p.t) / p.C := by
  unfold fcc
  have hN := N2_pos p A.t0 (by linarith [t1 A])
  rw [div_pow, one_pow, Real.sq_sqrt hN.le, N2_eq A]
  have := om_pos A; have := C_pos A
  field_simp

theorem cc_nonneg : 0 ≤ fcc p := by
  unfold fcc
  positivity

theorem I_eq : fI p = (1 + 2 * p.α) / (3 + 2 * p.α) := by
  have k1 : p.α * p.H0 * cb p = (1 + 2 * p.α) * p.e / (p.C - 4 * p.t) := by
    rw [cb_eq A]
    have h : p.α * p.H0 * (ν p * p.H0) = p.α * ν p * p.H0 ^ 2 := by ring
    rw [h, H0_sq A]
    unfold ν
    have h1 := α_ne A; have h2 := t_ne A; have h3 := om_ne A; have h4 := e_ne A
    have h5 := t1_ne A
    generalize p.C - 4 * p.t = ω at *
    field_simp
  unfold fI
  rw [k1, N2_eq A, div_div_div_cancel_right₀ (om_ne A)]
  have h7 : (3 + 2 * p.α) ≠ 0 := by linarith [A.α0]
  rw [div_eq_div_iff (C_ne A) h7, C_eq A, e_eq A]
  ring

theorem g_sq : fg p ^ 2 = 4 * p.t ^ 2 / (p.C - 4 * p.t) := by
  unfold fg
  rw [mul_pow, s_sq p A.t0.le, c2_sq A]
  ring

theorem g_nonneg : 0 ≤ fg p := by
  unfold fg
  exact mul_nonneg (s_pos p A.t0).le (c2_pos A).le

theorem cacb : ca p * cb p - p.H ^ 2 = (1 + p.α) * p.e ^ 2 / (p.α * (p.C - 4 * p.t)) := by
  rw [ca_eq A, cb_eq A, H_sq A]
  have h : (1 - ν p) * p.H0 * (ν p * p.H0) = (1 - ν p) * ν p * p.H0 ^ 2 := by ring
  rw [h, H0_sq A]
  unfold ν
  have h1 := α_ne A; have h2 := t_ne A; have h3 := om_ne A; have h4 := e_ne A
  have h5 := t1_ne A
  have hC : p.C = p.e * (4 - p.e) := rfl
  generalize hω : p.C - 4 * p.t = ω at *
  have hω' : ω = p.e * (4 - p.e) - 4 * p.t := by rw [← hω, hC]
  field_simp
  rw [hω']
  have he : p.e = 1 - 2 * p.α := rfl
  rw [he]
  ring

/-- `t (c₁² + 1) α² (1 - t) ω = ρ² + α² t ω` with `ρ = e(1-t) - α(1+2α)t`. -/
theorem c1_sq_one : p.t * (fc1 p ^ 2 + 1) * (p.α ^ 2 * (1 - p.t) * (p.C - 4 * p.t)) =
    (p.e * (1 - p.t) - p.α * (1 + 2 * p.α) * p.t) ^ 2 +
      p.α ^ 2 * p.t * (p.C - 4 * p.t) := by
  unfold fc1
  have h0 := sq_nonneg (ca p)
  have h0' := (fE_pos p A.t0 (by linarith [t1 A])).le
  rw [Real.sq_sqrt (by positivity), ca_eq A, mul_pow, H0_sq A]
  unfold ν fE
  have h1 := α_ne A; have h2 := t_ne A; have h3 := om_ne A; have h4 := e_ne A
  have h5 := t1_ne A
  generalize hω : p.C - 4 * p.t = ω at *
  field_simp
  ring

/-- `t c₁² α² (1 - t) ω = ρ² + α² t² ω`. -/
theorem c1_sq : p.t * fc1 p ^ 2 * (p.α ^ 2 * (1 - p.t) * (p.C - 4 * p.t)) =
    (p.e * (1 - p.t) - p.α * (1 + 2 * p.α) * p.t) ^ 2 +
      p.α ^ 2 * p.t ^ 2 * (p.C - 4 * p.t) := by
  have h := c1_sq_one A
  have := A.α0; have := A.t0; have := om_pos A; have := t1 A
  linear_combination h - p.t * (p.α ^ 2 * (1 - p.t) * (p.C - 4 * p.t)) +
    0 * p.α

theorem c1_pos : 0 < fc1 p := by
  unfold fc1
  apply Real.sqrt_pos.mpr
  have := sq_nonneg (ca p); have := fE_pos p A.t0 (by linarith [t1 A])
  positivity

/-- The certificate inputs in the variables `a = α`, `t`. -/
theorem gens : 0 ≤ p.α ∧ 0 ≤ 1 - 10 * p.α ∧ 0 ≤ p.t ∧ 0 ≤ 1 - 2 * p.α - 2 * p.t := by
  refine ⟨A.α0.le, by linarith [A.α1], A.t0.le, by linarith [two_t A]⟩

end ClipA

/-! ### The deficit on the clipped branch -/

set_option maxHeartbeats 2000000 in
/-- `U - β₁ ≤ arcsin (2 s/√3)` on the clipped branch. -/
theorem clip_G {p : Params} (A : ClipA p) :
    arctan (fc2 p) - arctan (1 / fc1 p) ≤ arcsin (2 * p.s / √3) := by
  have hs := s_pos p A.t0
  have hs2 := s_sq p A.t0.le
  have hC := A.C_pos
  have hω := A.om_pos
  have ht1 := A.t1
  have hc1 := A.c1_pos
  have hc2 := A.c2_pos
  set U := arctan (fc2 p) with hU
  set β := arctan (1 / fc1 p) with hβ
  -- `x0 = 2s/√3 ∈ [0, 1]`
  have h3 : (0 : ℝ) < √3 := by positivity
  have h33 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  set x0 := 2 * p.s / √3 with hx0
  have hx00 : 0 ≤ x0 := by positivity
  have hx01 : x0 ≤ 1 := by
    rw [hx0, div_le_one h3]
    have : (2 * p.s) ^ 2 ≤ √3 ^ 2 := by
      rw [mul_pow, hs2, h33]; nlinarith [A.two_t, A.α0]
    nlinarith
  set U0 := arcsin x0 with hU0
  have hU0s : sin U0 = x0 := sin_arcsin (by linarith) hx01
  have hU00 : 0 ≤ U0 := arcsin_nonneg.mpr hx00
  have hβ0 : 0 ≤ β := arctan_nonneg.mpr (by positivity)
  rcases le_or_gt U U0 with hle | hlt
  · linarith
  -- the main case `U0 < U`
  have hUpi : U ≤ π := by
    have := arctan_lt_pi_div_two (fc2 p); linarith [pi_pos]
  have hmv := sin_sub_ge hU00 hlt.le hUpi
  have hcos : cos U = 1 / √(1 + fc2 p ^ 2) := cos_arctan _
  have hsin : sin U = fc2 p / √(1 + fc2 p ^ 2) := sin_arctan _
  have h1c : 1 + fc2 p ^ 2 = p.C / (p.C - 4 * p.t) := by
    rw [A.c2_sq, one_add_div A.om_ne]
    congr 1; ring
  -- `sin β ≤ β` and `sin β = 1/√(c₁² + 1)`
  have hsβ : sin β = 1 / √(fc1 p ^ 2 + 1) := by
    rw [hβ, sin_arctan]
    have h' : (1 + (1 / fc1 p) ^ 2) = (fc1 p ^ 2 + 1) / fc1 p ^ 2 := by
      rw [div_pow, one_pow, one_add_div (pow_ne_zero 2 hc1.ne')]
    rw [h', Real.sqrt_div' _ (by positivity), Real.sqrt_sq hc1.le]
    field_simp
  have hβs : sin β ≤ β := sin_le hβ0
  -- square roots
  set rC := √p.C with hrC
  set rω := √(p.C - 4 * p.t) with hrω
  set rc := √(fc1 p ^ 2 + 1) with hrc
  have hrC0 : 0 < rC := Real.sqrt_pos.mpr hC
  have hrω0 : 0 < rω := Real.sqrt_pos.mpr hω
  have hrc0 : 0 < rc := Real.sqrt_pos.mpr (by positivity)
  have hrC2 : rC ^ 2 = p.C := Real.sq_sqrt hC.le
  have hrω2 : rω ^ 2 = p.C - 4 * p.t := Real.sq_sqrt hω.le
  have hrc2 : rc ^ 2 = fc1 p ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hsq1 : √(1 + fc2 p ^ 2) = rC / rω := by
    rw [h1c, Real.sqrt_div' _ hω.le]
  have hsinU : sin U = 2 * p.s / rC := by
    rw [hsin, hsq1]
    have : fc2 p = 2 * p.s / rω := by
      have h2 : (2 * p.s / rω) ^ 2 = fc2 p ^ 2 := by
        rw [div_pow, mul_pow, hs2, hrω2, A.c2_sq]; ring
      have h3' : 0 ≤ 2 * p.s / rω := by positivity
      nlinarith [sq_nonneg (fc2 p - 2 * p.s / rω), sq_nonneg (fc2 p + 2 * p.s / rω)]
    rw [this]; field_simp
  have hcosU : cos U = rω / rC := by
    rw [hcos, hsq1]; field_simp
  have hcosU0 : 0 < cos U := by rw [hcosU]; positivity
  -- step (a): `sin U - sin U0 ≤ s (3 - C) / (C √3)`
  have hstepA : sin U - sin U0 ≤ p.s * (3 - p.C) / (p.C * √3) := by
    rw [hsinU, hU0s, hx0]
    have e3 : (3 : ℝ) - p.C = √3 ^ 2 - rC ^ 2 := by rw [h33, hrC2]
    have eC : p.C = rC ^ 2 := hrC2.symm
    rw [e3, eC, div_sub_div _ _ hrC0.ne' h3.ne', div_le_div_iff₀ (by positivity) (by positivity)]
    have key : p.s * (√3 ^ 2 - rC ^ 2) * (rC * √3) - (2 * p.s * √3 - rC * (2 * p.s)) * (rC ^ 2 * √3) =
        p.s * rC * √3 * (√3 - rC) ^ 2 := by ring
    have : 0 ≤ p.s * rC * √3 * (√3 - rC) ^ 2 := by positivity
    linarith
  -- step (b): `s (3 - C)/(C √3) ≤ cos U · sin β`
  have hstepB : p.s * (3 - p.C) / (p.C * √3) ≤ cos U * sin β := by
    rw [hcosU, hsβ]
    have hpc := cert_pc1 p.α p.t A.gens.1 A.gens.2.1 A.gens.2.2.1 A.gens.2.2.2
    have hc1s := A.c1_sq_one
    have hCe := A.C_eq
    have he := A.e_eq
    have rhs0 : 0 ≤ rω / rC * (1 / rc) := by positivity
    apply le_of_sq_le_sq' rhs0
    have eL : (p.s * (3 - p.C) / (p.C * √3)) ^ 2 = p.t * (3 - p.C) ^ 2 / (p.C ^ 2 * 3) := by
      rw [div_pow, mul_pow, mul_pow, hs2, h33]
    have eR : (rω / rC * (1 / rc)) ^ 2 = (p.C - 4 * p.t) / (p.C * (fc1 p ^ 2 + 1)) := by
      rw [mul_pow, div_pow, div_pow, one_pow, hrω2, hrC2, hrc2, div_mul_div_comm, mul_one]
    rw [eL, eR, div_le_div_iff₀ (by positivity) (by positivity)]
    -- `t (3-C)² (c₁²+1) ≤ 3 C ω`, from the certificate
    have e3 : 3 - p.C = 4 * p.α * (1 + p.α) := by rw [hCe]; ring
    have hα := A.α0
    set M := p.α ^ 2 * (1 - p.t) * (p.C - 4 * p.t) with hM
    have hMpos : 0 < M := by positivity
    have k1 : p.t * (3 - p.C) ^ 2 * (fc1 p ^ 2 + 1) * M =
        16 * p.α ^ 2 * (1 + p.α) ^ 2 * ((p.e * (1 - p.t) - p.α * (1 + 2 * p.α) * p.t) ^ 2 +
          p.α ^ 2 * p.t * (p.C - 4 * p.t)) := by
      rw [← hc1s, e3]; ring
    have k2 := mul_le_mul_of_nonneg_left hpc (sq_nonneg p.α)
    have k3 : p.t * (3 - p.C) ^ 2 * (fc1 p ^ 2 + 1) * M ≤ 3 * p.C * (p.C - 4 * p.t) * M := by
      rw [k1]
      have eM : 3 * p.C * (p.C - 4 * p.t) * M =
          p.α ^ 2 * (3 * (p.C - 4 * p.t) ^ 2 * p.C * (1 - p.t)) := by rw [hM]; ring
      rw [eM, hCe, he]
      linarith
    have goal' : p.t * (3 - p.C) ^ 2 * (fc1 p ^ 2 + 1) ≤ 3 * p.C * (p.C - 4 * p.t) :=
      le_of_mul_le_mul_right k3 hMpos
    have := mul_le_mul_of_nonneg_left goal' hC.le
    linarith
  -- conclude
  have hfin : (U - U0) * cos U ≤ β * cos U := by
    calc (U - U0) * cos U ≤ sin U - sin U0 := hmv
      _ ≤ cos U * sin β := hstepA.trans hstepB
      _ ≤ cos U * β := mul_le_mul_of_nonneg_left hβs hcosU0.le
      _ = β * cos U := by ring
  have := le_of_mul_le_mul_right hfin hcosU0
  linarith

end Equal
end FiveZones
