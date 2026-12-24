/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Equal.Main

/-! # Coverage EqD: the standing facts of Section 4.4 (`1/2 ≤ t ≤ 13/25`, `α ≤ 1/10`)

On this range the parameters lie on the interior branch (`t > t_j = 1/2 - α`), so `H₀ = 1/α`,
`K = 0`, `1 ≤ E ≤ 13/12`, `E ≤ b < 1.684` (smaller-root formula), `U = π/2 - β₂ = arctan c₂` with
`c₂² = b² + E`, hence `cos U = 1/√N < .578` (`N = b² + 1 + E ≥ 3`) and `s tan U = √(t(b² + E)) < 1.43`.
This proves the claims of the first sentence of Section 4.4 (`cov_eq44_rows`). -/

@[expose] public section
noncomputable section
namespace FiveZones
namespace Coverage
namespace EqD

open Real Set SphericalZones Equal

/-- The standing hypotheses of Section 4.4. -/
structure S44 (p : Params) : Prop where
  hp : p.Admissible
  hα : p.α ≤ 1 / 10
  h1 : 1 / 2 ≤ p.t
  h2 : p.t ≤ 13 / 25

namespace S44

variable {p : Params} (W : S44 p)
include W

theorem α0 : 0 < p.α := W.hp.α_pos
theorem t0 : 0 < p.t := W.hp.t_pos
theorem t1 : p.t < 1 := by linarith [W.h2]
theorem t1' : 0 < 1 - p.t := by linarith [W.h2]

theorem tj_le : p.tj ≤ p.t := by
  simp only [Params.tj, Params.e]; linarith [W.hp.α_pos, W.h1]

theorem inter : InterA p :=
  ⟨W.hp.α_pos, W.hα, by simp only [Params.tj, Params.e]; linarith [W.hp.α_pos, W.h1], W.hp.t_le,
    W.h2⟩

theorem s_sq : p.s ^ 2 = p.t := Equal.s_sq p W.t0.le
theorem s_pos : 0 < p.s := Equal.s_pos p W.t0
theorem s_lo : 7071 / 10000 ≤ p.s := by
  have h := W.s_sq; have h0 := W.s_pos; have := W.h1; nlinarith
theorem s_hi : p.s ≤ 4507 / 6250 := by
  have h := W.s_sq; have h0 := W.s_pos; have := W.h2; nlinarith

theorem E_lo : 1 ≤ fE p := by
  unfold fE; rw [le_div_iff₀ W.t1']; linarith [W.h1]
theorem E_hi : fE p ≤ 13 / 12 := by
  unfold fE; rw [div_le_iff₀ W.t1']; linarith [W.h2]
theorem E_pos : 0 < fE p := fE_pos p W.t0 W.t1
theorem one_add_E : 1 + fE p = 1 / (1 - p.t) := by
  have h := W.t1'
  unfold fE
  field_simp
  try ring

theorem b_lo : 1 ≤ cb p := W.inter.b_ge_one
theorem E_le_b : fE p ≤ cb p := W.inter.E_le_b

/-- `b < 1.684` from the smaller-root equation `b - α b² = E + α(1 + 2E)`. -/
theorem b_hi : cb p < 1684 / 1000 := by
  have hid := W.inter.b_id
  have hab := W.inter.αb_le
  have ha := W.α0
  have hα := W.hα
  have hE := W.E_hi
  by_contra hb
  push_neg at hb
  have h1 : 0 ≤ (cb p - 1684 / 1000) * (1 - p.α * (cb p + 1684 / 1000)) := by
    apply mul_nonneg (by linarith); nlinarith
  have h2 : 0 ≤ p.α * (13 / 12 - fE p) := mul_nonneg ha.le (by linarith)
  nlinarith

theorem c2_sq : fc2 p ^ 2 = cb p ^ 2 + fE p := W.inter.c2_sq
theorem c1_sq : fc1 p ^ 2 = ca p ^ 2 + fE p := W.inter.c1_sq
theorem c2_pos : 0 < fc2 p := Real.sqrt_pos.mpr (by have := W.E_pos; positivity)
theorem c1_pos : 0 < fc1 p := Real.sqrt_pos.mpr (by have := W.E_pos; positivity)

theorem one_lt_norm1 : 1 < ‖p.scaledPole 1‖ := by
  apply one_lt_of_sq (norm_nonneg _)
  rw [normsq1 p W.t1]; have := W.E_pos; positivity

theorem one_lt_norm0 : 1 < ‖p.scaledPole 0‖ := by
  apply one_lt_of_sq (norm_nonneg _)
  rw [normsq0 p W.t1]; have := W.E_pos; positivity

/-- `U = π/2 - β₂ = arctan c₂`. -/
theorem U_eq : π / 2 - p.width 1 = arctan (fc2 p) := by
  rw [show p.width 1 = arcsin (1 / ‖p.scaledPole 1‖) from rfl, arcsin_inv_eq W.one_lt_norm1,
    normsq1 p W.t1]
  unfold fc2
  ring

/-- `β₁ = arctan (1/c₁)`. -/
theorem w0_eq : p.width 0 = arctan (1 / fc1 p) := by
  rw [show p.width 0 = arcsin (1 / ‖p.scaledPole 0‖) from rfl, arcsin_inv_eq W.one_lt_norm0,
    normsq0 p W.t1, one_div, arctan_inv_of_pos W.c1_pos]
  rfl

/-- `D = U - β₁ = arctan ((c₁c₂ - 1)/(c₁ + c₂))`. -/
theorem D_eq : π / 2 - p.width 1 - p.width 0 =
    arctan ((fc1 p * fc2 p - 1) / (fc1 p + fc2 p)) := by
  rw [W.U_eq, W.w0_eq, arctan_sub_inv W.c1_pos W.c2_pos]

theorem zpos (i : Fin 3) : 0 < p.z i :=
  cos_pos_of_mem_Ioo ⟨by linarith [W.hp.A_pos i, pi_pos], W.hp.A_lt i⟩

/-- A horizontal half-width is `arctan (s z)` (here `K = 0`). -/
theorem width_hw (i : Fin 3) : p.width (hw i) = arctan (p.s * p.z i) := by
  rw [Equal.width_hw p W.hp W.t1 i]
  unfold fφ
  rw [W.inter.K_eq, zero_mul, add_zero, Real.sqrt_one, div_one]

theorem N_eq : 1 + fc2 p ^ 2 = cb p ^ 2 + 1 + fE p := by rw [W.c2_sq]; ring

theorem cosU : cos (π / 2 - p.width 1) = 1 / √(cb p ^ 2 + 1 + fE p) := by
  rw [W.U_eq, cos_arctan, W.N_eq]

theorem sinU : sin (π / 2 - p.width 1) = fc2 p / √(cb p ^ 2 + 1 + fE p) := by
  rw [W.U_eq, sin_arctan, W.N_eq]

theorem tanU : tan (π / 2 - p.width 1) = fc2 p := by rw [W.U_eq, tan_arctan]

theorem N_ge : 3 ≤ cb p ^ 2 + 1 + fE p := by nlinarith [W.b_lo, W.E_lo]

theorem cosU_lt : cos (π / 2 - p.width 1) < 578 / 1000 := by
  rw [W.cosU]
  have hN := W.N_ge
  have hq : (1000 / 578 : ℝ) < √(cb p ^ 2 + 1 + fE p) := by
    apply Real.lt_sqrt_of_sq_lt; nlinarith
  rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by linarith))]
  nlinarith

theorem sTanU_sq : (p.s * tan (π / 2 - p.width 1)) ^ 2 = p.t * (cb p ^ 2 + fE p) := by
  rw [W.tanU, mul_pow, W.s_sq, W.c2_sq]

theorem sTanU_nonneg : 0 ≤ p.s * tan (π / 2 - p.width 1) := by
  rw [W.tanU]; exact mul_nonneg W.s_pos.le W.c2_pos.le

theorem sTanU_lt : p.s * tan (π / 2 - p.width 1) < 143 / 100 := by
  have hsq := W.sTanU_sq
  have h0 := W.sTanU_nonneg
  have hb := W.b_hi; have hb1 := W.b_lo; have hE := W.E_hi; have hE1 := W.E_lo
  have h2 := W.h2; have ht := W.t0
  have hb2 : cb p ^ 2 < (1684 / 1000) ^ 2 := by nlinarith
  have hprod : p.t * (cb p ^ 2 + fE p) < (143 / 100) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 h2) (show 0 ≤ cb p ^ 2 + fE p by positivity),
      mul_nonneg ht.le (show 0 ≤ (1684 / 1000) ^ 2 + 13 / 12 - (cb p ^ 2 + fE p) by linarith)]
  nlinarith

theorem sTanU_ge : 1 ≤ p.s * tan (π / 2 - p.width 1) := by
  have hsq := W.sTanU_sq
  have h0 := W.sTanU_nonneg
  have hb1 := W.b_lo; have hE1 := W.E_lo; have h1 := W.h1
  have h3 : 2 ≤ cb p ^ 2 + fE p := by nlinarith
  have h4 : 1 ≤ p.t * (cb p ^ 2 + fE p) := by nlinarith
  nlinarith

end S44

/-- **Section 4.4, first sentence.** -/
theorem cov_eq44_rows_proved (p : Params) (hp : p.Admissible) (hα : p.α ≤ 1 / 10)
    (h1 : 1 / 2 ≤ p.t) (h2 : p.t ≤ 13 / 25) :
    let b := (1 / 2 - p.δ) * p.H0
    let E := p.t / (1 - p.t)
    let U := π / 2 - p.width 1
    p.tj ≤ p.t ∧ 1 ≤ E ∧ E ≤ 13 / 12 ∧ E ≤ b ∧ b < 1684 / 1000 ∧ cos U < 578 / 1000 ∧
    p.s * tan U < 143 / 100 := by
  intro b E U
  have W : S44 p := ⟨hp, hα, h1, h2⟩
  exact ⟨W.tj_le, W.E_lo, W.E_hi, W.E_le_b, W.b_hi, W.cosU_lt, W.sTanU_lt⟩

end EqD
end Coverage
end FiveZones
