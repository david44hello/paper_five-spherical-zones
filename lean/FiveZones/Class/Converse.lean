/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Class.ConvScalar
public import FiveZones.Class.Instance
public import FiveZones.FamilyFacts.Facts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-! # Proposition 2.2, the converse

For admissible parameters the arrangement (2.2), (2.3) has unit poles, half-widths in `(0, π/2)`,
rank four with every four poles independent, and exactly the sign types of the canonical frame.
Every one of the sixteen antipodal sign pairs gets an explicit certificate:

* the nine section pairs: the unit witness `x_{στ} + ρ s T_h` (`ρ = 1 + α(σ+τ)`) is a nonnegative
  combination of its four tight signed scaled poles (`sec_tangent`);
* the tenth contact `C₁₂`: the witness with readings `(1/α - τ₀, τ₀)` and zero horizontal part is a
  nonnegative combination of `v₂` and the three negated horizontal poles (`tenth_tangent`);
* the live pairs: `x₁₁ - λ s T_h` has all readings at least one and norm below one (`live_corner`);
* `B₁, B₂`: averaging the horizontal inequalities gives `T = σ + τ ≥ 1/α`, and the forced split
  costs more than the tenth contact allows (`absent_split`); `Z`: the readings add up to a
  contradiction (`absent_root`). -/

@[expose] public section
noncomputable section
namespace FiveZones.Class

open Real SphericalZones FiveZones
open scoped RealInnerProductSpace BigOperators

/-! ## Two certificates -/

section Gen

variable {d n : ℕ} {u : Fin n → Vec d} {β : Fin n → ℝ}

theorem inner_comb4 (x a b c f : Vec d) (la lb lc lf : ℝ) :
    ⟪la • a + lb • b + lc • c + lf • f, x⟫ =
      la * ⟪a, x⟫ + lb * ⟪b, x⟫ + lc * ⟪c, x⟫ + lf * ⟪f, x⟫ := by
  simp only [inner_add_left, real_inner_smul_left]

/-- **Tangency from four tight signed poles.** A unit weak witness that is a nonnegative
combination of signed scaled poles, each with reading one where its weight is positive. -/
theorem tangent4 (hs : ∀ i, 0 < sin (β i)) {e : Signs n} (x : Vec d) (hx : ⟪x, x⟫ = 1)
    (hwx : ∀ i, 1 ≤ ⟪sw u β e i, x⟫) (a b c f : Fin n) (la lb lc lf : ℝ)
    (ha : 0 ≤ la) (hb : 0 ≤ lb) (hc : 0 ≤ lc) (hf : 0 ≤ lf)
    (ta : la * ⟪sw u β e a, x⟫ = la) (tb : lb * ⟪sw u β e b, x⟫ = lb)
    (tc : lc * ⟪sw u β e c, x⟫ = lc) (tf : lf * ⟪sw u β e f, x⟫ = lf)
    (hy : x = la • sw u β e a + lb • sw u β e b + lc • sw u β e c + lf • sw u β e f) :
    Tangent u β e := by
  have hsum : la + lb + lc + lf = 1 := by
    have h1 := inner_comb4 x (sw u β e a) (sw u β e b) (sw u β e c) (sw u β e f) la lb lc lf
    rw [← hy, hx, ta, tb, tc, tf] at h1
    linarith
  refine ⟨?_, ⟨x, norm_one_of_inner hx, fun i => ?_⟩⟩
  · rw [live_iff hs]
    rintro ⟨y, hy1, hyw⟩
    have h1 := inner_comb4 y (sw u β e a) (sw u β e b) (sw u β e c) (sw u β e f) la lb lc lf
    rw [← hy] at h1
    have h2 := real_inner_le_norm x y
    rw [hy1, mul_one, norm_one_of_inner hx] at h2
    have hpos : 0 < la ∨ 0 < lb ∨ 0 < lc ∨ 0 < lf := by
      by_contra hneg
      push Not at hneg
      obtain ⟨n1, n2, n3, n4⟩ := hneg
      linarith
    have pa := mul_nonneg ha (sub_nonneg.mpr (hyw a).le)
    have pb := mul_nonneg hb (sub_nonneg.mpr (hyw b).le)
    have pc := mul_nonneg hc (sub_nonneg.mpr (hyw c).le)
    have pf := mul_nonneg hf (sub_nonneg.mpr (hyw f).le)
    rcases hpos with h | h | h | h
    · nlinarith [mul_pos h (sub_pos.mpr (hyw a))]
    · nlinarith [mul_pos h (sub_pos.mpr (hyw b))]
    · nlinarith [mul_pos h (sub_pos.mpr (hyw c))]
    · nlinarith [mul_pos h (sub_pos.mpr (hyw f))]
  · have := hwx i
    rwa [inner_sw, one_le_div (hs i)] at this

/-- **Liveness from a short point.** A point with every signed reading at least one and norm below
one normalizes to a strict witness. -/
theorem live_of_short (hs : ∀ i, 0 < sin (β i)) {e : Signs n} (hn : 0 < n) (z : Vec d)
    (hz : ⟪z, z⟫ < 1) (hwz : ∀ i, 1 ≤ ⟪sw u β e i, z⟫) : Live u β e := by
  have hz0 : z ≠ 0 := by
    rintro rfl
    have := hwz ⟨0, hn⟩
    rw [inner_zero_right] at this
    linarith
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hr1 : ‖z‖ < 1 := by
    rw [norm_eq_sqrt_real_inner]
    exact (Real.sqrt_lt' one_pos).mpr (by simpa using hz)
  refine live_of_cert hs (‖z‖⁻¹ • z) ?_ fun i => ?_
  · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      show ‖z‖⁻¹ * (‖z‖⁻¹ * ‖z‖ ^ 2) = (‖z‖⁻¹ * ‖z‖) ^ 2 by ring, inv_mul_cancel₀ hr.ne', one_pow]
  · rw [real_inner_smul_right, inv_mul_eq_div, one_lt_div hr]
    linarith [hwz i]

theorem tangent_reverse (u : Fin n → Vec d) (β : Fin n → ℝ) (e : Signs n) :
    Tangent u β (reverseSigns e) ↔ Tangent u β e := by
  unfold Tangent
  rw [live_reverse, weak_reverse]

end Gen

/-! ## Coordinates of `Vec 4` -/

theorem smul4 (c a0 a1 a2 a3 : ℝ) :
    c • (!₂[a0, a1, a2, a3] : Vec 4) = !₂[c * a0, c * a1, c * a2, c * a3] := by
  ext i; fin_cases i <;> simp

theorem add4 (a0 a1 a2 a3 b0 b1 b2 b3 : ℝ) :
    (!₂[a0, a1, a2, a3] : Vec 4) + !₂[b0, b1, b2, b3] = !₂[a0 + b0, a1 + b1, a2 + b2, a3 + b3] := by
  ext i; fin_cases i <;> simp

theorem neg4 (a0 a1 a2 a3 : ℝ) : -(!₂[a0, a1, a2, a3] : Vec 4) = !₂[-a0, -a1, -a2, -a3] := by
  ext i; fin_cases i <;> simp

theorem zero4 : (0 : Vec 4) = !₂[0, 0, 0, 0] := by
  ext i; fin_cases i <;> simp

theorem vec4_eq {a0 a1 a2 a3 b0 b1 b2 b3 : ℝ} (h0 : a0 = b0) (h1 : a1 = b1) (h2 : a2 = b2)
    (h3 : a3 = b3) : (!₂[a0, a1, a2, a3] : Vec 4) = !₂[b0, b1, b2, b3] := by
  rw [h0, h1, h2, h3]

theorem single4_0 : (EuclideanSpace.single 0 1 : Vec 4) = !₂[1, 0, 0, 0] := by
  ext i; fin_cases i <;> simp
theorem single4_1 : (EuclideanSpace.single 1 1 : Vec 4) = !₂[0, 1, 0, 0] := by
  ext i; fin_cases i <;> simp
theorem single4_2 : (EuclideanSpace.single 2 1 : Vec 4) = !₂[0, 0, 1, 0] := by
  ext i; fin_cases i <;> simp
theorem single4_3 : (EuclideanSpace.single 3 1 : Vec 4) = !₂[0, 0, 0, 1] := by
  ext i; fin_cases i <;> simp

/-! ## The family: poles, readings, widths -/

theorem v0_def (p : Params) : p.scaledPole 0 = !₂[(1 / 2 + p.δ) * p.H0, p.H, 0, 0] := rfl
theorem v1_def (p : Params) : p.scaledPole 1 = !₂[(1 / 2 - p.δ) * p.H0, -p.H, 0, 0] := rfl
theorem vh_def (p : Params) (h : Fin 3) : p.scaledPole (hw h) =
    !₂[-(p.α * p.H0), 0, p.n₁ h / (p.s * p.z h), p.n₂ h / (p.s * p.z h)] := by
  rw [FamilyFacts.scaledPole_hw]; rfl

/-- The horizontal reading `w_m · (y₁, y₂)` with `w_m = n_m / (s z_m)`. -/
def cvr (p : Params) (m : Fin 3) (y1 y2 : ℝ) : ℝ :=
  p.n₁ m / (p.s * p.z m) * y1 + p.n₂ m / (p.s * p.z m) * y2

theorem cvr_smul (p : Params) (m : Fin 3) (c y1 y2 : ℝ) :
    cvr p m (c * y1) (c * y2) = c * cvr p m y1 y2 := by
  unfold cvr; ring

theorem cvr_zero (p : Params) (m : Fin 3) : cvr p m 0 0 = 0 := by
  unfold cvr; ring

theorem rd0 (p : Params) (a b c f : ℝ) :
    ⟪p.scaledPole 0, !₂[a, b, c, f]⟫ = (1 / 2 + p.δ) * p.H0 * a + p.H * b := by
  rw [v0_def, inner4]; ring

theorem rd1 (p : Params) (a b c f : ℝ) :
    ⟪p.scaledPole 1, !₂[a, b, c, f]⟫ = (1 / 2 - p.δ) * p.H0 * a - p.H * b := by
  rw [v1_def, inner4]; ring

theorem rdh (p : Params) (m : Fin 3) (a b c f : ℝ) :
    ⟪p.scaledPole (hw m), !₂[a, b, c, f]⟫ = -(p.α * p.H0) * a + cvr p m c f := by
  rw [vh_def, inner4]; unfold cvr; ring

theorem rd0x (p : Params) (x : Vec 4) :
    ⟪p.scaledPole 0, x⟫ = (1 / 2 + p.δ) * p.H0 * x 0 + p.H * x 1 := by
  rw [FamilyFacts.inner_vec4]
  show (1 / 2 + p.δ) * p.H0 * x 0 + p.H * x 1 + 0 * x 2 + 0 * x 3 = _
  ring

theorem rd1x (p : Params) (x : Vec 4) :
    ⟪p.scaledPole 1, x⟫ = (1 / 2 - p.δ) * p.H0 * x 0 - p.H * x 1 := by
  rw [FamilyFacts.inner_vec4]
  show (1 / 2 - p.δ) * p.H0 * x 0 + -p.H * x 1 + 0 * x 2 + 0 * x 3 = _
  ring

theorem H_facts {p : Params} (ht1 : p.t < 1) : 0 < p.H ∧ p.H ^ 2 * (1 - p.t) = 1 := by
  have hL : 0 < 1 - p.t := by linarith
  have hs : 0 < √(1 - p.t) := Real.sqrt_pos.mpr hL
  refine ⟨one_div_pos.mpr hs, ?_⟩
  show (1 / √(1 - p.t)) ^ 2 * (1 - p.t) = 1
  rw [div_pow, Real.sq_sqrt hL.le, one_pow, one_div_mul_cancel hL.ne']

theorem H0_facts {p : Params} (hκ : 0 < p.invH0sq) : 0 < p.H0 ∧ p.H0 ^ 2 * p.invH0sq = 1 := by
  have hs : 0 < √p.invH0sq := Real.sqrt_pos.mpr hκ
  refine ⟨one_div_pos.mpr hs, ?_⟩
  show (1 / √p.invH0sq) ^ 2 * p.invH0sq = 1
  rw [div_pow, Real.sq_sqrt hκ.le, one_pow, one_div_mul_cancel hκ.ne']

/-- The facts about an admissible parameter used below. -/
structure FamFacts (p : Params) : Prop where
  S : Scal p.α p.t p.δ p.invH0sq
  t1 : p.t < 1
  H_pos : 0 < p.H
  hH : p.H ^ 2 * (1 - p.t) = 1
  P_pos : 0 < p.H0
  hP : p.H0 ^ 2 * p.invH0sq = 1
  s_pos : 0 < p.s
  hs2 : p.s ^ 2 = p.t
  z_pos : ∀ m, 0 < p.z m
  z_lt : ∀ m, p.z m < 1
  sin_pos : ∀ m, 0 < sin (p.A m)

theorem famFacts {p : Params} (hp : p.Admissible) : FamFacts p := by
  have S := scal hp
  have t1 := S.t_lt_one
  obtain ⟨hH0, hH⟩ := H_facts t1
  obtain ⟨hP0, hP⟩ := H0_facts S.κ_pos
  exact ⟨S, t1, hH0, hH, hP0, hP, Real.sqrt_pos.mpr S.t_pos, Real.sq_sqrt S.t_pos.le,
    z_pos hp, z_lt_one hp, sinA_pos hp⟩

theorem norm_v_gt {p : Params} (hp : p.Admissible) (i : Fin 5) : 1 < ‖p.scaledPole i‖ := by
  have F := famFacts hp
  have hsq : 1 < ‖p.scaledPole i‖ ^ 2 := by
    have hH1 : 1 < p.H ^ 2 := by
      nlinarith [mul_pos (pow_pos F.H_pos 2) F.S.t_pos, F.hH]
    rcases FamilyFacts.fin5_cases i with rfl | rfl | ⟨h, rfl⟩
    · rw [FamilyFacts.norm_sq_vec4]
      show 1 < ((1 / 2 + p.δ) * p.H0) ^ 2 + p.H ^ 2 + 0 ^ 2 + 0 ^ 2
      nlinarith [sq_nonneg ((1 / 2 + p.δ) * p.H0)]
    · rw [FamilyFacts.norm_sq_vec4]
      show 1 < ((1 / 2 - p.δ) * p.H0) ^ 2 + (-p.H) ^ 2 + 0 ^ 2 + 0 ^ 2
      nlinarith [sq_nonneg ((1 / 2 - p.δ) * p.H0)]
    · rw [FamilyFacts.scaledPole_hw, FamilyFacts.norm_sq_horizPole]
      have hz := F.z_pos h
      have hsz : 0 < p.s * p.z h := mul_pos F.s_pos hz
      have hsz1 : (p.s * p.z h) ^ 2 < 1 := by
        rw [mul_pow, F.hs2]
        nlinarith [mul_pos (sub_pos.mpr F.t1) (mul_pos hz hz), mul_pos (sub_pos.mpr (F.z_lt h)) hz]
      have h1 : 1 < 1 / (p.s * p.z h) ^ 2 := by
        rw [lt_div_iff₀ (pow_pos hsz 2), one_mul]; exact hsz1
      nlinarith [sq_nonneg (p.α * p.H0)]
  nlinarith [norm_nonneg (p.scaledPole i)]

theorem psin {p : Params} (hp : p.Admissible) (i : Fin 5) :
    sin (p.width i) = 1 / ‖p.scaledPole i‖ := by
  have h1 := norm_v_gt hp i
  have h0 : 0 < ‖p.scaledPole i‖ := by linarith
  unfold Params.width
  exact Real.sin_arcsin (by linarith [one_div_pos.mpr h0]) ((div_le_one h0).mpr h1.le)

theorem sinw_pos {p : Params} (hp : p.Admissible) (i : Fin 5) : 0 < sin (p.width i) := by
  rw [psin hp]; exact one_div_pos.mpr (by linarith [norm_v_gt hp i])

/-- The signed scaled poles of the family are `± v_i`. -/
theorem psw {p : Params} (hp : p.Admissible) (e : Signs 5) (i : Fin 5) :
    sw p.pole p.width e i = if e i then p.scaledPole i else -p.scaledPole i := by
  have h0 : ‖p.scaledPole i‖ ≠ 0 := (by linarith [norm_v_gt hp i] : (0 : ℝ) < _).ne'
  by_cases h : e i = true <;>
    simp [sw, oriented, Params.pole, h, psin hp, smul_smul, mul_inv_cancel₀ h0]

theorem sw_pos {p : Params} (hp : p.Admissible) {e : Signs 5} {i : Fin 5} (h : e i = true) :
    sw p.pole p.width e i = p.scaledPole i := by
  rw [psw hp, h]; rfl

theorem sw_neg {p : Params} (hp : p.Admissible) {e : Signs 5} {i : Fin 5} (h : e i = false) :
    sw p.pole p.width e i = -p.scaledPole i := by
  rw [psw hp, h]; rfl

theorem rsw_pos {p : Params} (hp : p.Admissible) {e : Signs 5} {i : Fin 5} (h : e i = true)
    (x : Vec 4) : ⟪sw p.pole p.width e i, x⟫ = ⟪p.scaledPole i, x⟫ := by
  rw [sw_pos hp h]

theorem rsw_neg {p : Params} (hp : p.Admissible) {e : Signs 5} {i : Fin 5} (h : e i = false)
    (x : Vec 4) : ⟪sw p.pole p.width e i, x⟫ = -⟪p.scaledPole i, x⟫ := by
  rw [sw_neg hp h, inner_neg_left]

theorem pole_norm {p : Params} (hp : p.Admissible) (i : Fin 5) : ‖p.pole i‖ = 1 := by
  have h0 : 0 < ‖p.scaledPole i‖ := by linarith [norm_v_gt hp i]
  rw [Params.pole, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne']

theorem pwidth_pos {p : Params} (hp : p.Admissible) (i : Fin 5) : 0 < p.width i :=
  Real.arcsin_pos.mpr (one_div_pos.mpr (by linarith [norm_v_gt hp i]))

theorem pwidth_lt {p : Params} (hp : p.Admissible) (i : Fin 5) : p.width i < π / 2 :=
  Real.arcsin_lt_pi_div_two.mpr ((div_lt_one (by linarith [norm_v_gt hp i])).mpr (norm_v_gt hp i))

/-! ## The horizontal witness `s T_h` of a corner -/

/-- `s T_h = (s / sin A_h)(sin A_k n_j + sin A_j n_k)`, first coordinate. -/
def cY1 (p : Params) (h j k : Fin 3) : ℝ :=
  p.s * (sin (p.A k) * p.n₁ j + sin (p.A j) * p.n₁ k) / sin (p.A h)

/-- `s T_h`, second coordinate. -/
def cY2 (p : Params) (h j k : Fin 3) : ℝ :=
  p.s * (sin (p.A k) * p.n₂ j + sin (p.A j) * p.n₂ k) / sin (p.A h)

theorem cvr_Y {p : Params} (F : FamFacts p) (h j k m : Fin 3) :
    cvr p m (cY1 p h j k) (cY2 p h j k) =
      (sin (p.A k) * (p.n₁ m * p.n₁ j + p.n₂ m * p.n₂ j) +
        sin (p.A j) * (p.n₁ m * p.n₁ k + p.n₂ m * p.n₂ k)) / (p.z m * sin (p.A h)) := by
  have h1 := F.s_pos.ne'
  have h2 := (F.z_pos m).ne'
  have h3 := (F.sin_pos h).ne'
  unfold cvr cY1 cY2
  field_simp
  ring

theorem gself (p : Params) (m : Fin 3) : p.n₁ m * p.n₁ m + p.n₂ m * p.n₂ m = 1 := by
  linear_combination FamilyFacts.n_sq p m

theorem Yj {p : Params} (F : FamFacts p) {h j k : Fin 3} (c : Corner p h j k) :
    cvr p j (cY1 p h j k) (cY2 p h j k) = 1 := by
  rw [cvr_Y F, gself, c.gjk, div_eq_one_iff_eq (mul_pos (F.z_pos j) (F.sin_pos h)).ne']
  linear_combination c.T1

theorem Yk {p : Params} (F : FamFacts p) {h j k : Fin 3} (c : Corner p h j k) :
    cvr p k (cY1 p h j k) (cY2 p h j k) = 1 := by
  have gkj : p.n₁ k * p.n₁ j + p.n₂ k * p.n₂ j = -p.z h := by linear_combination c.gjk
  rw [cvr_Y F, gkj, gself, div_eq_one_iff_eq (mul_pos (F.z_pos k) (F.sin_pos h)).ne']
  linear_combination c.T2

theorem Yh {p : Params} (F : FamFacts p) {h j k : Fin 3} (c : Corner p h j k) :
    cvr p h (cY1 p h j k) (cY2 p h j k) < -1 := by
  rw [cvr_Y F, c.ghj, c.ghk, div_lt_iff₀ (mul_pos (F.z_pos h) (F.sin_pos h))]
  have Pj : p.z j ^ 2 + sin (p.A j) ^ 2 = 1 := cos_sq_add_sin_sq _
  have Pk : p.z k ^ 2 + sin (p.A k) ^ 2 = 1 := cos_sq_add_sin_sq _
  have key : sin (p.A k) * p.z k + sin (p.A j) * p.z j - p.z h * sin (p.A h) =
      2 * p.z j * p.z k * sin (p.A h) := by
    rw [c.T4, c.T3]
    linear_combination (-(sin (p.A j) * p.z j)) * Pk + (-(sin (p.A k) * p.z k)) * Pj
  nlinarith [mul_pos (mul_pos (F.z_pos j) (F.z_pos k)) (F.sin_pos h)]

theorem Y_comb {p : Params} (F : FamFacts p) (h j k : Fin 3) :
    cY1 p h j k = p.s ^ 2 * p.z j * sin (p.A k) / sin (p.A h) * (p.n₁ j / (p.s * p.z j)) +
      p.s ^ 2 * p.z k * sin (p.A j) / sin (p.A h) * (p.n₁ k / (p.s * p.z k)) ∧
    cY2 p h j k = p.s ^ 2 * p.z j * sin (p.A k) / sin (p.A h) * (p.n₂ j / (p.s * p.z j)) +
      p.s ^ 2 * p.z k * sin (p.A j) / sin (p.A h) * (p.n₂ k / (p.s * p.z k)) := by
  have h1 := F.s_pos.ne'
  have h2 := (F.z_pos j).ne'
  have h3 := (F.z_pos k).ne'
  have h4 := (F.sin_pos h).ne'
  unfold cY1 cY2
  constructor <;> field_simp

theorem mu_sum {p : Params} (F : FamFacts p) {h j k : Fin 3} (c : Corner p h j k) :
    p.s ^ 2 * p.z j * sin (p.A k) / sin (p.A h) + p.s ^ 2 * p.z k * sin (p.A j) / sin (p.A h) =
      p.t := by
  rw [← add_div, div_eq_iff (F.sin_pos h).ne', ← F.hs2]
  linear_combination (-(p.s ^ 2)) * c.T3

theorem Y_norm {p : Params} (F : FamFacts p) {h j k : Fin 3} (c : Corner p h j k) :
    cY1 p h j k ^ 2 + cY2 p h j k ^ 2 = p.t := by
  have e1 : cY1 p h j k ^ 2 + cY2 p h j k ^ 2 = p.s ^ 2 * (sin (p.A k) ^ 2 *
      (p.n₁ j * p.n₁ j + p.n₂ j * p.n₂ j) + 2 * sin (p.A j) * sin (p.A k) *
      (p.n₁ j * p.n₁ k + p.n₂ j * p.n₂ k) + sin (p.A j) ^ 2 *
      (p.n₁ k * p.n₁ k + p.n₂ k * p.n₂ k)) / sin (p.A h) ^ 2 := by
    have h4 := (F.sin_pos h).ne'
    unfold cY1 cY2
    field_simp
    ring
  rw [e1, gself, gself, c.gjk, div_eq_iff (pow_pos (F.sin_pos h) 2).ne', ← F.hs2]
  have Pj : p.z j ^ 2 + sin (p.A j) ^ 2 = 1 := cos_sq_add_sin_sq _
  have Pk : p.z k ^ 2 + sin (p.A k) ^ 2 = 1 := cos_sq_add_sin_sq _
  rw [c.T4, c.T3]
  linear_combination (-(p.s ^ 2 * sin (p.A k) ^ 2)) * Pj + (-(p.s ^ 2 * sin (p.A j) ^ 2)) * Pk

theorem three_of {p : Params} {h j k : Fin 3} (c : Corner p h j k) (m : Fin 3) :
    m = h ∨ m = j ∨ m = k := by
  have key : ∀ a b c' m : Fin 3, a ≠ b → a ≠ c' → b ≠ c' → m = a ∨ m = b ∨ m = c' := by decide
  exact key h j k m c.hj c.hk c.jk

/-- The horizontal dependence `∑ z_m sin A_m w_m = 0`, first coordinate. -/
theorem hdep1 {p : Params} (hp : p.Admissible) :
    p.z 0 * sin (p.A 0) * (p.n₁ 0 / (p.s * p.z 0)) + p.z 1 * sin (p.A 1) * (p.n₁ 1 / (p.s * p.z 1)) +
      p.z 2 * sin (p.A 2) * (p.n₁ 2 / (p.s * p.z 2)) = 0 := by
  have F := famFacts hp
  have key : ∀ m, p.z m * sin (p.A m) * (p.n₁ m / (p.s * p.z m)) = sin (p.A m) * p.n₁ m / p.s := by
    intro m
    have := (F.z_pos m).ne'
    have := F.s_pos.ne'
    field_simp
  rw [key, key, key, ← add_div, ← add_div, (sides_close hp.A_sum).1, zero_div]

theorem hdep2 {p : Params} (hp : p.Admissible) :
    p.z 0 * sin (p.A 0) * (p.n₂ 0 / (p.s * p.z 0)) + p.z 1 * sin (p.A 1) * (p.n₂ 1 / (p.s * p.z 1)) +
      p.z 2 * sin (p.A 2) * (p.n₂ 2 / (p.s * p.z 2)) = 0 := by
  have F := famFacts hp
  have key : ∀ m, p.z m * sin (p.A m) * (p.n₂ m / (p.s * p.z m)) = sin (p.A m) * p.n₂ m / p.s := by
    intro m
    have := (F.z_pos m).ne'
    have := F.s_pos.ne'
    field_simp
  rw [key, key, key, ← add_div, ← add_div, (sides_close hp.A_sum).2, zero_div]

/-! ## The nine section pairs -/

/-- **Section tangency** at the corner `h`, readings `(σ, τ)`, with weights `l0, l1` on the
distinguished poles and `ρ μ_j, ρ μ_k` on the two tight horizontal poles. -/
theorem sec_tangent {p : Params} (hp : p.Admissible) {h j k : Fin 3} (c : Corner p h j k)
    (e : Signs 5) (σ τ l0 l1 : ℝ) (hs0 : sw p.pole p.width e 0 = σ • p.scaledPole 0)
    (hs1 : sw p.pole p.width e 1 = τ • p.scaledPole 1)
    (heh : e (hw h) = false) (hej : e (hw j) = true) (hek : e (hw k) = true)
    (hσ : σ ^ 2 = 1) (hτ : τ ^ 2 = 1) (hst : 0 ≤ σ + τ) (hl0 : 0 ≤ l0) (hl1 : 0 ≤ l1)
    (hN : (σ + τ) ^ 2 * p.invH0sq + (1 - p.t) * ((σ - τ) / 2 - p.δ * (σ + τ)) ^ 2 +
      (1 + p.α * (σ + τ)) ^ 2 * p.t = 1)
    (hE0 : l0 * σ * (1 / 2 + p.δ) + l1 * τ * (1 / 2 - p.δ) -
      p.α * (1 + p.α * (σ + τ)) * p.t = (σ + τ) * p.invH0sq)
    (hE1 : l0 * σ - l1 * τ = (1 - p.t) * ((σ - τ) / 2 - p.δ * (σ + τ))) :
    Tangent p.pole p.width e := by
  have F := famFacts hp
  have hα := F.S.α_pos
  obtain ⟨hc1, hc2⟩ := Y_comb F h j k
  have hμ := mu_sum F c
  have hYn := Y_norm F c
  have hYj := Yj F c
  have hYk := Yk F c
  have hYh := Yh F c
  have hP := F.hP
  have hH := F.hH
  have hρ0 : 0 ≤ 1 + p.α * (σ + τ) := by linarith only [mul_nonneg hα.le hst]
  have hμj : 0 ≤ p.s ^ 2 * p.z j * sin (p.A k) / sin (p.A h) :=
    div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (F.z_pos j).le) (F.sin_pos k).le)
      (F.sin_pos h).le
  have hμk : 0 ≤ p.s ^ 2 * p.z k * sin (p.A j) / sin (p.A h) :=
    div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (F.z_pos k).le) (F.sin_pos j).le)
      (F.sin_pos h).le
  obtain ⟨X, hX⟩ : ∃ X : Vec 4, X = !₂[(σ + τ) * (p.invH0sq * p.H0),
      ((σ - τ) / 2 - p.δ * (σ + τ)) * ((1 - p.t) * p.H),
      (1 + p.α * (σ + τ)) * cY1 p h j k, (1 + p.α * (σ + τ)) * cY2 p h j k] := ⟨_, rfl⟩
  have r0 : ⟪sw p.pole p.width e 0, X⟫ = 1 := by
    rw [hs0, real_inner_smul_left, hX, rd0]
    linear_combination (σ * (1 / 2 + p.δ) * (σ + τ)) * hP +
      (σ * ((σ - τ) / 2 - p.δ * (σ + τ))) * hH + hσ
  have r1 : ⟪sw p.pole p.width e 1, X⟫ = 1 := by
    rw [hs1, real_inner_smul_left, hX, rd1]
    linear_combination (τ * (1 / 2 - p.δ) * (σ + τ)) * hP +
      (-(τ * ((σ - τ) / 2 - p.δ * (σ + τ)))) * hH + hτ
  have rj : ⟪sw p.pole p.width e (hw j), X⟫ = 1 := by
    rw [rsw_pos hp hej, hX, rdh, cvr_smul, hYj]
    linear_combination (-(p.α * (σ + τ))) * hP
  have rk : ⟪sw p.pole p.width e (hw k), X⟫ = 1 := by
    rw [rsw_pos hp hek, hX, rdh, cvr_smul, hYk]
    linear_combination (-(p.α * (σ + τ))) * hP
  have rh : 1 ≤ ⟪sw p.pole p.width e (hw h), X⟫ := by
    rw [rsw_neg hp heh, hX, rdh, cvr_smul]
    have e1 : -(-(p.α * p.H0) * ((σ + τ) * (p.invH0sq * p.H0)) +
        (1 + p.α * (σ + τ)) * cvr p h (cY1 p h j k) (cY2 p h j k)) =
        p.α * (σ + τ) - (1 + p.α * (σ + τ)) * cvr p h (cY1 p h j k) (cY2 p h j k) := by
      linear_combination (p.α * (σ + τ)) * hP
    rw [e1]
    linarith only [mul_le_mul_of_nonneg_left hYh.le hρ0, mul_nonneg hα.le hst]
  refine tangent4 (sinw_pos hp) X ?_ ?_ 0 1 (hw j) (hw k) l0 l1
    ((1 + p.α * (σ + τ)) * (p.s ^ 2 * p.z j * sin (p.A k) / sin (p.A h)))
    ((1 + p.α * (σ + τ)) * (p.s ^ 2 * p.z k * sin (p.A j) / sin (p.A h)))
    hl0 hl1 (mul_nonneg hρ0 hμj) (mul_nonneg hρ0 hμk)
    (by rw [r0, mul_one]) (by rw [r1, mul_one]) (by rw [rj, mul_one]) (by rw [rk, mul_one]) ?_
  · rw [hX, inner4]
    linear_combination hN + ((σ + τ) ^ 2 * p.invH0sq) * hP +
      (((σ - τ) / 2 - p.δ * (σ + τ)) ^ 2 * (1 - p.t)) * hH + (1 + p.α * (σ + τ)) ^ 2 * hYn
  · intro i
    rcases FamilyFacts.fin5_cases i with rfl | rfl | ⟨m, rfl⟩
    · exact r0.ge
    · exact r1.ge
    · rcases three_of c m with hm | hm | hm <;> rw [hm]
      · exact rh
      · exact rj.ge
      · exact rk.ge
  · rw [hs0, hs1, sw_pos hp hej, sw_pos hp hek, v0_def, v1_def, vh_def, vh_def, hX]
    simp only [smul4, add4]
    refine vec4_eq ?_ ?_ ?_ ?_
    · linear_combination (-p.H0) * hE0 + (p.α * p.H0 * (1 + p.α * (σ + τ))) * hμ
    · linear_combination (-p.H) * hE1
    · linear_combination (1 + p.α * (σ + τ)) * hc1
    · linear_combination (1 + p.α * (σ + τ)) * hc2

/-- `C_{hk}`-type tangents with both distinguished signs positive: sections at `(1, 1)`. -/
theorem sec11 {p : Params} (hp : p.Admissible) {h j k : Fin 3} (c : Corner p h j k) (e : Signs 5)
    (he0 : e 0 = true) (he1 : e 1 = true) (heh : e (hw h) = false) (hej : e (hw j) = true)
    (hek : e (hw k) = true) : Tangent p.pole p.width e := by
  have S := scal hp
  have hM := S.M
  have hd := S.δ_nonneg
  have h1t : 0 ≤ 1 - p.t := by linarith [S.t_lt_one]
  refine sec_tangent hp c e 1 1 ((1 / 2 - p.δ) * (1 - p.t) - p.α * p.t)
    ((1 / 2 + p.δ) * (1 - p.t) - p.α * p.t) (by rw [sw_pos hp he0, one_smul])
    (by rw [sw_pos hp he1, one_smul]) heh hej hek (by norm_num) (by norm_num) (by norm_num)
    (by linarith) (by nlinarith [mul_nonneg hd h1t]) ?_ ?_ ?_
  · linear_combination S.sec
  · linear_combination (-1 / 2 : ℝ) * S.sec
  · ring

/-- Sections at `(1, -1)`. -/
theorem sec1m {p : Params} (hp : p.Admissible) {h j k : Fin 3} (c : Corner p h j k) (e : Signs 5)
    (he0 : e 0 = true) (he1 : e 1 = false) (heh : e (hw h) = false) (hej : e (hw j) = true)
    (hek : e (hw k) = true) : Tangent p.pole p.width e := by
  have S := scal hp
  have hM := S.M
  have hd := S.δ_nonneg
  have h1t : 0 ≤ 1 - p.t := by linarith [S.t_lt_one]
  have hat : 0 ≤ p.α * p.t := (mul_pos S.α_pos S.t_pos).le
  refine sec_tangent hp c e 1 (-1) ((1 / 2 - p.δ) * (1 - p.t) + p.α * p.t)
    ((1 / 2 + p.δ) * (1 - p.t) - p.α * p.t) (by rw [sw_pos hp he0, one_smul])
    (by rw [sw_neg hp he1, neg_one_smul]) heh hej hek (by norm_num) (by norm_num) (by norm_num)
    (by linarith) (by nlinarith [mul_nonneg hd h1t]) ?_ ?_ ?_
  · ring
  · ring
  · ring

/-- Sections at `(-1, 1)` (the representative is the reversed sign). -/
theorem secm1 {p : Params} (hp : p.Admissible) {h j k : Fin 3} (c : Corner p h j k) (e : Signs 5)
    (he0 : e 0 = false) (he1 : e 1 = true) (heh : e (hw h) = false) (hej : e (hw j) = true)
    (hek : e (hw k) = true) : Tangent p.pole p.width e := by
  have S := scal hp
  have hM := S.M
  have hd := S.δ_nonneg
  have h1t : 0 ≤ 1 - p.t := by linarith [S.t_lt_one]
  have hat : 0 ≤ p.α * p.t := (mul_pos S.α_pos S.t_pos).le
  refine sec_tangent hp c e (-1) 1 ((1 / 2 - p.δ) * (1 - p.t) - p.α * p.t)
    ((1 / 2 + p.δ) * (1 - p.t) + p.α * p.t) (by rw [sw_neg hp he0, neg_one_smul])
    (by rw [sw_pos hp he1, one_smul]) heh hej hek (by norm_num) (by norm_num) (by norm_num)
    (by linarith) (by nlinarith [mul_nonneg hd h1t]) ?_ ?_ ?_
  · ring
  · ring
  · ring

/-! ## The three live pairs -/

theorem live_corner {p : Params} (hp : p.Admissible) {h j k : Fin 3} (c : Corner p h j k)
    (e : Signs 5) (he0 : e 0 = true) (he1 : e 1 = true) (heh : e (hw h) = true)
    (hej : e (hw j) = false) (hek : e (hw k) = false) : Live p.pole p.width e := by
  have F := famFacts hp
  have S := F.S
  have hα := S.α_pos
  have hα2 := S.α_lt
  have hYn := Y_norm F c
  have hYj := Yj F c
  have hYk := Yk F c
  have hYh := Yh F c
  have hP := F.hP
  have hH := F.hH
  obtain ⟨W, hW⟩ : ∃ W, W = -cvr p h (cY1 p h j k) (cY2 p h j k) := ⟨_, rfl⟩
  have hW1 : 1 < W := by rw [hW]; linarith
  have hW0 : 0 < W := by linarith
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = max (1 - 2 * p.α) ((1 + 2 * p.α) / W) := ⟨_, rfl⟩
  have hl1 : 1 - 2 * p.α ≤ lam := hlam ▸ le_max_left _ _
  have hl2 : (1 + 2 * p.α) / W ≤ lam := hlam ▸ le_max_right _ _
  have hl3 : lam < 1 + 2 * p.α := by
    rw [hlam]
    refine max_lt (by linarith) ?_
    rw [div_lt_iff₀ hW0]; nlinarith
  have hl0 : 0 ≤ lam := by linarith
  have hlW : 1 + 2 * p.α ≤ lam * W := by
    have := (div_le_iff₀ hW0).mp hl2; linarith
  have e1 : -(p.α * p.H0) * (2 * (p.invH0sq * p.H0)) = -2 * p.α := by
    linear_combination (-2 * p.α) * hP
  refine live_of_short (sinw_pos hp) (by norm_num)
    (!₂[2 * (p.invH0sq * p.H0), -(2 * p.δ) * ((1 - p.t) * p.H), -lam * cY1 p h j k,
      -lam * cY2 p h j k]) ?_ fun i => ?_
  · rw [inner4]
    have hlt : lam ^ 2 * p.t < (1 + 2 * p.α) ^ 2 * p.t := by
      have h2 : lam ^ 2 < (1 + 2 * p.α) ^ 2 := by nlinarith
      nlinarith [S.t_pos]
    have hval : 2 * (p.invH0sq * p.H0) * (2 * (p.invH0sq * p.H0)) +
        -(2 * p.δ) * ((1 - p.t) * p.H) * (-(2 * p.δ) * ((1 - p.t) * p.H)) +
        -lam * cY1 p h j k * (-lam * cY1 p h j k) + -lam * cY2 p h j k * (-lam * cY2 p h j k) =
        4 * p.invH0sq + 4 * p.δ ^ 2 * (1 - p.t) + lam ^ 2 * p.t := by
      linear_combination (4 * p.invH0sq) * hP + (4 * p.δ ^ 2 * (1 - p.t)) * hH + lam ^ 2 * hYn
    rw [hval]
    linarith [S.sec]
  · rcases FamilyFacts.fin5_cases i with rfl | rfl | ⟨m, rfl⟩
    · rw [rsw_pos hp he0, rd0]
      apply le_of_eq
      linear_combination (-(2 * (1 / 2 + p.δ))) * hP + (2 * p.δ) * hH
    · rw [rsw_pos hp he1, rd1]
      apply le_of_eq
      linear_combination (-(2 * (1 / 2 - p.δ))) * hP + (-(2 * p.δ)) * hH
    · rcases three_of c m with hm | hm | hm <;> rw [hm]
      · rw [rsw_pos hp heh, rdh, cvr_smul, e1, show cvr p h (cY1 p h j k) (cY2 p h j k) = -W by
          rw [hW]; ring]
        nlinarith
      · rw [rsw_neg hp hej, rdh, cvr_smul, e1, hYj]
        linarith
      · rw [rsw_neg hp hek, rdh, cvr_smul, e1, hYk]
        linarith

/-! ## The tenth contact -/

theorem tenth_tangent {p : Params} (hp : p.Admissible) (e : Signs 5) (he0 : e 0 = true)
    (he1 : e 1 = true) (hh : ∀ m, e (hw m) = false) : Tangent p.pole p.width e := by
  have F := famFacts hp
  have S := F.S
  obtain ⟨τ₀, G, hG, h1, h2, hG0, hG1, hGn, hor⟩ := S.tenth
  have hP := F.hP
  have hH := F.hH
  have hα := S.α_pos
  have h1t : 0 ≤ 1 - p.t := by linarith [S.t_lt_one]
  have hαi : p.α * p.α⁻¹ = 1 := mul_inv_cancel₀ hα.ne'
  have hGt : G * (τ₀ - 1) = 0 := by
    rcases hor with h | h
    · rw [h, zero_mul]
    · rw [h, sub_self, mul_zero]
  have k2 : G * (1 / 2 - p.δ - p.α) = -G ^ 2 := by
    linear_combination G * hG + p.α * hGt
  have k1 : (1 - p.t) * G * p.α⁻¹ * (1 / 2 - p.δ) + p.α * (1 - (1 - p.t) * G * p.α⁻¹) =
      p.α⁻¹ * p.invH0sq := by
    linear_combination ((1 - p.t) * p.α⁻¹) * k2 + (-p.α⁻¹) * hGn + (-p.α) * hαi
  -- weights of the horizontal dependence
  obtain ⟨C, hC⟩ : ∃ C, C = p.z 0 * sin (p.A 0) + p.z 1 * sin (p.A 1) + p.z 2 * sin (p.A 2) :=
    ⟨_, rfl⟩
  have hw0 : ∀ m, 0 < p.z m * sin (p.A m) := fun m => mul_pos (F.z_pos m) (F.sin_pos m)
  have hC0 : 0 < C := by rw [hC]; linarith [hw0 0, hw0 1, hw0 2]
  have hCi : C * C⁻¹ = 1 := mul_inv_cancel₀ hC0.ne'
  have hl1 : 0 ≤ (1 - p.t) * G * p.α⁻¹ := mul_nonneg (mul_nonneg h1t hG0) (inv_nonneg.mpr hα.le)
  have hl1le : (1 - p.t) * G * p.α⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hα]; exact hG1
  have hlh : ∀ m, 0 ≤ (1 - (1 - p.t) * G * p.α⁻¹) * (p.z m * sin (p.A m)) * C⁻¹ := fun m =>
    mul_nonneg (mul_nonneg (by linarith) (hw0 m).le) (inv_nonneg.mpr hC0.le)
  obtain ⟨X, hX⟩ : ∃ X : Vec 4, X = !₂[p.α⁻¹ * (p.invH0sq * p.H0),
      -(G * p.α⁻¹) * ((1 - p.t) * p.H), 0, 0] := ⟨_, rfl⟩
  have r0 : ⟪p.scaledPole 0, X⟫ = p.α⁻¹ - τ₀ := by
    rw [hX, rd0]
    linear_combination ((1 / 2 + p.δ) * p.α⁻¹) * hP + (-(G * p.α⁻¹)) * hH + (-p.α⁻¹) * hG +
      (-τ₀) * hαi
  have r1 : ⟪p.scaledPole 1, X⟫ = τ₀ := by
    rw [hX, rd1]
    linear_combination ((1 / 2 - p.δ) * p.α⁻¹) * hP + (G * p.α⁻¹) * hH + p.α⁻¹ * hG + τ₀ * hαi
  have rh : ∀ m, ⟪sw p.pole p.width e (hw m), X⟫ = 1 := by
    intro m
    rw [rsw_neg hp (hh m), hX, rdh, cvr_zero]
    linear_combination (p.α * p.α⁻¹) * hP + hαi
  have hinv : τ₀ + 1 ≤ p.α⁻¹ := by
    rw [← one_div, le_div_iff₀ hα]; linarith [mul_comm p.α (τ₀ + 1)]
  refine tangent4 (sinw_pos hp) X ?_ ?_ 1 (hw 0) (hw 1) (hw 2) ((1 - p.t) * G * p.α⁻¹)
    ((1 - (1 - p.t) * G * p.α⁻¹) * (p.z 0 * sin (p.A 0)) * C⁻¹)
    ((1 - (1 - p.t) * G * p.α⁻¹) * (p.z 1 * sin (p.A 1)) * C⁻¹)
    ((1 - (1 - p.t) * G * p.α⁻¹) * (p.z 2 * sin (p.A 2)) * C⁻¹)
    hl1 (hlh 0) (hlh 1) (hlh 2) ?_ (by rw [rh, mul_one]) (by rw [rh, mul_one])
    (by rw [rh, mul_one]) ?_
  · rw [hX, inner4]
    linear_combination (p.α⁻¹ ^ 2 * p.invH0sq) * hP + (G ^ 2 * p.α⁻¹ ^ 2 * (1 - p.t)) * hH +
      (p.α⁻¹ ^ 2) * hGn + (p.α * p.α⁻¹ + 1) * hαi
  · intro i
    rcases FamilyFacts.fin5_cases i with rfl | rfl | ⟨m, rfl⟩
    · rw [rsw_pos hp he0, r0]; linarith
    · rw [rsw_pos hp he1, r1]; exact h1
    · exact (rh m).ge
  · rw [rsw_pos hp he1, r1]
    linear_combination ((1 - p.t) * p.α⁻¹) * hGt
  · rw [sw_pos hp he1, sw_neg hp (hh 0), sw_neg hp (hh 1), sw_neg hp (hh 2), v1_def, vh_def,
      vh_def, vh_def, hX]
    simp only [smul4, add4, neg4]
    have hd1 := hdep1 hp
    have hd2 := hdep2 hp
    refine vec4_eq ?_ ?_ ?_ ?_
    · linear_combination (-p.H0) * k1 +
        (-(p.α * p.H0 * (1 - (1 - p.t) * G * p.α⁻¹))) * hCi +
        (p.α * p.H0 * (1 - (1 - p.t) * G * p.α⁻¹) * C⁻¹) * hC
    · ring
    · linear_combination ((1 - (1 - p.t) * G * p.α⁻¹) * C⁻¹) * hd1
    · linear_combination ((1 - (1 - p.t) * G * p.α⁻¹) * C⁻¹) * hd2

/-! ## The three absent pairs -/

/-- `B₁, B₂` oriented with all horizontal signs negative. -/
theorem absent_split {p : Params} (hp : p.Admissible) (e : Signs 5) (hh : ∀ m, e (hw m) = false)
    (h01 : e 1 = false ∨ e 0 = false) : Absent p.pole p.width e := by
  have F := famFacts hp
  have S := F.S
  obtain ⟨τ₀, G, hG, h1, h2, hG0, hG1, hGn, hor⟩ := S.tenth
  have hP := F.hP
  have hH := F.hH
  have hα := S.α_pos
  have h1t : 0 < 1 - p.t := by linarith [S.t_lt_one]
  have hD : 0 < 1 / 2 - p.δ := by
    have := S.M
    have hat := mul_pos hα S.t_pos
    by_contra hc
    push Not at hc
    linarith only [this, hat, mul_nonneg (show 0 ≤ -(1 / 2 - p.δ) by linarith) h1t.le]
  rw [absent_iff (sinw_pos hp)]
  rintro ⟨x, hx, hwx⟩
  have hav : 1 ≤ p.α * p.H0 * x 0 := by
    refine FamilyFacts.horiz_avg p hp.A_sum F.s_pos hp.A_pos hp.A_lt x fun m => ?_
    have := hwx (hw m)
    rwa [rsw_neg hp (hh m), FamilyFacts.scaledPole_hw] at this
  have hT0 : 0 < p.H0 * x 0 := by
    by_contra hc
    push Not at hc
    linarith only [hav, mul_nonneg hα.le (show 0 ≤ -(p.H0 * x 0) by linarith)]
  obtain ⟨R, hR⟩ : ∃ R, R = 1 + (1 / 2 - p.δ) * (p.H0 * x 0) := ⟨_, rfl⟩
  have hR1 : 1 ≤ R := by rw [hR]; linarith only [mul_pos hD hT0]
  have hHR : R ^ 2 ≤ (p.H * x 1) ^ 2 := by
    rcases h01 with h | h
    · have := hwx 1
      rw [rsw_neg hp h, rd1x] at this
      have hle : R ≤ p.H * x 1 := by rw [hR]; linarith only [this]
      exact pow_le_pow_left₀ (by linarith) hle 2
    · have := hwx 0
      rw [rsw_neg hp h, rd0x] at this
      have hle : R ≤ -(p.H * x 1) := by
        rw [hR]; linarith only [this, mul_nonneg S.δ_nonneg hT0.le]
      have := pow_le_pow_left₀ (by linarith) hle 2
      rwa [neg_sq] at this
  have hαR : p.α + (1 / 2 - p.δ) ≤ p.α * R := by
    rw [hR]
    linarith only [mul_le_mul_of_nonneg_left hav hD.le]
  have hGlt : G < p.α * R := by
    rcases hor with hg | ht
    · rw [hg]; linarith
    · rw [hG, ht]; linarith
  have hx2 : x 0 ^ 2 + x 1 ^ 2 ≤ 1 := by
    have := FamilyFacts.norm_sq_vec4 x
    rw [hx] at this
    linarith only [this, sq_nonneg (x 2), sq_nonneg (x 3)]
  have e0 : x 0 ^ 2 = (p.H0 * x 0) ^ 2 * p.invH0sq := by linear_combination (-(x 0 ^ 2)) * hP
  have e1 : x 1 ^ 2 = (p.H * x 1) ^ 2 * (1 - p.t) := by linear_combination (-(x 1 ^ 2)) * hH
  have hT1 : 1 ≤ (p.α * (p.H0 * x 0)) ^ 2 := by
    have h' : 1 ≤ p.α * (p.H0 * x 0) := by rw [← mul_assoc]; exact hav
    exact one_le_pow₀ h'
  have A1 : p.α ^ 2 * x 0 ^ 2 + p.α ^ 2 * x 1 ^ 2 ≤ p.α ^ 2 := by
    calc p.α ^ 2 * x 0 ^ 2 + p.α ^ 2 * x 1 ^ 2 = p.α ^ 2 * (x 0 ^ 2 + x 1 ^ 2) := by ring
      _ ≤ p.α ^ 2 * 1 := mul_le_mul_of_nonneg_left hx2 (sq_nonneg p.α)
      _ = p.α ^ 2 := mul_one _
  have A2 : p.invH0sq ≤ p.α ^ 2 * x 0 ^ 2 := by
    rw [e0]
    calc p.invH0sq = 1 * p.invH0sq := (one_mul _).symm
      _ ≤ (p.α * (p.H0 * x 0)) ^ 2 * p.invH0sq := mul_le_mul_of_nonneg_right hT1 S.κ_pos.le
      _ = p.α ^ 2 * ((p.H0 * x 0) ^ 2 * p.invH0sq) := by ring
  have A3 : (1 - p.t) * (p.α * R) ^ 2 ≤ p.α ^ 2 * x 1 ^ 2 := by
    rw [e1]
    calc (1 - p.t) * (p.α * R) ^ 2 = (1 - p.t) * p.α ^ 2 * R ^ 2 := by ring
      _ ≤ (1 - p.t) * p.α ^ 2 * (p.H * x 1) ^ 2 :=
        mul_le_mul_of_nonneg_left hHR (mul_nonneg h1t.le (sq_nonneg p.α))
      _ = p.α ^ 2 * ((p.H * x 1) ^ 2 * (1 - p.t)) := by ring
  have A4 : (1 - p.t) * G ^ 2 < (1 - p.t) * (p.α * R) ^ 2 :=
    mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hGlt hG0 two_ne_zero) h1t
  linarith

/-- `Z`: all readings at least one contradict the averaged horizontal inequalities. -/
theorem absent_root {p : Params} (hp : p.Admissible) (e : Signs 5) (he : ∀ i, e i = true) :
    Absent p.pole p.width e := by
  have F := famFacts hp
  have hα := F.S.α_pos
  rw [absent_iff (sinw_pos hp)]
  rintro ⟨x, hx, hwx⟩
  have hav : 1 ≤ p.α * p.H0 * (-x) 0 := by
    refine FamilyFacts.horiz_avg p hp.A_sum F.s_pos hp.A_pos hp.A_lt (-x) fun m => ?_
    rw [inner_neg_right, neg_neg]
    have := hwx (hw m)
    rwa [rsw_pos hp (he _), FamilyFacts.scaledPole_hw] at this
  have r0 := hwx 0
  have r1 := hwx 1
  rw [rsw_pos hp (he 0), rd0x] at r0
  rw [rsw_pos hp (he 1), rd1x] at r1
  have hneg : (-x) 0 = -x 0 := rfl
  rw [hneg] at hav
  have hsum : 2 ≤ p.H0 * x 0 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hsum hα.le]

/-! ## Classification -/

theorem cl_reverse_iff : ∀ e : Signs 5, CL (reverseSigns e) ↔ CL e := by decide +kernel
theorem ca_reverse_iff : ∀ e : Signs 5, CA (reverseSigns e) ↔ CA e := by decide +kernel
theorem ca_not_cl : ∀ e : Signs 5, CA e → ¬ CL e := by decide +kernel

/-- **The sign types of the family.** -/
theorem fclass {p : Params} (hp : p.Admissible) (e : Signs 5) (he : e 0 = true) :
    (Live p.pole p.width e ↔ CL e) ∧ (Tangent p.pole p.width e ↔ ¬ CL e ∧ ¬ CA e) := by
  have c0 := corner0 hp.A_sum
  have c1 := corner1 hp.A_sum
  have c2 := corner2 hp.A_sum
  have he' : e = ![true, e 1, e 2, e 3, e 4] := by funext i; fin_cases i <;> simp [he]
  rw [he']
  generalize e 1 = b1
  generalize e 2 = b2
  generalize e 3 = b3
  generalize e 4 = b4
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4
  · exact cls_absent (absent_split hp ![true, false, false, false, false] (by decide)
      (Or.inl (by decide))) (by decide) (by decide)
  · exact cls_tangent ((tangent_reverse _ _ ![true, false, false, false, true]).mp
      (secm1 hp c2 _ (by decide) (by decide) (by decide) (by decide) (by decide)))
      (by decide) (by decide)
  · exact cls_tangent ((tangent_reverse _ _ ![true, false, false, true, false]).mp
      (secm1 hp c1 _ (by decide) (by decide) (by decide) (by decide) (by decide)))
      (by decide) (by decide)
  · exact cls_tangent (sec1m hp c0 ![true, false, false, true, true] (by decide) (by decide)
      (by decide) (by decide) (by decide)) (by decide) (by decide)
  · exact cls_tangent ((tangent_reverse _ _ ![true, false, true, false, false]).mp
      (secm1 hp c0 _ (by decide) (by decide) (by decide) (by decide) (by decide)))
      (by decide) (by decide)
  · exact cls_tangent (sec1m hp c1 ![true, false, true, false, true] (by decide) (by decide)
      (by decide) (by decide) (by decide)) (by decide) (by decide)
  · exact cls_tangent (sec1m hp c2 ![true, false, true, true, false] (by decide) (by decide)
      (by decide) (by decide) (by decide)) (by decide) (by decide)
  · exact cls_absent ((absent_reverse _ _ ![true, false, true, true, true]).mp
      (absent_split hp _ (by decide) (Or.inr (by decide)))) (by decide) (by decide)
  · exact cls_tangent (tenth_tangent hp ![true, true, false, false, false] (by decide)
      (by decide) (by decide)) (by decide) (by decide)
  · exact cls_live (live_corner hp c2 ![true, true, false, false, true] (by decide) (by decide)
      (by decide) (by decide) (by decide)) (by decide)
  · exact cls_live (live_corner hp c1 ![true, true, false, true, false] (by decide) (by decide)
      (by decide) (by decide) (by decide)) (by decide)
  · exact cls_tangent (sec11 hp c0 ![true, true, false, true, true] (by decide) (by decide)
      (by decide) (by decide) (by decide)) (by decide) (by decide)
  · exact cls_live (live_corner hp c0 ![true, true, true, false, false] (by decide) (by decide)
      (by decide) (by decide) (by decide)) (by decide)
  · exact cls_tangent (sec11 hp c1 ![true, true, true, false, true] (by decide) (by decide)
      (by decide) (by decide) (by decide)) (by decide) (by decide)
  · exact cls_tangent (sec11 hp c2 ![true, true, true, true, false] (by decide) (by decide)
      (by decide) (by decide) (by decide)) (by decide) (by decide)
  · exact cls_absent (absent_root hp ![true, true, true, true, true] (by decide))
      (by decide) (by decide)

theorem fclass_all {p : Params} (hp : p.Admissible) (e : Signs 5) :
    (Live p.pole p.width e ↔ CL e) ∧ (Absent p.pole p.width e ↔ CA e) := by
  have key : ∀ f : Signs 5, f 0 = true →
      (Live p.pole p.width f ↔ CL f) ∧ (Absent p.pole p.width f ↔ CA f) := by
    intro f hf
    obtain ⟨hL, hT⟩ := fclass hp f hf
    refine ⟨hL, ⟨fun ha => ?_, fun hca => ?_⟩⟩
    · by_contra hca
      have hnl : ¬ CL f := fun hc => ha (weak_of_live (hL.mpr hc))
      exact ha (hT.mpr ⟨hnl, hca⟩).2
    · unfold Absent
      intro hwk
      have hnl : ¬ Live p.pole p.width f := fun hl => ca_not_cl f hca (hL.mp hl)
      exact (hT.mp ⟨hnl, hwk⟩).2 hca
  by_cases he : e 0 = true
  · exact key e he
  · have h := key (reverseSigns e) (by simpa [reverseSigns] using he)
    rwa [live_reverse, absent_reverse, cl_reverse_iff, ca_reverse_iff] at h

theorem flive_card {p : Params} (hp : p.Admissible) : (livePairs p.pole p.width).card = 3 := by
  classical
  have h : livePairs p.pole p.width = pairReps.filter CL := by
    unfold livePairs
    exact Finset.filter_congr fun e he => (fclass hp e (by simpa [pairReps] using he)).1
  rw [h]; decide +kernel

theorem ftan_card {p : Params} (hp : p.Admissible) : (tangentPairs p.pole p.width).card = 10 := by
  classical
  have h : tangentPairs p.pole p.width = pairReps.filter (fun e => ¬ CL e ∧ ¬ CA e) := by
    unfold tangentPairs
    exact Finset.filter_congr fun e he => (fclass hp e (by simpa [pairReps] using he)).2
  rw [h]; decide +kernel

/-! ## Rank and independence -/

theorem fspan {p : Params} (hp : p.Admissible) :
    Submodule.span ℝ (Set.range p.scaledPole) = ⊤ := by
  have F := famFacts hp
  have hP := F.hP
  have hH := F.hH
  have hs := F.s_pos.ne'
  have hz0 := (F.z_pos 0).ne'
  have hz1 := (F.z_pos 1).ne'
  have hS2 := (F.sin_pos 2).ne'
  have hmem : ∀ i, p.scaledPole i ∈ Submodule.span ℝ (Set.range p.scaledPole) :=
    fun i => Submodule.subset_span (Set.mem_range_self i)
  have k0 : (EuclideanSpace.single 0 1 : Vec 4) ∈ Submodule.span ℝ (Set.range p.scaledPole) := by
    rw [show (EuclideanSpace.single 0 1 : Vec 4) =
        (p.invH0sq * p.H0) • (p.scaledPole 0 + p.scaledPole 1) by
      rw [single4_0, v0_def, v1_def, add4, smul4]
      refine vec4_eq ?_ ?_ ?_ ?_
      · linear_combination (-1 : ℝ) * hP
      · ring
      · ring
      · ring]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _ (hmem 0) (hmem 1))
  have k1 : (EuclideanSpace.single 1 1 : Vec 4) ∈ Submodule.span ℝ (Set.range p.scaledPole) := by
    rw [show (EuclideanSpace.single 1 1 : Vec 4) =
        ((1 - p.t) * p.H * (1 / 2 - p.δ)) • p.scaledPole 0 +
          (-((1 - p.t) * p.H * (1 / 2 + p.δ))) • p.scaledPole 1 by
      rw [single4_1, v0_def, v1_def, smul4, smul4, add4]
      refine vec4_eq ?_ ?_ ?_ ?_
      · ring
      · linear_combination (-1 : ℝ) * hH
      · ring
      · ring]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hmem 0)) (Submodule.smul_mem _ _ (hmem 1))
  have k2 : (EuclideanSpace.single 2 1 : Vec 4) ∈ Submodule.span ℝ (Set.range p.scaledPole) := by
    rw [show (EuclideanSpace.single 2 1 : Vec 4) =
        (-(p.α * p.H0 * (p.s * p.z 0)) * (p.invH0sq * p.H0)) •
          (p.scaledPole 0 + p.scaledPole 1) + (-(p.s * p.z 0)) • p.scaledPole (hw 0) by
      rw [single4_2, v0_def, v1_def, vh_def, add4, smul4, smul4, add4, FamilyFacts.n₁_zero,
        FamilyFacts.n₂_zero]
      refine vec4_eq ?_ ?_ ?_ ?_
      · linear_combination (p.α * p.s * p.z 0 * p.H0) * hP
      · ring
      · field_simp
        ring
      · ring]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.add_mem _ (hmem 0) (hmem 1)))
      (Submodule.smul_mem _ _ (hmem (hw 0)))
  have k3 : (EuclideanSpace.single 3 1 : Vec 4) ∈ Submodule.span ℝ (Set.range p.scaledPole) := by
    rw [show (EuclideanSpace.single 3 1 : Vec 4) =
        (p.α * p.H0 * (p.s * p.z 1 / sin (p.A 2)) * (p.invH0sq * p.H0)) •
          (p.scaledPole 0 + p.scaledPole 1) + (p.s * p.z 1 / sin (p.A 2)) • p.scaledPole (hw 1) +
          (-(cos (p.A 2) / sin (p.A 2))) • (EuclideanSpace.single 2 1 : Vec 4) by
      rw [single4_3, single4_2, v0_def, v1_def, vh_def, add4, smul4, smul4, smul4, add4, add4,
        FamilyFacts.n₁_one, FamilyFacts.n₂_one]
      refine vec4_eq ?_ ?_ ?_ ?_
      · linear_combination (-(p.α * (p.s * p.z 1 / sin (p.A 2)) * p.H0)) * hP
      · ring
      · field_simp
        ring
      · field_simp
        ring]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.add_mem _ (hmem 0) (hmem 1)))
      (Submodule.smul_mem _ _ (hmem (hw 1)))) (Submodule.smul_mem _ _ k2)
  have key : ∀ a : Fin 4,
      (EuclideanSpace.single a 1 : Vec 4) ∈ Submodule.span ℝ (Set.range p.scaledPole) := by
    intro a
    fin_cases a
    exacts [k0, k1, k2, k3]
  rw [eq_top_iff, ← span_singles, Submodule.span_le]
  rintro _ ⟨a, rfl⟩
  exact key a

theorem v_eq_pole {p : Params} (hp : p.Admissible) (i : Fin 5) :
    p.scaledPole i = ‖p.scaledPole i‖ • p.pole i := by
  have h0 : ‖p.scaledPole i‖ ≠ 0 := (by linarith [norm_v_gt hp i] : (0 : ℝ) < _).ne'
  rw [Params.pole, smul_smul, mul_inv_cancel₀ h0, one_smul]

theorem fspan_pole {p : Params} (hp : p.Admissible) :
    Submodule.span ℝ (Set.range p.pole) = ⊤ := by
  rw [eq_top_iff, ← fspan hp, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  rw [v_eq_pole hp]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

theorem frank {p : Params} (hp : p.Admissible) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range p.pole)) = 4 := by
  rw [fspan_pole hp, finrank_top, finrank_euclideanSpace_fin]

/-- The positive dependence `αC (v₁ + v₂) + ∑ z_h sin A_h v_h = 0`. -/
theorem fdep {p : Params} (hp : p.Admissible) :
    ∑ i, (![p.α * (p.z 0 * sin (p.A 0) + p.z 1 * sin (p.A 1) + p.z 2 * sin (p.A 2)),
      p.α * (p.z 0 * sin (p.A 0) + p.z 1 * sin (p.A 1) + p.z 2 * sin (p.A 2)),
      p.z 0 * sin (p.A 0), p.z 1 * sin (p.A 1), p.z 2 * sin (p.A 2)] : Fin 5 → ℝ) i •
      p.scaledPole i = 0 := by
  have hd1 := hdep1 hp
  have hd2 := hdep2 hp
  have v2 : p.scaledPole 2 = !₂[-(p.α * p.H0), 0, p.n₁ 0 / (p.s * p.z 0),
      p.n₂ 0 / (p.s * p.z 0)] := vh_def p 0
  have v3 : p.scaledPole 3 = !₂[-(p.α * p.H0), 0, p.n₁ 1 / (p.s * p.z 1),
      p.n₂ 1 / (p.s * p.z 1)] := vh_def p 1
  have v4 : p.scaledPole 4 = !₂[-(p.α * p.H0), 0, p.n₁ 2 / (p.s * p.z 2),
      p.n₂ 2 / (p.s * p.z 2)] := vh_def p 2
  simp only [Fin.sum_univ_five]
  show (p.α * (p.z 0 * sin (p.A 0) + p.z 1 * sin (p.A 1) + p.z 2 * sin (p.A 2))) • p.scaledPole 0 +
    (p.α * (p.z 0 * sin (p.A 0) + p.z 1 * sin (p.A 1) + p.z 2 * sin (p.A 2))) • p.scaledPole 1 +
    (p.z 0 * sin (p.A 0)) • p.scaledPole 2 + (p.z 1 * sin (p.A 1)) • p.scaledPole 3 +
    (p.z 2 * sin (p.A 2)) • p.scaledPole 4 = 0
  rw [v0_def, v1_def, v2, v3, v4, zero4]
  simp only [smul4, add4]
  refine vec4_eq ?_ ?_ ?_ ?_
  · ring
  · ring
  · linear_combination hd1
  · linear_combination hd2

/-- Every four poles are independent: the pole span has rank four and the dependence has no zero
coefficient (the pattern of `tfour`). -/
theorem four_of_dep {u v : Fin 5 → Vec 4} (r : Fin 5 → ℝ) (huv : ∀ i, v i = r i • u i)
    (hspan : Submodule.span ℝ (Set.range v) = ⊤) (c : Fin 5 → ℝ) (hc : ∀ i, c i ≠ 0)
    (hdep : ∑ i, c i • v i = 0) (s : Finset (Fin 5)) (hs : s.card = 4) :
    LinearIndependent ℝ (fun i : s => u i) := by
  obtain ⟨k, hk⟩ : ∃ k, k ∉ s := by
    by_contra h
    push Not at h
    rw [Finset.eq_univ_of_forall h] at hs
    simp at hs
  have hmem : ∀ i, i ≠ k → i ∈ s := by
    have hsub : s ⊆ Finset.univ.erase k := fun i hi =>
      Finset.mem_erase.mpr ⟨fun h => hk (h ▸ hi), Finset.mem_univ _⟩
    have heq : s = Finset.univ.erase k := Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, hs])
    intro i hi
    rw [heq]; exact Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩
  set W := Submodule.span ℝ (Set.range (fun i : s => u i))
  have hv : ∀ i, i ≠ k → v i ∈ W := fun i hi => by
    rw [huv]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hmem i hi⟩, rfl⟩)
  have hsplit := Finset.add_sum_erase Finset.univ (fun i => c i • v i) (Finset.mem_univ k)
  rw [hdep] at hsplit
  have hk' : v k ∈ W := by
    have e : v k = (c k)⁻¹ • -(∑ i ∈ Finset.univ.erase k, c i • v i) := by
      rw [← smul_right_inj (hc k), smul_smul, mul_inv_cancel₀ (hc k), one_smul]
      exact eq_neg_of_add_eq_zero_left hsplit
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.sum_mem _ fun i hi =>
      Submodule.smul_mem _ _ (hv i (Finset.ne_of_mem_erase hi))))
  have htop : ⊤ ≤ W := by
    rw [← hspan, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    by_cases hi : i = k
    · subst hi; exact hk'
    · exact hv i hi
  exact linearIndependent_of_top_le_span_of_card_eq_finrank htop (by
    rw [finrank_euclideanSpace_fin, Fintype.card_coe, hs])

theorem ffour {p : Params} (hp : p.Admissible) (s : Finset (Fin 5)) (hs : s.card = 4) :
    LinearIndependent ℝ (fun i : s => p.pole i) := by
  have F := famFacts hp
  have hw0 : ∀ m, 0 < p.z m * sin (p.A m) := fun m => mul_pos (F.z_pos m) (F.sin_pos m)
  have hC : 0 < p.z 0 * sin (p.A 0) + p.z 1 * sin (p.A 1) + p.z 2 * sin (p.A 2) := by
    linarith [hw0 0, hw0 1, hw0 2]
  refine four_of_dep (fun i => ‖p.scaledPole i‖) (v_eq_pole hp) (fspan hp) _ ?_ (fdep hp) s hs
  intro i
  fin_cases i
  · exact (mul_pos F.S.α_pos hC).ne'
  · exact (mul_pos F.S.α_pos hC).ne'
  · exact (hw0 0).ne'
  · exact (hw0 1).ne'
  · exact (hw0 2).ne'

/-! ## Proposition 2.2, the converse -/

theorem prop_2_2_converse_proof (p : Params) (hp : p.Admissible) :
    (∀ i, ‖p.pole i‖ = 1) ∧ (∀ i, 0 < p.width i) ∧ (∀ i, p.width i < π / 2) ∧
    Module.finrank ℝ (Submodule.span ℝ (Set.range p.pole)) = 4 ∧
    (∀ s : Finset (Fin 5), s.card = 4 → LinearIndependent ℝ (fun i : s => p.pole i)) ∧
    (livePairs p.pole p.width).card = 3 ∧ (tangentPairs p.pole p.width).card = 10 ∧
    (∀ e, Absent p.pole p.width e ↔
        (e ∈ ({minusOn {0}, minusOn ∅, minusOn {1}} : Finset (Signs 5)) ∨
          reverseSigns e ∈ ({minusOn {0}, minusOn ∅, minusOn {1}} : Finset (Signs 5)))) ∧
    (∀ e, Live p.pole p.width e ↔
        (e ∈ ({minusOn {2, 3}, minusOn {2, 4}, minusOn {3, 4}} : Finset (Signs 5)) ∨
          reverseSigns e ∈ ({minusOn {2, 3}, minusOn {2, 4}, minusOn {3, 4}} : Finset (Signs 5)))) :=
  ⟨pole_norm hp, pwidth_pos hp, pwidth_lt hp, frank hp, ffour hp, flive_card hp, ftan_card hp,
    fun e => (fclass_all hp e).2.trans (CA_iff_mem e),
    fun e => (fclass_all hp e).1.trans (CL_iff_mem e)⟩

end FiveZones.Class
