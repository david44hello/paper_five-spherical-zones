/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Class.Converse
public import FiveZones.Class.Witness
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! # Coverage, Figure 1, Sections 1 and 2.1: the nine section contacts

At the corner `h` (other vertices `j, k`) and readings `(σ, τ)` the unit vector
`x_στ + ρ T_h`, `ρ = 1 + α (σ + τ)`, with `T_h = (0, 0, cY1, cY2)` the vertex of the reference
triangle, solves the weak inequalities of the section sign (the readings computed in
`Class.sec_tangent`). The sign is tangent (`sec11`, `secm1`, `sec1m`), so this is its only weak
solution. The three distinguished parts `x_στ` are the points `c 0, c 1, c 2`.

The vertices have norm `√t = s`; the Gram identities `T_h · T_j = t (1 - 2 sin² A_k)` (from the
corner identities of `ConvScalar`) give the sides `|T_j - T_h| = 2 s sin A_k`, and the law of
cosines `sin² A_h = sin² A_j + sin² A_k - 2 sin A_j sin A_k cos A_h` gives the angle `A_h` at
`T_h`. -/

@[expose] public section
noncomputable section
namespace FiveZones.Coverage.Intro

open Real SphericalZones FiveZones FiveZones.Class
open scoped RealInnerProductSpace

/-! ## The section witnesses -/

/-- The section witness `x_στ + ρ T_h` at the corner `(h, j, k)`. -/
def secX (p : Params) (h j k : Fin 3) (σ τ : ℝ) : Vec 4 :=
  !₂[(σ + τ) * (p.invH0sq * p.H0), ((σ - τ) / 2 - p.δ * (σ + τ)) * ((1 - p.t) * p.H),
    (1 + p.α * (σ + τ)) * cY1 p h j k, (1 + p.α * (σ + τ)) * cY2 p h j k]

/-- The section witness solves the weak inequalities (the computation of `sec_tangent`). -/
theorem sec_mem {p : Params} (hp : p.Admissible) {h j k : Fin 3} (c : Corner p h j k)
    (e : Signs 5) (σ τ : ℝ) (hs0 : sw p.pole p.width e 0 = σ • p.scaledPole 0)
    (hs1 : sw p.pole p.width e 1 = τ • p.scaledPole 1)
    (heh : e (hw h) = false) (hej : e (hw j) = true) (hek : e (hw k) = true)
    (hσ : σ ^ 2 = 1) (hτ : τ ^ 2 = 1) (hst : 0 ≤ σ + τ)
    (hN : (σ + τ) ^ 2 * p.invH0sq + (1 - p.t) * ((σ - τ) / 2 - p.δ * (σ + τ)) ^ 2 +
      (1 + p.α * (σ + τ)) ^ 2 * p.t = 1) :
    secX p h j k σ τ ∈ weakCell p.pole p.width e := by
  have F := famFacts hp
  have hα := F.S.α_pos
  have hYn := Y_norm F c
  have hYj := Yj F c
  have hYk := Yk F c
  have hYh := Yh F c
  have hP := F.hP
  have hH := F.hH
  have hρ0 : 0 ≤ 1 + p.α * (σ + τ) := by linarith only [mul_nonneg hα.le hst]
  obtain ⟨X, hX⟩ : ∃ X : Vec 4, X = !₂[(σ + τ) * (p.invH0sq * p.H0),
      ((σ - τ) / 2 - p.δ * (σ + τ)) * ((1 - p.t) * p.H),
      (1 + p.α * (σ + τ)) * cY1 p h j k, (1 + p.α * (σ + τ)) * cY2 p h j k] := ⟨_, rfl⟩
  have hXs : secX p h j k σ τ = X := by rw [hX]; rfl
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
  have hx : ⟪X, X⟫ = 1 := by
    rw [hX, inner4]
    linear_combination hN + ((σ + τ) ^ 2 * p.invH0sq) * hP +
      (((σ - τ) / 2 - p.δ * (σ + τ)) ^ 2 * (1 - p.t)) * hH + (1 + p.α * (σ + τ)) ^ 2 * hYn
  have hwx : ∀ i, 1 ≤ ⟪sw p.pole p.width e i, X⟫ := by
    intro i
    rcases FamilyFacts.fin5_cases i with rfl | rfl | ⟨m, rfl⟩
    · exact r0.ge
    · exact r1.ge
    · rcases three_of c m with hm | hm | hm <;> rw [hm]
      · exact rh
      · exact rj.ge
      · exact rk.ge
  rw [hXs]
  refine ⟨norm_one_of_inner hx, fun i => ?_⟩
  have := hwx i
  rwa [inner_sw, one_le_div (sinw_pos hp i)] at this

/-- A tangent sign whose weak inequalities are solved by `X` has the weak cell `{X}`. -/
theorem weak_eq_single {p : Params} (hp : p.Admissible) {e : Signs 5}
    (he : Tangent p.pole p.width e) {X : Vec 4} (hX : X ∈ weakCell p.pole p.width e) :
    weakCell p.pole p.width e = {X} := by
  obtain ⟨z, -, huniq⟩ := tangent_unique_witness_proof (by norm_num) p.pole p.width
    (pwidth_pos hp) (pwidth_lt hp) e he
  ext y
  rw [Set.mem_singleton_iff]
  constructor
  · intro hy
    rw [huniq y hy, huniq X hX]
  · intro hy
    rw [hy]
    exact hX

theorem hw_ne_zero (h : Fin 3) : hw h ≠ 0 := by
  intro e
  have := congrArg Fin.val e
  simp [hw] at this

theorem hw_ne_one (h : Fin 3) : hw h ≠ 1 := by
  intro e
  have := congrArg Fin.val e
  simp [hw] at this

theorem hw_ne {h j : Fin 3} (hne : h ≠ j) : hw j ≠ hw h := by
  intro e
  have := congrArg Fin.val e
  simp only [hw] at this
  exact hne (Fin.ext (by omega))

/-- Readings `(1, 1)`: the sign `minusOn {hw h}`. -/
theorem weak11 {p : Params} (hp : p.Admissible) {h j k : Fin 3} (c : Corner p h j k) :
    weakCell p.pole p.width (minusOn {hw h}) = {secX p h j k 1 1} := by
  have he0 : minusOn {hw h} 0 = true := by simp [minusOn, (hw_ne_zero h).symm]
  have he1 : minusOn {hw h} 1 = true := by simp [minusOn, (hw_ne_one h).symm]
  have heh : minusOn {hw h} (hw h) = false := by simp [minusOn]
  have hej : minusOn {hw h} (hw j) = true := by simp [minusOn, hw_ne c.hj]
  have hek : minusOn {hw h} (hw k) = true := by simp [minusOn, hw_ne c.hk]
  refine weak_eq_single hp (sec11 hp c _ he0 he1 heh hej hek) ?_
  exact sec_mem hp c _ 1 1 (by rw [sw_pos hp he0, one_smul]) (by rw [sw_pos hp he1, one_smul])
    heh hej hek (by norm_num) (by norm_num) (by norm_num) (by linear_combination (scal hp).sec)

/-- Readings `(-1, 1)`: the sign `minusOn {0, hw h}`. -/
theorem weakm1 {p : Params} (hp : p.Admissible) {h j k : Fin 3} (c : Corner p h j k) :
    weakCell p.pole p.width (minusOn {0, hw h}) = {secX p h j k (-1) 1} := by
  have he0 : minusOn {0, hw h} 0 = false := by simp [minusOn]
  have he1 : minusOn {0, hw h} 1 = true := by simp [minusOn, (hw_ne_one h).symm]
  have heh : minusOn {0, hw h} (hw h) = false := by simp [minusOn]
  have hej : minusOn {0, hw h} (hw j) = true := by
    simp [minusOn, hw_ne c.hj, hw_ne_zero j]
  have hek : minusOn {0, hw h} (hw k) = true := by
    simp [minusOn, hw_ne c.hk, hw_ne_zero k]
  refine weak_eq_single hp (secm1 hp c _ he0 he1 heh hej hek) ?_
  exact sec_mem hp c _ (-1) 1 (by rw [sw_neg hp he0, neg_one_smul])
    (by rw [sw_pos hp he1, one_smul]) heh hej hek (by norm_num) (by norm_num) (by norm_num)
    (by ring)

/-- Readings `(1, -1)`: the sign `minusOn {1, hw h}`. -/
theorem weak1m {p : Params} (hp : p.Admissible) {h j k : Fin 3} (c : Corner p h j k) :
    weakCell p.pole p.width (minusOn {1, hw h}) = {secX p h j k 1 (-1)} := by
  have he0 : minusOn {1, hw h} 0 = true := by simp [minusOn, (hw_ne_zero h).symm]
  have he1 : minusOn {1, hw h} 1 = false := by simp [minusOn]
  have heh : minusOn {1, hw h} (hw h) = false := by simp [minusOn]
  have hej : minusOn {1, hw h} (hw j) = true := by
    simp [minusOn, hw_ne c.hj, hw_ne_one j]
  have hek : minusOn {1, hw h} (hw k) = true := by
    simp [minusOn, hw_ne c.hk, hw_ne_one k]
  refine weak_eq_single hp (sec1m hp c _ he0 he1 heh hej hek) ?_
  exact sec_mem hp c _ 1 (-1) (by rw [sw_pos hp he0, one_smul])
    (by rw [sw_neg hp he1, neg_one_smul]) heh hej hek (by norm_num) (by norm_num) (by norm_num)
    (by ring)

/-! ## The reference triangle -/

theorem cY1_symm (p : Params) (h j k : Fin 3) : cY1 p h j k = cY1 p h k j := by
  unfold cY1; ring

theorem cY2_symm (p : Params) (h j k : Fin 3) : cY2 p h j k = cY2 p h k j := by
  unfold cY2; ring

/-- A corner with its two other vertices exchanged. -/
theorem corner_swap {p : Params} {h j k : Fin 3} (c : Corner p h j k) : Corner p h k j :=
  ⟨c.hk, c.hj, c.jk.symm, c.T2, c.T1, by linear_combination c.T3, by linear_combination c.T4,
    by linear_combination c.gjk, c.ghk, c.ghj⟩

/-- `sin A_k cos A_k + sin A_h cos A_h + sin A_j cos A_j = 2 sin A_h sin A_j sin A_k`. -/
theorem tri_sum {p : Params} {h j k : Fin 3} (c : Corner p h j k) :
    sin (p.A k) * p.z k + sin (p.A h) * p.z h + sin (p.A j) * p.z j =
      2 * sin (p.A h) * sin (p.A j) * sin (p.A k) := by
  have Pj : p.z j ^ 2 + sin (p.A j) ^ 2 = 1 := cos_sq_add_sin_sq _
  have Pk : p.z k ^ 2 + sin (p.A k) ^ 2 = 1 := cos_sq_add_sin_sq _
  linear_combination (p.z h - 2 * sin (p.A j) * sin (p.A k)) * c.T3 +
    (p.z j * sin (p.A k) + sin (p.A j) * p.z k) * c.T4 + (-(sin (p.A k) * p.z k)) * Pj +
    (-(sin (p.A j) * p.z j)) * Pk

/-- The law of cosines in sines: `sin² A_h = sin² A_j + sin² A_k - 2 sin A_j sin A_k cos A_h`. -/
theorem tri_law {p : Params} {h j k : Fin 3} (c : Corner p h j k) :
    sin (p.A h) ^ 2 = sin (p.A j) ^ 2 + sin (p.A k) ^ 2 - 2 * sin (p.A j) * sin (p.A k) * p.z h := by
  have Pj : p.z j ^ 2 + sin (p.A j) ^ 2 = 1 := cos_sq_add_sin_sq _
  have Pk : p.z k ^ 2 + sin (p.A k) ^ 2 = 1 := cos_sq_add_sin_sq _
  linear_combination (sin (p.A h) + (p.z j * sin (p.A k) + sin (p.A j) * p.z k)) * c.T3 +
    (2 * sin (p.A j) * sin (p.A k)) * c.T4 + sin (p.A k) ^ 2 * Pj + sin (p.A j) ^ 2 * Pk

/-- **Gram identity**: the vertices `T_h, T_j` have scalar product `t (1 - 2 sin² A_k)`. -/
theorem gram {p : Params} (F : FamFacts p) {h j k : Fin 3} (c : Corner p h j k) :
    cY1 p h j k * cY1 p j h k + cY2 p h j k * cY2 p j h k = p.t * (1 - 2 * sin (p.A k) ^ 2) := by
  have hSh := F.sin_pos h
  have hSj := F.sin_pos j
  have key1 : cY1 p h j k * sin (p.A h) = p.s * (sin (p.A k) * p.n₁ j + sin (p.A j) * p.n₁ k) := by
    unfold cY1; field_simp
  have key2 : cY1 p j h k * sin (p.A j) = p.s * (sin (p.A k) * p.n₁ h + sin (p.A h) * p.n₁ k) := by
    unfold cY1; field_simp
  have key3 : cY2 p h j k * sin (p.A h) = p.s * (sin (p.A k) * p.n₂ j + sin (p.A j) * p.n₂ k) := by
    unfold cY2; field_simp
  have key4 : cY2 p j h k * sin (p.A j) = p.s * (sin (p.A k) * p.n₂ h + sin (p.A h) * p.n₂ k) := by
    unfold cY2; field_simp
  have TI := tri_sum c
  have gk := gself p k
  have hmul : (cY1 p h j k * cY1 p j h k + cY2 p h j k * cY2 p j h k) *
      (sin (p.A h) * sin (p.A j)) =
      p.t * (1 - 2 * sin (p.A k) ^ 2) * (sin (p.A h) * sin (p.A j)) := by
    linear_combination (cY1 p j h k * sin (p.A j)) * key1 +
      (p.s * (sin (p.A k) * p.n₁ j + sin (p.A j) * p.n₁ k)) * key2 +
      (cY2 p j h k * sin (p.A j)) * key3 +
      (p.s * (sin (p.A k) * p.n₂ j + sin (p.A j) * p.n₂ k)) * key4 +
      (p.s ^ 2 * sin (p.A k) ^ 2) * c.ghj + (p.s ^ 2 * sin (p.A k) * sin (p.A h)) * c.gjk +
      (p.s ^ 2 * sin (p.A j) * sin (p.A k)) * c.ghk + (p.s ^ 2 * sin (p.A j) * sin (p.A h)) * gk +
      (-(p.s ^ 2 * sin (p.A k))) * TI +
      (sin (p.A h) * sin (p.A j) * (1 - 2 * sin (p.A k) ^ 2)) * F.hs2
  exact mul_right_cancel₀ (mul_pos hSh hSj).ne' hmul

/-- The angle at `Th` of a triangle on the circle of radius `s` from its Gram matrix. -/
theorem angle_of_gram {Th Tj Tk : Vec 4} {t s Sh Sj Sk z A : ℝ} (hs : 0 < s) (hs2 : s ^ 2 = t)
    (hSj : 0 < Sj) (hSk : 0 < Sk) (hhh : ⟪Th, Th⟫ = t) (hjj : ⟪Tj, Tj⟫ = t) (hkk : ⟪Tk, Tk⟫ = t)
    (hjk : ⟪Tj, Tk⟫ = t * (1 - 2 * Sh ^ 2)) (hhj : ⟪Th, Tj⟫ = t * (1 - 2 * Sk ^ 2))
    (hhk : ⟪Th, Tk⟫ = t * (1 - 2 * Sj ^ 2)) (hlaw : Sh ^ 2 = Sj ^ 2 + Sk ^ 2 - 2 * Sj * Sk * z)
    (hcos : cos A = z) (hA0 : 0 ≤ A) (hAπ : A ≤ π) :
    EuclideanGeometry.angle Tj Th Tk = A := by
  have hjh : ⟪Tj, Th⟫ = t * (1 - 2 * Sk ^ 2) := by rw [real_inner_comm]; exact hhj
  have hkh : ⟪Tk, Th⟫ = t * (1 - 2 * Sj ^ 2) := by rw [real_inner_comm]; exact hhk
  have huw : ⟪Tj - Th, Tk - Th⟫ = 4 * t * Sj * Sk * z := by
    simp only [inner_sub_left, inner_sub_right]
    rw [hjk, hjh, hhk, hhh]
    linear_combination (-2 * t) * hlaw
  have hu2 : ‖Tj - Th‖ ^ 2 = (2 * s * Sk) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right]
    rw [hjj, hjh, hhj, hhh, ← hs2]
    ring
  have hw2 : ‖Tk - Th‖ ^ 2 = (2 * s * Sj) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right]
    rw [hkk, hkh, hhk, hhh, ← hs2]
    ring
  have hu : ‖Tj - Th‖ = 2 * s * Sk :=
    (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hu2
  have hw : ‖Tk - Th‖ = 2 * s * Sj :=
    (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hw2
  unfold EuclideanGeometry.angle InnerProductGeometry.angle
  rw [vsub_eq_sub, vsub_eq_sub, huw, hu, hw]
  have hq : 4 * t * Sj * Sk * z / (2 * s * Sk * (2 * s * Sj)) = z := by
    rw [← hs2]
    field_simp
    ring
  rw [hq, ← hcos, Real.arccos_cos hA0 hAπ]

/-- The vertices of the reference triangle (horizontal coordinates). -/
def triT (p : Params) : Fin 3 → Vec 4 :=
  ![!₂[0, 0, cY1 p 0 1 2, cY2 p 0 1 2], !₂[0, 0, cY1 p 1 0 2, cY2 p 1 0 2],
    !₂[0, 0, cY1 p 2 0 1, cY2 p 2 0 1]]

/-- The distinguished parts `x_{11}, x_{-11}, x_{1-1}` of the section witnesses. -/
def triC (p : Params) : Fin 3 → Vec 4 :=
  ![!₂[2 * (p.invH0sq * p.H0), -(2 * p.δ) * ((1 - p.t) * p.H), 0, 0],
    !₂[0, -((1 - p.t) * p.H), 0, 0], !₂[0, (1 - p.t) * p.H, 0, 0]]

theorem fin3_cases (h : Fin 3) : h = 0 ∨ h = 1 ∨ h = 2 := by
  fin_cases h <;> simp

theorem fin3_third : ∀ a b : Fin 3, a ≠ b → ∃ k, a ≠ k ∧ b ≠ k := by decide

theorem triT_zero (p : Params) : triT p 0 = !₂[0, 0, cY1 p 0 1 2, cY2 p 0 1 2] := rfl
theorem triT_one (p : Params) : triT p 1 = !₂[0, 0, cY1 p 1 0 2, cY2 p 1 0 2] := rfl
theorem triT_two (p : Params) : triT p 2 = !₂[0, 0, cY1 p 2 0 1, cY2 p 2 0 1] := rfl
theorem triC_zero (p : Params) :
    triC p 0 = !₂[2 * (p.invH0sq * p.H0), -(2 * p.δ) * ((1 - p.t) * p.H), 0, 0] := rfl
theorem triC_one (p : Params) : triC p 1 = !₂[0, -((1 - p.t) * p.H), 0, 0] := rfl
theorem triC_two (p : Params) : triC p 2 = !₂[0, (1 - p.t) * p.H, 0, 0] := rfl

theorem triT_inner {p : Params} (a b : Fin 3) :
    ⟪triT p a, triT p b⟫ = (triT p a) 2 * (triT p b) 2 + (triT p a) 3 * (triT p b) 3 := by
  rw [FamilyFacts.inner_vec4]
  have h0 : ∀ m, triT p m 0 = 0 := by
    intro m; rcases fin3_cases m with rfl | rfl | rfl <;> rfl
  have h1 : ∀ m, triT p m 1 = 0 := by
    intro m; rcases fin3_cases m with rfl | rfl | rfl <;> rfl
  rw [h0, h0, h1, h1]
  ring

/-- **Figure 1, Sections 1 and 2.1** (exact statement of `FiveZones.cov_tri`). -/
theorem cov_tri_proved (p : Params) (hp : p.Admissible) :
    ∃ (c T : Fin 3 → Vec 4), Function.Injective c ∧ Function.Injective T ∧
      (∀ k, c k 2 = 0 ∧ c k 3 = 0) ∧
      (∀ h, T h 0 = 0 ∧ T h 1 = 0 ∧ ‖T h‖ = p.s) ∧
      (∀ h j k, h ≠ j → h ≠ k → j ≠ k → EuclideanGeometry.angle (T j) (T h) (T k) = p.A h) ∧
      (∀ h, weakCell p.pole p.width (minusOn {hw h}) = {c 0 + (1 + 2 * p.α) • T h}) ∧
      (∀ h, weakCell p.pole p.width (minusOn {0, hw h}) = {c 1 + T h}) ∧
      (∀ h, weakCell p.pole p.width (minusOn {1, hw h}) = {c 2 + T h}) := by
  have F := famFacts hp
  have c0 := corner0 hp.A_sum
  have c1 := corner1 hp.A_sum
  have c2 := corner2 hp.A_sum
  have hκ : 0 < p.invH0sq * p.H0 := mul_pos F.S.κ_pos F.P_pos
  have hL : 0 < (1 - p.t) * p.H := mul_pos (by linarith [F.t1]) F.H_pos
  -- Gram matrix of the vertices
  have N : ∀ m, ⟪triT p m, triT p m⟫ = p.t := by
    intro m
    rw [triT_inner]
    rcases fin3_cases m with rfl | rfl | rfl
    · have := Y_norm F c0
      change cY1 p 0 1 2 * cY1 p 0 1 2 + cY2 p 0 1 2 * cY2 p 0 1 2 = p.t
      linear_combination this
    · have := Y_norm F c1
      change cY1 p 1 0 2 * cY1 p 1 0 2 + cY2 p 1 0 2 * cY2 p 1 0 2 = p.t
      linear_combination this
    · have := Y_norm F c2
      change cY1 p 2 0 1 * cY1 p 2 0 1 + cY2 p 2 0 1 * cY2 p 2 0 1 = p.t
      linear_combination this
  have G01 : ⟪triT p 0, triT p 1⟫ = p.t * (1 - 2 * sin (p.A 2) ^ 2) := by
    rw [triT_inner]
    have := gram F c0
    exact this
  have G02 : ⟪triT p 0, triT p 2⟫ = p.t * (1 - 2 * sin (p.A 1) ^ 2) := by
    rw [triT_inner]
    have := gram F (corner_swap c0)
    rw [← cY1_symm, ← cY2_symm] at this
    exact this
  have G12 : ⟪triT p 1, triT p 2⟫ = p.t * (1 - 2 * sin (p.A 0) ^ 2) := by
    rw [triT_inner]
    have := gram F (corner_swap c1)
    rw [← cY1_symm p 1, ← cY2_symm p 1, ← cY1_symm p 2 0 1, ← cY2_symm p 2 0 1] at this
    exact this
  have G10 : ⟪triT p 1, triT p 0⟫ = p.t * (1 - 2 * sin (p.A 2) ^ 2) := by
    rw [real_inner_comm]; exact G01
  have G20 : ⟪triT p 2, triT p 0⟫ = p.t * (1 - 2 * sin (p.A 1) ^ 2) := by
    rw [real_inner_comm]; exact G02
  have G21 : ⟪triT p 2, triT p 1⟫ = p.t * (1 - 2 * sin (p.A 0) ^ 2) := by
    rw [real_inner_comm]; exact G12
  have L0 := tri_law c0
  have L1 := tri_law c1
  have L2 := tri_law c2
  have hA0 : ∀ m, 0 ≤ p.A m := fun m => (hp.A_pos m).le
  have hAπ : ∀ m, p.A m ≤ π := fun m => by linarith [hp.A_lt m, pi_pos]
  have S := F.sin_pos
  -- the angles
  have hang : ∀ h j k, h ≠ j → h ≠ k → j ≠ k →
      EuclideanGeometry.angle (triT p j) (triT p h) (triT p k) = p.A h := by
    intro h j k hhj hhk hjk
    rcases fin3_cases h with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
      rcases fin3_cases k with rfl | rfl | rfl
    all_goals try (first | exact absurd rfl hhj | exact absurd rfl hhk | exact absurd rfl hjk)
    · exact angle_of_gram (z := p.z 0) F.s_pos F.hs2 (S 1) (S 2) (N 0) (N 1) (N 2) G12 G01 G02 L0 rfl
        (hA0 0) (hAπ 0)
    · exact angle_of_gram (z := p.z 0) F.s_pos F.hs2 (S 2) (S 1) (N 0) (N 2) (N 1) G21 G02 G01
        (by linear_combination L0) rfl (hA0 0) (hAπ 0)
    · exact angle_of_gram (z := p.z 1) F.s_pos F.hs2 (S 0) (S 2) (N 1) (N 0) (N 2) G02 G10 G12 L1 rfl
        (hA0 1) (hAπ 1)
    · exact angle_of_gram (z := p.z 1) F.s_pos F.hs2 (S 2) (S 0) (N 1) (N 2) (N 0) G20 G12 G10
        (by linear_combination L1) rfl (hA0 1) (hAπ 1)
    · exact angle_of_gram (z := p.z 2) F.s_pos F.hs2 (S 0) (S 1) (N 2) (N 0) (N 1) G01 G20 G21 L2 rfl
        (hA0 2) (hAπ 2)
    · exact angle_of_gram (z := p.z 2) F.s_pos F.hs2 (S 1) (S 0) (N 2) (N 1) (N 0) G10 G21 G20
        (by linear_combination L2) rfl (hA0 2) (hAπ 2)
  -- the norms
  have hnorm : ∀ m, ‖triT p m‖ = p.s := by
    intro m
    have h2 : ‖triT p m‖ ^ 2 = p.s ^ 2 := by rw [← real_inner_self_eq_norm_sq, N m, F.hs2]
    exact (sq_eq_sq₀ (norm_nonneg _) F.s_pos.le).mp h2
  refine ⟨triC p, triT p, ?_, ?_, ?_, ?_, hang, ?_, ?_, ?_⟩
  · -- the three distinguished parts are distinct
    intro a b hab
    have e0 := congrArg (fun v : Vec 4 => v 0) hab
    have e1 := congrArg (fun v : Vec 4 => v 1) hab
    rcases fin3_cases a with rfl | rfl | rfl <;> rcases fin3_cases b with rfl | rfl | rfl
    all_goals try rfl
    all_goals simp only [triC] at e0 e1
    all_goals first
      | (exfalso; change 2 * (p.invH0sq * p.H0) = 0 at e0; linarith)
      | (exfalso; change 0 = 2 * (p.invH0sq * p.H0) at e0; linarith)
      | (exfalso; change -((1 - p.t) * p.H) = (1 - p.t) * p.H at e1; linarith)
      | (exfalso; change (1 - p.t) * p.H = -((1 - p.t) * p.H) at e1; linarith)
  · -- the vertices are distinct: a repeated vertex would give a right angle
    intro a b hab
    by_contra hne
    obtain ⟨k, hak, hbk⟩ := fin3_third a b hne
    have h1 := hang a b k hne hak hbk
    rw [hab] at h1
    unfold EuclideanGeometry.angle at h1
    rw [vsub_self, InnerProductGeometry.angle_zero_left] at h1
    linarith [hp.A_lt a]
  · intro k
    rcases fin3_cases k with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  · intro h
    refine ⟨?_, ?_, hnorm h⟩ <;> rcases fin3_cases h with rfl | rfl | rfl <;> rfl
  · intro h
    have key : ∀ {j k : Fin 3}, Corner p h j k →
        triC p 0 + (1 + 2 * p.α) • triT p h = secX p h j k 1 1 →
        weakCell p.pole p.width (minusOn {hw h}) = {triC p 0 + (1 + 2 * p.α) • triT p h} := by
      intro j k c hc
      rw [hc]
      exact weak11 hp c
    rcases fin3_cases h with rfl | rfl | rfl
    · refine key c0 ?_
      rw [triC_zero, triT_zero, smul4, add4]
      simp only [secX]
      refine vec4_eq ?_ ?_ ?_ ?_ <;> ring
    · refine key c1 ?_
      rw [triC_zero, triT_one, smul4, add4]
      simp only [secX]
      refine vec4_eq ?_ ?_ ?_ ?_ <;> ring
    · refine key c2 ?_
      rw [triC_zero, triT_two, smul4, add4]
      simp only [secX]
      refine vec4_eq ?_ ?_ ?_ ?_ <;> ring
  · intro h
    have key : ∀ {j k : Fin 3}, Corner p h j k → triC p 1 + triT p h = secX p h j k (-1) 1 →
        weakCell p.pole p.width (minusOn {0, hw h}) = {triC p 1 + triT p h} := by
      intro j k c hc
      rw [hc]
      exact weakm1 hp c
    rcases fin3_cases h with rfl | rfl | rfl
    · refine key c0 ?_
      rw [triC_one, triT_zero, add4]
      simp only [secX]
      refine vec4_eq ?_ ?_ ?_ ?_ <;> ring
    · refine key c1 ?_
      rw [triC_one, triT_one, add4]
      simp only [secX]
      refine vec4_eq ?_ ?_ ?_ ?_ <;> ring
    · refine key c2 ?_
      rw [triC_one, triT_two, add4]
      simp only [secX]
      refine vec4_eq ?_ ?_ ?_ ?_ <;> ring
  · intro h
    have key : ∀ {j k : Fin 3}, Corner p h j k → triC p 2 + triT p h = secX p h j k 1 (-1) →
        weakCell p.pole p.width (minusOn {1, hw h}) = {triC p 2 + triT p h} := by
      intro j k c hc
      rw [hc]
      exact weak1m hp c
    rcases fin3_cases h with rfl | rfl | rfl
    · refine key c0 ?_
      rw [triC_two, triT_zero, add4]
      simp only [secX]
      refine vec4_eq ?_ ?_ ?_ ?_ <;> ring
    · refine key c1 ?_
      rw [triC_two, triT_one, add4]
      simp only [secX]
      refine vec4_eq ?_ ?_ ?_ ?_ <;> ring
    · refine key c2 ?_
      rw [triC_two, triT_two, add4]
      simp only [secX]
      refine vec4_eq ?_ ?_ ?_ ?_ <;> ring

end FiveZones.Coverage.Intro
