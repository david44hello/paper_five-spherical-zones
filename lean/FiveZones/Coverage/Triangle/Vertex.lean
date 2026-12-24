/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Class.Triangle
public import FiveZones.Coverage.Triangle.Common
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-! # Coverage, group Triangle: the inscribed triangle of Proposition 2.2

Unit vectors `a = T_h`, `b = T_j`, `c = T_k` of the plane, `x = a·b`, `y = a·c`, `w = b·c`, and
`N = (b - a)·(c - a) = 1 + w - x - y`, so that the angle of `s T` at vertex `h` is the angle
between `b - a` and `c - a`, acute iff `N > 0`.

* With positive weights `q a + q' b + q'' c = 0` (`Class.vertex_gram`, `Class.tri_of_vertices`):
  `2 q q' q'' N = (q + q' + q'')(q - q' + q'')(q + q' - q'') > 0` (`vertex_pos`).
* Conversely, with `[u, v] = u₀ v₁ - u₁ v₀`, `[b, c] a + [c, a] b + [a, b] c = 0` and
  `[b, c] ([a, b] + [b, c] + [c, a]) = (1 - w) N` (`det_comb`, `det_key`): three acute angles
  make the three brackets of the sign of the area, a positive dependence.
* The plane Gram determinant `1 + 2xyw - x² - y² - w² = 0` gives `N² = 2(1 + w)(1 - x)(1 - y)`,
  hence `cos ∠ = N / (|b - a| |c - a|) = (1 + w)/|b + c|` (`vertex_cos`).
* Realization: `T = (circ 0, circ 2A₂, circ (2A₂ + 2A₀))`, with brackets `sin 2A_h > 0` and
  `T_j · T_k = cos 2A_h`, so `cos ∠_h = (1 + cos 2A_h)/(2 cos A_h) = cos A_h`. -/

@[expose] public section
noncomputable section
namespace FiveZones.Coverage.Triangle

open Real Set SphericalZones InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

/-! ## Coordinates of the plane -/

theorem inner_vec2 (a b : Vec 2) : ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  ring

theorem unit2 {a : Vec 2} (ha : ‖a‖ = 1) : a 0 ^ 2 + a 1 ^ 2 = 1 := by
  have h := real_inner_self_eq_norm_sq a
  rw [inner_vec2, ha] at h
  linear_combination h

theorem sq_inj_nonneg {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u ^ 2 = v ^ 2) : u = v := by
  rw [← Real.sqrt_sq hu, ← Real.sqrt_sq hv, h]

theorem inner_self_one {a : Vec 2} (ha : ‖a‖ = 1) : ⟪a, a⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, ha]; norm_num

theorem one_sub_inner_pos {u v : Vec 2} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : u ≠ v) :
    0 < 1 - ⟪u, v⟫ := by
  have h1 := norm_sub_sq_real u v
  have h2 : 0 < ‖u - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  rw [hu, hv] at h1
  nlinarith [pow_pos h2 2]

/-- The Gram determinant of three unit vectors of the plane vanishes. -/
theorem gram_unit2 {a b c : Vec 2} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) :
    1 + 2 * ⟪a, b⟫ * ⟪a, c⟫ * ⟪b, c⟫ - ⟪a, b⟫ ^ 2 - ⟪a, c⟫ ^ 2 - ⟪b, c⟫ ^ 2 = 0 := by
  have ha' := unit2 ha
  have hb' := unit2 hb
  have hc' := unit2 hc
  simp only [inner_vec2]
  linear_combination ((b 0 * c 0 + b 1 * c 1) ^ 2 - (b 0 ^ 2 + b 1 ^ 2) * (c 0 ^ 2 + c 1 ^ 2)) * ha' +
    ((a 0 * c 0 + a 1 * c 1) ^ 2 - (c 0 ^ 2 + c 1 ^ 2)) * hb' + ((a 0 * b 0 + a 1 * b 1) ^ 2 - 1) * hc'

/-- The bracket `[u, v] = u₀ v₁ - u₁ v₀`. -/
def det2 (u v : Vec 2) : ℝ := u 0 * v 1 - u 1 * v 0

theorem det2_self (u : Vec 2) : det2 u u = 0 := by unfold det2; ring

theorem ne_of_det2 {u v : Vec 2} (h : det2 u v ≠ 0) : u ≠ v := fun e => h (by rw [e, det2_self])

/-- The bracket dependence of three vectors of the plane. -/
theorem det_comb (a b c : Vec 2) : det2 b c • a + det2 c a • b + det2 a b • c = 0 := by
  ext i; fin_cases i <;> simp [det2] <;> ring

/-- `[b, c] ([a, b] + [b, c] + [c, a]) = (1 - b·c) (b - a)·(c - a)` for unit vectors. -/
theorem det_key {a b c : Vec 2} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) :
    det2 b c * (det2 a b + det2 b c + det2 c a) = (1 - ⟪b, c⟫) * ⟪b - a, c - a⟫ := by
  have ha' := unit2 ha
  have hb' := unit2 hb
  have hc' := unit2 hc
  have e : ⟪b - a, c - a⟫ = (b 0 - a 0) * (c 0 - a 0) + (b 1 - a 1) * (c 1 - a 1) := by
    rw [inner_vec2]; simp
  rw [e, inner_vec2]
  unfold det2
  linear_combination (c 0 ^ 2 + c 1 ^ 2 - (a 0 * c 0 + a 1 * c 1)) * hb' +
    (1 - (a 0 * b 0 + a 1 * b 1)) * hc' - (1 - (b 0 * c 0 + b 1 * c 1)) * ha'

/-! ## The angle at a vertex -/

theorem eangle_eq {s : ℝ} (hs : 0 < s) (a b c : Vec 2) :
    EuclideanGeometry.angle (s • b) (s • a) (s • c) = angle (b - a) (c - a) := by
  rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, ← smul_sub, ← smul_sub,
    angle_smul_smul hs.ne']

theorem angle_lt_iff (u v : Vec 2) : angle u v < π / 2 ↔ 0 < ⟪u, v⟫ := by
  rw [← not_le, ← inner_nonpos_iff_pi_div_two_le_angle, not_le]

theorem inner_sub_sub_eq {a b c : Vec 2} (ha : ‖a‖ = 1) :
    ⟪b - a, c - a⟫ = ⟪b, c⟫ - ⟪a, b⟫ - ⟪a, c⟫ + 1 := by
  rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm a b, inner_self_one ha]
  ring

/-- **Positive weights make the vertex angle acute.** -/
theorem vertex_pos {a b c : Vec 2} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) {qa qb qc : ℝ} (hqa : 0 < qa) (hqb : 0 < qb) (hqc : 0 < qc)
    (hsum : qa • a + qb • b + qc • c = 0) : 0 < ⟪b - a, c - a⟫ := by
  have hT := Class.tri_of_vertices one_pos hqa hqb hqc (inner_self_one ha) (inner_self_one hb)
    (inner_self_one hc) hsum hab hac hbc
  obtain ⟨g12, g02, g01⟩ := Class.vertex_gram (inner_self_one ha) (inner_self_one hb)
    (inner_self_one hc) hsum
  have key : 2 * qa * qb * qc * ⟪b - a, c - a⟫ =
      (qa + qb + qc) * (qa - qb + qc) * (qa + qb - qc) := by
    rw [inner_sub_sub_eq ha]
    linear_combination qa * g12 - qc * g01 - qb * g02
  have hprod : 0 < (qa + qb + qc) * (qa - qb + qc) * (qa + qb - qc) :=
    mul_pos (mul_pos (by linarith) (by linarith [hT.u1])) (by linarith [hT.u2])
  have h2 : 0 < 2 * qa * qb * qc := by positivity
  by_contra hle
  push Not at hle
  nlinarith [mul_nonpos_of_nonneg_of_nonpos h2.le hle]

/-- **The cosine of an acute vertex angle** is `(1 + b·c)/|b + c|`, the reading of `b` and of `c`
on the unit normal `(b + c)/|b + c|` of the opposite side. -/
theorem vertex_cos {a b c : Vec 2} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hab : a ≠ b)
    (hac : a ≠ c) (hN : 0 < ⟪b - a, c - a⟫) :
    b + c ≠ 0 ∧ ⟪‖b + c‖⁻¹ • (b + c), b⟫ = cos (angle (b - a) (c - a)) ∧
      ⟪‖b + c‖⁻¹ • (b + c), c⟫ = cos (angle (b - a) (c - a)) := by
  have hNe := inner_sub_sub_eq (b := b) (c := c) ha
  have hG := gram_unit2 ha hb hc
  have hx1 := one_sub_inner_pos ha hb hab
  have hy1 := one_sub_inner_pos ha hc hac
  have hNsq : ⟪b - a, c - a⟫ ^ 2 = 2 * (1 + ⟪b, c⟫) * ((1 - ⟪a, b⟫) * (1 - ⟪a, c⟫)) := by
    rw [hNe]
    linear_combination (-1 : ℝ) * hG
  have hw1 : 0 < 1 + ⟪b, c⟫ := by
    have h3 : 0 < (1 + ⟪b, c⟫) * (2 * ((1 - ⟪a, b⟫) * (1 - ⟪a, c⟫))) := by
      nlinarith [pow_pos hN 2]
    exact (pos_iff_pos_of_mul_pos h3).mpr (by have := mul_pos hx1 hy1; linarith)
  have nb : ‖b + c‖ ^ 2 = 2 + 2 * ⟪b, c⟫ := by
    rw [norm_add_sq_real, hb, hc]; ring
  have nba : ‖b - a‖ ^ 2 = 2 - 2 * ⟪a, b⟫ := by
    rw [norm_sub_sq_real, hb, ha, real_inner_comm a b]; ring
  have nca : ‖c - a‖ ^ 2 = 2 - 2 * ⟪a, c⟫ := by
    rw [norm_sub_sq_real, hc, ha, real_inner_comm a c]; ring
  have hP : 0 < ‖b + c‖ := by
    rcases (norm_nonneg (b + c)).lt_or_eq with h | h
    · exact h
    · rw [← h] at nb; linarith
  have hQ : 0 < ‖b - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hab))
  have hR : 0 < ‖c - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hac))
  have key : (1 + ⟪b, c⟫) * (‖b - a‖ * ‖c - a‖) = ⟪b - a, c - a⟫ * ‖b + c‖ := by
    refine sq_inj_nonneg (mul_pos hw1 (mul_pos hQ hR)).le (mul_pos hN hP).le ?_
    rw [mul_pow, mul_pow, mul_pow, nba, nca, nb, hNsq]
    ring
  have hval : ‖b + c‖⁻¹ * (1 + ⟪b, c⟫) = cos (angle (b - a) (c - a)) := by
    rw [cos_angle, eq_div_iff (mul_pos hQ hR).ne']
    calc ‖b + c‖⁻¹ * (1 + ⟪b, c⟫) * (‖b - a‖ * ‖c - a‖)
        = ‖b + c‖⁻¹ * ((1 + ⟪b, c⟫) * (‖b - a‖ * ‖c - a‖)) := by ring
      _ = ‖b + c‖⁻¹ * (⟪b - a, c - a⟫ * ‖b + c‖) := by rw [key]
      _ = ⟪b - a, c - a⟫ := by field_simp
  refine ⟨fun h0 => by rw [h0, norm_zero] at hP; exact lt_irrefl 0 hP, ?_, ?_⟩
  · rw [real_inner_smul_left, inner_add_left, inner_self_one hb, real_inner_comm b c]
    exact hval
  · rw [real_inner_smul_left, inner_add_left, inner_self_one hc, ← hval]
    ring

/-- **The vertex angle** equals `θ` when `b·c = cos 2θ`, `0 < θ < π/2`. -/
theorem vertex_angle_eq {a b c : Vec 2} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hab : a ≠ b) (hac : a ≠ c) (hN : 0 < ⟪b - a, c - a⟫) {θ : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < π / 2) (hw : ⟪b, c⟫ = cos (2 * θ)) : angle (b - a) (c - a) = θ := by
  obtain ⟨-, e1, -⟩ := vertex_cos ha hb hc hab hac hN
  have hc0 : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith, hθ1⟩
  have nb : ‖b + c‖ = 2 * cos θ := by
    refine sq_inj_nonneg (norm_nonneg _) (by linarith) ?_
    rw [norm_add_sq_real, hb, hc, hw, cos_two_mul]
    ring
  have hcos : cos (angle (b - a) (c - a)) = cos θ := by
    rw [← e1, real_inner_smul_left, inner_add_left, inner_self_one hb, real_inner_comm b c, hw,
      nb, cos_two_mul]
    have := hc0.ne'
    field_simp
    ring
  exact injOn_cos ⟨angle_nonneg _ _, angle_le_pi _ _⟩ ⟨hθ0.le, by linarith [pi_pos]⟩ hcos

/-! ## Proposition 2.2: the inscribed triangle -/

theorem cov_triangle_proved (s : ℝ) (hs : 0 < s) (T : Fin 3 → Vec 2) (hT : ∀ h, ‖T h‖ = 1)
    (hinj : Function.Injective T) :
    ((∃ q : Fin 3 → ℝ, (∀ h, 0 < q h) ∧ ∑ h, q h • T h = 0) ↔
      ∀ h j k, h ≠ j → h ≠ k → j ≠ k →
        EuclideanGeometry.angle (s • T j) (s • T h) (s • T k) < π / 2) ∧
    ((∃ q : Fin 3 → ℝ, (∀ h, 0 < q h) ∧ ∑ h, q h • T h = 0) →
      ∀ h j k, h ≠ j → h ≠ k → j ≠ k → T j + T k ≠ 0 ∧
        ⟪‖T j + T k‖⁻¹ • (T j + T k), s • T j⟫ =
          s * cos (EuclideanGeometry.angle (s • T j) (s • T h) (s • T k)) ∧
        ⟪‖T j + T k‖⁻¹ • (T j + T k), s • T k⟫ =
          s * cos (EuclideanGeometry.angle (s • T j) (s • T h) (s • T k))) := by
  have hN_of : (∃ q : Fin 3 → ℝ, (∀ h, 0 < q h) ∧ ∑ h, q h • T h = 0) →
      ∀ h j k, h ≠ j → h ≠ k → j ≠ k → 0 < ⟪T j - T h, T k - T h⟫ := by
    rintro ⟨q, hq, hsum⟩ h j k hhj hhk hjk
    rw [sum_fin3 (fun m => q m • T m) hhj hhk hjk] at hsum
    exact vertex_pos (hT h) (hT j) (hT k) (hinj.ne hhj) (hinj.ne hhk) (hinj.ne hjk) (hq h) (hq j)
      (hq k) hsum
  refine ⟨⟨fun hq h j k hhj hhk hjk => ?_, fun hac => ?_⟩, fun hq h j k hhj hhk hjk => ?_⟩
  · rw [eangle_eq hs, angle_lt_iff]
    exact hN_of hq h j k hhj hhk hjk
  · have hN : ∀ h j k, h ≠ j → h ≠ k → j ≠ k → 0 < ⟪T j - T h, T k - T h⟫ := by
      intro h j k hhj hhk hjk
      have := hac h j k hhj hhk hjk
      rwa [eangle_eq hs, angle_lt_iff] at this
    have N0 := hN 0 1 2 (by decide) (by decide) (by decide)
    have N1 := hN 1 2 0 (by decide) (by decide) (by decide)
    have N2 := hN 2 0 1 (by decide) (by decide) (by decide)
    have k0 := det_key (hT 0) (hT 1) (hT 2)
    have k1 := det_key (hT 1) (hT 2) (hT 0)
    have k2 := det_key (hT 2) (hT 0) (hT 1)
    have l0 := one_sub_inner_pos (hT 1) (hT 2) (hinj.ne (by decide))
    have l1 := one_sub_inner_pos (hT 2) (hT 0) (hinj.ne (by decide))
    have l2 := one_sub_inner_pos (hT 0) (hT 1) (hinj.ne (by decide))
    obtain ⟨D, hD⟩ : ∃ D, D = det2 (T 0) (T 1) + det2 (T 1) (T 2) + det2 (T 2) (T 0) := ⟨_, rfl⟩
    have p0 : 0 < det2 (T 1) (T 2) * D := by rw [hD, k0]; exact mul_pos l0 N0
    have p1 : 0 < det2 (T 2) (T 0) * D := by
      have e : det2 (T 2) (T 0) * D =
          det2 (T 2) (T 0) * (det2 (T 1) (T 2) + det2 (T 2) (T 0) + det2 (T 0) (T 1)) := by
        rw [hD]; ring
      rw [e, k1]; exact mul_pos l1 N1
    have p2 : 0 < det2 (T 0) (T 1) * D := by
      have e : det2 (T 0) (T 1) * D =
          det2 (T 0) (T 1) * (det2 (T 2) (T 0) + det2 (T 0) (T 1) + det2 (T 1) (T 2)) := by
        rw [hD]; ring
      rw [e, k2]; exact mul_pos l2 N2
    refine ⟨![det2 (T 1) (T 2) * D, det2 (T 2) (T 0) * D, det2 (T 0) (T 1) * D], ?_, ?_⟩
    · intro m
      fin_cases m
      · exact p0
      · exact p1
      · exact p2
    · rw [Fin.sum_univ_three]
      show (det2 (T 1) (T 2) * D) • T 0 + (det2 (T 2) (T 0) * D) • T 1 +
        (det2 (T 0) (T 1) * D) • T 2 = 0
      have hc := det_comb (T 0) (T 1) (T 2)
      calc (det2 (T 1) (T 2) * D) • T 0 + (det2 (T 2) (T 0) * D) • T 1 +
            (det2 (T 0) (T 1) * D) • T 2
          = D • (det2 (T 1) (T 2) • T 0 + det2 (T 2) (T 0) • T 1 + det2 (T 0) (T 1) • T 2) := by
            rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, mul_comm D, mul_comm D,
              mul_comm D]
        _ = 0 := by rw [hc, smul_zero]
  · obtain ⟨hne, e1, e2⟩ := vertex_cos (hT h) (hT j) (hT k) (hinj.ne hhj) (hinj.ne hhk)
      (hN_of hq h j k hhj hhk hjk)
    refine ⟨hne, ?_, ?_⟩
    · rw [real_inner_smul_right, e1, eangle_eq hs]
    · rw [real_inner_smul_right, e2, eangle_eq hs]

/-! ## Every acute triangle is inscribed -/

/-- A point of the unit circle. -/
def circ (x : ℝ) : Vec 2 := !₂[cos x, sin x]

theorem circ_inner (x y : ℝ) : ⟪circ x, circ y⟫ = cos (x - y) := by
  rw [inner_vec2, cos_sub]
  rfl

theorem circ_det (x y : ℝ) : det2 (circ x) (circ y) = sin (y - x) := by
  rw [sin_sub]
  show cos x * sin y - sin x * cos y = _
  ring

theorem circ_norm (x : ℝ) : ‖circ x‖ = 1 := by
  have h := real_inner_self_eq_norm_sq (circ x)
  rw [circ_inner, sub_self, cos_zero] at h
  exact sq_inj_nonneg (norm_nonneg _) zero_le_one (by rw [← h]; norm_num)

theorem cov_triangle_realize_proved (s : ℝ) (hs : 0 < s) (A : Fin 3 → ℝ) (hA : ∀ h, 0 < A h)
    (hA' : ∀ h, A h < π / 2) (hsum : A 0 + A 1 + A 2 = π) :
    ∃ T : Fin 3 → Vec 2, (∀ h, ‖T h‖ = 1) ∧ Function.Injective T ∧
      ∀ h j k, h ≠ j → h ≠ k → j ≠ k →
        EuclideanGeometry.angle (s • T j) (s • T h) (s • T k) = A h := by
  obtain ⟨T, hTd⟩ : ∃ T : Fin 3 → Vec 2,
      T = ![circ 0, circ (2 * A 2), circ (2 * A 2 + 2 * A 0)] := ⟨_, rfl⟩
  have T0 : T 0 = circ 0 := by rw [hTd]; rfl
  have T1 : T 1 = circ (2 * A 2) := by rw [hTd]; rfl
  have T2 : T 2 = circ (2 * A 2 + 2 * A 0) := by rw [hTd]; rfl
  have hS : ∀ m, 0 < sin (2 * A m) := fun m =>
    sin_pos_of_pos_of_lt_pi (by linarith [hA m]) (by linarith [hA' m])
  -- the brackets
  have d12 : det2 (T 1) (T 2) = sin (2 * A 0) := by
    rw [T1, T2, circ_det]; congr 1; ring
  have d20 : det2 (T 2) (T 0) = sin (2 * A 1) := by
    rw [T2, T0, circ_det, show (0 : ℝ) - (2 * A 2 + 2 * A 0) = 2 * A 1 - 2 * π by linarith,
      sin_sub_two_pi]
  have d01 : det2 (T 0) (T 1) = sin (2 * A 2) := by
    rw [T0, T1, circ_det, sub_zero]
  -- the scalar products
  have w12 : ⟪T 1, T 2⟫ = cos (2 * A 0) := by
    rw [T1, T2, circ_inner, show 2 * A 2 - (2 * A 2 + 2 * A 0) = -(2 * A 0) by ring, cos_neg]
  have w02 : ⟪T 0, T 2⟫ = cos (2 * A 1) := by
    rw [T0, T2, circ_inner, show (0 : ℝ) - (2 * A 2 + 2 * A 0) = 2 * A 1 - 2 * π by linarith,
      cos_sub_two_pi]
  have w01 : ⟪T 0, T 1⟫ = cos (2 * A 2) := by
    rw [T0, T1, circ_inner, zero_sub, cos_neg]
  have hunit : ∀ m, ‖T m‖ = 1 := by
    intro m; rw [hTd]; fin_cases m <;> exact circ_norm _
  have n12 : T 1 ≠ T 2 := ne_of_det2 (by rw [d12]; exact (hS 0).ne')
  have n20 : T 2 ≠ T 0 := ne_of_det2 (by rw [d20]; exact (hS 1).ne')
  have n01 : T 0 ≠ T 1 := ne_of_det2 (by rw [d01]; exact (hS 2).ne')
  have hinj : Function.Injective T := by
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | rfl
      | exact absurd hij n01 | exact absurd hij n01.symm
      | exact absurd hij n12 | exact absurd hij n12.symm
      | exact absurd hij n20 | exact absurd hij n20.symm
  -- the positive dependence
  have hdep : ∑ m, (![sin (2 * A 0), sin (2 * A 1), sin (2 * A 2)] : Fin 3 → ℝ) m • T m = 0 := by
    rw [Fin.sum_univ_three]
    show sin (2 * A 0) • T 0 + sin (2 * A 1) • T 1 + sin (2 * A 2) • T 2 = 0
    rw [← d12, ← d20, ← d01]
    exact det_comb (T 0) (T 1) (T 2)
  have hqpos : ∀ m, 0 < (![sin (2 * A 0), sin (2 * A 1), sin (2 * A 2)] : Fin 3 → ℝ) m := by
    intro m; fin_cases m
    · exact hS 0
    · exact hS 1
    · exact hS 2
  have hw : ∀ h j k, h ≠ j → h ≠ k → j ≠ k → ⟪T j, T k⟫ = cos (2 * A h) := by
    intro h j k hhj hhk hjk
    rcases perm3 h j k hhj hhk hjk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact w12
    · exact (real_inner_comm (T 1) (T 2)).trans w12
    · exact w02
    · exact (real_inner_comm (T 0) (T 2)).trans w02
    · exact w01
    · exact (real_inner_comm (T 0) (T 1)).trans w01
  refine ⟨T, hunit, hinj, fun h j k hhj hhk hjk => ?_⟩
  have hsum3 := hdep
  rw [sum_fin3 (fun m => (![sin (2 * A 0), sin (2 * A 1), sin (2 * A 2)] : Fin 3 → ℝ) m • T m)
    hhj hhk hjk] at hsum3
  have hN := vertex_pos (hunit h) (hunit j) (hunit k) (hinj.ne hhj) (hinj.ne hhk) (hinj.ne hjk)
    (hqpos h) (hqpos j) (hqpos k) hsum3
  rw [eangle_eq hs]
  exact vertex_angle_eq (hunit h) (hunit j) (hunit k) (hinj.ne hhj) (hinj.ne hhk) hN (hA h) (hA' h)
    (hw h j k hhj hhk hjk)

end FiveZones.Coverage.Triangle
