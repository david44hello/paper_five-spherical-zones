/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Class.Triangle
public import FiveZones.Class.FrameT
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-! # The orthonormal frame of the canonical arrangement (Section 2.4)

With the family parameters `α = p₀/P`, `t`, the triangle angles of `Triangle.lean`, and `δ`, `H₀⁻²`
equal to the offset and `κ` of the tenth contact, the four vectors
`E₀ = H₀((1/2+δ) m₁ + (1/2-δ) m₂)`, `E₁ = H (m₁ - m₂)`, `F₂ = -(D₁+D₂)/(2 s z₀)`,
`F₃ = (D₂-D₁)/(2 s sin A₀)` form an orthonormal frame of the pole span whose readings are the
coordinates of the family's scaled poles `(2.3)`. -/

@[expose] public section
noncomputable section
namespace FiveZones.Class

open Real SphericalZones FiveZones
open scoped RealInnerProductSpace BigOperators

/-- A statement about the four frame vectors, one by one. -/
theorem fin4_cases {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i, P i := by
  intro i; fin_cases i
  exacts [h0, h1, h2, h3]

/-- `|E₀|² = κ` in the plane of the centres. -/
theorem e0_norm {A B C L : ℝ} (hLd : L = A + B - 2 * C) (hL : L ≠ 0) :
    (1 / 2 + (B - A) / (2 * L)) ^ 2 * A +
        2 * (1 / 2 + (B - A) / (2 * L)) * (1 / 2 - (B - A) / (2 * L)) * C +
        (1 / 2 - (B - A) / (2 * L)) ^ 2 * B = (A * B - C ^ 2) / L := by
  field_simp
  subst hLd
  ring

/-- `⟪E₀, E₁⟫ = 0` in the plane of the centres. -/
theorem e01_zero {A B C L : ℝ} (hLd : L = A + B - 2 * C) (hL : L ≠ 0) :
    (1 / 2 + (B - A) / (2 * L)) * A - (1 / 2 - (B - A) / (2 * L)) * B -
        2 * ((B - A) / (2 * L)) * C = 0 := by
  field_simp
  subst hLd
  ring

theorem inv_sqrt_sq_mul {x : ℝ} (hx : 0 < x) : (1 / √x) ^ 2 * x = 1 := by
  rw [div_pow, one_pow, Real.sq_sqrt hx.le, one_div, inv_mul_cancel₀ hx.ne']

theorem inv_sq_mul_eq_one {c X : ℝ} (hc : c ≠ 0) (h : c ^ 2 = X) : c⁻¹ * (c⁻¹ * X) = 1 := by
  subst h; field_simp

theorem neg_inv_sq_mul_eq_one {c X : ℝ} (hc : c ≠ 0) (h : c ^ 2 = X) :
    (-c⁻¹) * ((-c⁻¹) * X) = 1 := by
  subst h; field_simp

/-- The family parameters of a canonical arrangement. -/
def famParams (p : Fin 5 → ℝ) (t : ℝ) : Params :=
  ⟨p 0 / (p 2 + p 3 + p 4), t, Tri.angles (p 2) (p 3) (p 4)⟩

variable {d : ℕ} {u : Fin 5 → Vec d} {β : Fin 5 → ℝ} {p : Fin 5 → ℝ}

/-- The orthonormal frame. -/
def frame (Pm : Params) (m1 m2 : Vec d) (D : Fin 3 → Vec d) : Fin 4 → Vec d :=
  ![Pm.H0 • ((1 / 2 + Pm.δ) • m1 + (1 / 2 - Pm.δ) • m2), Pm.H • (m1 - m2),
    (-(2 * Pm.s * Pm.z 0)⁻¹) • (D 1 + D 2), (2 * Pm.s * sin (Pm.A 0))⁻¹ • (D 2 - D 1)]

/-- **The frame.** Orthonormal, in the pole span, with the family coordinates as readings. -/
theorem frame_facts {m1 m2 : Vec d} {D : Fin 3 → Vec d} {t : ℝ} (hc : Canon u β p)
    (hd : SecData u β p m1 m2 D t)
    (hδ : (famParams p t).δ = (⟪m2, m2⟫ - ⟪m1, m1⟫) / (2 * (1 - t)))
    (hκ : (famParams p t).invH0sq = (⟪m1, m1⟫ * ⟪m2, m2⟫ - ⟪m1, m2⟫ ^ 2) / (1 - t))
    (hκpos : 0 < (⟪m1, m1⟫ * ⟪m2, m2⟫ - ⟪m1, m2⟫ ^ 2) / (1 - t))
    (htri : Tri (p 2) (p 3) (p 4)) :
    (∀ a b, ⟪frame (famParams p t) m1 m2 D a, frame (famParams p t) m1 m2 D b⟫ =
      if a = b then 1 else 0) ∧
    (∀ a, frame (famParams p t) m1 m2 D a ∈ Submodule.span ℝ (Set.range u)) ∧
    (∀ i a, rd u β i (frame (famParams p t) m1 m2 D a) = (famParams p t).scaledPole i a) := by
  set Pm := famParams p t with hPm
  have hp := hc.hp
  have ht0 := hd.t_pos
  have ht1 := hd.t_lt
  have hp01 := hd.p01
  obtain ⟨m10, m11, m1h⟩ := hd.rd_m1
  obtain ⟨m20, m21, m2h⟩ := hd.rd_m2
  -- the four frame vectors
  have hf0 : frame Pm m1 m2 D 0 = Pm.H0 • ((1 / 2 + Pm.δ) • m1 + (1 / 2 - Pm.δ) • m2) := rfl
  have hf1 : frame Pm m1 m2 D 1 = Pm.H • (m1 - m2) := rfl
  have hf2 : frame Pm m1 m2 D 2 = (-(2 * Pm.s * Pm.z 0)⁻¹) • (D 1 + D 2) := rfl
  have hf3 : frame Pm m1 m2 D 3 = (2 * Pm.s * sin (Pm.A 0))⁻¹ • (D 2 - D 1) := rfl
  -- the scalars of the family
  have hsq : Pm.s ^ 2 = t := Real.sq_sqrt ht0.le
  have hspos : 0 < Pm.s := Real.sqrt_pos.mpr ht0
  have hH : Pm.H ^ 2 * (1 - t) = 1 := inv_sqrt_sq_mul (show (0 : ℝ) < 1 - t by linarith)
  have hH0 : Pm.H0 ^ 2 * Pm.invH0sq = 1 := inv_sqrt_sq_mul (by rw [hκ]; exact hκpos)
  obtain ⟨c0, c1, c2⟩ := Tri.cos_angles htri
  obtain ⟨n0, n1, n2⟩ := Tri.sin_angles htri
  have z0 : Pm.z 0 = zc (p 2) (p 3) (p 4) := c0
  have z1 : Pm.z 1 = zc (p 3) (p 2) (p 4) := c1
  have z2 : Pm.z 2 = zc (p 4) (p 2) (p 3) := c2
  have hA0 : sin (Pm.A 0) = zs (p 2) (p 3) (p 4) := n0
  have hA1 : sin (Pm.A 1) = zs (p 3) (p 2) (p 4) := n1
  have hA2 : sin (Pm.A 2) = zs (p 4) (p 2) (p 3) := n2
  have hcA1 : cos (Pm.A 1) = zc (p 3) (p 2) (p 4) := c1
  have hcA2 : cos (Pm.A 2) = zc (p 4) (p 2) (p 3) := c2
  have Z0 := htri.z0; have Z1 := htri.z1; have Z2 := htri.z2
  have S0 := htri.s0; have S1 := htri.s1; have S2 := htri.s2
  -- readings of the vertices
  have d10 : rd u β 0 (D 1) = 0 := (hd.rd_D 1).1
  have d11 : rd u β 1 (D 1) = 0 := (hd.rd_D 1).2.1
  have d12 : rd u β 2 (D 1) = 1 := (hd.rd_D 1).2.2 0 (by decide)
  have d14 : rd u β 4 (D 1) = 1 := (hd.rd_D 1).2.2 2 (by decide)
  have d20 : rd u β 0 (D 2) = 0 := (hd.rd_D 2).1
  have d21 : rd u β 1 (D 2) = 0 := (hd.rd_D 2).2.1
  have d22 : rd u β 2 (D 2) = 1 := (hd.rd_D 2).2.2 0 (by decide)
  have d23 : rd u β 3 (D 2) = 1 := (hd.rd_D 2).2.2 1 (by decide)
  have dep1 := rd_dep hc.dep (D 1)
  have dep2 := rd_dep hc.dep (D 2)
  simp only [Fin.sum_univ_five] at dep1 dep2
  rw [d10, d11, d12, d14] at dep1
  rw [d20, d21, d22, d23] at dep2
  have r1 : rd u β 3 (D 1) = -(p 2 + p 4) / p 3 := by
    rw [eq_div_iff (hp 3).ne']; linarith only [dep1]
  have r2 : rd u β 4 (D 2) = -(p 2 + p 3) / p 4 := by
    rw [eq_div_iff (hp 4).ne']; linarith only [dep2]
  -- the readings of the centres
  have m12 : rd u β 2 m1 = -Pm.α := m1h 0
  have m13 : rd u β 3 m1 = -Pm.α := m1h 1
  have m14 : rd u β 4 m1 = -Pm.α := m1h 2
  have m22 : rd u β 2 m2 = -Pm.α := by have := m2h 0; rw [← hp01] at this; exact this
  have m23 : rd u β 3 m2 = -Pm.α := by have := m2h 1; rw [← hp01] at this; exact this
  have m24 : rd u β 4 m2 = -Pm.α := by have := m2h 2; rw [← hp01] at this; exact this
  -- the triangle relations
  have hz1 : zc (p 3) (p 2) (p 4) = (p 2 + p 3 - p 4) / (2 * p 4) * zc (p 4) (p 2) (p 3) /
      zc (p 2) (p 3) (p 4) := by
    rw [eq_div_iff Z0.ne', mul_comm]; exact Tri.z0z1 htri
  have hz2 : zc (p 4) (p 2) (p 3) = (p 2 + p 4 - p 3) / (2 * p 3) * zc (p 3) (p 2) (p 4) /
      zc (p 2) (p 3) (p 4) := by
    rw [eq_div_iff Z0.ne', mul_comm]; exact Tri.z0z2 htri
  have hs1 : zs (p 3) (p 2) (p 4) = (p 2 + p 3 + p 4) / (2 * p 4) * zc (p 4) (p 2) (p 3) /
      zs (p 2) (p 3) (p 4) := by
    rw [eq_div_iff S0.ne', mul_comm]; exact Tri.s0s1 htri
  have hs2 : zs (p 4) (p 2) (p 3) = (p 2 + p 3 + p 4) / (2 * p 3) * zc (p 3) (p 2) (p 4) /
      zs (p 2) (p 3) (p 4) := by
    rw [eq_div_iff S0.ne', mul_comm]; exact Tri.s0s2 htri
  have hp3 := (hp 3).ne'; have hp4 := (hp 4).ne'
  have hsne := hspos.ne'; have hZ0 := Z0.ne'; have hZ1 := Z1.ne'; have hZ2 := Z2.ne'
  have hS0 := S0.ne'
  -- the twenty readings
  have f00 : rd u β 0 (frame Pm m1 m2 D 0) = (1 / 2 + Pm.δ) * Pm.H0 := by
    rw [hf0, rd_smul, rd_add, rd_smul, rd_smul, m10, m20]; ring
  have f10 : rd u β 1 (frame Pm m1 m2 D 0) = (1 / 2 - Pm.δ) * Pm.H0 := by
    rw [hf0, rd_smul, rd_add, rd_smul, rd_smul, m11, m21]; ring
  have fh0 (i : Fin 5) (h1 : rd u β i m1 = -Pm.α) (h2 : rd u β i m2 = -Pm.α) :
      rd u β i (frame Pm m1 m2 D 0) = -(Pm.α * Pm.H0) := by
    rw [hf0, rd_smul, rd_add, rd_smul, rd_smul, h1, h2]; ring
  have f01 : rd u β 0 (frame Pm m1 m2 D 1) = Pm.H := by
    rw [hf1, rd_smul, rd_sub, m10, m20]; ring
  have f11 : rd u β 1 (frame Pm m1 m2 D 1) = -Pm.H := by
    rw [hf1, rd_smul, rd_sub, m11, m21]; ring
  have fh1 (i : Fin 5) (h1 : rd u β i m1 = -Pm.α) (h2 : rd u β i m2 = -Pm.α) :
      rd u β i (frame Pm m1 m2 D 1) = 0 := by
    rw [hf1, rd_smul, rd_sub, h1, h2]; ring
  have f02 : rd u β 0 (frame Pm m1 m2 D 2) = 0 := by rw [hf2, rd_smul, rd_add, d10, d20]; ring
  have f12 : rd u β 1 (frame Pm m1 m2 D 2) = 0 := by rw [hf2, rd_smul, rd_add, d11, d21]; ring
  have f03 : rd u β 0 (frame Pm m1 m2 D 3) = 0 := by rw [hf3, rd_smul, rd_sub, d10, d20]; ring
  have f13 : rd u β 1 (frame Pm m1 m2 D 3) = 0 := by rw [hf3, rd_smul, rd_sub, d11, d21]; ring
  have f22 : rd u β 2 (frame Pm m1 m2 D 2) = Pm.n₁ 0 / (Pm.s * Pm.z 0) := by
    rw [hf2, rd_smul, rd_add, d12, d22]
    show _ = -1 / (Pm.s * Pm.z 0)
    rw [z0]; field_simp; ring
  have f32 : rd u β 3 (frame Pm m1 m2 D 2) = Pm.n₁ 1 / (Pm.s * Pm.z 1) := by
    rw [hf2, rd_smul, rd_add, r1, d23]
    show _ = cos (Pm.A 2) / (Pm.s * Pm.z 1)
    rw [z0, z1, hcA2, hz2]; field_simp; ring
  have f42 : rd u β 4 (frame Pm m1 m2 D 2) = Pm.n₁ 2 / (Pm.s * Pm.z 2) := by
    rw [hf2, rd_smul, rd_add, d14, r2]
    show _ = cos (Pm.A 1) / (Pm.s * Pm.z 2)
    rw [z0, z2, hcA1, hz1]; field_simp; ring
  have f23 : rd u β 2 (frame Pm m1 m2 D 3) = Pm.n₂ 0 / (Pm.s * Pm.z 0) := by
    rw [hf3, rd_smul, rd_sub, d12, d22]
    show _ = 0 / (Pm.s * Pm.z 0)
    ring
  have f33 : rd u β 3 (frame Pm m1 m2 D 3) = Pm.n₂ 1 / (Pm.s * Pm.z 1) := by
    rw [hf3, rd_smul, rd_sub, r1, d23]
    show _ = sin (Pm.A 2) / (Pm.s * Pm.z 1)
    rw [hA0, hA2, z1, hs2]; field_simp; ring
  have f43 : rd u β 4 (frame Pm m1 m2 D 3) = Pm.n₂ 2 / (Pm.s * Pm.z 2) := by
    rw [hf3, rd_smul, rd_sub, d14, r2]
    show _ = -sin (Pm.A 1) / (Pm.s * Pm.z 2)
    rw [hA0, hA1, z2, hs1]; field_simp; ring
  -- the Gram matrix of the frame
  have orth := hd.orth
  have hn := hd.normD
  have hsumD := hd.sumD
  rw [Fin.sum_univ_three] at hsumD
  obtain ⟨g12, -, -⟩ := vertex_gram (hn 0) (hn 1) (hn 2) (hsumD : p 2 • D 0 + p 3 • D 1 + p 4 • D 2 = 0)
  have hp2' := hp 2; have hp3' := hp 3; have hp4' := hp 4
  have hc12 : ⟪D 1, D 2⟫ = t * (p 2 ^ 2 - p 3 ^ 2 - p 4 ^ 2) / (2 * p 3 * p 4) := by
    have g12' : 2 * p 3 * p 4 * ⟪D 1, D 2⟫ = t * (p 2 ^ 2 - p 3 ^ 2 - p 4 ^ 2) := g12
    rw [eq_div_iff (by positivity)]; linear_combination g12'
  have hZ0sq : zc (p 2) (p 3) (p 4) ^ 2 = (p 2 + p 4 - p 3) * (p 2 + p 3 - p 4) / (4 * p 3 * p 4) :=
    Real.sq_sqrt (div_nonneg (mul_nonneg (by linarith [htri.u1]) (by linarith [htri.u2]))
      (by positivity))
  have hS0sq : zs (p 2) (p 3) (p 4) ^ 2 = (p 3 + p 4 - p 2) * (p 2 + p 3 + p 4) / (4 * p 3 * p 4) :=
    Real.sq_sqrt (div_nonneg (mul_nonneg (by linarith [htri.u0]) (by linarith)) (by positivity))
  have hLt : 1 - t = ⟪m1, m1⟫ + ⟪m2, m2⟫ - 2 * ⟪m1, m2⟫ := by
    have := hd.secmp
    have e2 : ⟪m2 - m1, m2 - m1⟫ = ⟪m2, m2⟫ - 2 * ⟪m1, m2⟫ + ⟪m1, m1⟫ := by
      simp only [inner_sub_left, inner_sub_right, real_inner_comm m2 m1]; ring
    linarith only [this, e2]
  have hLne : (1 : ℝ) - t ≠ 0 := (sub_pos.mpr ht1).ne'
  have g00 : ⟪frame Pm m1 m2 D 0, frame Pm m1 m2 D 0⟫ = 1 := by
    have h : ⟪frame Pm m1 m2 D 0, frame Pm m1 m2 D 0⟫ = Pm.H0 ^ 2 *
        ((1 / 2 + Pm.δ) ^ 2 * ⟪m1, m1⟫ + 2 * (1 / 2 + Pm.δ) * (1 / 2 - Pm.δ) * ⟪m1, m2⟫ +
          (1 / 2 - Pm.δ) ^ 2 * ⟪m2, m2⟫) := by
      rw [hf0]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_comm m1 m2]
      ring
    rw [h, hδ, e0_norm hLt hLne, ← hκ, hH0]
  have g11 : ⟪frame Pm m1 m2 D 1, frame Pm m1 m2 D 1⟫ = 1 := by
    rw [hf1]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm m1 m2]
    linear_combination hH - Pm.H ^ 2 * hLt
  have g01 : ⟪frame Pm m1 m2 D 0, frame Pm m1 m2 D 1⟫ = 0 := by
    have h : ⟪frame Pm m1 m2 D 0, frame Pm m1 m2 D 1⟫ = Pm.H0 * Pm.H *
        ((1 / 2 + Pm.δ) * ⟪m1, m1⟫ - (1 / 2 - Pm.δ) * ⟪m2, m2⟫ - 2 * Pm.δ * ⟪m1, m2⟫) := by
      rw [hf0, hf1]
      simp only [inner_add_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_comm m1 m2]
      ring
    rw [h, hδ, e01_zero hLt hLne, mul_zero]
  have o1 := (orth 1).1; have o2 := (orth 1).2; have o3 := (orth 2).1; have o4 := (orth 2).2
  have g02 : ⟪frame Pm m1 m2 D 0, frame Pm m1 m2 D 2⟫ = 0 := by
    rw [hf0, hf2]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      o1, o2, o3, o4]
    ring
  have g03 : ⟪frame Pm m1 m2 D 0, frame Pm m1 m2 D 3⟫ = 0 := by
    rw [hf0, hf3]
    simp only [inner_add_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      o1, o2, o3, o4]
    ring
  have g12' : ⟪frame Pm m1 m2 D 1, frame Pm m1 m2 D 2⟫ = 0 := by
    rw [hf1, hf2]
    simp only [inner_sub_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      o1, o2, o3, o4]
    ring
  have g13 : ⟪frame Pm m1 m2 D 1, frame Pm m1 m2 D 3⟫ = 0 := by
    rw [hf1, hf3]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      o1, o2, o3, o4]
    ring
  have hz0' : Pm.z 0 ≠ 0 := by rw [z0]; exact hZ0
  have hsA0 : sin (Pm.A 0) ≠ 0 := by rw [hA0]; exact hS0
  have g22 : ⟪frame Pm m1 m2 D 2, frame Pm m1 m2 D 2⟫ = 1 := by
    rw [hf2]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm (D 1) (D 2), hn 1, hn 2]
    rw [← mul_add]
    refine neg_inv_sq_mul_eq_one (mul_ne_zero (mul_ne_zero two_ne_zero hsne) hz0') ?_
    rw [mul_pow, mul_pow, hsq, z0, hZ0sq, hc12]
    field_simp
    ring
  have g33 : ⟪frame Pm m1 m2 D 3, frame Pm m1 m2 D 3⟫ = 1 := by
    rw [hf3]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm (D 1) (D 2), hn 1, hn 2]
    rw [← mul_sub]
    refine inv_sq_mul_eq_one (mul_ne_zero (mul_ne_zero two_ne_zero hsne) hsA0) ?_
    rw [mul_pow, mul_pow, hsq, hA0, hS0sq, hc12]
    field_simp
    ring
  have g23 : ⟪frame Pm m1 m2 D 2, frame Pm m1 m2 D 3⟫ = 0 := by
    rw [hf2, hf3]
    simp only [inner_add_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm (D 1) (D 2), hn 1, hn 2]
    ring
  -- assembly
  refine ⟨fin4_cases (fin4_cases (by simpa using g00) (by simpa using g01) (by simpa using g02)
      (by simpa using g03))
    (fin4_cases (by simpa [real_inner_comm] using g01) (by simpa using g11)
      (by simpa using g12') (by simpa using g13))
    (fin4_cases (by simpa [real_inner_comm] using g02) (by simpa [real_inner_comm] using g12')
      (by simpa using g22) (by simpa using g23))
    (fin4_cases (by simpa [real_inner_comm] using g03) (by simpa [real_inner_comm] using g13)
      (by simpa [real_inner_comm] using g23) (by simpa using g33)),
    fin4_cases
      (by rw [hf0]; exact Submodule.smul_mem _ _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ hd.m1_mem) (Submodule.smul_mem _ _ hd.m2_mem)))
      (by rw [hf1]; exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hd.m1_mem hd.m2_mem))
      (by rw [hf2]; exact Submodule.smul_mem _ _ (Submodule.add_mem _ (hd.D_mem 1) (hd.D_mem 2)))
      (by rw [hf3]; exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (hd.D_mem 2) (hd.D_mem 1))),
    fin5_cases (fin4_cases f00 f01 f02 f03) (fin4_cases f10 f11 f12 f13)
      (fin4_cases (fh0 2 m12 m22) (fh1 2 m12 m22) f22 f23)
      (fin4_cases (fh0 3 m13 m23) (fh1 3 m13 m23) f32 f33)
      (fin4_cases (fh0 4 m14 m24) (fh1 4 m14 m24) f42 f43)⟩

end FiveZones.Class
