/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-! # The real inequalities of Sections 5.3 and 5.4

Letters as in the paper: `s = √t`, the horizontal cosines `z ≤ x ≤ V`, `D = √((1+t)(1-z²))`,
`G = D + s (x + V)`. The lens radii are `T = (1 - z) / G` (equal signs) and
`T = (1 + z - 2 t x V) / G` (opposite signs); they enter only through `T G = ...`.
All inequalities are stated after multiplying the paper's tests by `D` (so the centers are
polynomial). -/

@[expose] public section
noncomputable section
namespace FiveZones.Lens

/-- The standing hypotheses for `t ≥ 63/64` on the ordered horizontal cosines. -/
structure Base (s x V z D : ℝ) : Prop where
  s_ge : 124 / 125 ≤ s
  s_lt : s < 1
  t_ge : 63 / 64 ≤ s ^ 2
  z_pos : 0 < z
  z_le : z ≤ x
  x_le : x ≤ V
  V_le : V ≤ 1
  tri : V ^ 2 + x ^ 2 + z ^ 2 + 2 * x * V * z = 1
  D_pos : 0 < D
  D_sq : D ^ 2 = (1 + s ^ 2) * (1 - z ^ 2)

namespace Base

variable {s x V z D : ℝ}

theorem x_pos (hb : Base s x V z D) : 0 < x := lt_of_lt_of_le hb.z_pos hb.z_le

theorem V_pos (hb : Base s x V z D) : 0 < V := lt_of_lt_of_le hb.x_pos hb.x_le

theorem s_pos (hb : Base s x V z D) : 0 < s := by linarith [hb.s_ge]

theorem s_sq_le (hb : Base s x V z D) : s ^ 2 ≤ 1 := by nlinarith [hb.s_pos, hb.s_lt]

theorem D_le (hb : Base s x V z D) : D ≤ 70711 / 50000 := by
  have h1 : s ^ 2 * z ^ 2 ≥ 0 := by positivity
  have h2 : D ^ 2 ≤ 2 := by rw [hb.D_sq]; nlinarith [hb.s_sq_le, sq_nonneg z]
  nlinarith [hb.D_pos]

/-- `(1 - V) (1 + V + 2 x z) = (x + z)²`. -/
theorem one_sub_V (hb : Base s x V z D) : (1 - V) * (1 + V + 2 * x * z) = (x + z) ^ 2 := by
  linear_combination (-1 : ℝ) * hb.tri

/-- `(1 + z) p² + (1 - z) q² = 2 (1 - z²)` for `p = V + x`, `q = V - x`. -/
theorem pq (hb : Base s x V z D) :
    (1 + z) * (x + V) ^ 2 + (1 - z) * (V - x) ^ 2 = 2 * (1 - z ^ 2) := by
  linear_combination (2 : ℝ) * hb.tri

/-- `(1 + z) (1 + z - 2 t x V) = (1 + z) (w + (1 + t) z) + t q²`. -/
theorem opp_num (hb : Base s x V z D) :
    (1 + z) * (1 + z - 2 * s ^ 2 * x * V) =
      (1 + z) * ((1 - s ^ 2) + (1 + s ^ 2) * z) + s ^ 2 * (V - x) ^ 2 := by
  linear_combination (-s ^ 2) * hb.tri

theorem xV_le (hb : Base s x V z D) : 2 * x * V ≤ 1 := by
  nlinarith [hb.tri, sq_nonneg (V - x), hb.x_pos, hb.V_pos, hb.z_pos,
    mul_pos (mul_pos hb.x_pos hb.V_pos) hb.z_pos]

theorem sq_add_le (hb : Base s x V z D) : V ^ 2 + x ^ 2 ≤ 1 := by
  nlinarith [hb.tri, hb.x_pos, hb.V_pos, hb.z_pos, mul_pos (mul_pos hb.x_pos hb.V_pos) hb.z_pos]

/-- `d_h - 1 ≤ z² / 2` and `1 ≤ d_h` for `d_h = √(1 + t z²)`. -/
theorem dh_bounds (s z dh : ℝ) (hs : s ^ 2 ≤ 1) (hdh0 : 0 ≤ dh)
    (hdh : dh ^ 2 = 1 + s ^ 2 * z ^ 2) : 1 ≤ dh ∧ dh ≤ 1 + z ^ 2 / 2 := by
  have h0 : 0 ≤ s ^ 2 * z ^ 2 := by positivity
  constructor
  · nlinarith
  · nlinarith [sq_nonneg z, mul_le_of_le_one_left (sq_nonneg z) hs, sq_nonneg (z ^ 2)]

/-! ## Two small cosines: `x + z ≤ 0.14` -/

section Case1

variable (hb : Base s x V z D) (hc : x + z ≤ 7 / 50)
include hb hc

theorem c1_z : z ≤ 7 / 100 := by linarith [hb.z_le]

theorem c1_V : 99 / 100 ≤ V := by
  have h1 := hb.one_sub_V
  have hx := hb.x_pos
  have hz := hb.z_pos
  have hxz0 : 0 ≤ x * z := by positivity
  have hxz : (x + z) ^ 2 ≤ 49 / 2500 := by nlinarith
  have hV1 : 0 ≤ 1 - V := by linarith [hb.V_le]
  have hVp : 0 ≤ V + 2 * x * z := by nlinarith [hb.V_pos]
  have h2 : 1 - V ≤ 49 / 2500 := by nlinarith [mul_nonneg hV1 hVp]
  have hVq : 0 ≤ V + 2 * x * z - 98 / 100 := by nlinarith
  have h3 : (1 - V) * (198 / 100) ≤ 49 / 2500 := by nlinarith [mul_nonneg hV1 hVq]
  linarith

theorem c1_oneV : (1 - V) * (198 / 100) ≤ (x + z) ^ 2 := by
  have h1 := hb.one_sub_V
  have hV := c1_V hb hc
  have hV1 : 0 ≤ 1 - V := by linarith [hb.V_le]
  have hxz0 : 0 ≤ x * z := le_of_lt (mul_pos hb.x_pos hb.z_pos)
  have hVq : 0 ≤ V + 2 * x * z - 98 / 100 := by nlinarith
  nlinarith [mul_nonneg hV1 hVq]

theorem c1_D_ge : 281 / 200 ≤ D := by
  have hz := c1_z hb hc
  have hz2 : z ^ 2 ≤ 49 / 10000 := by nlinarith [hb.z_pos]
  have h1 : s ^ 2 * z ^ 2 ≤ z ^ 2 := by nlinarith [hb.s_sq_le, sq_nonneg z]
  have h2 : (281 / 200) ^ 2 ≤ D ^ 2 := by rw [hb.D_sq]; nlinarith [hb.t_ge]
  nlinarith [hb.D_pos]

theorem c1_G_ge : 2387 / 1000 ≤ D + s * (x + V) := by
  have hD := c1_D_ge hb hc
  have hV := c1_V hb hc
  have h1 : (124 / 125) * (99 / 100) ≤ s * V := by
    nlinarith [hb.s_ge, mul_le_mul hb.s_ge hV (by norm_num) hb.s_pos.le]
  have h2 : 0 ≤ s * x := le_of_lt (mul_pos hb.s_pos hb.x_pos)
  nlinarith

theorem c1_G_le : D + s * (x + V) ≤ 25543 / 10000 := by
  have hD := hb.D_le
  have h1 : s * (x + V) ≤ x + V := by
    nlinarith [hb.s_lt, hb.x_pos, hb.V_pos]
  have h2 : x ≤ 7 / 50 := by linarith [hb.z_pos]
  linarith [hb.V_le]

/-- Bounds on the equal-sign radius. -/
theorem c1_TS (T : ℝ) (hT0 : 0 ≤ T) (hT : T * (D + s * (x + V)) = 1 - z) :
    91 / 250 ≤ T ∧ T ≤ 419 / 1000 := by
  have hz := c1_z hb hc
  have hGl := c1_G_le hb hc
  have hGg := c1_G_ge hb hc
  have e1 : T * (D + s * (x + V)) ≤ T * (25543 / 10000) := mul_le_mul_of_nonneg_left hGl hT0
  have e2 : T * (2387 / 1000) ≤ T * (D + s * (x + V)) := mul_le_mul_of_nonneg_left hGg hT0
  constructor
  · nlinarith
  · nlinarith [hb.z_pos]

/-- Bounds on the opposite-sign radius. -/
theorem c1_TO (T : ℝ) (hT0 : 0 ≤ T) (hT : T * (D + s * (x + V)) = 1 + z - 2 * s ^ 2 * x * V) :
    7 / 25 ≤ T ∧ T ≤ 4483 / 10000 := by
  have hz := c1_z hb hc
  have hGl := c1_G_le hb hc
  have hGg := c1_G_ge hb hc
  have e1 : T * (D + s * (x + V)) ≤ T * (25543 / 10000) := mul_le_mul_of_nonneg_left hGl hT0
  have e2 : T * (2387 / 1000) ≤ T * (D + s * (x + V)) := mul_le_mul_of_nonneg_left hGg hT0
  have hxV : s ^ 2 * x * V ≤ x := by
    have : s ^ 2 * V ≤ 1 := by nlinarith [hb.s_sq_le, hb.V_le, hb.V_pos]
    nlinarith [hb.x_pos]
  have hxV0 : 0 ≤ s ^ 2 * x * V := by
    have := hb.x_pos; have := hb.V_pos; positivity
  constructor
  · nlinarith [hb.z_pos]
  · nlinarith

theorem c1_dist_S (T : ℝ) (hT0 : 0 ≤ T) (hT : T * (D + s * (x + V)) = 1 - z) :
    D * (1 - s ^ 2 + s * T) ≤ s ^ 2 * (s * (x + V) - 2 * s ^ 2 * x * V * T) := by
  obtain ⟨-, hT1⟩ := c1_TS hb hc T hT0 hT
  have hV := c1_V hb hc
  have hD := hb.D_le
  have hs := hb.s_pos
  have hx := hb.x_pos
  have hsT : s * T ≤ 419 / 1000 := by nlinarith [hb.s_lt]
  have hsT0 : 0 ≤ s * T := by positivity
  have hw : 1 - s ^ 2 ≤ 1 / 64 := by linarith [hb.t_ge]
  have hw0 : 0 ≤ 1 - s ^ 2 := by linarith [hb.s_sq_le]
  have hL : D * (1 - s ^ 2 + s * T) ≤ (70711 / 50000) * (1 / 64 + 419 / 1000) := by
    apply mul_le_mul hD (by linarith) (by linarith) (by norm_num)
  have h1 : 2 * s ^ 2 * x * V * T ≤ s * x := by
    have a1 : s * V ≤ 1 := by
      have := mul_le_mul hb.s_lt.le hb.V_le hb.V_pos.le zero_le_one; linarith
    have a2 : 2 * s * V * T ≤ 1 := by
      have := mul_le_mul_of_nonneg_right a1 hT0
      linarith
    calc 2 * s ^ 2 * x * V * T = (2 * s * V * T) * (s * x) := by ring
      _ ≤ 1 * (s * x) := mul_le_mul_of_nonneg_right a2 (mul_pos hs hx).le
      _ = s * x := one_mul _
  have h2 : (124 / 125) * (99 / 100) ≤ s * V := by
    nlinarith [mul_le_mul hb.s_ge hV (by norm_num) hs.le]
  have h3 : (124 / 125) * (99 / 100) ≤ s * (x + V) - 2 * s ^ 2 * x * V * T := by nlinarith
  have h4 : (63 / 64) * ((124 / 125) * (99 / 100)) ≤
      s ^ 2 * (s * (x + V) - 2 * s ^ 2 * x * V * T) :=
    mul_le_mul hb.t_ge h3 (by norm_num) (by positivity)
  nlinarith

theorem c1_dist_O (T : ℝ) (hT0 : 0 ≤ T)
    (hT : T * (D + s * (x + V)) = 1 + z - 2 * s ^ 2 * x * V) :
    D * (1 - s ^ 2 + s * T) ≤ s ^ 2 * (s * (V - x)) := by
  obtain ⟨-, hT1⟩ := c1_TO hb hc T hT0 hT
  have hV := c1_V hb hc
  have hD := hb.D_le
  have hs := hb.s_pos
  have hsT : s * T ≤ 4483 / 10000 := by nlinarith [hb.s_lt]
  have hsT0 : 0 ≤ s * T := by positivity
  have hw : 1 - s ^ 2 ≤ 1 / 64 := by linarith [hb.t_ge]
  have hw0 : 0 ≤ 1 - s ^ 2 := by linarith [hb.s_sq_le]
  have hL : D * (1 - s ^ 2 + s * T) ≤ (70711 / 50000) * (1 / 64 + 4483 / 10000) := by
    apply mul_le_mul hD (by linarith) (by linarith) (by norm_num)
  have hq : 85 / 100 ≤ V - x := by linarith [hb.z_pos]
  have h2 : (124 / 125) * (85 / 100) ≤ s * (V - x) := by
    nlinarith [mul_le_mul hb.s_ge hq (by norm_num) hs.le]
  have h4 : (63 / 64) * ((124 / 125) * (85 / 100)) ≤ s ^ 2 * (s * (V - x)) :=
    mul_le_mul hb.t_ge h2 (by norm_num) (by positivity)
  nlinarith

/-- The `h` wall at the equal-sign lens center, with the radius shrunk by `β_h / 2`
(Section 5.3): `(s z / 2 + T) d_h D ≤ C_s D`. -/
theorem c1_h_S (T dh : ℝ) (hT0 : 0 ≤ T) (hT : T * (D + s * (x + V)) = 1 - z)
    (hdh0 : 0 ≤ dh) (hdh : dh ^ 2 = 1 + s ^ 2 * z ^ 2) :
    (s * z / 2 + T) * dh * D ≤
      V * (1 - s * V * T) + x * (1 - s * x * T) - s * z * (s * (x + V) - 2 * s ^ 2 * x * V * T) := by
  obtain ⟨hTl, hTu⟩ := c1_TS hb hc T hT0 hT
  obtain ⟨hdh1, hdh2⟩ := dh_bounds s z dh hb.s_sq_le hdh0 hdh
  have hV := c1_V hb hc
  have hz7 := c1_z hb hc
  have hoV := c1_oneV hb hc
  have hD := hb.D_le
  have hs := hb.s_pos
  have hx := hb.x_pos
  have hz := hb.z_pos
  have hzx := hb.z_le
  have hV1 := hb.V_le
  have hVp := hb.V_pos
  have key : V * (1 - s * V * T) + x * (1 - s * x * T) -
      s * z * (s * (x + V) - 2 * s ^ 2 * x * V * T) - D * T =
      x - (1 - V) + z * (1 - s ^ 2 * V) - s ^ 2 * z * x +
        s * T * (V * (1 - V) + x * (1 - x) + 2 * s ^ 2 * z * x * V) := by
    linear_combination (-1 : ℝ) * hT
  have l1 : 0 ≤ z * (1 - s ^ 2 * V) := by
    have := mul_le_mul hb.s_sq_le hV1 hVp.le zero_le_one
    exact mul_nonneg hz.le (by linarith)
  have l2 : 0 ≤ s * T * (V * (1 - V)) :=
    mul_nonneg (mul_nonneg hs.le hT0) (mul_nonneg hVp.le (by linarith))
  have l3 : 0 ≤ s * T * (2 * s ^ 2 * z * x * V) := by positivity
  have l4 : s ^ 2 * z * x ≤ (7 / 100) * x := by
    have a : s ^ 2 * z ≤ 7 / 100 := by
      have := mul_le_mul hb.s_sq_le hz7 hz.le zero_le_one; linarith
    have := mul_le_mul_of_nonneg_right a hx.le; linarith
  have l6 : (124 / 125) * (91 / 250) * (43 / 50) * x ≤ s * T * (x * (1 - x)) := by
    have a1 : (124 / 125) * (91 / 250) ≤ s * T := mul_le_mul hb.s_ge hTl (by norm_num) hs.le
    have a2 : 43 / 50 ≤ 1 - x := by linarith
    have a3 := mul_le_mul a1 a2 (by norm_num) (mul_nonneg hs.le hT0)
    have a4 := mul_le_mul_of_nonneg_right a3 hx.le
    calc (124 / 125) * (91 / 250) * (43 / 50) * x ≤ s * T * (1 - x) * x := a4
      _ = s * T * (x * (1 - x)) := by ring
  have l7 : (x + z) ^ 2 ≤ (7 / 50) * (x + z) := by
    have := mul_le_mul_of_nonneg_right hc (by linarith : (0:ℝ) ≤ x + z)
    nlinarith
  have lowR : x - (1 - V) - (7 / 100) * x + (124 / 125) * (91 / 250) * (43 / 50) * x ≤
      V * (1 - s * V * T) + x * (1 - s * x * T) -
        s * z * (s * (x + V) - 2 * s ^ 2 * x * V * T) - D * T := by
    rw [key]; linarith
  have u1 : D * T * (dh - 1) ≤ (70711 / 50000) * (419 / 1000) * (z ^ 2 / 2) := by
    have b1 : 0 ≤ dh - 1 := by linarith
    have b2 : D * T ≤ (70711 / 50000) * (419 / 1000) := mul_le_mul hD hTu hT0 (by norm_num)
    exact mul_le_mul b2 (by linarith) b1 (by norm_num)
  have hzz : z ^ 2 ≤ (7 / 100) * z := by
    have := mul_le_mul_of_nonneg_right hz7 hz.le; nlinarith
  have u2 : D * dh * (s * z / 2) ≤ (70711 / 50000) * (1 + 49 / 20000) * (z / 2) := by
    have b1 : dh ≤ 1 + 49 / 20000 := by
      have := mul_le_mul hz7 hz7 hz.le (by norm_num); nlinarith
    have b2 : D * dh ≤ (70711 / 50000) * (1 + 49 / 20000) :=
      mul_le_mul hD b1 (by linarith) (by norm_num)
    have b3 : s * z / 2 ≤ z / 2 := by
      have := mul_le_mul_of_nonneg_right hb.s_lt.le hz.le; linarith
    exact mul_le_mul b2 b3 (by positivity) (by norm_num)
  have upL : (s * z / 2 + T) * dh * D - D * T ≤
      (70711 / 50000) * (419 / 1000) * (z ^ 2 / 2) +
        (70711 / 50000) * (1 + 49 / 20000) * (z / 2) := by
    linarith
  linarith

/-- The `h` wall at the opposite-sign lens center, with the radius shrunk by `β_h / 2`:
`(s z / 2 + T) d_h D ≤ C_o D`. -/
theorem c1_h_O (T dh : ℝ) (hT0 : 0 ≤ T)
    (hT : T * (D + s * (x + V)) = 1 + z - 2 * s ^ 2 * x * V)
    (hdh0 : 0 ≤ dh) (hdh : dh ^ 2 = 1 + s ^ 2 * z ^ 2) :
    (s * z / 2 + T) * dh * D ≤ V * (1 - s * V * T) - x * (1 - s * x * T) + s * z * (s * (V - x)) := by
  obtain ⟨hTl, hTu⟩ := c1_TO hb hc T hT0 hT
  obtain ⟨hdh1, hdh2⟩ := dh_bounds s z dh hb.s_sq_le hdh0 hdh
  have hV := c1_V hb hc
  have hz7 := c1_z hb hc
  have hoV := c1_oneV hb hc
  have hD := hb.D_le
  have hs := hb.s_pos
  have hx := hb.x_pos
  have hz := hb.z_pos
  have hzx := hb.z_le
  have hV1 := hb.V_le
  have hVp := hb.V_pos
  have hs2 := hb.s_sq_le
  have key : V * (1 - s * V * T) - x * (1 - s * x * T) + s * z * (s * (V - x)) - D * T =
      -(1 - V) + x * (2 * s ^ 2 * V - 1) - z * (1 - s ^ 2 * (V - x)) +
        s * (x + V) * T * (1 - (V - x)) := by
    linear_combination (-1 : ℝ) * hT
  have l1 : (2 * (63 / 64) * (99 / 100) - 1) * x ≤ x * (2 * s ^ 2 * V - 1) := by
    have a : (63 / 64) * (99 / 100) ≤ s ^ 2 * V := mul_le_mul hb.t_ge hV (by norm_num) (by positivity)
    have a2 : 2 * (63 / 64) * (99 / 100) - 1 ≤ 2 * s ^ 2 * V - 1 := by linarith
    have := mul_le_mul_of_nonneg_right a2 hx.le
    linarith
  have l2 : z * (1 - s ^ 2 * (V - x)) ≤ z * (1 / 64) + z * (1 / 100) + (7 / 100) * x := by
    have a1 : s ^ 2 * (1 - V) ≤ 1 - V := mul_le_of_le_one_left (by linarith) hs2
    have a2 : s ^ 2 * x ≤ x := mul_le_of_le_one_left hx.le hs2
    have hw : 1 - s ^ 2 ≤ 1 / 64 := by linarith [hb.t_ge]
    have hV' : 1 - V ≤ 1 / 100 := by linarith
    have a3 : 1 - s ^ 2 * (V - x) ≤ 1 / 64 + 1 / 100 + x := by linarith
    have a4 := mul_le_mul_of_nonneg_left a3 hz.le
    have a5 := mul_le_mul_of_nonneg_right hz7 hx.le
    linarith
  have l4 : (124 / 125) * (99 / 100) * (7 / 25) * x ≤ s * (x + V) * T * (1 - (V - x)) := by
    have a1 : (124 / 125) * (99 / 100) ≤ s * (x + V) :=
      mul_le_mul hb.s_ge (by linarith) (by norm_num) hs.le
    have a2 : (124 / 125) * (99 / 100) * (7 / 25) ≤ s * (x + V) * T :=
      mul_le_mul a1 hTl (by norm_num) (by positivity)
    have a3 : x ≤ 1 - (V - x) := by linarith
    exact mul_le_mul a2 a3 hx.le (by positivity)
  have l7 : (x + z) ^ 2 ≤ (7 / 50) * (x + z) := by
    have := mul_le_mul_of_nonneg_right hc (by linarith : (0:ℝ) ≤ x + z)
    nlinarith
  have lowR : -(1 - V) + (2 * (63 / 64) * (99 / 100) - 1) * x -
      (z * (1 / 64) + z * (1 / 100) + (7 / 100) * x) +
        (124 / 125) * (99 / 100) * (7 / 25) * x ≤
      V * (1 - s * V * T) - x * (1 - s * x * T) + s * z * (s * (V - x)) - D * T := by
    rw [key]; linarith
  have u1 : D * T * (dh - 1) ≤ (70711 / 50000) * (4483 / 10000) * (z ^ 2 / 2) := by
    have b1 : 0 ≤ dh - 1 := by linarith
    have b2 : D * T ≤ (70711 / 50000) * (4483 / 10000) := mul_le_mul hD hTu hT0 (by norm_num)
    exact mul_le_mul b2 (by linarith) b1 (by norm_num)
  have hzz : z ^ 2 ≤ (7 / 100) * z := by
    have := mul_le_mul_of_nonneg_right hz7 hz.le; nlinarith
  have u2 : D * dh * (s * z / 2) ≤ (70711 / 50000) * (1 + 49 / 20000) * (z / 2) := by
    have b1 : dh ≤ 1 + 49 / 20000 := by
      have := mul_le_mul hz7 hz7 hz.le (by norm_num); nlinarith
    have b2 : D * dh ≤ (70711 / 50000) * (1 + 49 / 20000) :=
      mul_le_mul hD b1 (by linarith) (by norm_num)
    have b3 : s * z / 2 ≤ z / 2 := by
      have := mul_le_mul_of_nonneg_right hb.s_lt.le hz.le; linarith
    exact mul_le_mul b2 b3 (by positivity) (by norm_num)
  have upL : (s * z / 2 + T) * dh * D - D * T ≤
      (70711 / 50000) * (4483 / 10000) * (z ^ 2 / 2) +
        (70711 / 50000) * (1 + 49 / 20000) * (z / 2) := by
    linarith
  linarith

end Case1

/-! ## One small cosine: `z ≤ 0.02 < 0.14 < x + z` -/

section Case2

variable (hb : Base s x V z D) (hz2 : z ≤ 1 / 50) (hc : 7 / 50 < x + z)
include hb hz2 hc

theorem c2_q : V - x ≤ 22 / 25 := by linarith [hb.V_le]

theorem c2_p : 136 / 125 ≤ x + V := by
  have h := hb.pq
  have hq := c2_q hb hz2 hc
  have hq0 : 0 ≤ V - x := by linarith [hb.x_le]
  have hq2 : (V - x) ^ 2 ≤ (22 / 25) ^ 2 := by nlinarith
  have hz := hb.z_pos
  have h1 : (1 - z) * (V - x) ^ 2 ≤ (V - x) ^ 2 := by nlinarith [sq_nonneg (V - x)]
  have h2 : (136 / 125) ^ 2 * (1 + z) ≤ (1 + z) * (x + V) ^ 2 := by nlinarith
  have h3 : (136 / 125) ^ 2 ≤ (x + V) ^ 2 := by nlinarith
  nlinarith [hb.x_pos, hb.V_pos]

theorem c2_D_ge : 1408 / 1000 ≤ D := by
  have hz2' : z ^ 2 ≤ 1 / 2500 := by nlinarith [hb.z_pos]
  have h1 : s ^ 2 * z ^ 2 ≤ z ^ 2 := by nlinarith [hb.s_sq_le, sq_nonneg z]
  have h2 : (1408 / 1000) ^ 2 ≤ D ^ 2 := by rw [hb.D_sq]; nlinarith [hb.t_ge]
  nlinarith [hb.D_pos]

theorem c2_G_ge : 248 / 100 ≤ D + s * (x + V) := by
  have hD := c2_D_ge hb hz2 hc
  have hp := c2_p hb hz2 hc
  have h1 : (124 / 125) * (136 / 125) ≤ s * (x + V) :=
    mul_le_mul hb.s_ge hp (by norm_num) hb.s_pos.le
  nlinarith

theorem c2_TS (T : ℝ) (hT0 : 0 ≤ T) (hT : T * (D + s * (x + V)) = 1 - z) : T ≤ 40323 / 100000 := by
  have hG := c2_G_ge hb hz2 hc
  have e2 : T * (248 / 100) ≤ T * (D + s * (x + V)) := mul_le_mul_of_nonneg_left hG hT0
  nlinarith [hb.z_pos]

/-- `1 + z - 2 t x V ≤ w + 2 z + q²`. -/
theorem c2_B :
    1 + z - 2 * s ^ 2 * x * V ≤ (1 - s ^ 2) + 2 * z + (V - x) ^ 2 := by
  have h := hb.opp_num
  have hz := hb.z_pos
  have hs2 := hb.s_sq_le
  have h1 : (1 + z) * (1 + z - 2 * s ^ 2 * x * V) ≤ (1 + z) * ((1 - s ^ 2) + 2 * z + (V - x) ^ 2) := by
    rw [h]
    have a1 : (1 + s ^ 2) * z ≤ 2 * z := by nlinarith
    have a2 : s ^ 2 * (V - x) ^ 2 ≤ (V - x) ^ 2 := by nlinarith [sq_nonneg (V - x)]
    have a3 : s ^ 2 * (V - x) ^ 2 ≤ (1 + z) * (V - x) ^ 2 := by nlinarith [sq_nonneg (V - x)]
    nlinarith
  exact le_of_mul_le_mul_left h1 (by linarith)

theorem c2_TO (T : ℝ) (hT0 : 0 ≤ T) (hT : T * (D + s * (x + V)) = 1 + z - 2 * s ^ 2 * x * V) :
    T ≤ (40323 / 100000) * ((1 - s ^ 2) + 2 * z + (V - x) ^ 2) := by
  have hG := c2_G_ge hb hz2 hc
  have hB := c2_B hb hz2 hc
  have e2 : T * (248 / 100) ≤ T * (D + s * (x + V)) := mul_le_mul_of_nonneg_left hG hT0
  nlinarith

theorem c2_TO_le (T : ℝ) (hT0 : 0 ≤ T)
    (hT : T * (D + s * (x + V)) = 1 + z - 2 * s ^ 2 * x * V) : T ≤ 1 / 2 := by
  have h := c2_TO hb hz2 hc T hT0 hT
  have hq := c2_q hb hz2 hc
  have hq0 : 0 ≤ V - x := by linarith [hb.x_le]
  have hq2 : (V - x) ^ 2 ≤ (22 / 25) ^ 2 := by nlinarith
  nlinarith [hb.t_ge]

theorem c2_dist_S (T : ℝ) (hT0 : 0 ≤ T) (hT : T * (D + s * (x + V)) = 1 - z) :
    D * (1 - s ^ 2 + s * T) ≤ s ^ 2 * (s * (x + V) - 2 * s ^ 2 * x * V * T) := by
  have hT1 := c2_TS hb hz2 hc T hT0 hT
  have hD := hb.D_le
  have hs := hb.s_pos
  have hp := c2_p hb hz2 hc
  have hsT : s * T ≤ 40323 / 100000 := by nlinarith [hb.s_lt]
  have hsT0 : 0 ≤ s * T := by positivity
  have hw : 1 - s ^ 2 ≤ 1 / 64 := by linarith [hb.t_ge]
  have hw0 : 0 ≤ 1 - s ^ 2 := by linarith [hb.s_sq_le]
  have hL : D * (1 - s ^ 2 + s * T) ≤ (70711 / 50000) * (1 / 64 + 40323 / 100000) := by
    apply mul_le_mul hD (by linarith) (by linarith) (by norm_num)
  have h1 : 2 * s ^ 2 * x * V * T ≤ 40323 / 100000 := by
    have a1 := hb.xV_le
    have a2 : 0 ≤ 2 * x * V := by have := hb.x_pos; have := hb.V_pos; positivity
    have a3 : s ^ 2 * (2 * x * V) ≤ 1 := by nlinarith [hb.s_sq_le]
    nlinarith
  have h2 : (124 / 125) * (136 / 125) ≤ s * (x + V) :=
    mul_le_mul hb.s_ge hp (by norm_num) hs.le
  have h3 : (124 / 125) * (136 / 125) - 40323 / 100000 ≤
      s * (x + V) - 2 * s ^ 2 * x * V * T := by linarith
  have h4 : (63 / 64) * ((124 / 125) * (136 / 125) - 40323 / 100000) ≤
      s ^ 2 * (s * (x + V) - 2 * s ^ 2 * x * V * T) :=
    mul_le_mul hb.t_ge h3 (by norm_num) (by positivity)
  nlinarith

theorem c2_h_S (T : ℝ) (hT0 : 0 ≤ T) (hT : T * (D + s * (x + V)) = 1 - z) :
    (s * z + T) * D ≤
      V * (1 - s * V * T) + x * (1 - s * x * T) - s * z * (s * (x + V) - 2 * s ^ 2 * x * V * T) := by
  have hT1 := c2_TS hb hz2 hc T hT0 hT
  have hD := hb.D_le
  have hs := hb.s_pos
  have hp := c2_p hb hz2 hc
  have hz := hb.z_pos
  have key : V * (1 - s * V * T) + x * (1 - s * x * T) -
      s * z * (s * (x + V) - 2 * s ^ 2 * x * V * T) =
      (x + V) * (1 - s ^ 2 * z) - s * T * (V ^ 2 + x ^ 2 - 2 * s ^ 2 * z * x * V) := by ring
  have l1 : (49 / 50) * (x + V) ≤ (x + V) * (1 - s ^ 2 * z) := by
    have : s ^ 2 * z ≤ 1 / 50 := by nlinarith [hb.s_sq_le]
    nlinarith [hb.x_pos, hb.V_pos]
  have l2 : s * T * (V ^ 2 + x ^ 2 - 2 * s ^ 2 * z * x * V) ≤ 40323 / 100000 := by
    have a1 : V ^ 2 + x ^ 2 - 2 * s ^ 2 * z * x * V ≤ 1 := by
      have := hb.sq_add_le
      have : 0 ≤ 2 * s ^ 2 * z * x * V := by have := hb.x_pos; have := hb.V_pos; positivity
      linarith
    have a0 : 0 ≤ V ^ 2 + x ^ 2 - 2 * s ^ 2 * z * x * V := by
      have h1 : 2 * s ^ 2 * z * x * V ≤ 2 * x * V := by
        have : s ^ 2 * z ≤ 1 := by nlinarith [hb.s_sq_le]
        have := hb.x_pos; have := hb.V_pos
        nlinarith [mul_pos hb.x_pos hb.V_pos]
      nlinarith [sq_nonneg (V - x)]
    have a2 : s * T ≤ 40323 / 100000 := by nlinarith [hb.s_lt]
    have a3 : 0 ≤ s * T := by positivity
    nlinarith
  have hsz : s * z ≤ 1 / 50 := by nlinarith [hb.s_lt]
  have hL : (s * z + T) * D ≤ (1 / 50 + 40323 / 100000) * (70711 / 50000) := by
    apply mul_le_mul (by linarith) hD hb.D_pos.le (by norm_num)
  nlinarith

/-- One ball suffices: the opposite-sign radius is below the distinguished half-widths
`(124/125) w` plus `sin β_h = s z / d_h`. -/
theorem c2_single (T dh : ℝ) (hT0 : 0 ≤ T)
    (hT : T * (D + s * (x + V)) = 1 + z - 2 * s ^ 2 * x * V)
    (hdh0 : 0 ≤ dh) (hdh : dh ^ 2 = 1 + s ^ 2 * z ^ 2)
    (hsplit : (101 / 250) * (V - x) ^ 2 ≤ (29 / 50) * (1 - s ^ 2) + (9 / 50) * z) :
    T ≤ (124 / 125) * (1 - s ^ 2) + s * z / dh := by
  have h := c2_TO hb hz2 hc T hT0 hT
  obtain ⟨hdh1, hdh2⟩ := dh_bounds s z dh hb.s_sq_le hdh0 hdh
  have hz := hb.z_pos
  have hdhl : dh ≤ 1 + 1 / 5000 := by nlinarith
  have hdhp : 0 < dh := by linarith
  have h1 : (99 / 100) * z ≤ s * z / dh := by
    rw [le_div_iff₀ hdhp]
    nlinarith [hb.s_ge]
  have hw0 : 0 ≤ 1 - s ^ 2 := by linarith [hb.s_sq_le]
  nlinarith

theorem c2_dist_O (T : ℝ) (hT0 : 0 ≤ T)
    (hT : T * (D + s * (x + V)) = 1 + z - 2 * s ^ 2 * x * V)
    (hsplit : (29 / 50) * (1 - s ^ 2) + (9 / 50) * z < (101 / 250) * (V - x) ^ 2) :
    D * (1 - s ^ 2 + s * T) ≤ s ^ 2 * (s * (V - x)) := by
  have hTb := c2_TO hb hz2 hc T hT0 hT
  have hD := hb.D_le
  have hs := hb.s_pos
  have hz := hb.z_pos
  have hq := c2_q hb hz2 hc
  have hq0 : 0 ≤ V - x := by linarith [hb.x_le]
  have hw0 : 0 ≤ 1 - s ^ 2 := by linarith [hb.s_sq_le]
  have hw : 1 - s ^ 2 ≤ 1 / 64 := by linarith [hb.t_ge]
  have hsT : s * T ≤ T := by nlinarith [hb.s_lt]
  have hL : D * (1 - s ^ 2 + s * T) ≤ (70711 / 50000) *
      ((1 - s ^ 2) + (40323 / 100000) * ((1 - s ^ 2) + 2 * z + (V - x) ^ 2)) := by
    apply mul_le_mul hD (by linarith) (by positivity) (by norm_num)
  have hR : (63 / 64) * (124 / 125) * (V - x) ≤ s ^ 2 * (s * (V - x)) := by
    have a1 : (63 / 64) * (124 / 125) ≤ s ^ 2 * s := mul_le_mul hb.t_ge hb.s_ge (by norm_num)
      (by positivity)
    nlinarith
  rcases le_or_gt (V - x) (1 / 10) with hq1 | hq1
  · -- small `q`: both `w` and `z` are `O(q²)`
    have hwq : (1 - s ^ 2) ≤ (101 / 250) / (29 / 50) * (V - x) ^ 2 := by nlinarith
    have hzq : z ≤ (101 / 250) / (9 / 50) * (V - x) ^ 2 := by nlinarith
    have hqq : (V - x) ^ 2 ≤ (1 / 10) * (V - x) := by nlinarith
    nlinarith
  · have hzq : z ≤ 1 / 50 := hz2
    have hqq : (V - x) ^ 2 ≤ (98 / 100) * (V - x) - 88 / 1000 := by nlinarith
    nlinarith

theorem c2_h_O (T : ℝ) (hT0 : 0 ≤ T)
    (hT : T * (D + s * (x + V)) = 1 + z - 2 * s ^ 2 * x * V)
    (hsplit : (29 / 50) * (1 - s ^ 2) + (9 / 50) * z < (101 / 250) * (V - x) ^ 2) :
    (s * z + T) * D ≤ V * (1 - s * V * T) - x * (1 - s * x * T) + s * z * (s * (V - x)) := by
  have hB := c2_B hb hz2 hc
  have hD := hb.D_le
  have hD0 := hb.D_pos
  have hs := hb.s_pos
  have hz := hb.z_pos
  have hq := c2_q hb hz2 hc
  have hq0 : 0 ≤ V - x := by linarith [hb.x_le]
  have hw0 : 0 ≤ 1 - s ^ 2 := by linarith [hb.s_sq_le]
  have hw : 1 - s ^ 2 ≤ 1 / 64 := by linarith [hb.t_ge]
  have key : V * (1 - s * V * T) - x * (1 - s * x * T) + s * z * (s * (V - x)) - (s * z + T) * D =
      (V - x) - (1 + z - 2 * s ^ 2 * x * V) - s * z * D + s ^ 2 * z * (V - x) +
        s * (x + V) * T * (1 - (V - x)) := by
    linear_combination (-1 : ℝ) * hT
  have l1 : 0 ≤ s ^ 2 * z * (V - x) := by positivity
  have l2 : 0 ≤ s * (x + V) * T * (1 - (V - x)) := by
    have := hb.x_pos; have := hb.V_pos
    apply mul_nonneg (by positivity); linarith
  have l3 : s * z * D ≤ (70711 / 50000) * z := by
    have : s * D ≤ 70711 / 50000 := by nlinarith [hb.s_lt]
    nlinarith
  have low : (V - x) - (V - x) ^ 2 - (1 - s ^ 2) - (2 + 70711 / 50000) * z ≤
      V * (1 - s * V * T) - x * (1 - s * x * T) + s * z * (s * (V - x)) - (s * z + T) * D := by
    rw [key]; nlinarith
  rcases le_or_gt (V - x) (1 / 10) with hq1 | hq1
  · have hwq : (1 - s ^ 2) ≤ (101 / 250) / (29 / 50) * (V - x) ^ 2 := by nlinarith
    have hzq : z ≤ (101 / 250) / (9 / 50) * (V - x) ^ 2 := by nlinarith
    have hqq : (V - x) ^ 2 ≤ (1 / 10) * (V - x) := by nlinarith
    have hq2 : 0 < (V - x) ^ 2 := by nlinarith
    nlinarith
  · have hqq : (V - x) - (V - x) ^ 2 ≥ 9 / 100 := by nlinarith
    nlinarith

end Case2

end Base

end FiveZones.Lens
