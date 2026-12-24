/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! # Rational identities of the two branches, over atoms

`field_simp` only clears denominators that are atoms (it normalizes a compound denominator such as
`e (4 - e) - 4 t` and then misses its nonvanishing hypothesis). So each identity of the branch
computations is stated here over fresh variables `e = 1 - 2a`, `u = 1 - t`, `D = e (4 - e) - 4 t`,
..., cleared with `field_simp`, and only then are the defining equations substituted. -/

@[expose] public section
noncomputable section
namespace FiveZones.Direction

theorem alg_Mf (a t e u D : ℝ) (ha : a ≠ 0) (ht : t ≠ 0) (hD : D ≠ 0) :
    t * (a ^ 2 * (e ^ 2 * u / (a ^ 2 * t * D))) = e ^ 2 * u / D := by
  field_simp
  try ring

theorem alg_N2sq (a t e u D : ℝ) (he : e = 1 - 2 * a) (hu : u = 1 - t)
    (hD : D = e * (4 - e) - 4 * t) (ha : a ≠ 0) (ht : t ≠ 0) (he0 : e ≠ 0) (hu0 : u ≠ 0)
    (hD0 : D ≠ 0) :
    (a * (1 + 2 * a) * t / (e * u)) ^ 2 * (e ^ 2 * u / (a ^ 2 * t * D)) + 1 / u =
      e * (4 - e) / D := by
  field_simp
  subst hD he hu
  ring

theorem alg_cR (t e D : ℝ) (hD : D = e * (4 - e) - 4 * t) (he0 : e ≠ 0) :
    4 - e - 4 * (t / e) = D / e := by
  field_simp
  subst hD
  ring

theorem alg_cH0 (a t e u D : ℝ) (ha : a ≠ 0) (ht : t ≠ 0) (he0 : e ≠ 0) (hD0 : D ≠ 0) :
    e * u / (t * (D / e)) / a ^ 2 = e ^ 2 * u / (a ^ 2 * t * D) := by
  field_simp
  try ring

theorem alg_key0 (a t e u D v : ℝ) (he : e = 1 - 2 * a) (hu : u = 1 - t)
    (hD : D = e * (4 - e) - 4 * t) (hv : v = 3 + 2 * a) (ha : a ≠ 0) (ht : t ≠ 0) (he0 : e ≠ 0)
    (hu0 : u ≠ 0) (hD0 : D ≠ 0) (hv0 : v ≠ 0) :
    ((a * (1 + 2 * a) * t / (e * u)) ^ 2 * (e ^ 2 * u / (a ^ 2 * t * D)) + 1 / u) *
        (e * (1 + a) / (a * v)) =
      (1 - a * (1 + 2 * a) * t / (e * u)) * (a * (1 + 2 * a) * t / (e * u)) *
        (e ^ 2 * u / (a ^ 2 * t * D)) - 1 / u := by
  field_simp
  subst hD he hu hv
  ring

theorem alg_frac (n1 n2 k : ℝ) (h1 : n1 ≠ 0) (h2 : n2 ≠ 0) :
    n2 * k / n1 = n2 ^ 2 * k / (n1 * n2) := by
  field_simp
  try ring

theorem alg_M (e u D : ℝ) (he0 : e ≠ 0) (hD0 : D ≠ 0) : e * u / (D / e) = e ^ 2 * u / D := by
  field_simp
  try ring

theorem alg_F (t e u D g h : ℝ) (hu : u = 1 - t) (hD : D = e * (4 - e) - 4 * t)
    (hg : g = e - t) (hh : h = D + e ^ 2 * u) (ht0 : t ≠ 0) (he0 : e ≠ 0) (hu0 : u ≠ 0)
    (hD0 : D ≠ 0) (hg0 : g ≠ 0) (hh0 : h ≠ 0) :
    t * (D / e) / (4 * u * (g / e)) * (1 - t / (h / D)) = t / (h / D) := by
  field_simp
  subst hh hg hD hu
  ring

theorem alg_kQ (t e u D : ℝ) (hu : u = 1 - t) (hD : D = e * (4 - e) - 4 * t) (hD0 : D ≠ 0) :
    (1 + (e ^ 2 * u / D - t)) * D = 4 * (e - t) * u := by
  field_simp
  subst hD hu
  ring

theorem alg_cos (t C D : ℝ) (hD : D = C - 4 * t) (hC0 : C ≠ 0) (hD0 : D ≠ 0) :
    1 - 1 / (C / D) = 4 * t / C := by
  field_simp
  subst hD
  ring

theorem alg_tmj (e b : ℝ) (hb : b = 2 - e) (hb0 : b ≠ 0) : e / b - e / 2 = e ^ 2 / (2 * b) := by
  field_simp
  subst hb
  ring

theorem alg_delta (a t e b u : ℝ) (he : e = 1 - 2 * a) (hb : b = 1 + 2 * a) (hu : u = 1 - t)
    (he0 : e ≠ 0) (hb0 : b ≠ 0) (hu0 : u ≠ 0) :
    e ^ 2 * ((e / b - t) / (e ^ 2 / (2 * b))) * (b / (8 * u)) =
      (1 - 4 * a ^ 2 - b ^ 2 * t) / (4 * u) := by
  field_simp
  subst he hb hu
  ring

theorem alg_iu12 (a t u b : ℝ) (hu : u = 1 - t) (hb : b = 1 + 2 * a) (ha0 : a ≠ 0)
    (hu0 : u ≠ 0) :
    (1 / 4 - (1 - 4 * a ^ 2 - b ^ 2 * t) / (4 * u)) * (1 / a) ^ 2 - 1 / u =
      (1 + 1 / a) * (t / u) := by
  field_simp
  subst hu hb
  ring

theorem alg_iF (t w : ℝ) (hw : w = 1 + t) (hw0 : w ≠ 0) : t * (1 - t / w) = t / w := by
  field_simp
  subst hw
  ring

end FiveZones.Direction
