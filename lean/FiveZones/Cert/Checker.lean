/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Nat.Factorial.Basic

/-! # A rational checker for computer check A.4

A computable test `checkBox b` on a rectangle `b = [ulo, uhi] × [vlo, vhi]` of the `(u, v)` plane,
carrying up to three cells (one per horizontal sign `c`), each with a center `Y = (Y₀, Y₁, Y₂)`, a
radius `r` and an upper bound `N` of `|Y|`. All arithmetic is exact in `ℚ`.

* `x_i = yAngle u v i` is enclosed using `π ∈ [piLo, piHi]` (Mathlib's twenty-digit bounds).
* `sin x` and `cos x` are enclosed by alternating Taylor partial sums (`sinPart`, `cosPart`),
  rounded outward to `10⁻¹⁸`.
* Each wall `i` of a cell is tested as one linear form in `(z_i, n_i)` minimized over the box
  (`minLin`); the distinguished bound is tested squared; the total is tested through
  `cos (Σ arctan z_i) < sin R` at the lower corner of the `z` box.

The soundness of `checkBox` is `FiveZones.Cert.checkBox_sound` (file `Sound`). -/

@[expose] public section
namespace FiveZones.Cert

/-! ## Rounding and Taylor partial sums -/

/-- The rounding scale `10¹⁸`. -/
def scale : ℚ := 1000000000000000000

/-- Round down to a multiple of `10⁻¹⁸`. -/
def roundDown (x : ℚ) : ℚ := (⌊x * scale⌋ : ℚ) / scale

/-- Round up to a multiple of `10⁻¹⁸`. -/
def roundUp (x : ℚ) : ℚ := (⌈x * scale⌉ : ℚ) / scale

/-- `∑_{k<n} (-1)^k x^(2k+1) / (2k+1)!`. -/
def sinPart (x : ℚ) : ℕ → ℚ
  | 0 => 0
  | n + 1 => sinPart x n + (-1) ^ n * (x ^ (2 * n + 1) / ((2 * n + 1).factorial : ℚ))

/-- `∑_{k<n} (-1)^k x^(2k) / (2k)!`. -/
def cosPart (x : ℚ) : ℕ → ℚ
  | 0 => 0
  | n + 1 => cosPart x n + (-1) ^ n * (x ^ (2 * n) / ((2 * n).factorial : ℚ))

/-- A lower bound of `sin x` for `0 ≤ x ≤ 2`. -/
def sinLo (x : ℚ) : ℚ := roundDown (sinPart x 8)

/-- An upper bound of `sin x` for `0 ≤ x ≤ 2`. -/
def sinUp (x : ℚ) : ℚ := roundUp (sinPart x 9)

/-- A lower bound of `cos x` for `0 ≤ x ≤ 1`. -/
def cosLo (x : ℚ) : ℚ := roundDown (cosPart x 10)

/-- An upper bound of `cos x` for `0 ≤ x ≤ 1`. -/
def cosUp (x : ℚ) : ℚ := roundUp (cosPart x 9)

/-- `piLo < π` (`Real.pi_gt_d20`). -/
def piLo : ℚ := 314159265358979323846 / 100000000000000000000

/-- `π < piHi` (`Real.pi_lt_d20`). -/
def piHi : ℚ := 314159265358979323847 / 100000000000000000000

/-! ## Data -/

/-- A cell: center `(y0, y1, y2)`, radius `r`, and `N ≥ |(y0, y1, y2)|`. -/
structure Cell where
  y0 : ℚ
  y1 : ℚ
  y2 : ℚ
  r : ℚ
  N : ℚ

/-- A rectangle `[ulo, uhi] × [vlo, vhi]` with the cells of the signs `c = 0, 1, 2`. -/
structure Box where
  ulo : ℚ
  uhi : ℚ
  vlo : ℚ
  vhi : ℚ
  s0 : Option Cell
  s1 : Option Cell
  s2 : Option Cell

/-- A wall: `z ∈ [zl, zh]` and the two normal coordinates in `[al, ah]`, `[bl, bh]`. -/
structure Wall where
  zl : ℚ
  zh : ℚ
  al : ℚ
  ah : ℚ
  bl : ℚ
  bh : ℚ

/-- `min_{x ∈ [lo, hi]} a x`. -/
def minLin (a lo hi : ℚ) : ℚ := if 0 ≤ a then a * lo else a * hi

namespace Box

variable (b : Box)

/-- Lower bound of `x₀ = π (1/2 - u/4 - u v/12)`. -/
def x0l : ℚ := piLo * (1 / 2 - b.uhi / 4 - b.uhi * b.vhi / 12)
/-- Upper bound of `x₀`. -/
def x0h : ℚ := piHi * (1 / 2 - b.ulo / 4 - b.ulo * b.vlo / 12)
/-- Lower bound of `x₁ = π u (1/4 - v/12)`. -/
def x1l : ℚ := piLo * (b.ulo * (1 / 4 - b.vhi / 12))
/-- Upper bound of `x₁`. -/
def x1h : ℚ := piHi * (b.uhi * (1 / 4 - b.vlo / 12))
/-- Lower bound of `x₂ = π u v / 6`. -/
def x2l : ℚ := piLo * (b.ulo * b.vlo / 6)
/-- Upper bound of `x₂`. -/
def x2h : ℚ := piHi * (b.uhi * b.vhi / 6)

/-- Bounds of `z_i = sin x_i`. -/
def z0l : ℚ := sinLo b.x0l
def z0h : ℚ := sinUp b.x0h
def z1l : ℚ := sinLo b.x1l
def z1h : ℚ := sinUp b.x1h
def z2l : ℚ := sinLo b.x2l
def z2h : ℚ := sinUp b.x2h

/-- Bounds of `cos x₁` and `cos x₂`. -/
def c1l : ℚ := cosLo b.x1h
def c1h : ℚ := cosUp b.x1l
def c2l : ℚ := cosLo b.x2h
def c2h : ℚ := cosUp b.x2l

/-- Wall `0`: normal `(-1, 0)`. -/
def wall0 : Wall := ⟨b.z0l, b.z0h, -1, -1, 0, 0⟩
/-- Wall `1`: normal `(sin x₂, cos x₂)`. -/
def wall1 : Wall := ⟨b.z1l, b.z1h, b.z2l, b.z2h, b.c2l, b.c2h⟩
/-- Wall `2`: normal `(sin x₁, -cos x₁)`. -/
def wall2 : Wall := ⟨b.z2l, b.z2h, b.z1l, b.z1h, -b.c1h, -b.c1l⟩

end Box

/-- The radius of a slot (`0` for an empty slot). -/
def slotR : Option Cell → ℚ
  | none => 0
  | some cl => cl.r

/-- The total radius. -/
def Box.R (b : Box) : ℚ := slotR b.s0 + slotR b.s1 + slotR b.s2

/-- `1 - z₀z₁ - z₁z₂ - z₀z₂` at the lower corner of the `z` box. -/
def Box.num (b : Box) : ℚ := 1 - b.z0l * b.z1l - b.z1l * b.z2l - b.z0l * b.z2l

/-! ## The tests -/

/-- The rectangle lies where the enclosures are valid. -/
def rangeOK (b : Box) : Bool :=
  decide (0 ≤ b.ulo) && decide (0 ≤ b.vlo) && decide (b.vhi ≤ 1) &&
  decide (0 ≤ 1 / 2 - b.uhi / 4 - b.uhi * b.vhi / 12) &&
  decide (b.x0h ≤ 3 / 2) && decide (b.x1h ≤ 1) && decide (b.x2h ≤ 1) &&
  decide (0 ≤ b.z0l) && decide (0 ≤ b.z1l) && decide (0 ≤ b.z2l)

/-- Wall test with sign `sg`: the linear form
`sg (-z Y₀ + n₁ Y₁ + n₂ Y₂) - (sinUp r + z cosUp r) N` is nonnegative on the wall's box. -/
def wallOK (cl : Cell) (sg : ℚ) (w : Wall) : Bool :=
  decide (0 ≤ minLin (-sg * cl.y0 - cosUp cl.r * cl.N) w.zl w.zh + minLin (sg * cl.y1) w.al w.ah +
    minLin (sg * cl.y2) w.bl w.bh - sinUp cl.r * cl.N)

/-- Cell test with the wall signs `sg0, sg1, sg2`. -/
def cellOK (b : Box) (sg0 sg1 sg2 : ℚ) (cl : Cell) : Bool :=
  decide (0 < cl.r) && decide (cl.r < 3 / 4) && decide (0 < cl.y0) && decide (0 ≤ cl.N) &&
  decide (cl.y0 ^ 2 + cl.y1 ^ 2 + cl.y2 ^ 2 ≤ cl.N ^ 2) &&
  decide (4033 * ((63 * sinUp cl.r + cosUp cl.r) * cl.N) ^ 2 ≤ 3970 * (63 * cl.y0) ^ 2) &&
  wallOK cl sg0 b.wall0 && wallOK cl sg1 b.wall1 && wallOK cl sg2 b.wall2

/-- Slot test (an empty slot passes). -/
def slotOK (b : Box) (sg0 sg1 sg2 : ℚ) : Option Cell → Bool
  | none => true
  | some cl => cellOK b sg0 sg1 sg2 cl

/-- Total test: `0 < R < 3/2` and `cos (Σ arctan z_i) < sinLo R`. -/
def totalOK (b : Box) : Bool :=
  decide (0 < b.R) && decide (b.R < 3 / 2) && decide (0 ≤ sinLo b.R) &&
  (decide (b.num ≤ 0) ||
    decide (b.num ^ 2 < sinLo b.R ^ 2 * ((1 + b.z0l ^ 2) * (1 + b.z1l ^ 2) * (1 + b.z2l ^ 2))))

/-- The full test of one rectangle. -/
def checkBox (b : Box) : Bool :=
  rangeOK b && slotOK b 1 (-1) (-1) b.s0 && slotOK b (-1) 1 (-1) b.s1 &&
  slotOK b (-1) (-1) 1 b.s2 && totalOK b

end FiveZones.Cert
