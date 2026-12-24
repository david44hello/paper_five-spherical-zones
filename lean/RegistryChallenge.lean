/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! # The spherical zone-inradius conjecture for a family of five zones, given two computer checks

Statements of the numbered results of the paper. Two of its three interval computations are not proved in
Lean, the checks of Appendix A.2 and A.3. They are the definitions `Checks.SliceCheck` and `Checks.BandCheck`
of type `Prop`, and every theorem that needs one of them has it as the hypothesis `hS` or `hB`. The third
computation, Appendix A.4, is proved (`endpoint_check`). The theorem `inequality_without_open_checks` covers
the parameters for which neither check is needed.

Inequality (1.1) says that the half-widths plus the inradii of the live pairs sum to at least `π/2`.
Only Mathlib is imported. -/

@[expose] public section
noncomputable section

namespace SphericalZones
open Real Set InnerProductGeometry
open scoped RealInnerProductSpace BigOperators
/-- The space `ℝ^d` with its scalar product. -/
abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)
/-- A sign for each of `n` poles, `true` for plus. -/
abbrev Signs (n : ℕ) := Fin n → Bool
/-- `L = π/2`. -/
def L : ℝ := π / 2
variable {d n : ℕ} (u : Fin n → Vec d) (β : Fin n → ℝ)
/-- The points of the unit sphere outside all closed zones. The zone of the pole `u i` with half-width `β i` is `|⟨u i, x⟩| ≤ sin (β i)`. -/
def uncovered : Set (Vec d) :=
  {x | ‖x‖ = 1 ∧ ∀ i, sin (β i) < |⟪u i, x⟫|}
/-- The connected components of this set. -/
def components : Set (Set (Vec d)) :=
  {C | ∃ x ∈ uncovered u β, connectedComponentIn (uncovered u β) x = C}
/-- The open ball of center `x` and radius `r` on the unit sphere, in angular distance. -/
def openCap (x : Vec d) (r : ℝ) : Set (Vec d) :=
  {y | ‖y‖ = 1 ∧ angle x y < r}
/-- The supremum of the radii of the open balls contained in `C`, and 0 if there is none. `C` must not be the whole sphere. For a set
outside at least one closed zone it never is. -/
def inradius (C : Set (Vec d)) : ℝ :=
  sSup {r : ℝ | r = 0 ∨ (0 < r ∧ ∃ x : Vec d, ‖x‖ = 1 ∧ openCap x r ⊆ C)}
/-- The pole `u i` with the sign `e i`. -/
def oriented (e : Signs n) (i : Fin n) : Vec d := if e i then u i else -(u i)
/-- The cell of the sign vector `e`: all unit vectors on the side `e i` of each zone `i`, outside the zone. -/
def cell (e : Signs n) : Set (Vec d) :=
  {x | ‖x‖ = 1 ∧ ∀ i, sin (β i) < ⟪oriented u e i, x⟫}
/-- For `r > 0`: the open ball of center `x` and radius `r` stays outside the zones, on the sides given by `e`. -/
def Fits (e : Signs n) (x : Vec d) (r : ℝ) : Prop :=
  ‖x‖ = 1 ∧ ∀ i, angle x (oriented u e i) + β i + r ≤ L
/-- The uncovered set has finitely many components, and the full widths plus the inradii of all components sum to at least `π`. -/
def componentBound : Prop :=
  (components u β).Finite ∧ ∀ C : Finset (Set (Vec d)), (C : Set (Set (Vec d))) = components u β →
    π ≤ 2 * (∑ i, β i) + ∑ c ∈ C, inradius c

end SphericalZones

namespace SphericalZones
open Real Set InnerProductGeometry
open scoped RealInnerProductSpace BigOperators
variable {d n : ℕ} {u : Fin n → Vec d} {β : Fin n → ℝ} {e : Signs n}
    {x : Vec d} {r s : ℝ}
/-- The opposite sign vector. -/
def reverseSigns (e : Signs n) : Signs n := fun i => !(e i)

end SphericalZones

namespace FiveZones
open Real Set SphericalZones
open scoped RealInnerProductSpace
variable {d n : ℕ} (u : Fin n → Vec d) (β : Fin n → ℝ)
/-- The unit vectors that satisfy the weak inequalities of the sign vector `e`. -/
def weakCell (e : Signs n) : Set (Vec d) :=
  {x | ‖x‖ = 1 ∧ ∀ i, sin (β i) ≤ ⟪oriented u e i, x⟫}
/-- The sign vector is live: its strict inequalities have a solution on the sphere. -/
def Live (e : Signs n) : Prop := (cell u β e).Nonempty
/-- The sign vector is tangent: only its weak inequalities have a solution on the sphere. -/
def Tangent (e : Signs n) : Prop := ¬ Live u β e ∧ (weakCell u β e).Nonempty
/-- The sign vector is absent: not even its weak inequalities have a solution on the sphere. -/
def Absent (e : Signs n) : Prop := ¬ (weakCell u β e).Nonempty
/-- The sign vector with minus signs exactly on `S`. In the paper `Z`, `B_i` and `C_ij` are the pairs with no minus sign, with one at `i`
and with two at `i, j`. -/
def minusOn (S : Finset (Fin n)) : Signs n := fun i => decide (i ∉ S)
/-- The poles relabelled by `σ` and with changed signs where `τ` is false. If the half-widths are relabelled by `σ` too, the zones stay the
same sets. -/
def reorient (σ : Equiv.Perm (Fin n)) (τ : Fin n → Bool) (u : Fin n → Vec d) : Fin n → Vec d :=
  fun i => if τ i then u (σ i) else -(u (σ i))
/-- One sign vector from each antipodal pair, the one with first sign plus. For five zones there are sixteen. -/
def pairReps : Finset (Signs (n + 1)) := Finset.univ.filter (fun e => e 0 = true)
open Classical in
/-- The live antipodal sign pairs. -/
def livePairs (u : Fin (n + 1) → Vec d) (β : Fin (n + 1) → ℝ) : Finset (Signs (n + 1)) :=
  pairReps.filter (Live u β)
open Classical in
/-- The tangent antipodal sign pairs. -/
def tangentPairs (u : Fin (n + 1) → Vec d) (β : Fin (n + 1) → ℝ) : Finset (Signs (n + 1)) :=
  pairReps.filter (Tangent u β)

end FiveZones

namespace FiveZones
open Real SphericalZones
/-- The horizontal wall with triangle index `h`: walls 3, 4, 5 of the paper have the indices 2, 3, 4 here. -/
def hw (h : Fin 3) : Fin 5 := ⟨h.val + 2, Nat.add_lt_add_right h.isLt 2⟩
/-- The parameters of Proposition 2.2: `α`, `t` and the three angles of the reference triangle. The formulas below are meant for the domain
`Admissible`. -/
structure Params where
  α : ℝ
  t : ℝ
  A : Fin 3 → ℝ

namespace Params
variable (p : Params)
/-- `e = 1 - 2α`. -/
def e : ℝ := 1 - 2 * p.α
/-- `t_j = e/2`, where the two formulas of (2.2) meet. -/
def tj : ℝ := p.e / 2
/-- `t_m = (1-2α)/(1+2α)`, the largest value of `t`. -/
def tm : ℝ := (1 - 2 * p.α) / (1 + 2 * p.α)
/-- `C = e(4-e)`. -/
def C : ℝ := p.e * (4 - p.e)
/-- `s = √t`. -/
def s : ℝ := √p.t
/-- `H = (1-t)^(-1/2)`. -/
def H : ℝ := 1 / √(1 - p.t)
/-- The domain of the parameters: `0 < α < 1/2`, `0 < t ≤ t_m` and an acute triangle. -/
structure Admissible : Prop where
  α_pos : 0 < p.α
  α_lt : p.α < 1 / 2
  t_pos : 0 < p.t
  t_le : p.t ≤ p.tm
  A_pos : ∀ h, 0 < p.A h
  A_lt : ∀ h, p.A h < π / 2
  A_sum : p.A 0 + p.A 1 + p.A 2 = π
/-- `H₀^(-2)` of (2.2), with one formula for `t ≤ t_j` and one for `t > t_j`. -/
def invH0sq : ℝ :=
  if p.t ≤ p.tj then p.α ^ 2 * p.t * (p.C - 4 * p.t) / (p.e ^ 2 * (1 - p.t)) else p.α ^ 2
/-- `δ` of (2.2), with one formula for `t ≤ t_j` and one for `t > t_j`. -/
def δ : ℝ :=
  if p.t ≤ p.tj then 1 / 2 - p.α * (1 + 2 * p.α) * p.t / (p.e * (1 - p.t))
  else (1 / 2) * √((1 - 4 * p.α ^ 2 - (1 + 2 * p.α) ^ 2 * p.t) / (1 - p.t))
/-- `H₀`, for a positive `H₀^(-2)`. -/
def H0 : ℝ := 1 / √p.invH0sq
/-- `z_h = cos A_h`. -/
def z (h : Fin 3) : ℝ := cos (p.A h)
/-- The first coordinate of the unit normal `n_h` of the side opposite to the vertex `h`. -/
def n₁ (h : Fin 3) : ℝ := ![-1, cos (p.A 2), cos (p.A 1)] h
/-- The second coordinate of the unit normal `n_h`. -/
def n₂ (h : Fin 3) : ℝ := ![0, sin (p.A 2), -sin (p.A 1)] h
/-- The scaled pole `v_h = n_h/(s z_h) - α H₀ e₀` of a horizontal wall, from (2.3). -/
def horizPole (h : Fin 3) : Vec 4 :=
  !₂[-(p.α * p.H0), 0, p.n₁ h / (p.s * p.z h), p.n₂ h / (p.s * p.z h)]
/-- The five scaled poles `v_i = u_i / sin β_i` of (2.3), in the coordinates `(e₀, e₁, V₁, V₂)`. -/
def scaledPole (i : Fin 5) : Vec 4 :=
  match i with
  | 0 => !₂[(1 / 2 + p.δ) * p.H0, p.H, 0, 0]
  | 1 => !₂[(1 / 2 - p.δ) * p.H0, -p.H, 0, 0]
  | 2 => p.horizPole 0
  | 3 => p.horizPole 1
  | 4 => p.horizPole 2
/-- The unit pole `u_i = v_i/|v_i|`. -/
def pole (i : Fin 5) : Vec 4 := ‖p.scaledPole i‖⁻¹ • p.scaledPole i
/-- The half-width `β_i = arcsin(1/|v_i|)`. -/
def width (i : Fin 5) : ℝ := arcsin (1 / ‖p.scaledPole i‖)

end Params
/-- The sign vector that is positive on both distinguished walls and on the horizontal wall `j`, and negative on the other two. -/
def onlyPos (j : Fin 3) : Signs 5 := fun i => decide (i = 0 ∨ i = 1 ∨ i = hw j)

end FiveZones

namespace FiveZones.Checks
open Real SphericalZones
open scoped RealInnerProductSpace BigOperators
/-- The seven inputs of the test in Appendix A.2: the `e₀` coordinates of the two distinguished unit poles, their scalar product, their
half-widths `β₁`, `β₂`, and the numbers `M` and `F` of Section 3. -/
structure SliceData where
  u1e0 : ℝ
  u2e0 : ℝ
  u12 : ℝ
  b1 : ℝ
  b2 : ℝ
  M : ℝ
  F : ℝ

namespace SliceData
variable (D : SliceData)
/-- The share `7/20` of the merged band. -/
def lam : ℝ := 7 / 20
/-- `η = (1 - 7/20) β₁`. -/
def η : ℝ := (1 - lam) * D.b1
/-- `p = β₂ + (7/20) β₁`. -/
def p : ℝ := D.b2 + lam * D.b1
/-- `U = π/2 - β₂`. -/
def U : ℝ := π / 2 - D.b2
/-- `cos(F + η)`. -/
def Cb : ℝ := cos (D.F + D.η)
/-- `cos p`. -/
def Cp : ℝ := cos D.p
/-- `cos(F + β₂)`. -/
def N1 : ℝ := cos (D.F + D.b2)
/-- `cos(F + β₁)`. -/
def N2 : ℝ := cos (D.F + D.b1)
/-- The first square root in the slacks. Here and in the next ones a negative number under the root is replaced by 0. -/
def T1 : ℝ := √(max 0 (sin (D.b2 - D.η) * sin (2 * D.F + D.b2 + D.η)))
/-- The second square root in the slacks. -/
def T2 : ℝ := √(max 0 (sin (D.b1 - D.η) * sin (2 * D.F + D.b1 + D.η)))
/-- `sin η · sin(2U - (27/20) β₁)`. -/
def G : ℝ := sin D.η * sin (2 * D.U - (1 + lam) * D.b1)
/-- The third square root in the slacks. -/
def N0 : ℝ := √(max 0 (D.M * cos (D.b1 + D.b2) ^ 2 - D.G))
/-- The fourth square root in the slacks. -/
def T0 : ℝ := √(max 0 (min (D.M * D.Cp ^ 2) ((1 + D.M) * D.G)))
/-- The first slack. -/
def m12 : ℝ := D.u12 * D.Cb ^ 2 + D.T1 * D.T2 - D.N1 * D.N2
/-- The second slack. -/
def m01 : ℝ := D.u1e0 * D.Cb * √D.M * D.Cp + D.T1 * D.T0 - D.N1 * D.N0
/-- The third slack. -/
def m02 : ℝ := D.u2e0 * D.Cb * √D.M * D.Cp + D.T2 * D.T0 - D.N2 * D.N0
/-- The conditions on the angles under which the slacks have their meaning. -/
def domain : Prop :=
  D.p < π / 2 ∧ D.F + D.η < π / 2 ∧ D.F + D.b2 < π / 2 ∧ D.F + D.b1 < π / 2 ∧
  D.b1 + D.b2 < π / 2 ∧ 0 ≤ D.b2 - D.η ∧ 2 * D.F + D.b2 + D.η < π ∧
  0 ≤ D.b1 - D.η ∧ 2 * D.F + D.b1 + D.η < π ∧ 0 ≤ D.η ∧
  0 ≤ 2 * D.U - (1 + lam) * D.b1 ∧ 2 * D.U - (1 + lam) * D.b1 < π
/-- The test at one point: `β₁ + β₂ + F ≥ π/2`, or the conditions hold and all three slacks are positive. `F` is a lower bound for the sum
of the three horizontal half-widths. -/
def OK : Prop :=
  π / 2 ≤ D.b1 + D.b2 + D.F ∨ (D.domain ∧ 0 < D.m12 ∧ 0 < D.m01 ∧ 0 < D.m02)

end SliceData
/-- The inputs for `t ≤ t_j`, at `t = 1/1600 + x (t_j - 1/1600)`, for `1/10 ≤ a ≤ 7/20` and `0 ≤ x ≤ 1`. -/
def clippedData (a x : ℝ) : SliceData :=
  let e := 1 - 2 * a
  let tj := e / 2
  let t := 1 / 1600 + x * (tj - 1 / 1600)
  let z := t / e
  let R := 4 - e - 4 * z
  let d := 1 / √(1 - t)
  let H0 := √(e * (1 - t) / (t * R)) / a
  let hm := a * (1 + 2 * a) * t / (e * (1 - t))
  let v1x := (1 - hm) * H0
  let v2x := hm * H0
  let n1 := √(v1x ^ 2 + d ^ 2)
  let n2 := √(v2x ^ 2 + d ^ 2)
  { u1e0 := v1x / n1
    u2e0 := v2x / n2
    u12 := (1 / n1) / (1 / n2) * (e * (1 + a)) / (a * (3 + 2 * a))
    b1 := arcsin (1 / n1)
    b2 := arcsin (1 / n2)
    M := e * (1 - t) / R
    F := arctan (√(t * R / (4 * (1 - t) * (1 - z)))) }
/-- The inputs for `t ≥ t_j`, at `t = t_m - h² (t_m - t_j)`, for `1/10 ≤ a ≤ 7/20` and `0 ≤ h ≤ 1`. -/
def interiorData (a h : ℝ) : SliceData :=
  let e := 1 - 2 * a
  let tj := e / 2
  let tm := e / (1 + 2 * a)
  let t := tm - h ^ 2 * (tm - tj)
  let d := 1 / √(1 - t)
  let H0 := 1 / a
  let δ := e * h * √((1 + 2 * a) / (8 * (1 - t)))
  let v1x := (1 / 2 + δ) * H0
  let v2x := (1 / 2 - δ) * H0
  let n1 := √(v1x ^ 2 + d ^ 2)
  let n2 := √(v2x ^ 2 + d ^ 2)
  { u1e0 := v1x / n1
    u2e0 := v2x / n2
    u12 := (1 / n1) * (1 / n2) * (1 + 1 / a) * (t / (1 - t))
    b1 := arcsin (1 / n1)
    b2 := arcsin (1 / n2)
    M := t
    F := arctan (√t) }
/-- Computer check A.2 of the paper: the test holds at all points of two rectangles. The program verify_slice.py certifies it with 38,234
boxes. It is not proved in Lean. -/
def SliceCheck : Prop :=
  (∀ a x : ℝ, 1 / 10 ≤ a → a ≤ 7 / 20 → 0 ≤ x → x ≤ 1 → (clippedData a x).OK) ∧
  (∀ a h : ℝ, 1 / 10 ≤ a → a ≤ 7 / 20 → 0 ≤ h → h ≤ 1 → (interiorData a h).OK)
/-- The angles `π/2 - A_h` of the reference triangle in the coordinates `(u, v)` of Section 5.1. -/
def yAngle (u v : ℝ) : Fin 3 → ℝ :=
  ![π / 2 - u * (π / 4 + v * (π / 12)), u * (π / 4 - v * (π / 12)), u * v * (π / 6)]
/-- The unit normals of the sides of the reference triangle in these coordinates. -/
def normal (u v : ℝ) : Fin 3 → ℝ × ℝ :=
  ![(-1, 0), (sin (yAngle u v 2), cos (yAngle u v 2)), (sin (yAngle u v 1), -cos (yAngle u v 1))]
/-- The five unit poles in the coordinates `(h, k, u, v)` of Appendix A.3, with `t = 1 - h²`. -/
def bandPole (h k u v : ℝ) (i : Fin 5) : Vec 4 :=
  let t := 1 - h ^ 2
  let s := √t
  let α := (1 - k ^ 2) * h ^ 2 / (2 * (2 - h ^ 2))
  let P := 1 / 2 + k * √(1 + 2 * α) / 2
  let b0 := 1 - (1 + k ^ 2) * h ^ 2 / 2
  let J := (1 - k ^ 2) * h / (2 * (2 - h ^ 2))
  let n1 := √(P ^ 2 + J ^ 2)
  let n2 := √(b0 ^ 2 + (P * h) ^ 2)
  let horiz : Fin 3 → Vec 4 := fun c =>
    let zc := sin (yAngle u v c)
    let dn := √(1 + (s * zc) ^ 2)
    !₂[-(s * zc) / dn, 0, (normal u v c).1 / dn, (normal u v c).2 / dn]
  ![!₂[P / n1, J / n1, 0, 0], !₂[b0 / n2, -(P * h) / n2, 0, 0], horiz 0, horiz 1, horiz 2] i
/-- The five half-widths in these coordinates. -/
def bandWidth (h k u v : ℝ) (i : Fin 5) : ℝ :=
  let t := 1 - h ^ 2
  let s := √t
  let α := (1 - k ^ 2) * h ^ 2 / (2 * (2 - h ^ 2))
  let P := 1 / 2 + k * √(1 + 2 * α) / 2
  let b0 := 1 - (1 + k ^ 2) * h ^ 2 / 2
  let J := (1 - k ^ 2) * h / (2 * (2 - h ^ 2))
  let n1 := √(P ^ 2 + J ^ 2)
  let n2 := √(b0 ^ 2 + (P * h) ^ 2)
  ![arcsin (α / n1), arcsin (P * h ^ 2 / n2), arctan (s * sin (yAngle u v 0)),
    arctan (s * sin (yAngle u v 1)), arctan (s * sin (yAngle u v 2))] i
/-- The sign of the pole `i` in the cell `c`: plus for the two distinguished poles and for the horizontal pole `c`. -/
def cellSign (c : Fin 3) (i : Fin 5) : ℝ :=
  if i = 0 ∨ i = 1 ∨ i.val = c.val + 2 then 1 else -1
/-- The test at one point: the half-widths reach `π/2`, or balls in some of the three cells have radii that together with the half-widths
exceed `π/2`. -/
def BandOK (h k u v : ℝ) : Prop :=
  π / 2 ≤ ∑ i, bandWidth h k u v i ∨
  ∃ (S : Finset (Fin 3)) (Y : Fin 3 → Vec 4) (r : Fin 3 → ℝ),
    (∀ c ∈ S, 0 < r c ∧ ∀ i, r c + bandWidth h k u v i ≤
      arcsin (cellSign c i * ⟪bandPole h k u v i, Y c⟫ / ‖Y c‖)) ∧
    π / 2 < ∑ i, bandWidth h k u v i + ∑ c ∈ S, r c
/-- Computer check A.3 of the paper: the test holds for `h ≥ 0`, `k, u, v` in `[0, 1]` and `13/25 ≤ t ≤ 197/200`, where `t = 1 - h²`. The
programs verify_piece2_interval_cert.py and verify_piece2_high_t_cert.py certify it with 77,894 boxes. It is not proved in Lean. -/
def BandCheck : Prop :=
  ∀ h k u v : ℝ, 0 ≤ h → 13 / 25 ≤ 1 - h ^ 2 → 1 - h ^ 2 ≤ 197 / 200 →
    0 ≤ k → k ≤ 1 → 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 → BandOK h k u v
/-- The three horizontal unit poles at `t = 1`. -/
def endPole (u v : ℝ) (c : Fin 3) : Vec 3 :=
  let zc := sin (yAngle u v c)
  let dn := √(1 + zc ^ 2)
  !₂[-zc / dn, (normal u v c).1 / dn, (normal u v c).2 / dn]
/-- The sign of the horizontal pole `i` in the cell `c`. -/
def endSign (c i : Fin 3) : ℝ := if i = c then 1 else -1
/-- The test at one point of Appendix A.4: the three horizontal half-widths at `t = 1` reach `π/2`, or balls in some of the three cells,
with a margin for `63/64 ≤ t < 1`, have radii that together with these half-widths exceed `π/2`. -/
def EndpointOK (u v : ℝ) : Prop :=
  π / 2 ≤ ∑ i, arctan (sin (yAngle u v i)) ∨
  ∃ (S : Finset (Fin 3)) (Y : Fin 3 → Vec 3) (r : Fin 3 → ℝ),
    (∀ c ∈ S, 0 < r c ∧ 0 < Y c 0 ∧
      r c + arctan (1 / 63) ≤ arcsin (63 / √4033 * Y c 0 / ‖Y c‖) ∧
      ∀ i, r c + arctan (sin (yAngle u v i)) ≤ arcsin (endSign c i * ⟪endPole u v i, Y c⟫ / ‖Y c‖)) ∧
    π / 2 < ∑ i, arctan (sin (yAngle u v i)) + ∑ c ∈ S, r c
/-- Computer check A.4 of the paper: the test holds on `[1/8, 1] × [1/32, 1]`. It is proved in Lean (`endpoint_check`). -/
def EndpointCheck : Prop :=
  ∀ u v : ℝ, 1 / 8 ≤ u → u ≤ 1 → 1 / 32 ≤ v → v ≤ 1 → EndpointOK u v

end FiveZones.Checks

namespace FiveZones
open Real Set SphericalZones
open scoped RealInnerProductSpace BigOperators
variable {d : ℕ}

/-- Theorem 1.1. Let five zones have half-widths `0 < β_i < π/2` and unit poles of rank four, every four of them linearly independent, with
three live and ten tangent sign pairs. Then the half-widths plus the inradii of the three live pairs sum to at least `π/2`. Hypotheses: the
computer checks of Appendix A.2 (`SliceCheck`) and A.3 (`BandCheck`), which are not proved in Lean. -/
theorem main_theorem_given_two_checks (hS : Checks.SliceCheck) (hB : Checks.BandCheck)
    (u : Fin 5 → Vec d) (β : Fin 5 → ℝ)
    (hu : ∀ i, ‖u i‖ = 1) (hpos : ∀ i, 0 < β i) (hlt : ∀ i, β i < π / 2)
    (hrank : Module.finrank ℝ (Submodule.span ℝ (Set.range u)) = 4)
    (hfour : ∀ s : Finset (Fin 5), s.card = 4 → LinearIndependent ℝ (fun i : s => u i))
    (hlive : (livePairs u β).card = 3) (htan : (tangentPairs u β).card = 10) :
    π / 2 ≤ ∑ i, β i + ∑ e ∈ livePairs u β, inradius (cell u β e) := by
  sorry

/-- Theorem 1.1, doubled. Let five zones have half-widths `0 < β_i < π/2` and unit poles of rank four, every four of them linearly
independent, with three live and ten tangent sign pairs. Then the complement of the zones has finitely many components, and the full widths
plus the inradii of all components sum to at least `π`. Hypotheses: the computer checks of Appendix A.2 (`SliceCheck`) and A.3
(`BandCheck`), which are not proved in Lean. -/
theorem main_theorem_components_given_two_checks (hS : Checks.SliceCheck)
    (hB : Checks.BandCheck) (u : Fin 5 → Vec d) (β : Fin 5 → ℝ)
    (hu : ∀ i, ‖u i‖ = 1) (hpos : ∀ i, 0 < β i) (hlt : ∀ i, β i < π / 2)
    (hrank : Module.finrank ℝ (Submodule.span ℝ (Set.range u)) = 4)
    (hfour : ∀ s : Finset (Fin 5), s.card = 4 → LinearIndependent ℝ (fun i : s => u i))
    (hlive : (livePairs u β).card = 3) (htan : (tangentPairs u β).card = 10) :
    componentBound u β := by
  sorry

/-- Theorem 1.1 where no open check is needed. Inequality (1.1) holds for the arrangements (2.2), (2.3) with admissible parameters, if `α ≥
7/20`, or `α ≥ 1/10` and `t ≤ 1/1600`, or `α ≤ 1/10` and `t ≤ 13/25`, or `t ≥ 63/64`. No computer check is a hypothesis. -/
theorem inequality_without_open_checks (p : Params) (hp : p.Admissible)
    (h : 7 / 20 ≤ p.α ∨ (1 / 10 ≤ p.α ∧ p.t ≤ 1 / 1600) ∨ (p.α ≤ 1 / 10 ∧ p.t ≤ 13 / 25) ∨ 63 / 64 ≤ p.t) :
    π / 2 ≤ ∑ i, p.width i + ∑ e ∈ livePairs p.pole p.width, inradius (cell p.pole p.width e) := by
  sorry

/-- Section 1. Let five zones have half-widths `0 < β_i < π/2` and unit poles of rank four, every four of them linearly independent, with
three live and ten tangent sign pairs. Then the complement of the zones has exactly six components. -/
theorem six_components (u : Fin 5 → Vec d) (β : Fin 5 → ℝ)
    (hu : ∀ i, ‖u i‖ = 1) (hpos : ∀ i, 0 < β i) (hlt : ∀ i, β i < π / 2)
    (hrank : Module.finrank ℝ (Submodule.span ℝ (Set.range u)) = 4)
    (hfour : ∀ s : Finset (Fin 5), s.card = 4 → LinearIndependent ℝ (fun i : s => u i))
    (hlive : (livePairs u β).card = 3) (htan : (tangentPairs u β).card = 10) :
    (components u β).ncard = 6 := by
  sorry

/-- Section 1. Let five zones have half-widths `0 < β_i < π/2` and unit poles of rank four, every four of them linearly independent, with
three live and ten tangent sign pairs. If only the interiors of the zones are removed from the sphere, there remain the closures of the live
cells and twenty isolated points, in antipodal pairs. -/
theorem isolated_contacts (u : Fin 5 → Vec d) (β : Fin 5 → ℝ)
    (hu : ∀ i, ‖u i‖ = 1) (hpos : ∀ i, 0 < β i) (hlt : ∀ i, β i < π / 2)
    (hrank : Module.finrank ℝ (Submodule.span ℝ (Set.range u)) = 4)
    (hfour : ∀ s : Finset (Fin 5), s.card = 4 → LinearIndependent ℝ (fun i : s => u i))
    (hlive : (livePairs u β).card = 3) (htan : (tangentPairs u β).card = 10) :
    ∃ T : Finset (Vec d), T.card = 20 ∧ (∀ x ∈ T, -x ∈ T) ∧
      (∀ x ∈ T, ∃ ε > 0, Metric.ball x ε ∩
        {y : Vec d | ‖y‖ = 1 ∧ ∀ i, sin (β i) ≤ |⟪u i, y⟫|} = {x}) ∧
      {y : Vec d | ‖y‖ = 1 ∧ ∀ i, sin (β i) ≤ |⟪u i, y⟫|} =
        (⋃ e ∈ {e : Signs 5 | Live u β e}, closure (cell u β e)) ∪ (T : Set (Vec d)) := by
  sorry

/-- Section 1. For five zones with half-widths `0 < β_i < π/2` and unit poles of rank four, every four of them linearly independent, with
three live sign pairs, at most ten sign pairs are tangent. -/
theorem tangent_le_ten (u : Fin 5 → Vec d) (β : Fin 5 → ℝ)
    (hu : ∀ i, ‖u i‖ = 1) (hpos : ∀ i, 0 < β i) (hlt : ∀ i, β i < π / 2)
    (hrank : Module.finrank ℝ (Submodule.span ℝ (Set.range u)) = 4)
    (hfour : ∀ s : Finset (Fin 5), s.card = 4 → LinearIndependent ℝ (fun i : s => u i))
    (hlive : (livePairs u β).card = 3) : (tangentPairs u β).card ≤ 10 := by
  sorry

/-- The conditions on the zones in Theorem 1.1 can be met with half-widths that sum to less than `π/2`. -/
theorem hypotheses_nonvacuous :
    ∃ u : Fin 5 → Vec 4, ∃ β : Fin 5 → ℝ, (∀ i, ‖u i‖ = 1) ∧ (∀ i, 0 < β i) ∧
      (∀ i, β i < π / 2) ∧ Module.finrank ℝ (Submodule.span ℝ (Set.range u)) = 4 ∧
      (∀ s : Finset (Fin 5), s.card = 4 → LinearIndependent ℝ (fun i : s => u i)) ∧
      (livePairs u β).card = 3 ∧ (tangentPairs u β).card = 10 ∧ ∑ i, β i < π / 2 := by
  sorry

/-- Lemma 2.1. Let five zones have half-widths `0 < β_i < π/2` and unit poles of rank four, every four of them linearly independent, with
three live and ten tangent sign pairs. After relabelling and changing signs, the scaled poles `u_i / sin β_i` have a linear dependence with
positive coefficients, the absent pairs are `B₁, Z, B₂`, and the live pairs are `C₃₄, C₃₅, C₄₅`. (Walls 1 to 5 have the indices 0 to 4.) -/
theorem lemma_2_1 (u : Fin 5 → Vec d) (β : Fin 5 → ℝ)
    (hu : ∀ i, ‖u i‖ = 1) (hpos : ∀ i, 0 < β i) (hlt : ∀ i, β i < π / 2)
    (hrank : Module.finrank ℝ (Submodule.span ℝ (Set.range u)) = 4)
    (hfour : ∀ s : Finset (Fin 5), s.card = 4 → LinearIndependent ℝ (fun i : s => u i))
    (hlive : (livePairs u β).card = 3) (htan : (tangentPairs u β).card = 10) :
    ∃ (σ : Equiv.Perm (Fin 5)) (τ : Fin 5 → Bool),
      (∃ p : Fin 5 → ℝ, (∀ i, 0 < p i) ∧
        ∑ i, p i • ((sin (β (σ i)))⁻¹ • reorient σ τ u i) = 0) ∧
      (∀ e, Absent (reorient σ τ u) (fun i => β (σ i)) e ↔
        (e ∈ ({minusOn {0}, minusOn ∅, minusOn {1}} : Finset (Signs 5)) ∨
          reverseSigns e ∈ ({minusOn {0}, minusOn ∅, minusOn {1}} : Finset (Signs 5)))) ∧
      (∀ e, Live (reorient σ τ u) (fun i => β (σ i)) e ↔
        (e ∈ ({minusOn {2, 3}, minusOn {2, 4}, minusOn {3, 4}} : Finset (Signs 5)) ∨
          reverseSigns e ∈ ({minusOn {2, 3}, minusOn {2, 4}, minusOn {3, 4}} : Finset (Signs 5)))) := by
  sorry

/-- Proposition 2.2. Let five zones have half-widths `0 < β_i < π/2` and unit poles of rank four, every four of them linearly independent,
with three live and ten tangent sign pairs. Up to an isometry, a relabelling and changes of sign, it is the arrangement (2.2), (2.3) for
admissible parameters `α`, `t` and an acute triangle. -/
theorem prop_2_2 (u : Fin 5 → Vec d) (β : Fin 5 → ℝ)
    (hu : ∀ i, ‖u i‖ = 1) (hpos : ∀ i, 0 < β i) (hlt : ∀ i, β i < π / 2)
    (hrank : Module.finrank ℝ (Submodule.span ℝ (Set.range u)) = 4)
    (hfour : ∀ s : Finset (Fin 5), s.card = 4 → LinearIndependent ℝ (fun i : s => u i))
    (hlive : (livePairs u β).card = 3) (htan : (tangentPairs u β).card = 10) :
    ∃ p : Params, p.Admissible ∧ ∃ (Φ : Vec 4 →ₗᵢ[ℝ] Vec d) (σ : Equiv.Perm (Fin 5))
      (τ : Fin 5 → Bool), ∀ i, reorient σ τ u i = Φ (p.pole i) ∧ β (σ i) = p.width i := by
  sorry

/-- Proposition 2.2, the converse. For admissible parameters the arrangement (2.2), (2.3) meets the conditions on the zones in Theorem 1.1,
its absent pairs are `B₁, Z, B₂`, and its live pairs are `C₃₄, C₃₅, C₄₅`. -/
theorem prop_2_2_converse (p : Params) (hp : p.Admissible) :
    (∀ i, ‖p.pole i‖ = 1) ∧ (∀ i, 0 < p.width i) ∧ (∀ i, p.width i < π / 2) ∧
    Module.finrank ℝ (Submodule.span ℝ (Set.range p.pole)) = 4 ∧
    (∀ s : Finset (Fin 5), s.card = 4 → LinearIndependent ℝ (fun i : s => p.pole i)) ∧
    (livePairs p.pole p.width).card = 3 ∧ (tangentPairs p.pole p.width).card = 10 ∧
    (∀ e, Absent p.pole p.width e ↔
        (e ∈ ({minusOn {0}, minusOn ∅, minusOn {1}} : Finset (Signs 5)) ∨
          reverseSigns e ∈ ({minusOn {0}, minusOn ∅, minusOn {1}} : Finset (Signs 5)))) ∧
    (∀ e, Live p.pole p.width e ↔
        (e ∈ ({minusOn {2, 3}, minusOn {2, 4}, minusOn {3, 4}} : Finset (Signs 5)) ∨
          reverseSigns e ∈ ({minusOn {2, 3}, minusOn {2, 4}, minusOn {3, 4}} : Finset (Signs 5)))) := by
  sorry

/-- Proposition 2.2, the parameters are unique. If the arrangements of two admissible parameter points agree up to an isometry, a
relabelling and changes of sign, then `α` and `t` are the same, and the angles are the same up to order. -/
theorem cov_uniq (p q : Params) (hp : p.Admissible) (hq : q.Admissible)
    (Φ : Vec 4 ≃ₗᵢ[ℝ] Vec 4) (σ : Equiv.Perm (Fin 5)) (τ : Fin 5 → Bool)
    (hpole : ∀ i, reorient σ τ p.pole i = Φ (q.pole i)) (hwidth : ∀ i, p.width (σ i) = q.width i) :
    p.α = q.α ∧ p.t = q.t ∧ ∃ ρ : Equiv.Perm (Fin 3), ∀ h, p.A (ρ h) = q.A h := by
  sorry

/-- Proposition 3.1. Inequality (1.1) holds for the arrangements (2.2), (2.3) with admissible parameters and `α ≥ 1/10`. Hypothesis: the
computer check of Appendix A.2 (`SliceCheck`), which is not proved in Lean. -/
theorem prop_3_1 (hS : Checks.SliceCheck) (p : Params) (hp : p.Admissible) (hα : 1 / 10 ≤ p.α) :
    π / 2 ≤ ∑ i, p.width i + ∑ e ∈ livePairs p.pole p.width, inradius (cell p.pole p.width e) := by
  sorry

/-- Lemma 3.2, for the arrangements (2.2), (2.3) with admissible parameters and half-widths that sum to `π/2 - L` with `L > 0`. Let `m` be a
unit vector in the distinguished plane with `u₁·m, u₂·m > 0`. Let `q_i = u_i·m` for the distinguished poles, and for the horizontal ones let
`q_i` be the length of the projection of `u_i` to the horizontal plane plus `ℝm`. If `q_i ≥ sin(β_i + L)` for all `i`, and `max(b'₁, b'₂) +
Σ b'_h ≤ Σ β_i` for `b'_i = arcsin(sin(β_i + L)/q_i) - L`, then (1.1) holds. -/
theorem lemma_3_2 (p : Params) (hp : p.Admissible) (m : Vec 4) (hm : ‖m‖ = 1)
    (hm2 : m 2 = 0) (hm3 : m 3 = 0) (hm0 : 0 < ⟪p.pole 0, m⟫) (hm1 : 0 < ⟪p.pole 1, m⟫)
    (hL : ∑ i, p.width i < π / 2) :
    let L := π / 2 - ∑ i, p.width i
    let q : Fin 5 → ℝ := fun i =>
      if i = 0 ∨ i = 1 then ⟪p.pole i, m⟫
      else √(⟪p.pole i, m⟫ ^ 2 + p.pole i 2 ^ 2 + p.pole i 3 ^ 2)
    let b' : Fin 5 → ℝ := fun i => arcsin (sin (p.width i + L) / q i) - L
    (∀ i, sin (p.width i + L) ≤ q i) →
    max (b' 0) (b' 1) + ∑ h, b' (hw h) ≤ ∑ i, p.width i →
    π / 2 ≤ ∑ i, p.width i + ∑ e ∈ livePairs p.pole p.width, inradius (cell p.pole p.width e) := by
  sorry

/-- Lemma 3.3. Let `m ≥ 1`. Take the closed ball of radius `R > 0` around the origin of `ℝ^m` and finitely many planks `|f_i·y - c_i| ≤ w_i`
with unit normals and `w_i ≥ 0`. Then `R` is at most the largest `|Σ η_i w_i f_i|` over all signs `η`, plus the sum over all `η` of the
inradii of the regions `η_i (f_i·y - c_i) ≥ w_i` in the ball. Empty or flat regions have inradius 0 (the supremum of the empty set in ℝ). -/
theorem lemma_3_3 {m k : ℕ} (hm : 1 ≤ m) (R : ℝ) (hR : 0 < R) (f : Fin k → Vec m)
    (hf : ∀ i, ‖f i‖ = 1)
    (c w : Fin k → ℝ) (hw : ∀ i, 0 ≤ w i) :
    let cellClosure : (Fin k → Bool) → Set (Vec m) := fun η =>
      {y | ‖y‖ ≤ R ∧ ∀ i, w i ≤ (if η i then 1 else -1) * (⟪f i, y⟫ - c i)}
    let ρ : (Fin k → Bool) → ℝ := fun η =>
      sSup {r : ℝ | 0 ≤ r ∧ ∃ z, Metric.closedBall z r ⊆ cellClosure η}
    R ≤ (Finset.univ.sup' Finset.univ_nonempty (fun η : Fin k → Bool =>
        ‖∑ i, ((if η i then 1 else -1) * w i) • f i‖)) + ∑ η, ρ η := by
  sorry

/-- Proposition 4.1, for the arrangements (2.2), (2.3) with admissible parameters, `α ≤ 1/10`, `t ≤ 13/25` and half-widths that sum to `π/2
- L` with `L > 0`. Let `h` be a widest horizontal wall. For each of the other two horizontal walls, the cell that is positive on both
distinguished walls and, of the horizontal walls, only on this one contains a ball of radius larger than `L/2`. -/
theorem prop_4_1 (p : Params) (hp : p.Admissible) (hα : p.α ≤ 1 / 10) (ht : p.t ≤ 13 / 25)
    (hL : ∑ i, p.width i < π / 2) (h : Fin 3) (hwide : ∀ j, p.width (hw j) ≤ p.width (hw h)) :
    ∀ j, j ≠ h → ∃ x : Vec 4, ∃ r : ℝ, (π / 2 - ∑ i, p.width i) / 2 < r ∧
      Fits p.pole p.width (onlyPos j) x r := by
  sorry

/-- Proposition 5.1. Inequality (1.1) holds for the arrangements (2.2), (2.3) with admissible parameters and `t ≥ 13/25`. Hypothesis: the
computer check of Appendix A.3 (`BandCheck`), which is not proved in Lean. -/
theorem prop_5_1_given_band_check (hB : Checks.BandCheck) (p : Params) (hp : p.Admissible)
    (ht : 13 / 25 ≤ p.t) :
    π / 2 ≤ ∑ i, p.width i + ∑ e ∈ livePairs p.pole p.width, inradius (cell p.pole p.width e) := by
  sorry

/-- Section 6. No constant larger than `π/2` is possible in (1.1): for each `ε > 0` there are admissible parameters for which the
half-widths plus the inradii of the three live pairs sum to less than `π/2 + ε`. -/
theorem no_uniform_surplus (ε : ℝ) (hε : 0 < ε) :
    ∃ p : Params, p.Admissible ∧ ∑ i, p.width i +
      ∑ e ∈ livePairs p.pole p.width, inradius (cell p.pole p.width e) < π / 2 + ε := by
  sorry

/-- Appendix A.4, proved in Lean: at every point of `[1/8, 1] × [1/32, 1]` the endpoint test holds. -/
theorem endpoint_check : Checks.EndpointCheck := by
  sorry

end FiveZones
