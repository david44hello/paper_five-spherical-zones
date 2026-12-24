/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Defs
public import FiveZones.Family
public import FiveZones.Checks
public import SphericalZones.Definitions
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import FiveZones.Coverage.Programs
public import FiveZones.Coverage.Interp
public import FiveZones.Coverage.Seq.Final
public import FiveZones.Coverage.Uniq.Final
public import FiveZones.Coverage.Sec.Dual
public import FiveZones.Coverage.Sec.Alpha
public import FiveZones.Coverage.Sec.Contact
public import FiveZones.Coverage.Sec.Main
public import FiveZones.Coverage.Sec3.Ratio
public import FiveZones.Coverage.Sec3.W31
public import FiveZones.Coverage.Sec3.Family
public import FiveZones.Coverage.Triangle.Vertex
public import FiveZones.Coverage.Triangle.Conv
public import FiveZones.Coverage.Triangle.Tenth
public import FiveZones.Coverage.EqD.Setup
public import FiveZones.Coverage.EqD.Deficit
public import FiveZones.Coverage.EqD.Y
public import FiveZones.Coverage.EqD.Tests
public import FiveZones.Coverage.EqD.Upper
public import FiveZones.Coverage.EqD.Comparisons
public import FiveZones.Coverage.Cap.Cap
public import FiveZones.Coverage.Cap.Reduction
public import FiveZones.Coverage.Cap.Cara
public import FiveZones.Coverage.Cap.Dir
public import FiveZones.Coverage.Disc.Lim6
public import FiveZones.Coverage.Disc.Oq
public import FiveZones.Coverage.Disc.Lim1
public import FiveZones.Coverage.Disc.Circ
public import FiveZones.Coverage.EqA.Eq41
public import FiveZones.Coverage.EqA.Point
public import FiveZones.Coverage.EqA.Interp
public import FiveZones.Coverage.EqA.Junction
public import FiveZones.Coverage.Intro.Iso
public import FiveZones.Coverage.Intro.OneZone
public import FiveZones.Coverage.Intro.Tri
public import FiveZones.Coverage.Intro.Proj
public import FiveZones.Coverage.Intro.Orth
public import FiveZones.Coverage.Intro.Graph
public import FiveZones.Coverage.Intro.EndCirc
public import FiveZones.Coverage.Sec5.UV
public import FiveZones.Coverage.Sec5.LensRadius
public import FiveZones.Coverage.Sec5.LensFamily
public import FiveZones.Coverage.Sec5.TanB
public import FiveZones.Coverage.Sec5.TanBTo
public import FiveZones.Coverage.Sec5.CollarCov
public import FiveZones.Coverage.EqB.RowF
public import FiveZones.Coverage.EqB.Basic
public import FiveZones.Coverage.EqB.PS2
public import FiveZones.Coverage.EqB.S2Upper
public import FiveZones.Coverage.EqB.Comparisons
public import FiveZones.Coverage.EqC.Rows
public import FiveZones.Coverage.EqC.Root
public import FiveZones.Coverage.EqC.S4
public import FiveZones.Coverage.EqC.Arctan
public import FiveZones.Coverage.EqC.Horiz
public import FiveZones.Coverage.EqC.VDeriv
public import FiveZones.Coverage.Table2.Rows

/-! # Coverage links: the printed claims of the paper that the rows of `Statements` do not state

One theorem per printed claim (or per tight group of claims), named `cov_<link>`. These are exact
statements for audit, each proved in a module under `FiveZones/Coverage`. The claim map `CLAIM_MAP.tsv` gives the
paper lines of every statement.

Conventions are those of `Statements`: paper walls 1, 2 are indices `0, 1`, the horizontal walls
are `hw h`; coordinates of `Vec 4` are `(e₀, e₁, V₁, V₂)`. The reversed sign of `e` is written
`fun i => !(e i)`.

The comments leave out the standing range of their section. Section 3.1: `α ≥ 7/20`. Section 3.4:
`1/10 ≤ α ≤ 7/20` and `t ≤ 1/1600`. Section 4: `α ≤ 1/10` and `t ≤ 13/25`, with `t ≤ t_j` in
Section 4.2 on the clipped branch, `t_j ≤ t ≤ 1/2` in Section 4.3 and `1/2 ≤ t ≤ 13/25` in
Section 4.4. Sections 5.2 to 5.5: `t ≥ 63/64`. In Section 4 the variables `α`, `E`, `s` and `y` of a
scalar statement run over the matching intervals. -/

@[expose] public section
noncomputable section
namespace FiveZones

open Real Set SphericalZones
open scoped RealInnerProductSpace BigOperators

variable {d : ℕ}

/-! ## Section 1 -/

/-- Abstract: ten antipodal pairs of isolated points is the maximum. For five zones of
rank four, every four poles independent and three live pairs, the set left by removing the open
zones has at most twenty isolated points. -/
theorem cov_iso (u : Fin 5 → Vec d) (β : Fin 5 → ℝ)
    (hu : ∀ i, ‖u i‖ = 1) (hpos : ∀ i, 0 < β i) (hlt : ∀ i, β i < π / 2)
    (hrank : Module.finrank ℝ (Submodule.span ℝ (Set.range u)) = 4)
    (hfour : ∀ s : Finset (Fin 5), s.card = 4 → LinearIndependent ℝ (fun i : s => u i))
    (hlive : (livePairs u β).card = 3) (T : Finset (Vec d))
    (hT : ∀ x ∈ T, ∃ ε > 0, Metric.ball x ε ∩
      {y : Vec d | ‖y‖ = 1 ∧ ∀ i, sin (β i) ≤ |⟪u i, y⟫|} = {x}) :
    T.card ≤ 20 :=
  Coverage.Intro.cov_iso_proved u β hu hpos hlt hrank hfour hlive T hT

/-- Section 1, footnote to the doubled inequality, in `ℝ^d` with `d ≥ 2`: one zone gives equality in the
doubled form, so the sharp proposed bound is `π`. -/
theorem cov_onezone (hd : 2 ≤ d) (u : Fin 1 → Vec d) (β : Fin 1 → ℝ) (hu : ‖u 0‖ = 1)
    (hb : 0 < β 0) (hL : β 0 < π / 2) :
    (components u β).Finite ∧ ∀ C : Finset (Set (Vec d)),
      (C : Set (Set (Vec d))) = components u β → 2 * (∑ i, β i) + ∑ c ∈ C, inradius c = π :=
  Coverage.Intro.cov_onezone_proved hd u β hu hb hL

/-! ## Section 2 -/

/-- Figure 1 and its caption, Section 1 (role of the contacts), Section 2.1 and Figure 2:
in the family the nine section contacts are the vertices of three copies of one acute triangle
`T` (vertices of norm `√t` in `𝓥`, angle `A h` at vertex `h`), placed in three distinct parallel
planes `c k + 𝓥` and scaled by `1 + 2α, 1, 1`. So the circumradii are `(1 + 2α)√t, √t, √t`.
The tangent signs are `B_h` at readings `(1, 1)`, `C₁ₕ` at `(-1, 1)` and `C₂ₕ` at `(1, -1)`. -/
theorem cov_tri (p : Params) (hp : p.Admissible) :
    ∃ (c T : Fin 3 → Vec 4), Function.Injective c ∧ Function.Injective T ∧
      (∀ k, c k 2 = 0 ∧ c k 3 = 0) ∧
      (∀ h, T h 0 = 0 ∧ T h 1 = 0 ∧ ‖T h‖ = p.s) ∧
      (∀ h j k, h ≠ j → h ≠ k → j ≠ k → EuclideanGeometry.angle (T j) (T h) (T k) = p.A h) ∧
      (∀ h, weakCell p.pole p.width (minusOn {hw h}) = {c 0 + (1 + 2 * p.α) • T h}) ∧
      (∀ h, weakCell p.pole p.width (minusOn {0, hw h}) = {c 1 + T h}) ∧
      (∀ h, weakCell p.pole p.width (minusOn {1, hw h}) = {c 2 + T h}) :=
  Coverage.Intro.cov_tri_proved p hp

/-- Proposition 2.2, the parameters are unique. If the arrangements of two admissible parameter points agree up to an isometry, a
relabelling and changes of sign, then `α` and `t` are the same, and the angles are the same up to order. -/
theorem cov_uniq (p q : Params) (hp : p.Admissible) (hq : q.Admissible)
    (Φ : Vec 4 ≃ₗᵢ[ℝ] Vec 4) (σ : Equiv.Perm (Fin 5)) (τ : Fin 5 → Bool)
    (hpole : ∀ i, reorient σ τ p.pole i = Φ (q.pole i)) (hwidth : ∀ i, p.width (σ i) = q.width i) :
    p.α = q.α ∧ p.t = q.t ∧ ∃ ρ : Equiv.Perm (Fin 3), ∀ h, p.A (ρ h) = q.A h :=
  Coverage.Uniq.cov_uniq_proved p q hp hq Φ σ τ hpole hwidth

/-- Section 2, opening: projecting a unit vector to a subspace that contains a vector `w`
and normalizing can only increase a positive scalar product with `w`. -/
theorem cov_proj (K : Submodule ℝ (Vec d)) [K.HasOrthogonalProjection] (w x : Vec d)
    (hw : w ∈ K) (hx : ‖x‖ = 1) (hpos : 0 < ⟪w, x⟫) :
    K.starProjection x ≠ 0 ∧
      ⟪w, x⟫ ≤ ⟪w, ‖K.starProjection x‖⁻¹ • K.starProjection x⟫ :=
  Coverage.Intro.cov_proj_proved K w x hw hx hpos

/-- Proof of Lemma 2.1, second paragraph: with a positive dependence `p` of the scaled
poles, the image of the readings map `x ↦ (v_i · x)_i` is the hyperplane `p^⊥`; it meets every
mixed open orthant, so every nonconstant sign has a strict solution with threshold zero, and its
signed scaled poles have a convex hull that omits zero. -/
theorem cov_orth (u : Fin 5 → Vec d) (β : Fin 5 → ℝ) (hpos : ∀ i, 0 < β i)
    (hlt : ∀ i, β i < π / 2)
    (hrank : Module.finrank ℝ (Submodule.span ℝ (Set.range u)) = 4)
    (p : Fin 5 → ℝ) (hp : ∀ i, 0 < p i) (hdep : ∑ i, p i • ((sin (β i))⁻¹ • u i) = 0) :
    let v : Fin 5 → Vec d := fun i => (sin (β i))⁻¹ • u i
    Set.range (fun x : Vec d => fun i => ⟪v i, x⟫) = {y : Fin 5 → ℝ | ∑ i, p i * y i = 0} ∧
    ∀ e : Signs 5, (∃ i j, e i ≠ e j) →
      (∃ y : Fin 5 → ℝ, ∑ i, p i * y i = 0 ∧ ∀ i, 0 < (if e i then 1 else -1) * y i) ∧
      (∃ x : Vec d, ∀ i, 0 < ⟪oriented v e i, x⟫) ∧
      (0 : Vec d) ∉ convexHull ℝ (Set.range (oriented v e)) :=
  Coverage.Intro.cov_orth_proved u β hpos hlt hrank p hp hdep

/-- Proof of Lemma 2.1, third paragraph: the graph of the sixteen antipodal sign pairs,
two pairs joined when they differ by one flip. `same a b`: `a, b` are the same pair; `nb a b`:
`b` is in the closed neighbourhood of `a`; `adj a b`: neighbours. Sixteen vertices; closed
neighbourhoods of six; two distinct ones meet in exactly two vertices (the endpoints at distance
one, the two intermediates at distance two); only distances one and two; two closed
neighbourhoods hold at most ten vertices; inclusion-exclusion for three; no triangles; if
the root is isolated and the other two are neighbours, the triple intersection is empty; hence three absent signs as in the proof form
a path. -/
theorem cov_graph :
    let same : Signs 5 → Signs 5 → Bool := fun a b => decide (a = b ∨ a = fun i => !(b i))
    let nb : Signs 5 → Signs 5 → Bool := fun a b =>
      same a b || decide (∃ x : Fin 5, same (Function.update a x (!(a x))) b = true)
    let adj : Signs 5 → Signs 5 → Bool := fun a b => !(same a b) && nb a b
    (pairReps : Finset (Signs 5)).card = 16 ∧
    (∀ a : Signs 5, (pairReps.filter fun b => nb a b = true).card = 6) ∧
    (∀ a b : Signs 5, same a b = false →
      (pairReps.filter fun c => nb a c = true ∧ nb b c = true).card = 2) ∧
    (∀ a b c : Signs 5, adj a b = true → nb a c = true → nb b c = true →
      same c a = true ∨ same c b = true) ∧
    (∀ a b c : Signs 5, same a b = false → adj a b = false → nb a c = true → nb b c = true →
      adj a c = true ∧ adj c b = true) ∧
    (∀ a b : Signs 5, ∃ c : Signs 5, nb a c = true ∧ nb c b = true) ∧
    (∀ a b : Signs 5, (pairReps.filter fun c => nb a c = true ∨ nb b c = true).card ≤ 10) ∧
    (∀ a b c : Signs 5, same a b = false → same a c = false → same b c = false →
      (pairReps.filter fun x => nb a x = true ∨ nb b x = true ∨ nb c x = true).card =
        12 + (pairReps.filter fun x => nb a x = true ∧ nb b x = true ∧ nb c x = true).card) ∧
    (∀ a b c : Signs 5, adj a b = true → adj b c = true → adj a c = false) ∧
    (∀ a b c : Signs 5, same a b = false → same a c = false → adj b c = true →
      adj a b = false → adj a c = false →
      ¬ ∃ x : Signs 5, nb a x = true ∧ nb b x = true ∧ nb c x = true) ∧
    (∀ a b c : Signs 5, same a b = false → same a c = false → same b c = false →
      (adj b a = true ∨ adj b c = true) → (adj c a = true ∨ adj c b = true) →
      (∃ x : Signs 5, nb a x = true ∧ nb b x = true ∧ nb c x = true) →
      (adj a b = true ∧ adj a c = true ∧ adj b c = false) ∨
      (adj b a = true ∧ adj b c = true ∧ adj a c = false) ∨
      (adj c a = true ∧ adj c b = true ∧ adj a b = false)) :=
  Coverage.Intro.cov_graph_proved

/-- Proof of Lemma 2.1, last paragraph: a triangle on a circle and its homothetic image
with ratio `r ≠ 0`, `|r| ≠ 1` cannot both lie on that circle (their circumradii differ). Written
in coordinates of the plane `v₁ · x = v₂ · x = 1`. -/
theorem cov_endcirc (o c : Vec 2) (ρ r : ℝ) (X : Fin 3 → Vec 2)
    (hX : Function.Injective X) (hr0 : r ≠ 0) (hr1 : |r| ≠ 1)
    (hXo : ∀ h, ‖X h - o‖ = ρ) (hYo : ∀ h, ‖(c + r • (X h - c)) - o‖ = ρ) : False :=
  Coverage.Intro.cov_endcirc_proved o c ρ r X hX hr0 hr1 hXo hYo

/-- Section 2.1, three parallel triangles, for every arrangement of Theorem 1.1 after the
relabelling of Lemma 2.1 (absent pairs `B₁, Z, B₂`, positive dependence `p`). With `𝓔` the span
of `v₁, v₂`, `𝓥 = 𝓔^⊥` in the pole span and `w_h = proj_𝓥 v_h`: every two `w_h` are independent,
`∑ p_h w_h = 0`, the readings satisfy `v_h · x = -a₁ σ - a₂ τ` on `𝓔`, and the reference triangle
`w_h · z ≤ 1` is nondegenerate with zero inside, has circumcentre zero, and at the sections
`(1, 1), (-1, 1), (1, -1)` the unique tangent witnesses are `x_στ + ρ T_h` with
`ρ = 1 + a₁ σ + a₂ τ`. -/
theorem cov_sec (u : Fin 5 → Vec d) (β : Fin 5 → ℝ)
    (hu : ∀ i, ‖u i‖ = 1) (hpos : ∀ i, 0 < β i) (hlt : ∀ i, β i < π / 2)
    (hrank : Module.finrank ℝ (Submodule.span ℝ (Set.range u)) = 4)
    (hfour : ∀ s : Finset (Fin 5), s.card = 4 → LinearIndependent ℝ (fun i : s => u i))
    (hlive : (livePairs u β).card = 3) (htan : (tangentPairs u β).card = 10)
    (p : Fin 5 → ℝ) (hp : ∀ i, 0 < p i) (hdep : ∑ i, p i • ((sin (β i))⁻¹ • u i) = 0)
    (habs : ∀ e : Signs 5, Absent u β e ↔
      (e ∈ ({minusOn {0}, minusOn ∅, minusOn {1}} : Finset (Signs 5)) ∨
        (fun i => !(e i)) ∈ ({minusOn {0}, minusOn ∅, minusOn {1}} : Finset (Signs 5)))) :
    let v : Fin 5 → Vec d := fun i => (sin (β i))⁻¹ • u i
    let E : Submodule ℝ (Vec d) := Submodule.span ℝ {v 0, v 1}
    let V : Submodule ℝ (Vec d) := Eᗮ ⊓ Submodule.span ℝ (Set.range u)
    let w : Fin 3 → Vec d := fun h => v (hw h) - E.starProjection (v (hw h))
    let a₁ : ℝ := p 0 / ∑ h, p (hw h)
    let a₂ : ℝ := p 1 / ∑ h, p (hw h)
    (∀ h j, h ≠ j → LinearIndependent ℝ ![w h, w j]) ∧
    ∑ h, p (hw h) • w h = 0 ∧
    (∀ x ∈ E, ∀ h, ⟪v (hw h), x⟫ = -a₁ * ⟪v 0, x⟫ - a₂ * ⟪v 1, x⟫) ∧
    ∃ T : Fin 3 → Vec d, Function.Injective T ∧ (∀ h, T h ∈ V) ∧
      (∀ h j, j ≠ h → ⟪w j, T h⟫ = 1) ∧ (∀ h, ⟪w h, T h⟫ < 1) ∧
      (∃ q : Fin 3 → ℝ, (∀ h, 0 < q h) ∧ ∑ h, q h • T h = 0) ∧
      ‖T 0‖ = ‖T 1‖ ∧ ‖T 1‖ = ‖T 2‖ ∧
      (∀ x ∈ E, ⟪v 0, x⟫ = 1 → ⟪v 1, x⟫ = 1 → ∀ h,
        weakCell u β (minusOn {hw h}) = {x + (1 + a₁ + a₂) • T h}) ∧
      (∀ x ∈ E, ⟪v 0, x⟫ = -1 → ⟪v 1, x⟫ = 1 → ∀ h,
        weakCell u β (minusOn {0, hw h}) = {x + (1 - a₁ + a₂) • T h}) ∧
      (∀ x ∈ E, ⟪v 0, x⟫ = 1 → ⟪v 1, x⟫ = -1 → ∀ h,
        weakCell u β (minusOn {1, hw h}) = {x + (1 + a₁ - a₂) • T h}) :=
  Coverage.Sec.cov_sec_proved u β hu hpos hlt hrank hfour hlive htan p hp hdep habs

/-- Section 2.1, the longitudinal coefficients: if `b₁, b₂` in the span of `v₁, v₂` are
dual to them and `b₁ · b₂ < 0`, then `v₁ · v₂ > 0`, so both longitudinal coefficients
`v_i · (v₁ + v₂)` are positive. -/
theorem cov_dual (v₁ v₂ b₁ b₂ : Vec d)
    (hb₁ : b₁ ∈ Submodule.span ℝ {v₁, v₂}) (hb₂ : b₂ ∈ Submodule.span ℝ {v₁, v₂})
    (h11 : ⟪v₁, b₁⟫ = 1) (h12 : ⟪v₁, b₂⟫ = 0) (h21 : ⟪v₂, b₁⟫ = 0) (h22 : ⟪v₂, b₂⟫ = 1)
    (hneg : ⟪b₁, b₂⟫ < 0) : 0 < ⟪v₁, v₂⟫ ∧ 0 < ⟪v₁, v₁ + v₂⟫ ∧ 0 < ⟪v₂, v₁ + v₂⟫ :=
  Coverage.Sec.cov_dual_proved v₁ v₂ b₁ b₂ hb₁ hb₂ h11 h12 h21 h22 hneg

/-- Section 2.2, the tenth contact, first step: a point with distinguished scaled
readings `1, 1`, horizontal scaled readings `-2α` with `α ≥ 1/2` and norm below one makes `C₁₂`
(both distinguished signs positive, the horizontal ones negative) live after normalization. -/
theorem cov_tenth_alpha (u : Fin 5 → Vec d) (β : Fin 5 → ℝ) (hpos : ∀ i, 0 < β i)
    (hlt : ∀ i, β i < π / 2) (x : Vec d) (α : ℝ) (hα : 1 / 2 ≤ α)
    (h0 : ⟪(sin (β 0))⁻¹ • u 0, x⟫ = 1) (h1 : ⟪(sin (β 1))⁻¹ • u 1, x⟫ = 1)
    (hh : ∀ h : Fin 3, ⟪(sin (β (hw h)))⁻¹ • u (hw h), x⟫ = -2 * α) (hx : ‖x‖ < 1) :
    Live u β (minusOn {2, 3, 4}) :=
  Coverage.Sec.cov_tenth_alpha_proved u β hpos hlt x α hα h0 h1 hh hx

/-- Section 2.2, the tenth contact, second step, for every arrangement of Theorem 1.1
after the relabelling of Lemma 2.1: `C₁₂` is tangent, its witness has zero horizontal component
(it lies in `𝓔`), and its distinguished readings satisfy `a₁ σ + a₂ τ = 1` (that is `T = 1/α`
once `a₁ = a₂ = α`). -/
theorem cov_tenth_contact (u : Fin 5 → Vec d) (β : Fin 5 → ℝ)
    (hu : ∀ i, ‖u i‖ = 1) (hpos : ∀ i, 0 < β i) (hlt : ∀ i, β i < π / 2)
    (hrank : Module.finrank ℝ (Submodule.span ℝ (Set.range u)) = 4)
    (hfour : ∀ s : Finset (Fin 5), s.card = 4 → LinearIndependent ℝ (fun i : s => u i))
    (hlive : (livePairs u β).card = 3) (htan : (tangentPairs u β).card = 10)
    (p : Fin 5 → ℝ) (hp : ∀ i, 0 < p i) (hdep : ∑ i, p i • ((sin (β i))⁻¹ • u i) = 0)
    (habs : ∀ e : Signs 5, Absent u β e ↔
      (e ∈ ({minusOn {0}, minusOn ∅, minusOn {1}} : Finset (Signs 5)) ∨
        (fun i => !(e i)) ∈ ({minusOn {0}, minusOn ∅, minusOn {1}} : Finset (Signs 5)))) :
    let v : Fin 5 → Vec d := fun i => (sin (β i))⁻¹ • u i
    let E : Submodule ℝ (Vec d) := Submodule.span ℝ {v 0, v 1}
    let a₁ : ℝ := p 0 / ∑ h, p (hw h)
    let a₂ : ℝ := p 1 / ∑ h, p (hw h)
    Tangent u β (minusOn {2, 3, 4}) ∧
    ∀ x ∈ weakCell u β (minusOn {2, 3, 4}), x ∈ E ∧ a₁ * ⟪v 0, x⟫ + a₂ * ⟪v 1, x⟫ = 1 :=
  Coverage.Sec.cov_tenth_contact_proved u β hu hpos hlt hrank hfour hlive htan p hp hdep habs

/-- Proof of Proposition 2.2: an inscribed triangle `s T_h` has its circumcentre
strictly inside exactly when it is acute; then the side opposite `h` has unit normal
`(T_j + T_k)/|T_j + T_k|` at distance `s cos A_h` from the centre. -/
theorem cov_triangle (s : ℝ) (hs : 0 < s) (T : Fin 3 → Vec 2) (hT : ∀ h, ‖T h‖ = 1)
    (hinj : Function.Injective T) :
    ((∃ q : Fin 3 → ℝ, (∀ h, 0 < q h) ∧ ∑ h, q h • T h = 0) ↔
      ∀ h j k, h ≠ j → h ≠ k → j ≠ k →
        EuclideanGeometry.angle (s • T j) (s • T h) (s • T k) < π / 2) ∧
    ((∃ q : Fin 3 → ℝ, (∀ h, 0 < q h) ∧ ∑ h, q h • T h = 0) →
      ∀ h j k, h ≠ j → h ≠ k → j ≠ k → T j + T k ≠ 0 ∧
        ⟪‖T j + T k‖⁻¹ • (T j + T k), s • T j⟫ =
          s * cos (EuclideanGeometry.angle (s • T j) (s • T h) (s • T k)) ∧
        ⟪‖T j + T k‖⁻¹ • (T j + T k), s • T k⟫ =
          s * cos (EuclideanGeometry.angle (s • T j) (s • T h) (s • T k))) :=
  Coverage.Triangle.cov_triangle_proved s hs T hT hinj

/-- Proof of Proposition 2.2 (converse): every acute triangle is realized on a circle of
radius `s` centred at zero. -/
theorem cov_triangle_realize (s : ℝ) (hs : 0 < s) (A : Fin 3 → ℝ) (hA : ∀ h, 0 < A h)
    (hA' : ∀ h, A h < π / 2) (hsum : A 0 + A 1 + A 2 = π) :
    ∃ T : Fin 3 → Vec 2, (∀ h, ‖T h‖ = 1) ∧ Function.Injective T ∧
      ∀ h j k, h ≠ j → h ≠ k → j ≠ k →
        EuclideanGeometry.angle (s • T j) (s • T h) (s • T k) = A h :=
  Coverage.Triangle.cov_triangle_realize_proved s hs A hA hA' hsum

/-- Proof of Proposition 2.2, the converse, the section witnesses: with `q_h` the
barycentric weight of the circumcentre at vertex `h` and `s T_h` the vertex, `0 < q_h < 1/2`,
`w_h · s T_h = 1 - 1/q_h`; at each section `(σ, τ)` the point `x_στ + ρ s T_h`,
`ρ = 1 + α (σ + τ)`, has norm one, readings `σ, τ` on the distinguished walls and one on walls
`j, k`, and off-wall reading `1 - ρ/q_h < -1`. -/
theorem cov_conv_sections (p : Params) (hp : p.Admissible) (h j k : Fin 3)
    (hhj : h ≠ j) (hhk : h ≠ k) (hjk : j ≠ k) :
    let q : Fin 3 → ℝ := fun m => p.z m * sin (p.A m) / ∑ l, p.z l * sin (p.A l)
    let n : Fin 3 → Vec 4 := fun m => !₂[0, 0, p.n₁ m, p.n₂ m]
    let w : Fin 3 → Vec 4 := fun m => (p.s * p.z m)⁻¹ • n m
    let sT : Vec 4 := (p.s / sin (p.A h)) • (sin (p.A k) • n j + sin (p.A j) • n k)
    let x : ℝ → ℝ → Vec 4 := fun σ τ =>
      !₂[(σ + τ) / p.H0, ((σ - τ) / 2 - p.δ * (σ + τ)) / p.H, 0, 0]
    0 < q h ∧ q h < 1 / 2 ∧ ⟪w h, sT⟫ = 1 - 1 / q h ∧ ⟪w j, sT⟫ = 1 ∧ ⟪w k, sT⟫ = 1 ∧
    ∀ στ ∈ ({(1, 1), (-1, 1), (1, -1)} : Set (ℝ × ℝ)),
      ‖x στ.1 στ.2 + (1 + p.α * (στ.1 + στ.2)) • sT‖ = 1 ∧
      ⟪p.scaledPole 0, x στ.1 στ.2 + (1 + p.α * (στ.1 + στ.2)) • sT⟫ = στ.1 ∧
      ⟪p.scaledPole 1, x στ.1 στ.2 + (1 + p.α * (στ.1 + στ.2)) • sT⟫ = στ.2 ∧
      ⟪p.scaledPole (hw j), x στ.1 στ.2 + (1 + p.α * (στ.1 + στ.2)) • sT⟫ = 1 ∧
      ⟪p.scaledPole (hw k), x στ.1 στ.2 + (1 + p.α * (στ.1 + στ.2)) • sT⟫ = 1 ∧
      ⟪p.scaledPole (hw h), x στ.1 στ.2 + (1 + p.α * (στ.1 + στ.2)) • sT⟫ =
        1 - (1 + p.α * (στ.1 + στ.2)) / q h ∧
      1 - (1 + p.α * (στ.1 + στ.2)) / q h < -1 :=
  Coverage.Triangle.cov_conv_sections_proved p hp h j k hhj hhk hjk

/-- Proof of Proposition 2.2, the converse, the tenth contact: with `f` of (2.1),
`f (1/α) = 1`, `f` is convex, its right derivative at `1/α` is `2 g` with
`g = α - (1 - t)(α - 1/2 + δ) > 0` on the clipped branch and `g = α` on the interior branch,
so `f ≥ 1` on the ray `T ≥ 1/α`. -/
theorem cov_conv_tenth (p : Params) (hp : p.Admissible) :
    let f : ℝ → ℝ := fun T => T ^ 2 * p.invH0sq + (1 - p.t) * (max 0 (1 - (1 / 2 - p.δ) * T)) ^ 2
    let g : ℝ := if p.t ≤ p.tj then p.α - (1 - p.t) * (p.α - 1 / 2 + p.δ) else p.α
    f (1 / p.α) = 1 ∧ ConvexOn ℝ univ f ∧ 0 < g ∧
    HasDerivWithinAt f (2 * g) (Ici (1 / p.α)) (1 / p.α) ∧ ∀ T, 1 / p.α ≤ T → 1 ≤ f T :=
  Coverage.Triangle.cov_conv_tenth_proved p hp

/-- Proof of Proposition 2.2, the converse, the live corner: `x₁₁ - (1 + 2α) s T_h` is a
unit vector with distinguished readings one, readings `-1 - 4α` on walls `j, k`, and reading
`-2α + (1 + 2α)(1/q_h - 1) > 1` on wall `h`. -/
theorem cov_conv_corner (p : Params) (hp : p.Admissible) (h j k : Fin 3)
    (hhj : h ≠ j) (hhk : h ≠ k) (hjk : j ≠ k) :
    let q : Fin 3 → ℝ := fun m => p.z m * sin (p.A m) / ∑ l, p.z l * sin (p.A l)
    let n : Fin 3 → Vec 4 := fun m => !₂[0, 0, p.n₁ m, p.n₂ m]
    let sT : Vec 4 := (p.s / sin (p.A h)) • (sin (p.A k) • n j + sin (p.A j) • n k)
    let y : Vec 4 := !₂[2 / p.H0, -2 * p.δ / p.H, 0, 0] - (1 + 2 * p.α) • sT
    ‖y‖ = 1 ∧ ⟪p.scaledPole 0, y⟫ = 1 ∧ ⟪p.scaledPole 1, y⟫ = 1 ∧
      ⟪p.scaledPole (hw j), y⟫ = -1 - 4 * p.α ∧ ⟪p.scaledPole (hw k), y⟫ = -1 - 4 * p.α ∧
      ⟪p.scaledPole (hw h), y⟫ = -2 * p.α + (1 + 2 * p.α) * (1 / q h - 1) ∧
      1 < -2 * p.α + (1 + 2 * p.α) * (1 / q h - 1) :=
  Coverage.Triangle.cov_conv_corner_proved p hp h j k hhj hhk hjk

/-! ## Section 3 -/

/-- Section 3, opening: the horizontal half-width sum tends to `F = b(1)` as the cosines
tend to `(1, 0, 0)`, uniformly over acute triangles: it is below `F + ε` once one cosine is
within `η` of one. -/
theorem cov_inf (p : Params) (hp : p.Admissible) (ε : ℝ) (hε : 0 < ε) :
    ∃ η > 0, ∀ A : Fin 3 → ℝ, (∀ h, 0 < A h) → (∀ h, A h < π / 2) → A 0 + A 1 + A 2 = π →
      ∀ h, 1 - η < cos (A h) →
        ∑ m, Params.width ⟨p.α, p.t, A⟩ (hw m) <
          arctan (p.s / √(1 + (p.t * (p.α * p.H0) ^ 2 - p.t))) + ε :=
  Coverage.Sec3.cov_inf_proved p hp ε hε

/-- Section 3, opening; Section 3.3; Section 4.2: with `M = t (α H₀)²`, `κ = M - t ≥ 0`
and `b(z) = arctan (s z / √(1 + κ z²))` (the horizontal half-width), `x ↦ b (sin x)` has derivative
`s cos x / ((1 + M sin² x) √(1 + κ sin² x))`, which decreases strictly on `[0, π/2]`; so
`b ∘ sin` is strictly increasing and strictly concave there and lies strictly above its chord. -/
theorem cov_bsin (p : Params) (hp : p.Admissible) :
    let M := p.t * (p.α * p.H0) ^ 2
    let κ := M - p.t
    let b : ℝ → ℝ := fun z => arctan (p.s * z / √(1 + κ * z ^ 2))
    let b' : ℝ → ℝ := fun x => p.s * cos x / ((1 + M * sin x ^ 2) * √(1 + κ * sin x ^ 2))
    0 ≤ κ ∧ (∀ h, p.width (hw h) = b (p.z h)) ∧
    (∀ x, HasDerivAt (fun x => b (sin x)) (b' x) x) ∧
    StrictAntiOn b' (Icc 0 (π / 2)) ∧
    StrictMonoOn (fun x => b (sin x)) (Icc 0 (π / 2)) ∧
    StrictConcaveOn ℝ (Icc 0 (π / 2)) (fun x => b (sin x)) ∧
    ∀ x ∈ Ioo 0 (π / 2), 2 * x / π * b 1 < b (sin x) :=
  Coverage.Sec3.cov_bsin_proved p hp

/-- Section 3.1, the clipped branch: the quotient increases in `g`; `g ≤ g₁`; at `g₁` it
equals `e (A + B₀ u)/(1 + h u)`; `A h - B₀ = b₀(1 - b₀)(3 + b₀)/8`, so the quotient is at most
`e A`; hence the printed expression for `tan D / tan F` is at most `(5 - e)√(e/(2 - e))/2`, which increases with `e` and is below one at
`e = 3/10`. -/
theorem cov_w31_clipped {e u : ℝ} (he : 0 < e) (he' : e ≤ 3 / 10) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    let b₀ := 1 - e
    let A := 1 + b₀ / 4
    let B₀ := 1 / 2 + 3 * b₀ / 4
    let hh := b₀ + e * (1 + b₀) / 2
    let P := 1 - e * (1 + u) / 4
    let g := √(1 + e * (1 + b₀) * u)
    let g₁ := 1 + e * (1 + b₀) * u / 2
    MonotoneOn (fun γ => (γ - b₀ * P) / (γ + b₀ * u)) (Ioi 0) ∧ g ≤ g₁ ∧
    (g₁ - b₀ * P) / (g₁ + b₀ * u) = e * (A + B₀ * u) / (1 + hh * u) ∧
    A * hh - B₀ = b₀ * (1 - b₀) * (3 + b₀) / 8 ∧
    e * (A + B₀ * u) / (1 + hh * u) ≤ e * A ∧
    √(1 + b₀ * u) / (√e * P) * ((g - b₀ * P) / (g + b₀ * u)) ≤ (5 - e) * √(e / (2 - e)) / 2 ∧
    MonotoneOn (fun e => (5 - e) * √(e / (2 - e)) / 2) (Icc 0 (3 / 10)) ∧
    (5 - 3 / 10) * √((3 / 10) / (2 - 3 / 10)) / 2 < (1 : ℝ) :=
  Coverage.Sec3.cov_w31_clipped_proved he he' hu hu'

/-- Section 3.1, the interior branch: for `a ≥ 7/20`, `t_m ≤ 3/17`; the three factors
increase in `t` on `[0, t_m]`; at `t = t_m` the bound equals `(1 + 3a)√((1 - 2a)/(1 - a))/(4a)`;
this ratio decreases in `a` and is below one at `7/20`, since `1 + 4a - 19a² - 2a³ < 0` there. -/
theorem cov_w31_interior {a : ℝ} (ha : 7 / 20 ≤ a) (ha' : a < 1 / 2) :
    let tm := (1 - 2 * a) / (1 + 2 * a)
    tm ≤ 3 / 17 ∧
    MonotoneOn (fun t => √t / (2 + (1 + 1 / a) * t)) (Icc 0 tm) ∧
    MonotoneOn (fun t => (2 * a + 2 + 1 / a - a * t) / √(1 - t)) (Icc 0 tm) ∧
    MonotoneOn (fun t => 1 / √(1 - (1 - 4 * a ^ 2) * t)) (Icc 0 tm) ∧
    √tm * (2 * a + 2 + 1 / a - a * tm) /
        ((2 + (1 + 1 / a) * tm) * √((1 - tm) * (1 - (1 - 4 * a ^ 2) * tm)))
      = (1 + 3 * a) * √((1 - 2 * a) / (1 - a)) / (4 * a) ∧
    AntitoneOn (fun a => (1 + 3 * a) * √((1 - 2 * a) / (1 - a)) / (4 * a)) (Icc (7 / 20) (1 / 2)) ∧
    1 + 4 * (7 / 20 : ℝ) - 19 * (7 / 20) ^ 2 - 2 * (7 / 20) ^ 3 < 0 ∧
    (1 + 3 * (7 / 20 : ℝ)) * √((1 - 2 * (7 / 20)) / (1 - 7 / 20)) / (4 * (7 / 20)) < 1 :=
  Coverage.Sec3.cov_w31_interior_proved ha ha'

/-- Section 3.1, the interior branch: at `t = t_m` the two distinguished longitudinal
coefficients agree. -/
theorem cov_w31_delta_tm (p : Params) (hp : p.Admissible) (h : p.t = p.tm) :
    p.δ = 0 ∧ (1 / 2 + p.δ) * p.H0 = (1 / 2 - p.δ) * p.H0 :=
  Coverage.Sec3.cov_w31_delta_tm_proved p hp h

/-- Proof of Lemma 3.2: for `0 < β ≤ b'` and `b' + L ≤ π/2` the ratio
`sin (β + r) / sin (b' + r)` is nondecreasing on `[0, L]`. -/
theorem cov_ratio_mono {β b' L : ℝ} (hβ : 0 < β) (hb : β ≤ b') (hL : 0 ≤ L)
    (hb' : b' + L ≤ π / 2) :
    MonotoneOn (fun r => sin (β + r) / sin (b' + r)) (Icc 0 L) :=
  Coverage.Sec3.cov_ratio_mono_proved hβ hb hL hb'

/-- Proof of Lemma 3.2: with `b' = arcsin (sin (β + L) / q) - L`,
`β > 0`, `L ≥ 0`, `β + L ≤ π/2` and `sin (β + L) ≤ q ≤ 1`, one has `b' ≥ β`, `b' + L ≤ π/2`, and the ratio at `r = L` equals `q`. -/
theorem cov_ratio_at_L {β L q : ℝ} (hβ : 0 < β) (hL : 0 ≤ L) (hβL : β + L ≤ π / 2)
    (hq : sin (β + L) ≤ q) (hq1 : q ≤ 1) :
    β ≤ arcsin (sin (β + L) / q) - L ∧ arcsin (sin (β + L) / q) - L + L ≤ π / 2 ∧
      sin (β + L) / sin (arcsin (sin (β + L) / q) - L + L) = q :=
  Coverage.Sec3.cov_ratio_at_L_proved hβ hL hβL hq hq1

/-- Section 3.4, the small cap, as printed. `U = π/2 - β₂`; `g_i`, `ℓ_i`, `f_i`, `w_i` are
the cosine to the cap pole, the length and direction of the tangent projection, and the plank
half-width. The range is clipped; `C ≥ 1.11`, `U = arctan (2s/√(C - 4t)) < 2s ≤ 1/20`; `|arcsin g_i| ≤ U + β_i`
and `ℓ_i > 0`; if all half-widths sum to less than `π/2`, the other four sum to less than `U`, `U + β_i < 2U`, and the budget
`U - sin U + ∑ (w_i - β_i)` is at most `U³/6 + U(sec 2U - 1) + 2 tan 2U (1 - cos U)`; the last sum is below `5U³`; `M ≤ e/2 ≤ 0.4`,
`s²|v₁|² < 41`, `sin β₁ > 0.15 s`; a wall with `z_h ≥ 1/2` exists and has
`sin β_h ≥ s/(2√1.4) > 0.15 s`; `f₁` lies in `𝓔`, horizontal unit poles have `𝓥`-part at least
`1/√1.4`, `|f₁ · f_h| ≤ √(2/7) < 0.54`; the product exceeds `0.069 s`; `10U³ < 80s³ ≤ 0.05 s`. -/
theorem cov_cap (p : Params) (hp : p.Admissible) (hα : 1 / 10 ≤ p.α) (hα' : p.α ≤ 7 / 20)
    (ht : p.t ≤ 1 / 1600) :
    let U := π / 2 - p.width 1
    let g : Fin 5 → ℝ := fun i => ⟪p.pole i, p.pole 1⟫
    let tp : Fin 5 → Vec 4 := fun i => p.pole i - g i • p.pole 1
    let ℓ : Fin 5 → ℝ := fun i => ‖tp i‖
    let f : Fin 5 → Vec 4 := fun i => (ℓ i)⁻¹ • tp i
    let w : Fin 5 → ℝ := fun i => (sin (p.width i) + |g i| * (1 - cos U) / 2) / ℓ i
    let M := p.t * (p.α * p.H0) ^ 2
    p.t ≤ p.tj ∧ 111 / 100 ≤ p.C ∧ U = arctan (2 * p.s / √(p.C - 4 * p.t)) ∧ U < 2 * p.s ∧
    2 * p.s ≤ 1 / 20 ∧
    (∑ i, p.width i < π / 2 → ∑ i ∈ Finset.univ.erase 1, p.width i < U) ∧
    (∀ i, i ≠ 1 → |arcsin (g i)| ≤ U + p.width i ∧ 0 < ℓ i) ∧
    (∑ i, p.width i < π / 2 → ∀ i, i ≠ 1 → U + p.width i < 2 * U) ∧
    (∑ i, p.width i < π / 2 →
      U - sin U + ∑ i ∈ Finset.univ.erase 1, (w i - p.width i) ≤
        U ^ 3 / 6 + U * (1 / cos (2 * U) - 1) + 2 * tan (2 * U) * (1 - cos U)) ∧
    U ^ 3 / 6 + U * (1 / cos (2 * U) - 1) + 2 * tan (2 * U) * (1 - cos U) < 5 * U ^ 3 ∧
    M ≤ p.e / 2 ∧ p.e / 2 ≤ 2 / 5 ∧
    p.t * ‖p.scaledPole 0‖ ^ 2 ≤ M / p.α ^ 2 + p.t / (1 - p.t) ∧
    M / p.α ^ 2 + p.t / (1 - p.t) < 41 ∧ 15 / 100 * p.s < sin (p.width 0) ∧
    (∃ h, 1 / 2 ≤ p.z h) ∧
    (∀ h, 1 / 2 ≤ p.z h → p.s / (2 * √(14 / 10)) ≤ sin (p.width (hw h))) ∧
    15 / 100 * p.s < p.s / (2 * √(14 / 10)) ∧
    f 0 2 = 0 ∧ f 0 3 = 0 ∧
    (∀ h, 1 / √(14 / 10) ≤ √(p.pole (hw h) 2 ^ 2 + p.pole (hw h) 3 ^ 2)) ∧
    (∀ h, |⟪f 0, f (hw h)⟫| ≤ √(2 / 7)) ∧ √(2 / 7) < (54 / 100 : ℝ) ∧
    (∀ h, 1 / 2 ≤ p.z h → 69 / 1000 * p.s <
      min (sin (p.width 0)) (sin (p.width (hw h))) * (1 - |⟪f 0, f (hw h)⟫|)) ∧
    10 * U ^ 3 < 80 * p.s ^ 3 ∧ 80 * p.s ^ 3 ≤ 5 / 100 * p.s :=
  Coverage.Cap.cov_cap_proved p hp hα hα' ht

/-- Section 3.4, the reduction: in the small-cap range with `B < π/2`, a pair of plank
walls with `min (sin β_i, sin β_j)(1 - |f_i · f_j|) ≥ 10U³` suffices for (1.1). -/
theorem cov_cap_reduction (p : Params) (hp : p.Admissible) (hα : 1 / 10 ≤ p.α)
    (hα' : p.α ≤ 7 / 20) (ht : p.t ≤ 1 / 1600) (hB : ∑ i, p.width i < π / 2) :
    let U := π / 2 - p.width 1
    let g : Fin 5 → ℝ := fun i => ⟪p.pole i, p.pole 1⟫
    let tp : Fin 5 → Vec 4 := fun i => p.pole i - g i • p.pole 1
    let f : Fin 5 → Vec 4 := fun i => ‖tp i‖⁻¹ • tp i
    (∃ i j : Fin 5, i ≠ 1 ∧ j ≠ 1 ∧ i ≠ j ∧
      10 * U ^ 3 ≤ min (sin (p.width i)) (sin (p.width j)) * (1 - |⟪f i, f j⟫|)) →
    π / 2 ≤ ∑ i, p.width i + ∑ e ∈ livePairs p.pole p.width, inradius (cell p.pole p.width e) :=
  Coverage.Cap.cov_cap_reduction_proved p hp hα hα' ht hB

/-- Proof of Lemma 3.3: Carathéodory's theorem in the three-dimensional tangent space. -/
theorem cov_cara (S : Set (Vec 3)) (h0 : (0 : Vec 3) ∈ convexHull ℝ S) :
    ∃ T : Finset (Vec 3), ↑T ⊆ S ∧ T.card ≤ 4 ∧ (0 : Vec 3) ∈ convexHull ℝ (T : Set (Vec 3)) :=
  Coverage.Cap.cov_cara_proved S h0

/-- Section 3.5: `β₁ ≤ β₂ ≤ p ≤ β₁ + β₂` for `p = β₂ + (7/20) β₁`, and when `W < π/2` the
three thresholds `d₀, d₁, d₂` lie in `[0, 1]`. -/
theorem cov_dir (p : Params) (hp : p.Admissible) :
    let M := p.t * (p.α * p.H0) ^ 2
    let F := arctan (p.s / √(1 + (M - p.t)))
    let W := p.width 0 + p.width 1 + F
    let q := p.width 1 + 7 / 20 * p.width 0
    let d₁ := cos (p.width 1 + F) / cos (W - q)
    let d₂ := cos (p.width 0 + F) / cos (W - q)
    let d₀ := √(max 0 (((1 + M) * (cos (p.width 0 + p.width 1) / cos q) ^ 2 - 1) / M))
    p.width 0 ≤ p.width 1 ∧ p.width 1 ≤ q ∧ q ≤ p.width 0 + p.width 1 ∧
    (W < π / 2 → 0 ≤ d₀ ∧ d₀ ≤ 1 ∧ 0 ≤ d₁ ∧ d₁ ≤ 1 ∧ 0 ≤ d₂ ∧ d₂ ≤ 1) :=
  Coverage.Cap.cov_dir_proved p hp

/-! ## Section 4 -/

/-- Section 4.1: a continuous family of unit centres, tight on the walls of `S` for all
radii near `r₀` and strictly clear of the other walls at `r₀`, fits a ball of a radius larger
than `r₀`. -/
theorem cov_eq41 {n : ℕ} (u : Fin n → Vec d) (β : Fin n → ℝ) (e : Signs n) (X : ℝ → Vec d)
    (r₀ : ℝ) (hX : ContinuousAt X r₀) (hunit : ∀ r, ‖X r‖ = 1) (S : Finset (Fin n))
    (htight : Filter.Eventually (fun r => ∀ i ∈ S,
      InnerProductGeometry.angle (X r) (oriented u e i) + β i + r ≤ π / 2) (nhds r₀))
    (hstrict : ∀ i ∉ S,
      InnerProductGeometry.angle (X r₀) (oriented u e i) + β i + r₀ < π / 2) :
    ∃ r > r₀, Fits u β e (X r) r :=
  Coverage.EqA.cov_eq41_proved u β e X r₀ hX hunit S htight hstrict

/-- Section 4.2, clipped branch, the facts at a parameter point: with `I = m ξ c`,
`1/3 ≤ I = (1 + 2α)/(3 + 2α) ≤ 1/3 + 4α/9`; `s tan U = 2t/√(C - 4t) ≤ 1`;
`V = 2/√C ≥ 2/√3 + 4α/(3√3)`; `m² = (1 - 2α)²(1 - t)/(C - 4t)` and
`K = m² - t = (1 - 2α - 2t)²/(C - 4t)`. -/
theorem cov_eq42_point (p : Params) (hp : p.Admissible) (hα : p.α ≤ 1 / 10) (ht : p.t ≤ p.tj) :
    let U := π / 2 - p.width 1
    let m := p.s * p.α * p.H0
    let I := m * (p.pole 1 0 / p.s) * cos U
    I = (1 + 2 * p.α) / (3 + 2 * p.α) ∧ 1 / 3 ≤ I ∧ I ≤ 1 / 3 + 4 * p.α / 9 ∧
    p.s * tan U = 2 * p.t / √(p.C - 4 * p.t) ∧ p.s * tan U ≤ 1 ∧
    sin U / p.s = 2 / √p.C ∧ 2 / √3 + 4 * p.α / (3 * √3) ≤ sin U / p.s ∧
    m ^ 2 = (1 - 2 * p.α) ^ 2 * (1 - p.t) / (p.C - 4 * p.t) ∧
    m ^ 2 - p.t = (1 - 2 * p.α - 2 * p.t) ^ 2 / (p.C - 4 * p.t) :=
  Coverage.EqA.cov_eq42_point_proved p hp hα ht

/-- Section 4.2, clipped branch, monotonicity in the parameters: at fixed `α`, `s tan U`
and `m²` increase with `t` up to the junction, `m² = t` there and `K = m² - t` decreases; at fixed
`t`, `m²` and `K` decrease with `α` up to the junction; and
`∂_α ((C - 4t)/(1 - 2α)²) = 8(1 - 2α - 2t)/(1 - 2α)³`. -/
theorem cov_eq42_monotone (A : Fin 3 → ℝ) :
    let fam : ℝ → ℝ → Params := fun α t => ⟨α, t, A⟩
    let sTanU : ℝ → ℝ → ℝ := fun α t => (fam α t).s * tan (π / 2 - (fam α t).width 1)
    let m2 : ℝ → ℝ → ℝ := fun α t => (fam α t).t * ((fam α t).α * (fam α t).H0) ^ 2
    (∀ α, 0 < α → α < 1 / 2 →
      MonotoneOn (sTanU α) (Ioc 0 ((1 - 2 * α) / 2)) ∧
      MonotoneOn (m2 α) (Ioc 0 ((1 - 2 * α) / 2)) ∧
      m2 α ((1 - 2 * α) / 2) = (1 - 2 * α) / 2 ∧
      AntitoneOn (fun t => m2 α t - t) (Ioc 0 ((1 - 2 * α) / 2))) ∧
    (∀ t, 0 < t → t < 1 / 2 →
      AntitoneOn (fun α => m2 α t) (Ioc 0 ((1 - 2 * t) / 2)) ∧
      AntitoneOn (fun α => m2 α t - t) (Ioc 0 ((1 - 2 * t) / 2))) ∧
    ∀ α t : ℝ, α < 1 / 2 →
      HasDerivAt (fun α => ((1 - 2 * α) * (3 + 2 * α) - 4 * t) / (1 - 2 * α) ^ 2)
        (8 * (1 - 2 * α - 2 * t) / (1 - 2 * α) ^ 3) α :=
  Coverage.EqA.cov_eq42_monotone_proved A

/-- Section 4.2, the fourth column of Table 2: `∂_α (U/s) = (4 + 8α)/(C√(C - 4t))`;
first row: the derivative is at most `1.51`, `U/s` at `α = 0` increases with `t` and is at most
`2 arcsin (1/√3) < 1.240`; second row: the derivative is convex in `α` and increasing in `t`, the
mean of its values at `α = 0, 0.10` and `t = 0.40` is below `1.523`, and the `α = 0` value is
`arcsin (2√(0.4/3))/√0.4 < 1.295`; third row: `U/s - 1.4α` is convex in `α` on `[0, 1/2 - t]`,
`arctan (1/√(1 - t))` has derivative `1/(2(2 - t)√(1 - t))`, the junction expression is convex
in `t` on `[0.4, 0.5]`, and the endpoint values are below `1.353`. -/
theorem cov_eq42_deficit_rows :
    let Cf : ℝ → ℝ := fun α => (1 - 2 * α) * (3 + 2 * α)
    let Us : ℝ → ℝ → ℝ := fun α t => arcsin (2 * √t / √(Cf α)) / √t
    let dUs : ℝ → ℝ → ℝ := fun α t => (4 + 8 * α) / (Cf α * √(Cf α - 4 * t))
    (∀ α t : ℝ, 0 < t → α < 1 / 2 → 4 * t < Cf α →
      HasDerivAt (fun α => Us α t) (dUs α t) α) ∧
    (∀ α ∈ Icc (0 : ℝ) (1 / 10), ∀ t ∈ Ioc (0 : ℝ) (1 / 4), dUs α t ≤ 151 / 100) ∧
    MonotoneOn (fun t => Us 0 t) (Ioc 0 (1 / 2)) ∧
    Us 0 (1 / 4) = 2 * arcsin (1 / √3) ∧ 2 * arcsin (1 / √3) < (1240 / 1000 : ℝ) ∧
    (∀ t ∈ Icc (1 / 4 : ℝ) (2 / 5), ConvexOn ℝ (Icc 0 (1 / 10)) (fun α => dUs α t)) ∧
    (∀ α ∈ Icc (0 : ℝ) (1 / 10), MonotoneOn (fun t => dUs α t) (Icc (1 / 4) (2 / 5))) ∧
    (dUs 0 (2 / 5) + dUs (1 / 10) (2 / 5)) / 2 < 1523 / 1000 ∧
    Us 0 (2 / 5) = arcsin (2 * √((2 / 5) / 3)) / √(2 / 5) ∧
    arcsin (2 * √((2 / 5) / 3)) / √(2 / 5) < (1295 / 1000 : ℝ) ∧
    (∀ t ∈ Ico (2 / 5 : ℝ) (1 / 2),
      ConvexOn ℝ (Icc 0 (1 / 2 - t)) (fun α => Us α t - 14 / 10 * α)) ∧
    (∀ t : ℝ, t < 1 →
      HasDerivAt (fun t => arctan (1 / √(1 - t))) (1 / (2 * (2 - t) * √(1 - t))) t) ∧
    ConvexOn ℝ (Icc (2 / 5) (1 / 2)) (fun t => arctan (1 / √(1 - t)) / √t - 14 / 10 * (1 / 2 - t)) ∧
    arctan (1 / √(1 - 2 / 5)) / √(2 / 5) - 14 / 10 * (1 / 2 - 2 / 5) < (1353 / 1000 : ℝ) ∧
    arctan (1 / √(1 - 1 / 2)) / √(1 / 2) - 14 / 10 * (1 / 2 - 1 / 2) < (1353 / 1000 : ℝ) ∧
    Us 0 (1 / 2) < 1353 / 1000 :=
  Coverage.EqA.cov_eq42_deficit_rows_proved

/-- Section 4.2, the fourth column of Table 2, the family side:
`sin β₁/s ≥ α/√(m² + α² t/(1 - t))`, which exceeds `1.60α` in the first row; in the second row
`m² ≤ 3/7` and `sin β₁/s > 1.51α`; in the third row `m² ≤ 1/2` and `β₁/s > 1.4α`. -/
theorem cov_eq42_width1 (p : Params) (hp : p.Admissible) (hα : p.α ≤ 1 / 10) (ht : p.t ≤ p.tj) :
    let m := p.s * p.α * p.H0
    p.α / √(m ^ 2 + p.α ^ 2 * p.t / (1 - p.t)) ≤ sin (p.width 0) / p.s ∧
    (p.t ≤ 1 / 4 → 160 / 100 * p.α < p.α / √(m ^ 2 + p.α ^ 2 * p.t / (1 - p.t))) ∧
    (1 / 4 ≤ p.t → p.t ≤ 2 / 5 → m ^ 2 ≤ 3 / 7 ∧ 151 / 100 * p.α < sin (p.width 0) / p.s) ∧
    (2 / 5 ≤ p.t → m ^ 2 ≤ 1 / 2 ∧ 14 / 10 * p.α < p.width 0 / p.s) :=
  Coverage.EqA.cov_eq42_width1_proved p hp hα ht

/-- Section 4.2, Table 2: for `α ≤ 1/10` and `t` in each row (the last row on both
branches through `t = 1/2`), `K ≤` and `c = cos U ≤` the row bounds, `U - β₁ ≤ D₀ s`, and with
`h` a widest horizontal wall, `θ = A_h` and `y = tan (L/2)/s`: `y ≤ y₀ + (y₄₅ - y₀) 4θ/π` for
`θ ≤ π/4` and `y ≤ y₄₅` for `θ ≥ π/4`. -/
theorem cov_eq42_table2 :
    let row : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun t₀ t₁ Kb cb Db y₀ y₄₅ =>
      ∀ p : Params, p.Admissible → p.α ≤ 1 / 10 → t₀ ≤ p.t → p.t ≤ t₁ →
        p.t * (p.α * p.H0) ^ 2 - p.t ≤ Kb ∧ cos (π / 2 - p.width 1) ≤ cb ∧
        π / 2 - p.width 1 - p.width 0 ≤ Db * p.s ∧
        ∀ h, (∀ j, p.z j ≤ p.z h) → 0 < π / 2 - ∑ i, p.width i →
          (p.A h ≤ π / 4 →
            tan ((π / 2 - ∑ i, p.width i) / 2) / p.s ≤ y₀ + (y₄₅ - y₀) * (4 * p.A h / π)) ∧
          (π / 4 ≤ p.A h → tan ((π / 2 - ∑ i, p.width i) / 2) / p.s ≤ y₄₅)
    row 0 (1 / 4) (1 / 3) 1 (1240 / 1000) (196 / 1000) 0 ∧
    row (1 / 4) (2 / 5) (125 / 1000) (817 / 1000) (1307 / 1000) (227 / 1000) (3 / 1000) ∧
    row (2 / 5) (1 / 2) (30 / 1000) (684 / 1000) (1353 / 1000) (250 / 1000) (27 / 1000) :=
  Coverage.Table2.cov_eq42_table2_proved

/-- Section 4.2, angular interpolation: with `F(x) = b(sin x)/s` and `h` a widest wall,
`θ = A_h ≤ π/3`, every horizontal half-width is `s F(π/2 - A)`, and the horizontal sum divided by
`s` is at least `J(θ)`, which is `F(π/2 - θ) + F(θ)` up to `π/4` and
`2F(π/2 - θ) + F(2θ - π/2)` above; both formulas are concave; `J(0) = F(π/2)`,
`J(π/4) = 2F(π/4)`, `J(π/3) = 3F(π/6)`. -/
theorem cov_eq42_J (p : Params) (hp : p.Admissible) (h : Fin 3) (hmax : ∀ j, p.z j ≤ p.z h) :
    let K := p.t * (p.α * p.H0) ^ 2 - p.t
    let F : ℝ → ℝ := fun x => arctan (p.s * sin x / √(1 + K * sin x ^ 2)) / p.s
    let J : ℝ → ℝ := fun θ =>
      if θ ≤ π / 4 then F (π / 2 - θ) + F θ else 2 * F (π / 2 - θ) + F (2 * θ - π / 2)
    p.A h ≤ π / 3 ∧ (∀ m, p.width (hw m) = p.s * F (π / 2 - p.A m)) ∧
    J (p.A h) ≤ (∑ m, p.width (hw m)) / p.s ∧
    ConcaveOn ℝ (Icc 0 (π / 4)) (fun θ => F (π / 2 - θ) + F θ) ∧
    ConcaveOn ℝ (Icc (π / 4) (π / 3)) (fun θ => 2 * F (π / 2 - θ) + F (2 * θ - π / 2)) ∧
    J 0 = F (π / 2) ∧ J (π / 4) = 2 * F (π / 4) ∧ J (π / 3) = 3 * F (π / 6) :=
  Coverage.EqA.cov_eq42_J_proved p hp h hmax

/-- Section 4.2, angular interpolation: if `U - β₁ ≤ D₀ s` with `0 ≤ D₀ ≤ 1.4`, then
`y = tan (L/2)/s ≤ (1/s) tan ((s/2) max {0, D₀ - J(θ)})`; the right side is convex in `θ` on
`[0, π/4]` and on `[π/4, π/3]`, and `tan (s X/2)/s` increases with `s` on `(0, 1]` for fixed `0 ≤ X ≤ 1.4`. -/
theorem cov_eq42_ybound (p : Params) (hp : p.Admissible) (D₀ : ℝ) (hD₀ : 0 ≤ D₀)
    (hD₀' : D₀ ≤ 14 / 10) (hD : π / 2 - p.width 1 - p.width 0 ≤ D₀ * p.s) (h : Fin 3)
    (hmax : ∀ j, p.z j ≤ p.z h) :
    let K := p.t * (p.α * p.H0) ^ 2 - p.t
    let F : ℝ → ℝ := fun x => arctan (p.s * sin x / √(1 + K * sin x ^ 2)) / p.s
    let J : ℝ → ℝ := fun θ =>
      if θ ≤ π / 4 then F (π / 2 - θ) + F θ else 2 * F (π / 2 - θ) + F (2 * θ - π / 2)
    let Y : ℝ → ℝ := fun θ => tan (p.s / 2 * max 0 (D₀ - J θ)) / p.s
    (0 < π / 2 - ∑ i, p.width i → tan ((π / 2 - ∑ i, p.width i) / 2) / p.s ≤ Y (p.A h)) ∧
    ConvexOn ℝ (Icc 0 (π / 4)) Y ∧ ConvexOn ℝ (Icc (π / 4) (π / 3)) Y ∧
    ∀ X ∈ Icc (0 : ℝ) (14 / 10), MonotoneOn (fun s => tan (s * X / 2) / s) (Ioc 0 1) :=
  Coverage.EqA.cov_eq42_ybound_proved p hp D₀ hD₀ hD₀' hD h hmax

/-- Section 4.2, angular interpolation, the row lower bounds on `F`: first row
`m² ≤ 0.375` and `F ≥ z/√(1 + 0.375 z²)`; second row `m² ≤ 3/7 < 0.43` and `F ≥ f + 0.25 f³/6`
with `f = z/√(1 + 0.43 z²)`; third row `F ≥ arctan (z/√(2(1 + 0.030 z²)))/√0.5` (here `z = sin x`);
and for the equilateral triangle the half-widths alone cover `π/2`. All this for `α ≤ 1/10`, the last statement for `t ≤ 13/25`. -/
theorem cov_eq42_rowF (p : Params) (hp : p.Admissible) (hα : p.α ≤ 1 / 10) :
    let K := p.t * (p.α * p.H0) ^ 2 - p.t
    let F : ℝ → ℝ := fun x => arctan (p.s * sin x / √(1 + K * sin x ^ 2)) / p.s
    (p.t ≤ 1 / 4 → p.t * (p.α * p.H0) ^ 2 ≤ 375 / 1000 ∧
      ∀ x ∈ Icc 0 (π / 2), sin x / √(1 + 375 / 1000 * sin x ^ 2) ≤ F x) ∧
    (1 / 4 ≤ p.t → p.t ≤ 2 / 5 → p.t * (p.α * p.H0) ^ 2 ≤ 3 / 7 ∧ (3 / 7 : ℝ) < 43 / 100 ∧
      ∀ x ∈ Icc 0 (π / 2),
        sin x / √(1 + 43 / 100 * sin x ^ 2) +
          25 / 100 * (sin x / √(1 + 43 / 100 * sin x ^ 2)) ^ 3 / 6 ≤ F x) ∧
    (2 / 5 ≤ p.t → p.t ≤ 1 / 2 → ∀ x ∈ Icc 0 (π / 2),
      arctan (sin x / √(2 * (1 + 30 / 1000 * sin x ^ 2))) / √(1 / 2) ≤ F x) ∧
    (p.t ≤ 13 / 25 → (∀ h, p.A h = π / 3) → π / 2 ≤ ∑ i, p.width i) :=
  Coverage.EqB.cov_eq42_rowF_proved p hp hα

/-- Section 4.2, the first distinguished wall: the margin identity
`(g cos U - sin β₁)/s = (sin β₁/s)(I/α - 2)` with `ν I/α + H² cos² U = 1` (from
`C = 4 - (1 + 2α)²`) and `(v₁ · u₂) cos U = a s ξ c - H² c² = I/α - 1`; the case bounds; the
gain exceeds `0.26`; `g > 0`; and for `y = tan r/s ≤ 1/4` the gain exceeds
`y (cos β₁ - g sin U)`, so wall 1 is strictly cleared at radius `r`. -/
theorem cov_eq42_wall1 (p : Params) (hp : p.Admissible) (hα : p.α ≤ 1 / 10) (ht : p.t ≤ p.tj) :
    let U := π / 2 - p.width 1
    let c := cos U
    let m := p.s * p.α * p.H0
    let ξ := p.pole 1 0 / p.s
    let I := m * ξ * c
    let ν := p.α * (1 + 2 * p.α) * p.t / ((1 - 2 * p.α) * (1 - p.t))
    let a := (1 / 2 + p.δ) * p.H0
    let g := ⟪p.pole 0, p.pole 1⟫
    let gain := sin (p.width 0) / p.s * (I / p.α - 2)
    (g * cos U - sin (p.width 0)) / p.s = gain ∧ p.C = 4 - (1 + 2 * p.α) ^ 2 ∧
    ν * I / p.α + p.H ^ 2 * c ^ 2 = 1 ∧
    ⟪p.scaledPole 0, p.pole 1⟫ * c = a * p.s * ξ * c - p.H ^ 2 * c ^ 2 ∧
    a * p.s * ξ * c - p.H ^ 2 * c ^ 2 = I / p.α - 1 ∧
    (p.α ≤ 8 / 100 → 206 / 1000 < I - 2 * p.α ∧ m ^ 2 + p.α ^ 2 * p.t / (1 - p.t) ≤ 51 / 100) ∧
    (8 / 100 ≤ p.α → 175 / 1000 ≤ I - 2 * p.α ∧ m ^ 2 ≤ 42 / 100 ∧
      p.α ^ 2 * p.t / (1 - p.t) < 8 / 1000) ∧
    26 / 100 < gain ∧ 0 < g ∧
    ∀ r, 0 ≤ r → r < π / 2 → tan r / p.s ≤ 1 / 4 →
      tan r / p.s * (cos (p.width 0) - g * sin U) < gain ∧
        sin (p.width 0 + r) < g * cos (U - r) :=
  Coverage.EqB.cov_eq42_wall1_proved p hp hα ht

/-- Section 4.2, the remaining horizontal walls: with `h` a widest wall, `θ = A_h`,
`y = tan (L/2)/s`, `W = I(1 + s tan U y)`, `P = (1 - W) cos θ + √(1 + K cos² θ) y`:
`W < 1` and `0 < P ≤ P₀ = (2/3) cos θ + √(1 + K) y ≤ cos θ`. -/
theorem cov_eq42_P (p : Params) (hp : p.Admissible) (hα : p.α ≤ 1 / 10) (ht : p.t ≤ p.tj)
    (hL : ∑ i, p.width i < π / 2) (h : Fin 3) (hmax : ∀ j, p.z j ≤ p.z h) :
    let U := π / 2 - p.width 1
    let y := tan ((π / 2 - ∑ i, p.width i) / 2) / p.s
    let K := p.t * (p.α * p.H0) ^ 2 - p.t
    let I := (p.s * p.α * p.H0) * (p.pole 1 0 / p.s) * cos U
    let W := I * (1 + p.s * tan U * y)
    let θ := p.A h
    W < 1 ∧ 0 < (1 - W) * cos θ + √(1 + K * cos θ ^ 2) * y ∧
    (1 - W) * cos θ + √(1 + K * cos θ ^ 2) * y ≤ 2 / 3 * cos θ + √(1 + K) * y ∧
    2 / 3 * cos θ + √(1 + K) * y ≤ cos θ :=
  Coverage.EqB.cov_eq42_P_proved p hp hα ht hL h hmax

/-- Section 4.2, the remaining horizontal walls, the `α` allowance:
`1 + W ≤ (4 + y)/3 + (4α/9)(1 + y)`, the `α` term is at most `5α/9 < V - 2/√3`, and increasing one
component increases the Euclidean norm by at most the same amount. -/
theorem cov_eq42_allowance (p : Params) (hp : p.Admissible) (hα : p.α ≤ 1 / 10)
    (ht : p.t ≤ p.tj) :
    let U := π / 2 - p.width 1
    let I := (p.s * p.α * p.H0) * (p.pole 1 0 / p.s) * cos U
    (∀ y ∈ Icc (0 : ℝ) (1 / 4), 1 + I * (1 + p.s * tan U * y) ≤ (4 + y) / 3 + 4 * p.α / 9 * (1 + y) ∧
      4 * p.α / 9 * (1 + y) ≤ 5 * p.α / 9) ∧
    5 * p.α / 9 < sin U / p.s - 2 / √3 ∧
    ∀ a b δ : ℝ, 0 ≤ δ → √(a ^ 2 + (b + δ) ^ 2) ≤ √(a ^ 2 + b ^ 2) + δ :=
  Coverage.EqB.cov_eq42_allowance_proved p hp hα ht

/-- Section 4.2, (S2): with `h` a widest wall, `θ = A_h`, `j, k` the other two walls and
`R_i` the right side of (S1), `R_i ≤ T + 5α/9` with `T` the two printed expressions; hence (S2)
gives `√(P² + R_i²) + c y < V`. -/
theorem cov_eq42_S2 (p : Params) (hp : p.Admissible) (hα : p.α ≤ 1 / 10) (ht : p.t ≤ p.tj)
    (hL : ∑ i, p.width i < π / 2) (h j k : Fin 3) (hhj : h ≠ j) (hhk : h ≠ k) (hjk : j ≠ k)
    (hmax : ∀ m, p.z m ≤ p.z h) :
    let U := π / 2 - p.width 1
    let y := tan ((π / 2 - ∑ i, p.width i) / 2) / p.s
    let K := p.t * (p.α * p.H0) ^ 2 - p.t
    let I := (p.s * p.α * p.H0) * (p.pole 1 0 / p.s) * cos U
    let W := I * (1 + p.s * tan U * y)
    let θ := p.A h
    let P := (1 - W) * cos θ + √(1 + K * cos θ ^ 2) * y
    let P₀ := 2 / 3 * cos θ + √(1 + K) * y
    let T : ℝ := if θ ≤ π / 4 then (4 + y) / 3 * sin θ + y * √(1 + K * sin θ ^ 2) / cos θ
      else (4 + y) / (3 * √2) + y * √(2 + K)
    let R : Fin 3 → ℝ := fun i =>
      (sin (π / 2 - p.A i) + |P * sin (θ - (π / 2 - p.A i)) - W * sin (π / 2 - p.A i)| +
        y * √(1 + K * sin (π / 2 - p.A i) ^ 2)) / √(1 - sin (θ - (π / 2 - p.A i)) ^ 2)
    (∀ i ∈ ({j, k} : Set (Fin 3)), R i ≤ T + 5 * p.α / 9) ∧
    (√(P₀ ^ 2 + T ^ 2) + cos U * y < 2 / √3 →
      ∀ i ∈ ({j, k} : Set (Fin 3)), √(P ^ 2 + R i ^ 2) + cos U * y < sin U / p.s) :=
  Coverage.EqB.cov_eq42_S2_proved p hp hα ht hL h j k hhj hhk hjk hmax

/-- Section 4.2, (S2) above `π/4`: in each row of Table 2, with `y₄₅` for `y`,
`√(P₀² + T²) + c y₄₅ < 2/√3` for every `θ ∈ [π/4, π/3]`. -/
theorem cov_eq42_S2_upper :
    let row : ℝ → ℝ → ℝ → Prop := fun K c y₄₅ =>
      ∀ θ ∈ Icc (π / 4) (π / 3),
        √((2 / 3 * cos θ + √(1 + K) * y₄₅) ^ 2 +
          ((4 + y₄₅) / (3 * √2) + y₄₅ * √(2 + K)) ^ 2) + c * y₄₅ < 2 / √3
    row (1 / 3) 1 0 ∧ row (125 / 1000) (817 / 1000) (3 / 1000) ∧
    row (30 / 1000) (684 / 1000) (27 / 1000) :=
  Coverage.EqB.cov_eq42_S2_upper_proved

/-- Section 4.2, (S2) below `π/4`: the node bounds `S_e ≥ sin (eπ/16)`,
`C_e ≥ cos (eπ/16)`, `c_e ≤ cos (eπ/16)`; the allowance `(π/16)²/8 < 0.005` and the interpolation
bound between nodes; the 24 comparisons; and `1.153 < 2/√3`. -/
theorem cov_eq42_comparisons :
    let K : Fin 3 → ℝ := ![1 / 3, 125 / 1000, 30 / 1000]
    let c : Fin 3 → ℝ := ![1, 817 / 1000, 684 / 1000]
    let y₀ : Fin 3 → ℝ := ![196 / 1000, 227 / 1000, 250 / 1000]
    let y₄₅ : Fin 3 → ℝ := ![0, 3 / 1000, 27 / 1000]
    let S : Fin 5 → ℝ := ![0, 19510 / 100000, 38269 / 100000, 55558 / 100000, 70711 / 100000]
    let Cu : Fin 5 → ℝ := ![1, 98079 / 100000, 92388 / 100000, 83148 / 100000, 70711 / 100000]
    let cl : Fin 5 → ℝ := ![1, 98078 / 100000, 92387 / 100000, 83146 / 100000, 70710 / 100000]
    let Y : Fin 3 → Fin 5 → ℝ := fun r e => y₀ r + (y₄₅ r - y₀ r) * (e : ℕ) / 4
    (∀ e : Fin 5, sin ((e : ℕ) * π / 16) ≤ S e ∧ cos ((e : ℕ) * π / 16) ≤ Cu e ∧
      cl e ≤ cos ((e : ℕ) * π / 16)) ∧
    (π / 16) ^ 2 / 8 < 5 / 1000 ∧
    (∀ i : Fin 4, ∀ θ ∈ Icc ((i : ℕ) * π / 16) (((i : ℕ) + 1) * π / 16),
      sin θ ≤ (1 - (θ - (i : ℕ) * π / 16) / (π / 16)) * S i.castSucc +
        (θ - (i : ℕ) * π / 16) / (π / 16) * S i.succ + 5 / 1000 ∧
      cos θ ≤ (1 - (θ - (i : ℕ) * π / 16) / (π / 16)) * Cu i.castSucc +
        (θ - (i : ℕ) * π / 16) / (π / 16) * Cu i.succ + 5 / 1000) ∧
    (∀ r : Fin 3, ∀ i : Fin 4, ∀ e ∈ ({i.castSucc, i.succ} : Finset (Fin 5)),
      (2 / 3 * (Cu e + 5 / 1000) + √(1 + K r) * Y r e) ^ 2 +
        ((4 + Y r i.castSucc) * (S e + 5 / 1000) / 3 +
          Y r e * √(1 + K r * S i.succ ^ 2) / cl i.succ) ^ 2
        < (1153 / 1000 - c r * Y r e) ^ 2) ∧
    (1153 / 1000 : ℝ) < 2 / √3 :=
  Coverage.EqB.cov_eq42_comparisons_proved

/-- Section 4.3, interior branch through `t = 1/2`: `2/3 ≤ E ≤ 1`; `b` is the smaller root
of `b = E + α(1 + 2E + b²)` and `1 ≤ b < 1.536`; `N = b² + 1 + E`, `c = 1/√N`, `I = b/N`,
`m = s`, `K = 0`; `c < 0.613` and `s tan U < 1.30`. -/
theorem cov_eq43_rows (p : Params) (hp : p.Admissible) (hα : p.α ≤ 1 / 10) (h1 : p.tj ≤ p.t)
    (h2 : p.t ≤ 1 / 2) :
    let b := (1 / 2 - p.δ) * p.H0
    let E := p.t / (1 - p.t)
    let N := b ^ 2 + 1 + E
    let U := π / 2 - p.width 1
    2 / 3 ≤ E ∧ E ≤ 1 ∧ 1 ≤ b ∧ b < 1536 / 1000 ∧
    b = E + p.α * (1 + 2 * E + b ^ 2) ∧
    b = (1 - √(1 - 4 * p.α * (E + p.α * (1 + 2 * E)))) / (2 * p.α) ∧
    cos U = 1 / √N ∧ (p.s * p.α * p.H0) * (p.pole 1 0 / p.s) * cos U = b / N ∧
    p.s * p.α * p.H0 = p.s ∧ p.t * (p.α * p.H0) ^ 2 - p.t = 0 ∧
    cos U < 613 / 1000 ∧ p.s * tan U < 130 / 100 :=
  Coverage.EqC.cov_eq43_rows_proved p hp hα h1 h2

/-- Sections 4.3 and 4.4: the smaller root `b(α, E)` increases in both arguments,
equals one at the junction `E = (1 - 2α)/(1 + 2α)`, is `(1 - √0.48)/0.20 < 1.536` at
`α = 1/10, E = 1`, and is below `1.684` at `α = 1/10, E = 13/12`. -/
theorem cov_eq43_root :
    let bb : ℝ → ℝ → ℝ := fun α E => (1 - √(1 - 4 * α * (E + α * (1 + 2 * E)))) / (2 * α)
    (∀ E ∈ Icc (2 / 3 : ℝ) (13 / 12), MonotoneOn (fun α => bb α E) (Ioc 0 (1 / 10))) ∧
    (∀ α ∈ Ioc (0 : ℝ) (1 / 10), MonotoneOn (bb α) (Icc (2 / 3) (13 / 12))) ∧
    (∀ α ∈ Ioc (0 : ℝ) (1 / 10), bb α ((1 - 2 * α) / (1 + 2 * α)) = 1) ∧
    bb (1 / 10) 1 = (1 - √(48 / 100)) / (20 / 100) ∧ (1 - √(48 / 100)) / (20 / 100) < (1536 / 1000 : ℝ) ∧
    bb (1 / 10) (13 / 12) < 1684 / 1000 :=
  Coverage.EqC.cov_eq43_root_proved

/-- Section 4.3, (S3): on the interior branch through `t = 1/2`,
`U - β₁ ≤ arctan (s/(1 - t))`. -/
theorem cov_eq43_S3 (p : Params) (hp : p.Admissible) (hα : p.α ≤ 1 / 10) (h1 : p.tj ≤ p.t)
    (h2 : p.t ≤ 1 / 2) :
    π / 2 - p.width 1 - p.width 0 ≤ arctan (p.s / (1 - p.t)) :=
  Coverage.EqC.cov_eq43_S3_proved p hp hα h1 h2

/-- Section 4.3, (S4): with `E = s²/(1 - s²)` and `K₀ = s/(1 - s²) = √(E(1 + E))`, (S4)
holds for `√0.4 ≤ s ≤ √0.5` and `0 ≤ α ≤ 1/10`; at `α = 0` it is `1 - s² - s³ ≥ 0`; at
`α = 1/10`, multiplied by `20(1 - s²)³/(1 - s)`, it is `22s(1 - s² - s³) ≥ (1 + s)(1 + (1 - s²)²)`;
the left side decreases; up to `0.70` it exceeds `2.57` while the right side is below `2.33`, and
from `0.70` upward it exceeds `2.27` while the right side is below `2.16`. -/
theorem cov_eq43_S4 :
    let E : ℝ → ℝ := fun s => s ^ 2 / (1 - s ^ 2)
    let K₀ : ℝ → ℝ := fun s => s / (1 - s ^ 2)
    let gap : ℝ → ℝ → ℝ := fun α s =>
      (1 + α) * (1 + K₀ s ^ 2) * K₀ s -
        (K₀ s ^ 2 * (1 + E s) + α / 2 * ((1 + E s) ^ 2 + 1 + 2 * K₀ s ^ 2 * (1 + E s)))
    (∀ s ∈ Ioo (0 : ℝ) 1, K₀ s = √(E s * (1 + E s))) ∧
    (∀ s ∈ Icc (√(2 / 5)) (√(1 / 2)), ∀ α ∈ Icc (0 : ℝ) (1 / 10), 0 ≤ gap α s) ∧
    (∀ s ∈ Ioo (0 : ℝ) 1, (0 ≤ gap 0 s ↔ 0 ≤ 1 - s ^ 2 - s ^ 3)) ∧
    (∀ s ∈ Ioo (0 : ℝ) 1, gap (1 / 10) s * (20 * (1 - s ^ 2) ^ 3 / (1 - s)) =
      22 * s * (1 - s ^ 2 - s ^ 3) - (1 + s) * (1 + (1 - s ^ 2) ^ 2)) ∧
    (∀ s ∈ Icc (√(2 / 5)) (√(1 / 2)), 0 ≤ 1 - s ^ 2 - s ^ 3 ∧
      (1 + s) * (1 + (1 - s ^ 2) ^ 2) ≤ 22 * s * (1 - s ^ 2 - s ^ 3)) ∧
    AntitoneOn (fun s => 22 * s * (1 - s ^ 2 - s ^ 3)) (Icc (√(2 / 5)) (√(1 / 2))) ∧
    (∀ s ∈ Icc (√(2 / 5)) (70 / 100), 257 / 100 < 22 * s * (1 - s ^ 2 - s ^ 3) ∧
      (1 + s) * (1 + (1 - s ^ 2) ^ 2) < 233 / 100) ∧
    (∀ s ∈ Icc (70 / 100) (√(1 / 2)), 227 / 100 < 22 * s * (1 - s ^ 2 - s ^ 3) ∧
      (1 + s) * (1 + (1 - s ^ 2) ^ 2) < 216 / 100) :=
  Coverage.EqC.cov_eq43_S4_proved

/-- Section 4.3: `arctan (s/(1 - s²))` has derivative `(1 + s²)/(1 - s² + s⁴)`, which
increases on `[0, √0.5]`; so `arctan (K₀)/s` increases and stays below `1.353` on
`[√0.4, √0.5]`. -/
theorem cov_eq43_arctan :
    (∀ s ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun s => arctan (s / (1 - s ^ 2))) ((1 + s ^ 2) / (1 - s ^ 2 + s ^ 4)) s) ∧
    MonotoneOn (fun s => (1 + s ^ 2) / (1 - s ^ 2 + s ^ 4)) (Icc 0 (√(1 / 2))) ∧
    MonotoneOn (fun s => arctan (s / (1 - s ^ 2)) / s) (Ioc 0 (√(1 / 2))) ∧
    ∀ s ∈ Icc (√(2 / 5)) (√(1 / 2)), arctan (s / (1 - s ^ 2)) / s < 1353 / 1000 :=
  Coverage.EqC.cov_eq43_arctan_proved

/-- Section 4.3, (S5): `v₁ · v₂ = E(1 + α)/α`; the strict wall-1 test at radius `r` is
(S5) with `y = tan r/s`; `b = [E + α(1 + 2E)]/(1 - αb)`, `b/E < 1.35/0.846 < 1.60`,
`N/E ≤ 2.56E + 1 + 1/E ≤ 4.56`, `s tan U > 0.81`, the square root is at most one, the bilinear
inequality holds on `[0, 0.10] × [0, 0.250]`, and (S5) holds for `0 ≤ y ≤ 1/4`. -/
theorem cov_eq43_S5 (p : Params) (hp : p.Admissible) (hα : p.α ≤ 1 / 10) (h1 : p.tj ≤ p.t)
    (h2 : p.t ≤ 1 / 2) :
    let b := (1 / 2 - p.δ) * p.H0
    let E := p.t / (1 - p.t)
    let N := b ^ 2 + 1 + E
    let U := π / 2 - p.width 1
    let M₁ := (1 + p.α) * E / N
    let g := ⟪p.pole 0, p.pole 1⟫
    let sq := √((1 - p.α * b) ^ 2 + p.α ^ 2 * E)
    ⟪p.scaledPole 0, p.scaledPole 1⟫ = E * (1 + p.α) / p.α ∧
    (∀ r, 0 ≤ r → r < π / 2 →
      (sin (p.width 0 + r) < g * cos (U - r) ↔
        p.α + tan r / p.s * p.s * sq < M₁ * (1 + tan r / p.s * p.s * tan U))) ∧
    b = (E + p.α * (1 + 2 * E)) / (1 - p.α * b) ∧
    b / E < 135 / 100 / (846 / 1000) ∧ (135 / 100 : ℝ) / (846 / 1000) < 160 / 100 ∧
    N / E ≤ 256 / 100 * E + 1 + 1 / E ∧ 256 / 100 * E + 1 + 1 / E ≤ 456 / 100 ∧
    81 / 100 < p.s * tan U ∧ sq ≤ 1 ∧
    (∀ α ∈ Icc (0 : ℝ) (1 / 10), ∀ y ∈ Icc (0 : ℝ) (1 / 4),
      α + 708 / 1000 * y < (1 + α) * (1 + 81 / 100 * y) / (456 / 100)) ∧
    ∀ y ∈ Icc (0 : ℝ) (1 / 4), p.α + y * p.s * sq < M₁ * (1 + y * p.s * tan U) :=
  Coverage.EqC.cov_eq43_S5_proved p hp hα h1 h2

/-- Section 4.3, the horizontal tests: `1/3 ≤ I ≤ √(1 - t)/2 < 0.388` (with
`3b - b² ≥ 2 ≥ 1 + E`); `V ≥ V_* = 2/√3` and `I ≤ 1/3 + 0.71(V - V_*)`;
`1 + W ≤ (4 + y)/3 + 0.10y + 0.71(1 + 1.30y)(V - V_*)` with last coefficient below one;
`c + 0.071 < 0.684` and `0.10/√2 < 0.071`; and with `h` a widest wall,
`P ≤ (2/3) cos θ + y ≤ cos θ`. -/
theorem cov_eq43_horizontal (p : Params) (hp : p.Admissible) (hα : p.α ≤ 1 / 10)
    (h1 : p.tj ≤ p.t) (h2 : p.t ≤ 1 / 2) :
    let b := (1 / 2 - p.δ) * p.H0
    let E := p.t / (1 - p.t)
    let N := b ^ 2 + 1 + E
    let U := π / 2 - p.width 1
    let I := b / N
    let V := sin U / p.s
    1 / 3 ≤ I ∧ I ≤ √(1 - p.t) / 2 ∧ √(1 - p.t) / 2 < 388 / 1000 ∧ 2 ≤ 3 * b - b ^ 2 ∧
    1 + E ≤ 2 ∧ 2 / √3 ≤ V ∧ I ≤ 1 / 3 + 71 / 100 * (V - 2 / √3) ∧
    (∀ y ∈ Icc (0 : ℝ) (1 / 4),
      1 + I * (1 + p.s * tan U * y) ≤
        (4 + y) / 3 + 10 / 100 * y + 71 / 100 * (1 + 130 / 100 * y) * (V - 2 / √3) ∧
      71 / 100 * (1 + 130 / 100 * y) < 1) ∧
    cos U + 71 / 1000 < 684 / 1000 ∧ 10 / 100 / √2 < (71 / 1000 : ℝ) ∧
    ∀ h, (∀ j, p.z j ≤ p.z h) → 0 < π / 2 - ∑ i, p.width i →
      (1 - I * (1 + p.s * tan U * (tan ((π / 2 - ∑ i, p.width i) / 2) / p.s))) * cos (p.A h) +
          tan ((π / 2 - ∑ i, p.width i) / 2) / p.s ≤
        2 / 3 * cos (p.A h) + tan ((π / 2 - ∑ i, p.width i) / 2) / p.s ∧
      2 / 3 * cos (p.A h) + tan ((π / 2 - ∑ i, p.width i) / 2) / p.s ≤ cos (p.A h) :=
  Coverage.EqC.cov_eq43_horizontal_proved p hp hα h1 h2

/-- Sections 4.3 and 4.4: at `b = 1`, `V = 1/√(t(2 - t))` and
`I = (1 - t)/(2 - t)`, equal to `2/√3` and `1/3` at `t = 1/2`; the ratio of their
`t`-derivatives is `t^{3/2}/((1 - t)√(2 - t)) < 0.58` on `[0.4, 0.5]`; at fixed `t` the ratio of
`b`-derivatives is `dI/dV = t V (1 + E - b²)/b`, and it is at most `√t` for `b ≥ 1`. -/
theorem cov_eq43_V :
    (∀ t ∈ Icc (2 / 5 : ℝ) (13 / 25),
      let E := t / (1 - t)
      let I : ℝ → ℝ := fun b => b / (b ^ 2 + 1 + E)
      let V : ℝ → ℝ := fun b => √((b ^ 2 + E) / (b ^ 2 + 1 + E)) / √t
      V 1 = 1 / √(t * (2 - t)) ∧ I 1 = (1 - t) / (2 - t) ∧
      ∀ b, 1 ≤ b → deriv I b / deriv V b = t * V b * (1 + E - b ^ 2) / b ∧
        t * V b * (1 + E - b ^ 2) / b ≤ √t) ∧
    1 / √((1 / 2 : ℝ) * (2 - 1 / 2)) = 2 / √3 ∧ (1 - (1 / 2 : ℝ)) / (2 - 1 / 2) = 1 / 3 ∧
    (∀ t ∈ Ioo (0 : ℝ) 1,
      deriv (fun t => (1 - t) / (2 - t)) t / deriv (fun t => 1 / √(t * (2 - t))) t =
        t * √t / ((1 - t) * √(2 - t))) ∧
    ∀ t ∈ Icc (2 / 5 : ℝ) (1 / 2), t * √t / ((1 - t) * √(2 - t)) < 58 / 100 :=
  Coverage.EqC.cov_eq43_V_proved

/-- Section 4.4, continuation to `t = 13/25`: the interior branch holds, `1 ≤ E ≤ 13/12`,
`E ≤ b < 1.684`, `c < 0.578`, `s tan U < 1.43`. -/
theorem cov_eq44_rows (p : Params) (hp : p.Admissible) (hα : p.α ≤ 1 / 10) (h1 : 1 / 2 ≤ p.t)
    (h2 : p.t ≤ 13 / 25) :
    let b := (1 / 2 - p.δ) * p.H0
    let E := p.t / (1 - p.t)
    let U := π / 2 - p.width 1
    p.tj ≤ p.t ∧ 1 ≤ E ∧ E ≤ 13 / 12 ∧ E ≤ b ∧ b < 1684 / 1000 ∧ cos U < 578 / 1000 ∧
    p.s * tan U < 143 / 100 :=
  Coverage.EqD.cov_eq44_rows_proved p hp hα h1 h2

/-- Section 4.4, the deficit: the shortfall in (S4) is at most `0.071` (the reduced
difference at `α = 1/10` exceeds `1.64 - 2.153`, and `0.513 · 0.293/(20 · 0.48³) < 0.071`);
`D₁ ≥ 1 - 2α²(1 + E) ≥ 0.958`; `tan²(U - β₁) - K₀² ≤ 2α(0.071)/D₁ < 0.015`; the tangent exceeds
`K₀ ≥ √2` by at most `0.015/(2√2)`; the arctangent slope is at most `1/3` above `K₀`;
`arctan (K₀)/s < 1.366`; so `(U - β₁)/s < 1.370`. -/
theorem cov_eq44_deficit (p : Params) (hp : p.Admissible) (hα : p.α ≤ 1 / 10) (h1 : 1 / 2 ≤ p.t)
    (h2 : p.t ≤ 13 / 25) :
    let E := p.t / (1 - p.t)
    let K₀ := p.s / (1 - p.t)
    let R := √((E + p.α * (1 + E)) ^ 2 + E)
    let D₁ := 1 + 2 * p.α * (R - E) - 2 * p.α ^ 2 * (1 + E)
    let D := π / 2 - p.width 1 - p.width 0
    let gap : ℝ → ℝ → ℝ := fun α s =>
      (1 + α) * (1 + (s / (1 - s ^ 2)) ^ 2) * (s / (1 - s ^ 2)) -
        ((s / (1 - s ^ 2)) ^ 2 * (1 / (1 - s ^ 2)) + α / 2 * ((1 / (1 - s ^ 2)) ^ 2 + 1 +
          2 * (s / (1 - s ^ 2)) ^ 2 * (1 / (1 - s ^ 2))))
    (∀ s ∈ Icc (√(1 / 2)) (√(13 / 25)), ∀ α ∈ Icc (0 : ℝ) (1 / 10), -gap α s ≤ 71 / 1000) ∧
    (∀ s ∈ Icc (√(1 / 2)) (√(13 / 25)),
      164 / 100 - 2153 / 1000 < 22 * s * (1 - s ^ 2 - s ^ 3) - (1 + s) * (1 + (1 - s ^ 2) ^ 2)) ∧
    (513 / 1000 : ℝ) * (293 / 1000) / (20 * (48 / 100) ^ 3) < 71 / 1000 ∧
    958 / 1000 ≤ 1 - 2 * p.α ^ 2 * (1 + E) ∧ 1 - 2 * p.α ^ 2 * (1 + E) ≤ D₁ ∧
    tan D ^ 2 - K₀ ^ 2 ≤ 2 * p.α * (71 / 1000) / D₁ ∧ 2 * p.α * (71 / 1000) / D₁ < 15 / 1000 ∧
    √2 ≤ K₀ ∧ tan D - K₀ ≤ 15 / 1000 / (2 * √2) ∧ (∀ x, K₀ ≤ x → 1 / (1 + x ^ 2) ≤ 1 / 3) ∧
    arctan K₀ / p.s < 1366 / 1000 ∧ D < 1370 / 1000 * p.s :=
  Coverage.EqD.cov_eq44_deficit_proved p hp hα h1 h2

/-- Section 4.4, the new endpoint bounds: `β_i/s ≥ arctan (√0.52 z_i)/√0.52`, and with
`h` a widest wall, `θ = A_h`, `y = tan (L/2)/s`: `y ≤ 0.260 + (0.033 - 0.260) 4θ/π` on
`[0, π/4]` and `y ≤ 0.033 (π/3 - θ)/(π/12)` on `[π/4, π/3]` (endpoint values
`y₀ = 0.260, y₄₅ = 0.033, y₆₀ = 0`). -/
theorem cov_eq44_y (p : Params) (hp : p.Admissible) (hα : p.α ≤ 1 / 10) (h1 : 1 / 2 ≤ p.t)
    (h2 : p.t ≤ 13 / 25) :
    (∀ m, arctan (√(13 / 25) * p.z m) / √(13 / 25) ≤ p.width (hw m) / p.s) ∧
    ∀ h, (∀ j, p.z j ≤ p.z h) → 0 < π / 2 - ∑ i, p.width i →
      (p.A h ≤ π / 4 → tan ((π / 2 - ∑ i, p.width i) / 2) / p.s ≤
        260 / 1000 + (33 / 1000 - 260 / 1000) * (4 * p.A h / π)) ∧
      (π / 4 ≤ p.A h → tan ((π / 2 - ∑ i, p.width i) / 2) / p.s ≤
        33 / 1000 * ((π / 3 - p.A h) / (π / 12))) :=
  Coverage.EqD.cov_eq44_y_proved p hp hα h1 h2

/-- Section 4.4, (S5): `b/E < 1.3/(1 - 0.1684) < 1.565`, `N/E < 4.66`, `s tan U ≥ 1`, the
bilinear inequality holds on `[0, 0.10] × [0, 0.260]`, and (S5) holds for `0 ≤ y ≤ 0.26`. -/
theorem cov_eq44_S5 (p : Params) (hp : p.Admissible) (hα : p.α ≤ 1 / 10) (h1 : 1 / 2 ≤ p.t)
    (h2 : p.t ≤ 13 / 25) :
    let b := (1 / 2 - p.δ) * p.H0
    let E := p.t / (1 - p.t)
    let N := b ^ 2 + 1 + E
    let U := π / 2 - p.width 1
    let M₁ := (1 + p.α) * E / N
    let sq := √((1 - p.α * b) ^ 2 + p.α ^ 2 * E)
    b / E < 13 / 10 / (1 - 1684 / 10000) ∧ (13 / 10 : ℝ) / (1 - 1684 / 10000) < 1565 / 1000 ∧
    N / E < 466 / 100 ∧ 1 ≤ p.s * tan U ∧
    (∀ α ∈ Icc (0 : ℝ) (1 / 10), ∀ y ∈ Icc (0 : ℝ) (26 / 100),
      α + 722 / 1000 * y < (1 + α) * (1 + y) / (466 / 100)) ∧
    ∀ y ∈ Icc (0 : ℝ) (26 / 100), p.α + y * p.s * sq < M₁ * (1 + y * p.s * tan U) :=
  Coverage.EqD.cov_eq44_S5_proved p hp hα h1 h2

/-- Section 4.4, the horizontal tests: at `b = E`, `V_b = 1/√(1 - t + t²) > 1.154` and
`I_b = t(1 - t)/(1 - t + t²) ≤ 1/3`; `V ≥ V_b`, `I ≤ I_b + 0.722(V - V_b)` and `I ≥ 0.332`;
`W ≤ (1 + 1.43y)/3 + 0.722(1 + 1.43y)(V - V_b)` with last coefficient below one; and with `h` a
widest wall, `P ≤ 0.668 cos θ + y ≤ cos θ`. -/
theorem cov_eq44_horizontal (p : Params) (hp : p.Admissible) (hα : p.α ≤ 1 / 10)
    (h1 : 1 / 2 ≤ p.t) (h2 : p.t ≤ 13 / 25) :
    let b := (1 / 2 - p.δ) * p.H0
    let E := p.t / (1 - p.t)
    let N := b ^ 2 + 1 + E
    let U := π / 2 - p.width 1
    let I := b / N
    let V := sin U / p.s
    let Vb := 1 / √(1 - p.t + p.t ^ 2)
    let Ib := p.t * (1 - p.t) / (1 - p.t + p.t ^ 2)
    √((E ^ 2 + E) / (E ^ 2 + 1 + E)) / p.s = Vb ∧ E / (E ^ 2 + 1 + E) = Ib ∧
    1154 / 1000 < Vb ∧ Ib ≤ 1 / 3 ∧ Vb ≤ V ∧ I ≤ Ib + 722 / 1000 * (V - Vb) ∧
    332 / 1000 ≤ I ∧ √p.t < 722 / 1000 ∧
    (∀ y ∈ Icc (0 : ℝ) (26 / 100),
      I * (1 + p.s * tan U * y) ≤
        (1 + 143 / 100 * y) / 3 + 722 / 1000 * (1 + 143 / 100 * y) * (V - Vb) ∧
      722 / 1000 * (1 + 143 / 100 * y) < 1) ∧
    ∀ h, (∀ j, p.z j ≤ p.z h) → 0 < π / 2 - ∑ i, p.width i →
      (1 - I * (1 + p.s * tan U * (tan ((π / 2 - ∑ i, p.width i) / 2) / p.s))) * cos (p.A h) +
          tan ((π / 2 - ∑ i, p.width i) / 2) / p.s ≤
        668 / 1000 * cos (p.A h) + tan ((π / 2 - ∑ i, p.width i) / 2) / p.s ∧
      668 / 1000 * cos (p.A h) + tan ((π / 2 - ∑ i, p.width i) / 2) / p.s ≤ cos (p.A h) :=
  Coverage.EqD.cov_eq44_horizontal_proved p hp hα h1 h2

/-- Section 4.4, the upper interval: for `θ ∈ [π/4, π/3]` the remaining norm is below
`1.154`; in particular the printed numerical bound. -/
theorem cov_eq44_upper :
    (∀ θ ∈ Icc (π / 4) (π / 3),
      √((668 / 1000 * cos θ + 33 / 1000) ^ 2 +
        ((4 / 3 + 477 / 1000 * (33 / 1000)) / √2 + √2 * (33 / 1000)) ^ 2) +
        578 / 1000 * (33 / 1000) < (1154 / 1000 : ℝ)) ∧
    √((668 / 1000 / √2 + 33 / 1000) ^ 2 +
      ((4 / 3 + 477 / 1000 * (33 / 1000)) / √2 + √2 * (33 / 1000)) ^ 2) +
      578 / 1000 * (33 / 1000) < (1154 / 1000 : ℝ) :=
  Coverage.EqD.cov_eq44_upper_proved

/-- Section 4.4, the 32 comparisons at `θ_i = iπ/64`, `Y_i = 0.260 - 0.227 i/16`; the
allowance `0.00031 > (π/64)²/8`; the outward Taylor substitutions (cosine upper bound of degree
eight at `3.14159`, sine upper bound of degree five at `3.14160`, cosine lower bound of degree six
at `3.14160`); and the 32 comparisons with these substitutions. -/
theorem cov_eq44_comparisons :
    let θ : Fin 17 → ℝ := fun m => (m : ℕ) * π / 64
    let Y : Fin 17 → ℝ := fun m => 260 / 1000 - 227 / 1000 * (m : ℕ) / 16
    let cU : Fin 17 → ℝ := fun m =>
      let u : ℝ := (m : ℕ) * (314159 / 100000) / 64
      1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320
    let sU : Fin 17 → ℝ := fun m =>
      let u : ℝ := (m : ℕ) * (314160 / 100000) / 64
      u - u ^ 3 / 6 + u ^ 5 / 120
    let cL : Fin 17 → ℝ := fun m =>
      let u : ℝ := (m : ℕ) * (314160 / 100000) / 64
      1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720
    (∀ i : Fin 16, ∀ e ∈ ({i.castSucc, i.succ} : Finset (Fin 17)),
      (668 / 1000 * (cos (θ e) + 31 / 100000) + Y e) ^ 2 +
        ((4 / 3 + 477 / 1000 * Y i.castSucc) * (sin (θ e) + 31 / 100000) +
          Y e / cos (θ i.succ)) ^ 2 < (1153 / 1000 - 578 / 1000 * Y e) ^ 2) ∧
    (π / 64) ^ 2 / 8 < 31 / 100000 ∧
    (∀ e : Fin 17, cos (θ e) ≤ cU e ∧ sin (θ e) ≤ sU e ∧ cL e ≤ cos (θ e)) ∧
    (∀ i : Fin 16, ∀ e ∈ ({i.castSucc, i.succ} : Finset (Fin 17)),
      (668 / 1000 * (cU e + 31 / 100000) + Y e) ^ 2 +
        ((4 / 3 + 477 / 1000 * Y i.castSucc) * (sU e + 31 / 100000) +
          Y e / cL i.succ) ^ 2 < (1153 / 1000 - 578 / 1000 * Y e) ^ 2) :=
  Coverage.EqD.cov_eq44_comparisons_proved

/-- Sections 4.2 and 4.4, the convexity step of the printed endpoint comparisons: between two nodes the
quantity is the norm of an affine pair plus an affine last term, so a strict bound at both nodes holds along the
segment. -/
theorem cov_interp_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (p q : E)
    (a b c μ : ℝ) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hp : ‖p‖ + a < c) (hq : ‖q‖ + b < c) :
    ‖(1 - μ) • p + μ • q‖ + ((1 - μ) * a + μ * b) < c :=
  Coverage.Interp.cov_interp_norm_proved p q a b c μ hμ0 hμ1 hp hq

/-! ## Section 5 -/

/-- Section 5.1: the formulas keep the ordering `y₁ ≥ y₂ ≥ y₃ ≥ 0` and the sum `π/2`; the
edge `v = 0` gives a right angle and the edge `u = 0` two right angles. -/
theorem cov_uv (u v : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    0 ≤ Checks.yAngle u v 2 ∧ Checks.yAngle u v 2 ≤ Checks.yAngle u v 1 ∧
    Checks.yAngle u v 1 ≤ Checks.yAngle u v 0 ∧ ∑ c, Checks.yAngle u v c = π / 2 ∧
    (v = 0 → Checks.yAngle u v 2 = 0) ∧
    (u = 0 → Checks.yAngle u v 1 = 0 ∧ Checks.yAngle u v 2 = 0) :=
  Coverage.Sec5.cov_uv_proved u v hu hu' hv hv'

/-- Section 5.2, the upper bound: a ball of radius `r` in two caps about `a, b` of
half-widths `β_a, β_b` (distances `≤ π/2 - β - r` from the poles) has
`2r ≤ π - β_a - β_b - ∠(a, b)`. -/
theorem cov_lens_bound (a b x : Vec d) (βa βb r : ℝ)
    (ha : InnerProductGeometry.angle x a + βa + r ≤ π / 2)
    (hb : InnerProductGeometry.angle x b + βb + r ≤ π / 2) :
    2 * r ≤ π - βa - βb - InnerProductGeometry.angle a b :=
  Coverage.Seq.cov_lens_bound_proved a b x βa βb r ha hb

/-- Section 5.2, in `ℝ^d` with `d ≥ 2`: when neither cap contains the other and the lens is nonempty, the
inradius of the two-zone cell is `(π - β₀ - β₁ - d')/2`, `d'` the angle between the signed poles. -/
theorem cov_lens_radius (hd : 2 ≤ d) (u : Fin 2 → Vec d) (β : Fin 2 → ℝ) (hu : ∀ i, ‖u i‖ = 1)
    (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i < π / 2) (e : Signs 2)
    (hsep : |β 0 - β 1| ≤ InnerProductGeometry.angle (oriented u e 0) (oriented u e 1))
    (hpos : 0 < π - β 0 - β 1 - InnerProductGeometry.angle (oriented u e 0) (oriented u e 1)) :
    inradius (cell u β e) =
      (π - β 0 - β 1 - InnerProductGeometry.angle (oriented u e 0) (oriented u e 1)) / 2 :=
  Coverage.Sec5.cov_lens_radius_proved hd u β hu hb hL e hsep hpos

/-- Section 5.2, the family: for `t ≥ 63/64` and horizontal walls `h, j, k` in order of
increasing cosine `z, x, V`, the two lens cells of walls `j, k` (signs `(-, -)` and `(+, -)`) have
`tan r_s = (1 - z)/G`, `tan r_o = (1 + z - 2t x V)/G` (`G = √((1 + t)(1 - z²)) + s (V + x)`)
and `r_s + r_o = π/2 - β_j - β_k`. -/
theorem cov_lens_family (p : Params) (hp : p.Admissible) (ht : 63 / 64 ≤ p.t) (h j k : Fin 3)
    (hhj : h ≠ j) (hhk : h ≠ k) (hjk : j ≠ k) (hzhj : p.z h ≤ p.z j) (hzjk : p.z j ≤ p.z k) :
    let u : Fin 2 → Vec 4 := ![p.pole (hw j), p.pole (hw k)]
    let β : Fin 2 → ℝ := ![p.width (hw j), p.width (hw k)]
    let G := √((1 + p.t) * (1 - p.z h ^ 2)) + p.s * (p.z k + p.z j)
    tan (inradius (cell u β ![false, false])) = (1 - p.z h) / G ∧
    tan (inradius (cell u β ![true, false])) = (1 + p.z h - 2 * p.t * p.z j * p.z k) / G ∧
    inradius (cell u β ![false, false]) + inradius (cell u β ![true, false]) =
      π / 2 - p.width (hw j) - p.width (hw k) :=
  Coverage.Sec5.cov_lens_family_proved p hp ht h j k hhj hhk hjk hzhj hzjk

/-- Sections 5.4 and 5.5: for `t ≥ 63/64`, `tan β_i = 1/√(a_i² + E) ≥ s/a_i` with
`b ≥ E`; `ab/(a + b) = E + α(1 + 2E) ≤ E + 1/2`; `tan B_s ≥ s/(E + 1/2) = 2sw/(1 + t) > 0.99w`;
`B_s < π/2` since `b ≥ 63`; `0.984w + 0.988z_h ≤ tan (B_s + β_h)`; and the distinguished sum is at
least `arctan (2sw/(1 + t))` and at least `sw/(1 + w²) > 0.99w`. -/
theorem cov_tanb (p : Params) (hp : p.Admissible) (ht : 63 / 64 ≤ p.t) :
    let E := p.t / (1 - p.t)
    let w := 1 - p.t
    let a := (1 / 2 + p.δ) * p.H0
    let b := (1 / 2 - p.δ) * p.H0
    tan (p.width 0) = 1 / √(a ^ 2 + E) ∧ tan (p.width 1) = 1 / √(b ^ 2 + E) ∧
    E ≤ b ∧ b ≤ a ∧ p.s / a ≤ tan (p.width 0) ∧ p.s / b ≤ tan (p.width 1) ∧
    a * b / (a + b) = E + p.α * (1 + 2 * E) ∧ E + p.α * (1 + 2 * E) ≤ E + 1 / 2 ∧
    p.s / (E + 1 / 2) = 2 * p.s * w / (1 + p.t) ∧
    2 * p.s * w / (1 + p.t) ≤ tan (p.width 0 + p.width 1) ∧
    99 / 100 * w < 2 * p.s * w / (1 + p.t) ∧
    63 ≤ b ∧ p.width 0 + p.width 1 < π / 2 ∧
    (∀ h, 984 / 1000 * w + 988 / 1000 * p.z h ≤ tan (p.width 0 + p.width 1 + p.width (hw h))) ∧
    arctan (2 * p.s * w / (1 + p.t)) ≤ p.width 0 + p.width 1 ∧ 2 * p.s / (1 + p.t) ≤ 1 ∧
    p.s * w / (1 + w ^ 2) ≤ p.width 0 + p.width 1 ∧ 99 / 100 * w < p.s * w / (1 + w ^ 2) :=
  Coverage.Sec5.cov_tanb_proved p hp ht

/-- Section 5.4, one small cosine: with horizontal walls `h, j, k` in order of increasing
cosine `z, x, V`, `z ≤ 0.02` and `x + z > 0.14`, if `0.58w + 0.18z ≥ 0.404q²` then the
opposite-sign lens has `T_o < 0.984w + 0.988z`. -/
theorem cov_tanb_To (p : Params) (hp : p.Admissible) (ht : 63 / 64 ≤ p.t) (h j k : Fin 3)
    (hhj : h ≠ j) (hhk : h ≠ k) (hjk : j ≠ k) (hzhj : p.z h ≤ p.z j) (hzjk : p.z j ≤ p.z k)
    (hz : p.z h ≤ 2 / 100) (hxz : 14 / 100 < p.z h + p.z j) :
    let w := 1 - p.t
    let q := p.z k - p.z j
    let G := √((1 + p.t) * (1 - p.z h ^ 2)) + p.s * (p.z k + p.z j)
    404 / 1000 * q ^ 2 ≤ 58 / 100 * w + 18 / 100 * p.z h →
      (1 + p.z h - 2 * p.t * p.z j * p.z k) / G < 984 / 1000 * w + 988 / 1000 * p.z h :=
  Coverage.Sec5.cov_tanb_To_proved p hp ht h j k hhj hhk hjk hzhj hzjk hz hxz

/-- Section 5.5: for `t ≥ 63/64`, with `δ_i = arctan z_i - β_i` the horizontal losses,
`∑ δ_i ≤ (1 - s) ∑ z_i/(1 + s z_i²) ≤ 3(1 - t)/(1 + s)² < 0.757(1 - t)` (using monotonicity of
`z/(1 + s z²)` on `[0, 1]`); `b ≥ E`; and each distinguished unit pole has `e₀` coefficient at
least `t/√(1 - t + t²)` and half-width at most `arctan (1/E)`. -/
theorem cov_collar (p : Params) (hp : p.Admissible) (ht : 63 / 64 ≤ p.t) :
    let w := 1 - p.t
    let E := p.t / (1 - p.t)
    ∑ h, (arctan (p.z h) - p.width (hw h)) ≤ (1 - p.s) * ∑ h, p.z h / (1 + p.s * p.z h ^ 2) ∧
    (1 - p.s) * ∑ h, p.z h / (1 + p.s * p.z h ^ 2) ≤ 3 * w / (1 + p.s) ^ 2 ∧
    3 * w / (1 + p.s) ^ 2 < 757 / 1000 * w ∧
    MonotoneOn (fun z => z / (1 + p.s * z ^ 2)) (Icc 0 1) ∧
    E ≤ (1 / 2 - p.δ) * p.H0 ∧
    ∀ i ∈ ({0, 1} : Finset (Fin 5)),
      p.t / √(1 - p.t + p.t ^ 2) ≤ p.pole i 0 ∧ p.width i ≤ arctan (1 / E) :=
  Coverage.Sec5.cov_collar_proved p hp ht

/-! ## Section 6 -/

/-- Section 6, when two equal radii fail. The limit arrangement at `α = 0`, `t = 3/5`,
`A₂ = π/2`, `A₀ = A₁ = π/4` (`f = √(3/10)`, `b = 3/2`, `H = √(5/2)`): the family converges to it;
`L = arctan (√15/2) - 2 arctan f` with `2 arctan (9/200) < L < arctan (1/8)` and
`0.091 < tan L < 0.094`; the denominator is `125/32` and the Cauchy-Schwarz bound exceeds
`1.004 > 1 + u²`, so the two cells positive on `j` or `k` contain no ball of radius
`arctan (9/200)`; and the unit point `(1/2, -1/2, -1/2, -1/2)` (along `e₀, e₁, n_j, n_k`) has the
printed signed scalar products and strictly clears `arctan (1/8)` in the third cell. -/
theorem cov_lim6 :
    let f := √(3 / 10)
    let b : ℝ := 3 / 2
    let H := √(5 / 2)
    let u : ℝ := 9 / 200
    let U : Fin 5 → Vec 4 := ![!₂[1, 0, 0, 0], (√(b ^ 2 + H ^ 2))⁻¹ • !₂[b, -H, 0, 0],
      (√(1 + f ^ 2))⁻¹ • !₂[-f, 0, -1, 0], (√(1 + f ^ 2))⁻¹ • !₂[-f, 0, 0, 1],
      !₂[0, 0, 1 / √2, -1 / √2]]
    let βl : Fin 5 → ℝ := ![0, arcsin (1 / √(b ^ 2 + H ^ 2)), arctan f, arctan f, 0]
    let L := π / 2 - ∑ i, βl i
    let x₀ : Vec 4 := !₂[1 / 2, -1 / 2, 1 / 2, -1 / 2]
    (∀ ε > 0, ∃ η > 0, ∀ p : Params, p.Admissible → p.t = 3 / 5 → p.α < η →
      |p.A 2 - π / 2| < η → |p.A 0 - π / 4| < η → |p.A 1 - π / 4| < η →
      ∀ i, ‖p.pole i - U i‖ < ε ∧ |p.width i - βl i| < ε) ∧
    L = arctan (√15 / 2) - 2 * arctan f ∧
    2 * arctan (9 / 200) < L ∧ L < arctan (1 / 8) ∧ 91 / 1000 < tan L ∧ tan L < 94 / 1000 ∧
    H ^ 2 + b ^ 2 / (1 + 2 * f ^ 2) = 125 / 32 ∧
    1004 / 1000 < 2 * (f + u) ^ 2 + (1 + √15 * u / 2) ^ 2 / (H ^ 2 + b ^ 2 / (1 + 2 * f ^ 2)) ∧
    1 + u ^ 2 < 1004 / 1000 ∧
    (∀ X Y Zj Zk : ℝ, X ^ 2 + Y ^ 2 + Zj ^ 2 + Zk ^ 2 = 1 + u ^ 2 →
      ¬ (f * (1 + X) + u ≤ Zj ∧ f * (1 - X) + u ≤ -Zk ∧ 1 + √15 * u / 2 ≤ b * X - H * Y)) ∧
    (∀ x : Vec 4, ¬ Fits U βl (onlyPos 0) x (arctan u)) ∧
    (∀ x : Vec 4, ¬ Fits U βl (onlyPos 1) x (arctan u)) ∧
    ‖x₀‖ = 1 ∧
    ⟪oriented U (onlyPos 2) 0, x₀⟫ = 1 / 2 ∧
    ⟪oriented U (onlyPos 2) 1, x₀⟫ = (b + H) / (2 * √(b ^ 2 + H ^ 2)) ∧
    ⟪oriented U (onlyPos 2) 4, x₀⟫ = 1 / √2 ∧
    ⟪oriented U (onlyPos 2) 2, x₀⟫ = (1 + f) / (2 * √(1 + f ^ 2)) ∧
    ⟪oriented U (onlyPos 2) 3, x₀⟫ = (1 + f) / (2 * √(1 + f ^ 2)) ∧
    ∀ i, arctan (1 / 8) < arcsin ⟪oriented U (onlyPos 2) i, x₀⟫ - βl i :=
  Coverage.Disc.cov_lim6_proved

/-- Section 6, after Proposition 4.1: the example at `t = 3/5` limits how far Proposition 4.1
extends. Near the limit configuration the deficit is positive and no two distinct live pairs both
have inradius at least `L/2`; and such parameters exist with `α ≤ 1/10`. -/
theorem cov_oq :
    let bad : Params → Prop := fun p =>
      0 < π / 2 - ∑ i, p.width i ∧
      ¬ ∃ e₁ ∈ livePairs p.pole p.width, ∃ e₂ ∈ livePairs p.pole p.width, e₁ ≠ e₂ ∧
        (π / 2 - ∑ i, p.width i) / 2 ≤ inradius (cell p.pole p.width e₁) ∧
        (π / 2 - ∑ i, p.width i) / 2 ≤ inradius (cell p.pole p.width e₂)
    (∃ ε > 0, ∀ p : Params, p.Admissible → p.t = 3 / 5 → p.α < ε → |p.A 2 - π / 2| < ε →
      |p.A 0 - π / 4| < ε → |p.A 1 - π / 4| < ε → bad p) ∧
    ∃ p : Params, p.Admissible ∧ p.α ≤ 1 / 10 ∧ p.t = 3 / 5 ∧ bad p :=
  Coverage.Disc.cov_oq_proved

/-- Section 6, why a uniform positive surplus is impossible: as `t → 1` both distinguished
unit poles tend to `e₀`, uniformly over the family. -/
theorem cov_lim1 (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ p : Params, p.Admissible → 1 - δ < p.t →
      ‖p.pole 0 - EuclideanSpace.single 0 1‖ < ε ∧ ‖p.pole 1 - EuclideanSpace.single 0 1‖ < ε :=
  Coverage.Disc.cov_lim1_proved ε hε

/-- Section 6, why a uniform positive surplus is impossible: along admissible parameters
with `t → 1` and cosines tending to `(0, x, V)` on the walls `h, j, k` (`0 ≤ x ≤ V`; then
`x² + V² = 1` follows), the normals `n_j, n_k` become orthogonal, the cell positive on `k` has
inradius tending to zero, the other two cells (inside the two lenses of walls `j, k`) eventually
have inradii summing to at most `π/2 - β_j - β_k`, and `β_h → 0`. -/
theorem cov_seq (P : ℕ → Params) (hP : ∀ n, (P n).Admissible) (h j k : Fin 3) (hhj : h ≠ j)
    (hhk : h ≠ k) (hjk : j ≠ k) (x V : ℝ) (hx : 0 ≤ x) (hxle : x ≤ V)
    (ht : Filter.Tendsto (fun n => (P n).t) Filter.atTop (nhds 1))
    (hzh : Filter.Tendsto (fun n => (P n).z h) Filter.atTop (nhds 0))
    (hzj : Filter.Tendsto (fun n => (P n).z j) Filter.atTop (nhds x))
    (hzk : Filter.Tendsto (fun n => (P n).z k) Filter.atTop (nhds V)) :
    Filter.Tendsto (fun n => (P n).n₁ j * (P n).n₁ k + (P n).n₂ j * (P n).n₂ k)
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun n => inradius (cell (P n).pole (P n).width (onlyPos k)))
      Filter.atTop (nhds 0) ∧
    Filter.Eventually (fun n => inradius (cell (P n).pole (P n).width (onlyPos h)) +
        inradius (cell (P n).pole (P n).width (onlyPos j)) ≤
          π / 2 - (P n).width (hw j) - (P n).width (hw k)) Filter.atTop ∧
    Filter.Tendsto (fun n => (P n).width (hw h)) Filter.atTop (nhds 0) :=
  Coverage.Seq.cov_seq_proved P hP h j k hhj hhk hjk x V hx hxle ht hzh hzj hzk

/-- Section 6, why a uniform positive surplus is impossible, the limit: along such a
sequence `Φ → π/2`. No computer check is needed: eventually `t ≥ 63/64` and the smallest cosine is
at most `1/50`, where the two-lens estimate of Section 5 gives the lower bound. -/
theorem cov_seq_limit (P : ℕ → Params) (hP : ∀ n, (P n).Admissible) (h j k : Fin 3)
    (hhj : h ≠ j) (hhk : h ≠ k) (hjk : j ≠ k) (x V : ℝ) (hx : 0 ≤ x) (hxle : x ≤ V)
    (ht : Filter.Tendsto (fun n => (P n).t) Filter.atTop (nhds 1))
    (hzh : Filter.Tendsto (fun n => (P n).z h) Filter.atTop (nhds 0))
    (hzj : Filter.Tendsto (fun n => (P n).z j) Filter.atTop (nhds x))
    (hzk : Filter.Tendsto (fun n => (P n).z k) Filter.atTop (nhds V)) :
    Filter.Tendsto (fun n => ∑ i, (P n).width i +
        ∑ e ∈ livePairs (P n).pole (P n).width, inradius (cell (P n).pole (P n).width e))
      Filter.atTop (nhds (π / 2)) :=
  Coverage.Seq.cov_seq_limit_proved P hP h j k hhj hhk hjk x V hx hxle ht hzh hzj hzk

/-- Section 6, beyond the contact hypotheses: the circle examples give equality in every
dimension, through a linear isometric embedding of the plane. -/
theorem cov_circ {n : ℕ} (hn : 1 ≤ n) (Φ : Vec 2 →ₗᵢ[ℝ] Vec d) (u : Fin n → Vec 2)
    (β : Fin n → ℝ) (hu : ∀ i, ‖u i‖ = 1) (hb : ∀ i, 0 < β i) (hL : ∀ i, β i < π / 2)
    (hdisj : ∀ i j, i ≠ j → Disjoint {x : Vec 2 | ‖x‖ = 1 ∧ |⟪u i, x⟫| < sin (β i)}
      {x : Vec 2 | ‖x‖ = 1 ∧ |⟪u j, x⟫| < sin (β j)}) :
    total (fun i => Φ (u i)) β = π / 2 :=
  Coverage.Disc.cov_circ_proved hn Φ u β hu hb hL hdisj

/-! ## Appendix A -/

/-- Appendix A.1, enclosures: three halvings `y ↦ y / (1 + √(1 + y²))` reduce every arctangent,
`arctan x = 8 arctan (g (g (g x)))`, with the reduced argument below `1/4` in absolute value. -/
theorem cov_arctan_reduction (x : ℝ) :
    let g : ℝ → ℝ := fun y => y / (1 + √(1 + y ^ 2))
    arctan x = 8 * arctan (g (g (g x))) ∧ |g (g (g x))| < 1 / 4 :=
  Coverage.Programs.cov_arctan_reduction_proved x

/-- Appendix A.1, enclosures: `π = 16 arctan (1/5) - 4 arctan (1/239)`, and both arguments already
lie in the reduced interval. -/
theorem cov_machin :
    π = 16 * arctan (1 / 5) - 4 * arctan (1 / 239) ∧ |(1 : ℝ) / 5| ≤ 1 / 4 ∧
      |(1 : ℝ) / 239| ≤ 1 / 4 :=
  Coverage.Programs.cov_machin_proved

/-- Appendix A.1, enclosures: `arcsin x = arctan (x / √(1 - x²))` on `(-1, 1)` (the programs use
`0 ≤ x < 1`), and `arcsin 1 = π/2`. -/
theorem cov_arcsin_arctan :
    (∀ x : ℝ, -1 < x → x < 1 → arcsin x = arctan (x / √(1 - x ^ 2))) ∧ arcsin 1 = π / 2 :=
  Coverage.Programs.cov_arcsin_arctan_proved

/-- Appendix A.3, the band coordinates: every denominator is positive for `h² < 2` and `0 ≤ k` (the
text uses `0 ≤ k ≤ 1`), in particular through `h = 0`. -/
theorem cov_band_denominators (h k : ℝ) (hh : h ^ 2 < 2) (hk0 : 0 ≤ k) :
    let α := (1 - k ^ 2) * h ^ 2 / (2 * (2 - h ^ 2))
    let P := (1 + k * √(1 + 2 * α)) / 2
    let J := (1 - k ^ 2) * h / (2 * (2 - h ^ 2))
    let b₀ := 1 - (1 + k ^ 2) * h ^ 2 / 2
    0 < 2 * (2 - h ^ 2) ∧ 0 < P ^ 2 + J ^ 2 ∧ 0 < b₀ ^ 2 + P ^ 2 * h ^ 2 :=
  Coverage.Programs.cov_band_denominators_proved h k hh hk0

end FiveZones
