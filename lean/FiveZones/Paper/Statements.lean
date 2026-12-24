/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Defs
public import FiveZones.Family
public import FiveZones.Checks
public import FiveZones.Basic
public import FiveZones.Assembly
public import FiveZones.Class.Projection
public import FiveZones.Class.Dependence
public import FiveZones.Planks.Bang
public import FiveZones.Transfer.BandsFinal
public import FiveZones.Transfer.Endpoint
public import FiveZones.Collar.Collar
public import FiveZones.Sphere.Clearance
public import FiveZones.Sphere.Circle
public import FiveZones.FamilyFacts.Facts
public import FiveZones.Contacts.Rows
public import FiveZones.Widths.Suffice
public import FiveZones.Widths.Horizontal
public import FiveZones.Discussion.Limit
public import FiveZones.Discussion.Surplus
public import FiveZones.SmallCap.Main
public import FiveZones.Class.Prop22
public import FiveZones.Class.TenBound
public import FiveZones.Lens.Strips
public import FiveZones.Direction.Main
public import FiveZones.Class.Instance
public import FiveZones.Discussion.EqualFail
public import FiveZones.Class.Converse
public import FiveZones.Equal.Main
public import FiveZones.Class.Path
public import FiveZones.Class.Witness
public import FiveZones.Lift.Lemma32
public import SphericalZones.Statements

/-! # The statements of the paper

One theorem per claim, named by the paper's numbering. The three computer checks of Appendix A
(`Checks.SliceCheck`, `Checks.BandCheck`, `Checks.EndpointCheck`) appear as explicit hypotheses of
the statements whose proofs use them. -/

@[expose] public section
noncomputable section
namespace FiveZones

open Real Set SphericalZones
open scoped RealInnerProductSpace BigOperators

variable {d : ℕ}

/-! ## Section 1 -/

/-- Section 1: a nonempty cell is connected. -/
theorem cell_connected {n : ℕ} (u : Fin n → Vec d) (β : Fin n → ℝ) (hn : 1 ≤ n)
    (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ π / 2) (e : Signs n) (hne : (cell u β e).Nonempty) :
    IsConnected (cell u β e) :=
  cell_connected_proved u β hn hb hL e hne

/-- Section 1: the nonempty cells are the components of the complement of the closed zones. -/
theorem components_eq_cells {n : ℕ} (u : Fin n → Vec d) (β : Fin n → ℝ) (hn : 1 ≤ n)
    (hu : ∀ i, ‖u i‖ = 1) (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ π / 2) :
    components u β = {C | ∃ e : Signs n, (cell u β e).Nonempty ∧ C = cell u β e} :=
  components_eq_cells_proved u β hn hu hb hL

/-- Section 1: reversing all signs maps each cell to its antipode. -/
theorem cell_reverse {n : ℕ} (u : Fin n → Vec d) (β : Fin n → ℝ) (e : Signs n) :
    cell u β (reverseSigns e) = (fun x => -x) '' cell u β e :=
  cell_reverse_proved u β e

/-- Section 1, footnote 1, in `ℝ^d` with `d ≥ 2`: one zone of half-width `β` leaves two caps of radius `π / 2 - β`. -/
theorem one_zone (hd : 2 ≤ d) (u : Fin 1 → Vec d) (β : Fin 1 → ℝ) (hu : ‖u 0‖ = 1)
    (hb : 0 < β 0) (hL : β 0 < π / 2) (e : Signs 1) :
    (cell u β e).Nonempty ∧ inradius (cell u β e) = π / 2 - β 0 :=
  one_zone_proved hd u β hu hb hL e

/-- Section 1 and Table 1, first column, in `ℝ^d` with `d ≥ 2`: the companion theorem `[A, Theorem 1.1]` for at most four
zones (proved in Lean in the companion library). -/
theorem companion_four (hd : 2 ≤ d) {n : ℕ} (hn : 1 ≤ n) (hn4 : n ≤ 4) (u : Fin n → Vec d)
    (β : Fin n → ℝ) (hu : ∀ i, ‖u i‖ = 1) (hb : ∀ i, 0 < β i) (hL : ∀ i, β i ≤ π / 2) :
    componentBound u β :=
  companion_four_proved hd hn hn4 u β hu hb hL

/-- Section 1 and Table 1, first column, in `ℝ^d` with `d ≥ 2`: `[A, Theorem 1.1]` for any number of zones leaving at most
two antipodal pairs of gaps. -/
theorem companion_two_pairs (hd : 2 ≤ d) {n : ℕ} (hn : 1 ≤ n) (u : Fin n → Vec d)
    (β : Fin n → ℝ) (hu : ∀ i, ‖u i‖ = 1) (hb : ∀ i, 0 < β i) (hL : ∀ i, β i ≤ π / 2)
    (hm : (components u β).ncard ≤ 4) : componentBound u β :=
  companion_two_pairs_proved hd hn u β hu hb hL hm

/-- Section 1. For five zones with half-widths `0 < β_i < π/2` and unit poles of rank four, every four of them linearly independent, with
three live sign pairs, at most ten sign pairs are tangent. -/
theorem tangent_le_ten (u : Fin 5 → Vec d) (β : Fin 5 → ℝ)
    (hu : ∀ i, ‖u i‖ = 1) (hpos : ∀ i, 0 < β i) (hlt : ∀ i, β i < π / 2)
    (hrank : Module.finrank ℝ (Submodule.span ℝ (Set.range u)) = 4)
    (hfour : ∀ s : Finset (Fin 5), s.card = 4 → LinearIndependent ℝ (fun i : s => u i))
    (hlive : (livePairs u β).card = 3) : (tangentPairs u β).card ≤ 10 :=
  FiveZones.Class.tangent_le_ten_proof u β hu hpos hlt hrank hfour hlive

/-- (1.2), in `ℝ^d` with `d ≥ 2`: an open ball of radius `r > 0` with unit center `x` lies in the cell of
`e` exactly when `ε_i u_i · x ≥ sin (β_i + r)` and `β_i + r ≤ π / 2` for every `i`. -/
theorem ball_test (hd : 2 ≤ d) {n : ℕ} (u : Fin n → Vec d) (β : Fin n → ℝ)
    (hu : ∀ i, ‖u i‖ = 1) (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ π / 2) (e : Signs n)
    (x : Vec d) (hx : ‖x‖ = 1) (r : ℝ) (hr : 0 < r) :
    openCap x r ⊆ cell u β e ↔
      ∀ i, sin (β i + r) ≤ ⟪oriented u e i, x⟫ ∧ β i + r ≤ π / 2 :=
  ball_test_proved hd u β hu hb hL e x hx r hr

/-! ## Section 2 -/

/-- Section 2, in `ℝ^d` with `d ≥ 2`: the signed clearance `max_x min_i {arcsin (ε_i u_i · x) - β_i}` is attained, and
its positive part is the inradius of the cell. -/
theorem clearance_attained (hd : 2 ≤ d) {n : ℕ} (hn : 1 ≤ n) (u : Fin n → Vec d)
    (β : Fin n → ℝ) (hu : ∀ i, ‖u i‖ = 1) (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ π / 2)
    (e : Signs n) :
    ∃ x : Vec d, ‖x‖ = 1 ∧
      (∀ y : Vec d, ‖y‖ = 1 → (⨅ i, (arcsin ⟪oriented u e i, y⟫ - β i)) ≤
        ⨅ i, (arcsin ⟪oriented u e i, x⟫ - β i)) ∧
      inradius (cell u β e) = max 0 (⨅ i, (arcsin ⟪oriented u e i, x⟫ - β i)) :=
  clearance_attained_proved hd hn u β hu hb hL e

/-- Section 2: replacing the sphere by the unit sphere of a subspace of dimension at least two containing the poles (here the
image of a linear isometric embedding `Φ`) preserves every cell's inradius and the type of every
sign. -/
theorem pole_span_reduction {m n : ℕ} (hm : 2 ≤ m) (Φ : Vec m →ₗᵢ[ℝ] Vec d)
    (u : Fin n → Vec m) (β : Fin n → ℝ) (hu : ∀ i, ‖u i‖ = 1) (hb : ∀ i, 0 < β i)
    (hL : ∀ i, β i ≤ π / 2) (e : Signs n) :
    inradius (cell (fun i => Φ (u i)) β e) = inradius (cell u β e) ∧
    (Live (fun i => Φ (u i)) β e ↔ Live u β e) ∧
    (Tangent (fun i => Φ (u i)) β e ↔ Tangent u β e) ∧
    (Absent (fun i => Φ (u i)) β e ↔ Absent u β e) :=
  FiveZones.Class.pole_span_reduction_proof hm Φ u β hu hb hL e

/-- Section 2: the unique linear dependence of the scaled poles has no zero coefficient, so after
reorienting the poles it is positive. -/
theorem positive_dependence (u : Fin 5 → Vec d) (β : Fin 5 → ℝ) (hpos : ∀ i, 0 < β i)
    (hlt : ∀ i, β i < π / 2)
    (hrank : Module.finrank ℝ (Submodule.span ℝ (Set.range u)) = 4)
    (hfour : ∀ s : Finset (Fin 5), s.card = 4 → LinearIndependent ℝ (fun i : s => u i)) :
    ∃ τ : Fin 5 → Bool, ∃ p : Fin 5 → ℝ, (∀ i, 0 < p i) ∧ ∑ i, p i = 1 ∧
      ∑ i, p i • ((sin (β i))⁻¹ • reorient (Equiv.refl _) τ u i) = 0 :=
  FiveZones.Class.positive_dependence_proof hpos hlt hrank hfour

/-- Section 2: for a tangent sign the weak inequalities have exactly one unit solution. -/
theorem tangent_unique_witness (u : Fin 5 → Vec d) (β : Fin 5 → ℝ) (hu : ∀ i, ‖u i‖ = 1)
    (hpos : ∀ i, 0 < β i) (hlt : ∀ i, β i < π / 2) (e : Signs 5) (he : Tangent u β e) :
    ∃! x, x ∈ weakCell u β e :=
  FiveZones.Class.tangent_unique_witness_proof (by norm_num) u β hpos hlt e he

/-- Section 2: in a live pair every weak witness is a limit of strict witnesses. -/
theorem live_weak_closure (u : Fin 5 → Vec d) (β : Fin 5 → ℝ) (hu : ∀ i, ‖u i‖ = 1)
    (hpos : ∀ i, 0 < β i) (hlt : ∀ i, β i < π / 2) (e : Signs 5) (he : Live u β e) :
    weakCell u β e ⊆ closure (cell u β e) :=
  FiveZones.Class.live_weak_closure_proof (by norm_num) u β hpos hlt e he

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
          reverseSigns e ∈ ({minusOn {2, 3}, minusOn {2, 4}, minusOn {3, 4}} : Finset (Signs 5)))) :=
  FiveZones.Class.lemma_2_1_proof u β hu hpos hlt hrank hfour hlive htan

/-- Proposition 2.2. Let five zones have half-widths `0 < β_i < π/2` and unit poles of rank four, every four of them linearly independent,
with three live and ten tangent sign pairs. Up to an isometry, a relabelling and changes of sign, it is the arrangement (2.2), (2.3) for
admissible parameters `α`, `t` and an acute triangle. -/
theorem prop_2_2 (u : Fin 5 → Vec d) (β : Fin 5 → ℝ)
    (hu : ∀ i, ‖u i‖ = 1) (hpos : ∀ i, 0 < β i) (hlt : ∀ i, β i < π / 2)
    (hrank : Module.finrank ℝ (Submodule.span ℝ (Set.range u)) = 4)
    (hfour : ∀ s : Finset (Fin 5), s.card = 4 → LinearIndependent ℝ (fun i : s => u i))
    (hlive : (livePairs u β).card = 3) (htan : (tangentPairs u β).card = 10) :
    ∃ p : Params, p.Admissible ∧ ∃ (Φ : Vec 4 →ₗᵢ[ℝ] Vec d) (σ : Equiv.Perm (Fin 5))
      (τ : Fin 5 → Bool), ∀ i, reorient σ τ u i = Φ (p.pole i) ∧ β (σ i) = p.width i :=
  FiveZones.Class.prop_2_2_proof u β hu hpos hlt hrank hfour hlive htan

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
          reverseSigns e ∈ ({minusOn {2, 3}, minusOn {2, 4}, minusOn {3, 4}} : Finset (Signs 5)))) :=
  FiveZones.Class.prop_2_2_converse_proof p hp

/-- The conditions on the zones in Theorem 1.1 can be met with half-widths that sum to less than `π/2`. -/
theorem hypotheses_nonvacuous :
    ∃ u : Fin 5 → Vec 4, ∃ β : Fin 5 → ℝ, (∀ i, ‖u i‖ = 1) ∧ (∀ i, 0 < β i) ∧
      (∀ i, β i < π / 2) ∧ Module.finrank ℝ (Submodule.span ℝ (Set.range u)) = 4 ∧
      (∀ s : Finset (Fin 5), s.card = 4 → LinearIndependent ℝ (fun i : s => u i)) ∧
      (livePairs u β).card = 3 ∧ (tangentPairs u β).card = 10 ∧ ∑ i, β i < π / 2 :=
  FiveZones.Class.hypotheses_nonvacuous_proof

/-! ## Sections 3-5: the inequality on the family -/

/-- Section 3.1: for `α ≥ 7/20` the half-widths alone exceed `π / 2`. -/
theorem widths_suffice (p : Params) (hp : p.Admissible) (hα : 7 / 20 ≤ p.α) :
    π / 2 < ∑ i, p.width i :=
  widths_suffice_proved p hp hα

/-- Section 3, opening: the horizontal half-width sum is strictly greater than `F = b(1)`, the
half-width of a horizontal wall of cosine one. -/
theorem horizontal_sum_gt (p : Params) (hp : p.Admissible) :
    arctan (p.s / √(1 + (p.t * (p.α * p.H0) ^ 2 - p.t))) < ∑ h, p.width (hw h) :=
  horizontal_sum_gt_proved p hp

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
    π / 2 ≤ ∑ i, p.width i + ∑ e ∈ livePairs p.pole p.width, inradius (cell p.pole p.width e) :=
  lemma_3_2_proved p hp m hm hm2 hm3 hm0 hm1 hL

/-- Section 3.4, the small cap: for `1/10 ≤ α ≤ 7/20` and `0 < t ≤ 1/1600` the inequality (1.1)
holds. -/
theorem small_cap (p : Params) (hp : p.Admissible) (hα : 1 / 10 ≤ p.α) (hα' : p.α ≤ 7 / 20)
    (ht : p.t ≤ 1 / 1600) :
    π / 2 ≤ ∑ i, p.width i + ∑ e ∈ livePairs p.pole p.width, inradius (cell p.pole p.width e) :=
  small_cap_of lemma_3_3_proved p hp hα hα' ht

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
        ‖∑ i, ((if η i then 1 else -1) * w i) • f i‖)) + ∑ η, ρ η :=
  lemma_3_3_proved hm R hR f hf c w hw

/-- Section 3.5, the common direction: for `1/10 ≤ α ≤ 7/20` and `t ≥ 1/1600` the inequality (1.1)
holds, given the computer check of Appendix A.2. -/
theorem common_direction (hS : Checks.SliceCheck) (p : Params) (hp : p.Admissible)
    (hα : 1 / 10 ≤ p.α) (hα' : p.α ≤ 7 / 20) (ht : 1 / 1600 ≤ p.t) :
    π / 2 ≤ ∑ i, p.width i + ∑ e ∈ livePairs p.pole p.width, inradius (cell p.pole p.width e) :=
  common_direction_of lemma_3_2 hS p hp hα hα' ht

/-- Proposition 3.1. Inequality (1.1) holds for the arrangements (2.2), (2.3) with admissible parameters and `α ≥ 1/10`. Hypothesis: the
computer check of Appendix A.2 (`SliceCheck`), which is not proved in Lean. -/
theorem prop_3_1 (hS : Checks.SliceCheck) (p : Params) (hp : p.Admissible) (hα : 1 / 10 ≤ p.α) :
    π / 2 ≤ ∑ i, p.width i + ∑ e ∈ livePairs p.pole p.width, inradius (cell p.pole p.width e) := by
  by_cases h7 : 7 / 20 ≤ p.α
  · linarith [widths_suffice p hp h7, live_sum_nonneg p.pole p.width]
  push Not at h7
  by_cases ht : p.t ≤ 1 / 1600
  · exact small_cap p hp hα h7.le ht
  push Not at ht
  exact common_direction hS p hp hα h7.le ht.le

/-- Proposition 4.1, for the arrangements (2.2), (2.3) with admissible parameters, `α ≤ 1/10`, `t ≤ 13/25` and half-widths that sum to `π/2
- L` with `L > 0`. Let `h` be a widest horizontal wall. For each of the other two horizontal walls, the cell that is positive on both
distinguished walls and, of the horizontal walls, only on this one contains a ball of radius larger than `L/2`. -/
theorem prop_4_1 (p : Params) (hp : p.Admissible) (hα : p.α ≤ 1 / 10) (ht : p.t ≤ 13 / 25)
    (hL : ∑ i, p.width i < π / 2) (h : Fin 3) (hwide : ∀ j, p.width (hw j) ≤ p.width (hw h)) :
    ∀ j, j ≠ h → ∃ x : Vec 4, ∃ r : ℝ, (π / 2 - ∑ i, p.width i) / 2 < r ∧
      Fits p.pole p.width (onlyPos j) x r :=
  prop_4_1_proved p hp hα ht hL h hwide

/-- Section 5.1, the four-variable boxes: for `13/25 ≤ t ≤ 197/200` the inequality (1.1) holds, given
the computer check of Appendix A.3. -/
theorem bands (hB : Checks.BandCheck) (p : Params) (hp : p.Admissible) (ht : 13 / 25 ≤ p.t)
    (ht' : p.t ≤ 197 / 200) :
    π / 2 ≤ ∑ i, p.width i + ∑ e ∈ livePairs p.pole p.width, inradius (cell p.pole p.width e) :=
  bands_proved hB p hp ht ht'

/-- Sections 5.2-5.4, the two spherical lenses: for `t ≥ 63/64`, with the horizontal cosines ordered
`z₀ ≥ z₁ ≥ z₂`, if the two smaller cosines sum to at most `0.14` (two small cosines, Section 5.3) or
the smallest is at most `0.02` (one small cosine, Section 5.4), then (1.1) holds. -/
theorem lens_strips (p : Params) (hp : p.Admissible) (ht : 63 / 64 ≤ p.t) (h01 : p.z 1 ≤ p.z 0)
    (h12 : p.z 2 ≤ p.z 1) (hs : p.z 1 + p.z 2 ≤ 7 / 50 ∨ p.z 2 ≤ 1 / 50) :
    π / 2 ≤ ∑ i, p.width i + ∑ e ∈ livePairs p.pole p.width, inradius (cell p.pole p.width e) :=
  lens_strips_proved p hp ht h01 h12 hs

/-- Section 5.5, the uniform estimate on the remaining rectangle: for `t ≥ 63/64` and a triangle whose
ordered complementary angles `π/2 - A_c` are `yAngle u v c` with `1/8 ≤ u ≤ 1` and `1/32 ≤ v ≤ 1`,
(1.1) holds, given the computer check of Appendix A.4. -/
theorem collar (hE : Checks.EndpointCheck) (p : Params) (hp : p.Admissible) (ht : 63 / 64 ≤ p.t)
    (u v : ℝ) (hu : 1 / 8 ≤ u) (hu' : u ≤ 1) (hv : 1 / 32 ≤ v) (hv' : v ≤ 1)
    (hy : ∀ c, π / 2 - p.A c = Checks.yAngle u v c) :
    π / 2 ≤ ∑ i, p.width i + ∑ e ∈ livePairs p.pole p.width, inradius (cell p.pole p.width e) :=
  collar_proved hE p hp ht u v hu hu' hv hv' hy

/-- Sections 5.2-5.5: for `63/64 ≤ t < 1` the inequality (1.1) holds, given the computer check of
Appendix A.4 (the two strips are covered by the spherical lenses). -/
theorem endpoint (hE : Checks.EndpointCheck) (p : Params) (hp : p.Admissible)
    (ht : 63 / 64 ≤ p.t) :
    π / 2 ≤ ∑ i, p.width i + ∑ e ∈ livePairs p.pole p.width, inradius (cell p.pole p.width e) :=
  endpoint_of p hp ht lens_strips (collar hE)

/-- **Proposition 5.1.** For `13/25 ≤ t ≤ t_m` the inequality (1.1) holds for every admissible `α`
and every acute triangle, given the computer checks of Appendix A.3 and A.4. -/
theorem prop_5_1 (hB : Checks.BandCheck) (hE : Checks.EndpointCheck) (p : Params)
    (hp : p.Admissible) (ht : 13 / 25 ≤ p.t) :
    π / 2 ≤ ∑ i, p.width i + ∑ e ∈ livePairs p.pole p.width, inradius (cell p.pole p.width e) := by
  by_cases ht' : p.t ≤ 197 / 200
  · exact bands hB p hp ht ht'
  push Not at ht'
  exact endpoint hE p hp (by linarith)

/-! ## Further printed claims -/

/-- Section 1. Let five zones have half-widths `0 < β_i < π/2` and unit poles of rank four, every four of them linearly independent, with
three live and ten tangent sign pairs. Then the complement of the zones has exactly six components. -/
theorem six_components (u : Fin 5 → Vec d) (β : Fin 5 → ℝ)
    (hu : ∀ i, ‖u i‖ = 1) (hpos : ∀ i, 0 < β i) (hlt : ∀ i, β i < π / 2)
    (hrank : Module.finrank ℝ (Submodule.span ℝ (Set.range u)) = 4)
    (hfour : ∀ s : Finset (Fin 5), s.card = 4 → LinearIndependent ℝ (fun i : s => u i))
    (hlive : (livePairs u β).card = 3) (htan : (tangentPairs u β).card = 10) :
    (components u β).ncard = 6 :=
  six_components_proved u β hu hpos hlt hrank hfour hlive htan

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
        (⋃ e ∈ {e : Signs 5 | Live u β e}, closure (cell u β e)) ∪ (T : Set (Vec d)) :=
  isolated_contacts_proved u β hu hpos hlt hrank hfour hlive htan

/-- Section 2, before Lemma 2.1: the weak witness of a tangent sign satisfies the weak inequalities
of no other sign. -/
theorem tangent_witness_isolated {n : ℕ} (u : Fin n → Vec d) (β : Fin n → ℝ)
    (hpos : ∀ i, 0 < β i) (hlt : ∀ i, β i < π / 2) (e : Signs n) (x : Vec d) (hx : x ∈ weakCell u β e) (e' : Signs n)
    (he' : e' ≠ e) : x ∉ weakCell u β e' :=
  tangent_witness_isolated_proved u β hpos hlt e x hx e' he'

/-- Section 2, before Lemma 2.1: when the scaled poles have a positive dependence, the all-positive
sign is absent. -/
theorem root_absent {n : ℕ} (hn : 1 ≤ n) (u : Fin n → Vec d) (β : Fin n → ℝ)
    (hpos : ∀ i, 0 < β i) (hlt : ∀ i, β i < π / 2) (p : Fin n → ℝ) (hp : ∀ i, 0 < p i) (hdep : ∑ i, p i • ((sin (β i))⁻¹ • u i) = 0) :
    Absent u β (minusOn ∅) :=
  root_absent_proved hn u β hpos hlt p hp hdep

/-- Section 2, before Lemma 2.1: the linear dependence of the five poles is unique up to scale and
has no zero coefficient. -/
theorem dependence_unique (u : Fin 5 → Vec d)
    (hrank : Module.finrank ℝ (Submodule.span ℝ (Set.range u)) = 4)
    (hfour : ∀ s : Finset (Fin 5), s.card = 4 → LinearIndependent ℝ (fun i : s => u i))
    (μ ν : Fin 5 → ℝ) (hμ : ∑ i, μ i • u i = 0) (hν : ∑ i, ν i • u i = 0) (hν0 : ν ≠ 0) :
    (∃ c : ℝ, μ = c • ν) ∧ ∀ i, ν i ≠ 0 :=
  dependence_unique_proved u hrank hfour μ ν hμ hν hν0

/-- Section 3, opening: the bound of `horizontal_sum_gt` is sharp, the infimum of the horizontal
half-width sum over acute triangles being `F`. -/
theorem horizontal_sum_inf (p : Params) (hp : p.Admissible) (ε : ℝ) (hε : 0 < ε) :
    ∃ A : Fin 3 → ℝ, (∀ h, 0 < A h) ∧ (∀ h, A h < π / 2) ∧ A 0 + A 1 + A 2 = π ∧
      ∑ h, Params.width ⟨p.α, p.t, A⟩ (hw h) <
        arctan (p.s / √(1 + (p.t * (p.α * p.H0) ^ 2 - p.t))) + ε :=
  horizontal_sum_inf_proved p hp ε hε

/-- Section 4.2, the clipped branch of Proposition 4.1. -/
theorem prop_4_1_clipped (p : Params) (hp : p.Admissible) (hα : p.α ≤ 1 / 10) (ht : p.t ≤ p.tj)
    (hL : ∑ i, p.width i < π / 2) (h : Fin 3) (hwide : ∀ j, p.width (hw j) ≤ p.width (hw h)) :
    ∀ j, j ≠ h → ∃ x : Vec 4, ∃ r : ℝ, (π / 2 - ∑ i, p.width i) / 2 < r ∧
      Fits p.pole p.width (onlyPos j) x r :=
  prop_4_1 p hp hα (by have := hp.α_pos; unfold Params.tj Params.e at ht; linarith) hL h hwide

/-- Section 4.3, the interior branch of Proposition 4.1 through `t = 1/2`. -/
theorem prop_4_1_interior (p : Params) (hp : p.Admissible) (hα : p.α ≤ 1 / 10) (ht : p.t ≤ 1 / 2)
    (hL : ∑ i, p.width i < π / 2) (h : Fin 3) (hwide : ∀ j, p.width (hw j) ≤ p.width (hw h)) :
    ∀ j, j ≠ h → ∃ x : Vec 4, ∃ r : ℝ, (π / 2 - ∑ i, p.width i) / 2 < r ∧
      Fits p.pole p.width (onlyPos j) x r :=
  prop_4_1 p hp hα (by linarith) hL h hwide

/-- Figure 1 and its caption: with `R₊ / R = 1 + 2α` and `R² = t`, the domain `1 < R₊/R < 2`,
`0 < R² ≤ 2R/R₊ - 1` is the parameter domain `0 < α < 1/2`, `0 < t ≤ t_m` of Proposition 2.2. -/
theorem figure1_domain (α t : ℝ) :
    (0 < α ∧ α < 1 / 2 ∧ 0 < t ∧ t ≤ (1 - 2 * α) / (1 + 2 * α)) ↔
      (1 < 1 + 2 * α ∧ 1 + 2 * α < 2 ∧ 0 < t ∧ t ≤ 2 / (1 + 2 * α) - 1) := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨by linarith, by linarith, h3, ?_⟩
    have : (1 - 2 * α) / (1 + 2 * α) = 2 / (1 + 2 * α) - 1 := by field_simp; ring
    linarith
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨by linarith, by linarith, h3, ?_⟩
    have hα : 0 < 1 + 2 * α := by linarith
    have : (1 - 2 * α) / (1 + 2 * α) = 2 / (1 + 2 * α) - 1 := by field_simp; ring
    linarith

/-- Figure 2 and its caption: for `α = 1/6` and `t = t_m = 1/2` the tenth contact `C₁₂` (both
distinguished signs positive) has distinguished scaled readings `(3, 3)` and zero horizontal
component. -/
theorem figure2_tenth (A : Fin 3 → ℝ) (hp : Params.Admissible ⟨1 / 6, 1 / 2, A⟩) :
    (⟨1 / 6, 1 / 2, A⟩ : Params).tm = 1 / 2 ∧
    ∃ x : Vec 4, weakCell (Params.pole ⟨1 / 6, 1 / 2, A⟩) (Params.width ⟨1 / 6, 1 / 2, A⟩)
        (minusOn {2, 3, 4}) = {x} ∧
      ⟪Params.scaledPole ⟨1 / 6, 1 / 2, A⟩ 0, x⟫ = 3 ∧
      ⟪Params.scaledPole ⟨1 / 6, 1 / 2, A⟩ 1, x⟫ = 3 ∧ x 2 = 0 ∧ x 3 = 0 :=
  figure2_tenth_proved A hp

/-- Section 2.3: as `t → 1` the two distinguished poles coalesce and their half-widths tend to zero. -/
theorem distinguished_limit (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ p : Params, p.Admissible → 1 - δ < p.t →
      p.width 0 < ε ∧ p.width 1 < ε ∧ ‖p.pole 0 - p.pole 1‖ < ε :=
  Discussion.distinguished_limit_proved ε hε

/-- Section 6, "When two equal radii fail": at `t = 3/5`, for all sufficiently small positive `α`
and all acute triangles sufficiently close to the limit `A₂ → π/2`, `A₀, A₁ → π/4`, the deficit is
positive, the cell positive on the narrowest wall covers it, and the two other cells have inradii
below half of it. -/
theorem equal_radii_fail :
    ∃ ε > 0, ∀ p : Params, p.Admissible → p.t = 3 / 5 → p.α < ε → |p.A 2 - π / 2| < ε →
      |p.A 0 - π / 4| < ε → |p.A 1 - π / 4| < ε →
      0 < π / 2 - ∑ i, p.width i ∧
      π / 2 - ∑ i, p.width i ≤ inradius (cell p.pole p.width (onlyPos 2)) ∧
      inradius (cell p.pole p.width (onlyPos 0)) < (π / 2 - ∑ i, p.width i) / 2 ∧
      inradius (cell p.pole p.width (onlyPos 1)) < (π / 2 - ∑ i, p.width i) / 2 :=
  Discussion.equal_radii_fail_proved

/-- Section 6. No constant larger than `π/2` is possible in (1.1): for each `ε > 0` there are admissible parameters for which the
half-widths plus the inradii of the three live pairs sum to less than `π/2 + ε`. -/
theorem no_uniform_surplus (ε : ℝ) (hε : 0 < ε) :
    ∃ p : Params, p.Admissible ∧ ∑ i, p.width i +
      ∑ e ∈ livePairs p.pole p.width, inradius (cell p.pole p.width e) < π / 2 + ε :=
  Discussion.no_uniform_surplus_proved ε hε

/-- Section 6, "Beyond the contact hypotheses": on a circle, zones with pairwise disjoint interiors
give equality in the zone-inradius inequality. -/
theorem circle_equality {n : ℕ} (hn : 1 ≤ n) (u : Fin n → Vec 2) (β : Fin n → ℝ)
    (hu : ∀ i, ‖u i‖ = 1) (hb : ∀ i, 0 < β i) (hL : ∀ i, β i < π / 2)
    (hdisj : ∀ i j, i ≠ j → Disjoint {x : Vec 2 | ‖x‖ = 1 ∧ |⟪u i, x⟫| < sin (β i)}
      {x : Vec 2 | ‖x‖ = 1 ∧ |⟪u j, x⟫| < sin (β j)}) :
    total u β = π / 2 :=
  circle_equality_proved hn u β hu hb hL hdisj

/-! ## The main theorem (Section 5, proof of Theorem 1.1) -/

/-- **Theorem 1.1.** Let five zones have half-widths `0 < β i < π / 2`. Suppose their poles have
rank four and every four are linearly independent. Of the sixteen antipodal sign pairs, suppose three
are live and ten are tangent. If `r₁, r₂, r₃` are the inradii of the three live pairs, then
`∑ β i + r₁ + r₂ + r₃ ≥ π / 2`. The proof uses the three computer checks of Appendix A. -/
theorem main_theorem (hS : Checks.SliceCheck) (hB : Checks.BandCheck) (hE : Checks.EndpointCheck)
    (u : Fin 5 → Vec d) (β : Fin 5 → ℝ)
    (hu : ∀ i, ‖u i‖ = 1) (hpos : ∀ i, 0 < β i) (hlt : ∀ i, β i < π / 2)
    (hrank : Module.finrank ℝ (Submodule.span ℝ (Set.range u)) = 4)
    (hfour : ∀ s : Finset (Fin 5), s.card = 4 → LinearIndependent ℝ (fun i : s => u i))
    (hlive : (livePairs u β).card = 3) (htan : (tangentPairs u β).card = 10) :
    π / 2 ≤ ∑ i, β i + ∑ e ∈ livePairs u β, inradius (cell u β e) := by
  have hd : 2 ≤ d := by
    have h := Submodule.finrank_le (Submodule.span ℝ (Set.range u))
    rw [hrank, finrank_euclideanSpace_fin] at h
    omega
  exact main_of u β hd hu hpos hlt (prop_2_2 u β hu hpos hlt hrank hfour hlive htan)
    (fun Φ p hpu hpw hpL e => (pole_span_reduction (by norm_num) Φ p.pole p.width hpu hpw hpL e).1)
    (fun p hp hα => prop_3_1 hS p hp hα)
    (fun p hp hα ht hB h hwide => prop_4_1 p hp hα ht hB h hwide)
    (fun p hp ht => prop_5_1 hB hE p hp ht)

/-- **Theorem 1.1, doubled**: under the same hypotheses the complement of the closed zones
has finitely many components, and the full widths plus the inradii of all components sum to at
least `π`. -/
theorem main_theorem_components (hS : Checks.SliceCheck) (hB : Checks.BandCheck)
    (hE : Checks.EndpointCheck) (u : Fin 5 → Vec d) (β : Fin 5 → ℝ)
    (hu : ∀ i, ‖u i‖ = 1) (hpos : ∀ i, 0 < β i) (hlt : ∀ i, β i < π / 2)
    (hrank : Module.finrank ℝ (Submodule.span ℝ (Set.range u)) = 4)
    (hfour : ∀ s : Finset (Fin 5), s.card = 4 → LinearIndependent ℝ (fun i : s => u i))
    (hlive : (livePairs u β).card = 3) (htan : (tangentPairs u β).card = 10) :
    componentBound u β := by
  have hd : 2 ≤ d := by
    have h := Submodule.finrank_le (Submodule.span ℝ (Set.range u))
    rw [hrank, finrank_euclideanSpace_fin] at h
    omega
  have hb : ∀ i, 0 ≤ β i := fun i => (hpos i).le
  have hL : ∀ i, β i ≤ π / 2 := fun i => (hlt i).le
  apply (geometric_iff_signed hd (by norm_num) hu hb hL).2.2.mpr
  rw [← width_add_live_eq_total hd u β hu hb hL]
  exact main_theorem hS hB hE u β hu hpos hlt hrank hfour hlive htan

end FiveZones
