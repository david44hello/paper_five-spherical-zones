/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Class.Tenth
public import FiveZones.Class.Path
public import FiveZones.Class.Dependence
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # The canonical frame from the hypotheses of the coverage links, and the plane `𝓔`

`canon_of`: the hypotheses of `cov_sec` / `cov_tenth_contact` (positive dependence, canonical
absent pairs `B₁, Z, B₂`, three live pairs, every four poles independent) give the canonical frame
`Canon`: the six signs `C₃₄, C₃₅, C₄₅` (and reverses) have no absent neighbour, so they are live,
and there are exactly six live signs.

`mem_E_of_orth`: with the sections `m₁, m₂, D_h` of `FiveZones.Class.sections`, a vector of the pole
span orthogonal to `D₀, D₁` lies in `𝓔 = span (v₀, v₁)`. Its component `r` orthogonal to `𝓔` has
zero distinguished readings, hence is a combination of `D₀, D₁` (the horizontal readings of `D₀, D₁`
form an invertible `2 × 2` system, the dependence fixes the third), so `|r|² = ⟪z, r⟫ = 0`. In
particular `m₁, m₂ ∈ 𝓔`, every `x ∈ 𝓔` is `(v₀·x) m₁ + (v₁·x) m₂`, and on `𝓔` the horizontal
readings are `-a₁ (v₀·x) - a₂ (v₁·x)`. -/

@[expose] public section
noncomputable section
namespace FiveZones.Coverage.Sec

open Real Set SphericalZones FiveZones FiveZones.Class
open scoped RealInnerProductSpace BigOperators

variable {d : ℕ}

/-! ### The canonical frame -/

/-- The canonical live signs have no absent neighbour and are not constant. -/
theorem cl_out : ∀ f : Signs 5, CL f → (∃ i j, f i ≠ f j) ∧ ∀ x, ¬ CA (flip f x) := by
  decide +kernel

theorem cl_card : (Finset.univ.filter CL).card = 6 := by decide +kernel

theorem reorient_true (u : Fin 5 → Vec d) : reorient (Equiv.refl _) (fun _ => true) u = u := by
  funext i; simp [reorient]

/-- **The canonical frame** from the hypotheses of the coverage links. -/
theorem canon_of (u : Fin 5 → Vec d) (β : Fin 5 → ℝ)
    (hpos : ∀ i, 0 < β i) (hlt : ∀ i, β i < π / 2)
    (hfour : ∀ s : Finset (Fin 5), s.card = 4 → LinearIndependent ℝ (fun i : s => u i))
    (hlive : (livePairs u β).card = 3)
    (p : Fin 5 → ℝ) (hp : ∀ i, 0 < p i) (hdep : ∑ i, p i • ((sin (β i))⁻¹ • u i) = 0)
    (habs : ∀ e : Signs 5, Absent u β e ↔
      (e ∈ ({minusOn {0}, minusOn ∅, minusOn {1}} : Finset (Signs 5)) ∨
        (fun i => !(e i)) ∈ ({minusOn {0}, minusOn ∅, minusOn {1}} : Finset (Signs 5)))) :
    Canon u β p := by
  classical
  have hs : ∀ i, 0 < sin (β i) := fun i =>
    sin_pos_of_pos_of_lt_pi (hpos i) (by linarith [hlt i, pi_pos])
  have hA : ∀ f, Absent u β f ↔ CA f := fun f => (habs f).trans (CA_iff_mem f).symm
  have hdep' : ∑ i, p i • scaled u β i = 0 := hdep
  have huniq : ∀ μ : Fin 5 → ℝ, ∑ i, μ i • scaled u β i = 0 → ∃ k : ℝ, μ = k • p := by
    intro μ hμ
    exact dep_unique hfour (fun i => (hs i).ne') (fun _ => true) (hp 0).ne'
      (by rw [reorient_true]; exact hdep') μ (by rw [reorient_true]; exact hμ)
  have hCLlive : ∀ f, CL f → Live u β f := by
    intro f hf
    by_contra hnl
    obtain ⟨⟨i, j, hij⟩, hno⟩ := cl_out f hf
    obtain ⟨x, hx⟩ := exists_absent_flip hs hp (by norm_num) hdep' huniq
      (fun hc => hij (hc i j)) hnl
    exact hno x ((hA _).mp hx)
  have hL : ∀ f, Live u β f ↔ CL f := by
    have hsub : Finset.univ.filter CL ⊆ Finset.univ.filter (Live u β) := by
      intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      exact hCLlive f hf
    have h6 : (Finset.univ.filter (Live u β)).card = 6 := by rw [← card_live_all, hlive]
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [h6, cl_card])
    intro f
    have := congrArg (f ∈ ·) heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, eq_iff_iff] at this
    exact this.symm
  exact ⟨hs, hp, hdep', hA, hL⟩

/-! ### The plane `𝓔` -/

variable {u : Fin 5 → Vec d} {β : Fin 5 → ℝ} {p : Fin 5 → ℝ}

theorem scaled_mem (i : Fin 5) : scaled u β i ∈ Submodule.span ℝ (Set.range u) :=
  Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

theorem v0_mem_E : scaled u β 0 ∈ Submodule.span ℝ {scaled u β 0, scaled u β 1} :=
  Submodule.subset_span (Set.mem_insert _ _)

theorem v1_mem_E : scaled u β 1 ∈ Submodule.span ℝ {scaled u β 0, scaled u β 1} :=
  Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))

theorem E_le :
    Submodule.span ℝ {scaled u β 0, scaled u β 1} ≤ Submodule.span ℝ (Set.range u) := by
  rw [Submodule.span_le]
  rintro _ (rfl | rfl)
  · exact scaled_mem 0
  · exact scaled_mem 1

/-- A vector of `𝓔` with zero distinguished readings vanishes. -/
theorem E_eq_zero {z : Vec d} (hz : z ∈ Submodule.span ℝ {scaled u β 0, scaled u β 1})
    (h0 : rd u β 0 z = 0) (h1 : rd u β 1 z = 0) : z = 0 := by
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hz
  have : ⟪z, z⟫ = 0 := by
    nth_rewrite 1 [← hab]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    unfold rd at h0 h1
    rw [h0, h1]; ring
  exact inner_self_eq_zero.mp this

/-- Zero distinguished readings mean orthogonal to `𝓔`. -/
theorem mem_Eperp {y : Vec d} (h0 : rd u β 0 y = 0) (h1 : rd u β 1 y = 0) :
    y ∈ (Submodule.span ℝ {scaled u β 0, scaled u β 1})ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro z hz
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hz
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  unfold rd at h0 h1
  rw [h0, h1]; ring

theorem rd_of_Eperp {y : Vec d} (hy : y ∈ (Submodule.span ℝ {scaled u β 0, scaled u β 1})ᗮ) :
    rd u β 0 y = 0 ∧ rd u β 1 y = 0 :=
  ⟨Submodule.inner_right_of_mem_orthogonal v0_mem_E hy,
    Submodule.inner_right_of_mem_orthogonal v1_mem_E hy⟩

/-- `∑ p_h` over the horizontal walls. -/
theorem sum_hw (p : Fin 5 → ℝ) : ∑ h : Fin 3, p (hw h) = p 2 + p 3 + p 4 := by
  rw [Fin.sum_univ_three]; rfl

/-! ### The sections span the pole span with `𝓔` -/

variable {m1 m2 : Vec d} {D : Fin 3 → Vec d} {t : ℝ}

/-- A vector of the pole span with zero distinguished readings is a combination of `D₀, D₁`. -/
theorem V_decomp (hc : Canon u β p) (hd : SecData u β p m1 m2 D t) {r : Vec d}
    (hr : r ∈ Submodule.span ℝ (Set.range u)) (h0 : rd u β 0 r = 0) (h1 : rd u β 1 r = 0) :
    ∃ c0 c1 : ℝ, r = c0 • D 0 + c1 • D 1 := by
  have hp := hc.hp
  obtain ⟨a00, a01, a0h⟩ := hd.rd_D 0
  obtain ⟨a10, a11, a1h⟩ := hd.rd_D 1
  have a03 : rd u β 3 (D 0) = 1 := a0h 1 (by decide)
  have a04 : rd u β 4 (D 0) = 1 := a0h 2 (by decide)
  have a12 : rd u β 2 (D 1) = 1 := a1h 0 (by decide)
  have a14 : rd u β 4 (D 1) = 1 := a1h 2 (by decide)
  have dep0 := rd_dep hc.dep (D 0)
  have dep1 := rd_dep hc.dep (D 1)
  simp only [Fin.sum_univ_five] at dep0 dep1
  rw [a00, a01, a03, a04] at dep0
  rw [a10, a11, a12, a14] at dep1
  obtain ⟨ρ0, hρ0⟩ : ∃ ρ : ℝ, ρ = rd u β 2 (D 0) := ⟨_, rfl⟩
  obtain ⟨ρ1, hρ1⟩ : ∃ ρ : ℝ, ρ = rd u β 3 (D 1) := ⟨_, rfl⟩
  rw [← hρ0] at dep0
  rw [← hρ1] at dep1
  have hdet : p 2 * p 3 * (ρ0 * ρ1 - 1) = p 4 * (p 2 + p 3 + p 4) := by
    linear_combination (p 3 * ρ1) * dep0 - (p 3 + p 4) * dep1
  have hdet0 : ρ0 * ρ1 - 1 ≠ 0 := by
    intro h
    rw [h, mul_zero] at hdet
    have : 0 < p 4 * (p 2 + p 3 + p 4) := mul_pos (hp 4) (by linarith [hp 2, hp 3, hp 4])
    linarith
  obtain ⟨y0, hy0⟩ : ∃ y : ℝ, y = rd u β 2 r := ⟨_, rfl⟩
  obtain ⟨y1, hy1⟩ : ∃ y : ℝ, y = rd u β 3 r := ⟨_, rfl⟩
  obtain ⟨c0, hc0⟩ : ∃ c : ℝ, c = (y0 * ρ1 - y1) / (ρ0 * ρ1 - 1) := ⟨_, rfl⟩
  obtain ⟨c1, hc1⟩ : ∃ c : ℝ, c = (y1 * ρ0 - y0) / (ρ0 * ρ1 - 1) := ⟨_, rfl⟩
  have e0 : c0 * (ρ0 * ρ1 - 1) = y0 * ρ1 - y1 := by rw [hc0]; exact div_mul_cancel₀ _ hdet0
  have e1 : c1 * (ρ0 * ρ1 - 1) = y1 * ρ0 - y0 := by rw [hc1]; exact div_mul_cancel₀ _ hdet0
  refine ⟨c0, c1, ?_⟩
  have hmem : c0 • D 0 + c1 • D 1 ∈ Submodule.span ℝ (Set.range u) :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ (hd.D_mem 0)) (Submodule.smul_mem _ _ (hd.D_mem 1))
  refine eq_of_rd_but (fun i => (hc.hs i).ne') hc.dep (h := 4) (hp 4).ne' hr hmem
    (fin5_cases ?_ ?_ ?_ ?_ ?_) <;> intro hi' <;> rw [rd_add, rd_smul, rd_smul]
  · rw [h0, a00, a10]; ring
  · rw [h1, a01, a11]; ring
  · rw [← hy0, ← hρ0, a12]
    exact mul_right_cancel₀ hdet0 (by linear_combination (-ρ0) * e0 - e1)
  · rw [← hy1, ← hρ1, a03]
    exact mul_right_cancel₀ hdet0 (by linear_combination (-1 : ℝ) * e0 - ρ1 * e1)
  · exact absurd rfl hi'

/-- **A vector of the pole span orthogonal to `D₀, D₁` lies in `𝓔`.** -/
theorem mem_E_of_orth (hc : Canon u β p) (hd : SecData u β p m1 m2 D t) {z : Vec d}
    (hz : z ∈ Submodule.span ℝ (Set.range u)) (h0 : ⟪z, D 0⟫ = 0) (h1 : ⟪z, D 1⟫ = 0) :
    z ∈ Submodule.span ℝ {scaled u β 0, scaled u β 1} := by
  set E := Submodule.span ℝ {scaled u β 0, scaled u β 1} with hE
  obtain ⟨r, hr⟩ : ∃ r : Vec d, r = z - E.starProjection z := ⟨_, rfl⟩
  have hrperp : r ∈ Eᗮ := by rw [hr]; exact Submodule.sub_starProjection_mem_orthogonal z
  have hπE : E.starProjection z ∈ E := Submodule.starProjection_apply_mem E z
  have hrW : r ∈ Submodule.span ℝ (Set.range u) := by
    rw [hr]; exact Submodule.sub_mem _ hz (E_le hπE)
  obtain ⟨r0, r1⟩ := rd_of_Eperp hrperp
  obtain ⟨c0, c1, hcr⟩ := V_decomp hc hd hrW r0 r1
  have hzr : ⟪z, r⟫ = 0 := by
    rw [hcr, inner_add_right, real_inner_smul_right, real_inner_smul_right, h0, h1]; ring
  have hπr : ⟪E.starProjection z, r⟫ = 0 := Submodule.inner_right_of_mem_orthogonal hπE hrperp
  have hrr : ⟪r, r⟫ = 0 := by
    nth_rewrite 1 [hr]
    rw [inner_sub_left, hzr, hπr, sub_zero]
  have hr0 : r = 0 := inner_self_eq_zero.mp hrr
  rw [hr0] at hr
  rw [sub_eq_zero.mp hr.symm]
  exact hπE

theorem m1_mem_E (hc : Canon u β p) (hd : SecData u β p m1 m2 D t) :
    m1 ∈ Submodule.span ℝ {scaled u β 0, scaled u β 1} :=
  mem_E_of_orth hc hd hd.m1_mem (hd.orth 0).1 (hd.orth 1).1

theorem m2_mem_E (hc : Canon u β p) (hd : SecData u β p m1 m2 D t) :
    m2 ∈ Submodule.span ℝ {scaled u β 0, scaled u β 1} :=
  mem_E_of_orth hc hd hd.m2_mem (hd.orth 0).2 (hd.orth 1).2

/-- Every `x ∈ 𝓔` is `(v₀·x) m₁ + (v₁·x) m₂`. -/
theorem E_expand (hc : Canon u β p) (hd : SecData u β p m1 m2 D t) {x : Vec d}
    (hx : x ∈ Submodule.span ℝ {scaled u β 0, scaled u β 1}) :
    x = rd u β 0 x • m1 + rd u β 1 x • m2 := by
  obtain ⟨m10, m11, -⟩ := hd.rd_m1
  obtain ⟨m20, m21, -⟩ := hd.rd_m2
  have hy : rd u β 0 x • m1 + rd u β 1 x • m2 ∈ Submodule.span ℝ {scaled u β 0, scaled u β 1} :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ (m1_mem_E hc hd))
      (Submodule.smul_mem _ _ (m2_mem_E hc hd))
  refine sub_eq_zero.mp (E_eq_zero (Submodule.sub_mem _ hx hy) ?_ ?_)
  · rw [rd_sub, rd_add, rd_smul, rd_smul, m10, m20]; ring
  · rw [rd_sub, rd_add, rd_smul, rd_smul, m11, m21]; ring

/-- **The horizontal readings on `𝓔`**: `v_h · x = -a₁ (v₀·x) - a₂ (v₁·x)`. -/
theorem rd_hw_E (hc : Canon u β p) (hd : SecData u β p m1 m2 D t) {x : Vec d}
    (hx : x ∈ Submodule.span ℝ {scaled u β 0, scaled u β 1}) (h : Fin 3) :
    rd u β (hw h) x = -(p 0 / ∑ l, p (hw l)) * rd u β 0 x - (p 1 / ∑ l, p (hw l)) * rd u β 1 x := by
  obtain ⟨-, -, m1h⟩ := hd.rd_m1
  obtain ⟨-, -, m2h⟩ := hd.rd_m2
  conv_lhs => rw [E_expand hc hd hx]
  rw [rd_add, rd_smul, rd_smul, m1h h, m2h h, sum_hw]
  ring

end FiveZones.Coverage.Sec
