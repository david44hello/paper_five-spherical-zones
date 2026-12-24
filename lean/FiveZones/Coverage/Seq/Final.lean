/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Coverage.Seq.KCell
public import FiveZones.Lens.Strips
public import FiveZones.Transfer.Endpoint
public import FiveZones.Class.Converse
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-! # The sequence lemma (Section 6) and the lens bound (Section 5.2)

`cov_lens_bound_proved`: the triangle inequality for angles.

For admissible parameters with `t ≥ 63/64` the live cells are the three cells `onlyPos h`
(`live_eq`), so `Φ = Σ β + Σ_h radius (onlyPos h)` (`phi_eq`). Two exact bounds follow:
`Φ ≤ π/2 + β₀ + β₁ + β_h + radius (onlyPos k)` (`phi_upper`, from the two lenses of walls `j, k`)
and `π/2 ≤ Φ` when some cosine is at most `1/50` (`phi_lower`, the two-lens estimate after
sorting the angles). Along a sequence with `t → 1` and cosines `(0, x, V)` on `(h, j, k)`,
`0 ≤ x ≤ V`, the widths `β₀, β₁ ≤ arcsin √(1 - t)` and `β_h ≤ z_h` tend to zero, and so does the
radius of the cell positive on `k`, which is at most `arcsin √((1 - t) + 4 z_h + 2 max 0 (z_j² - z_k²))`
(`kcell_radius`). Hence `Φ → π/2` (`cov_seq_limit_proved`). -/

@[expose] public section
noncomputable section
namespace FiveZones.Coverage.Seq

open Real Set SphericalZones InnerProductGeometry Filter
open scoped RealInnerProductSpace BigOperators

/-- Section 5.2, the upper bound: a ball of radius `r` in two caps about `a, b` of
half-widths `β_a, β_b` has `2r ≤ π - β_a - β_b - ∠(a, b)`. -/
theorem cov_lens_bound_proved {d : ℕ} (a b x : Vec d) (βa βb r : ℝ)
    (ha : InnerProductGeometry.angle x a + βa + r ≤ π / 2)
    (hb : InnerProductGeometry.angle x b + βb + r ≤ π / 2) :
    2 * r ≤ π - βa - βb - InnerProductGeometry.angle a b := by
  have htri := angle_le_angle_add_angle a x b
  rw [angle_comm a x] at htri
  linarith

/-! ## The live cells and `Φ` -/

/-- The three live antipodal pairs are represented by the cells `onlyPos h`. -/
theorem live_eq (p : Params) (hp : p.Admissible) :
    livePairs p.pole p.width = {onlyPos 0, onlyPos 1, onlyPos 2} := by
  have hL := (Class.prop_2_2_converse_proof p hp).2.2.2.2.2.2.2.2
  ext e
  simp only [livePairs, pairReps, Finset.mem_filter, Finset.mem_univ, true_and, hL]
  revert e
  decide

/-- `β = arcsin (1/N) ≤ arcsin √(1 - t)` when `N² = a² + H²`, `H² = 1/(1 - t)`. -/
theorem arcsin_inv_le {N a H t : ℝ} (hN : 0 < N) (hsq : N ^ 2 = a ^ 2 + H ^ 2)
    (hH : H ^ 2 = 1 / (1 - t)) (ht1 : t < 1) : arcsin (1 / N) ≤ arcsin √(1 - t) := by
  apply arcsin_le_arcsin
  refine le_trans (le_abs_self _) (Real.abs_le_sqrt ?_)
  rw [div_pow, one_pow, div_le_iff₀ (by positivity), hsq, hH, mul_add]
  have e1 : (1 - t) * (1 / (1 - t)) = 1 := by field_simp
  rw [e1]
  nlinarith [mul_nonneg (sub_nonneg.2 ht1.le) (sq_nonneg a)]

section Interior

variable {p : Params} (hp : p.Admissible) (ht : 63 / 64 ≤ p.t)
include hp ht

theorem inr_eq (e : Signs 5) : inradius (cell p.pole p.width e) = radius p.pole p.width e :=
  inradius_eq_radius (by norm_num) (Lens.pole_unit hp ht) (Lens.width_nonneg hp ht)
    (Lens.width_le hp ht) e

/-- `Φ = Σ β + Σ_h radius (onlyPos h)`. -/
theorem phi_eq :
    ∑ i, p.width i + ∑ e ∈ livePairs p.pole p.width, inradius (cell p.pole p.width e) =
      ∑ i, p.width i + (radius p.pole p.width (onlyPos 0) + radius p.pole p.width (onlyPos 1) +
        radius p.pole p.width (onlyPos 2)) := by
  rw [live_eq p hp,
    Finset.sum_insert (show onlyPos 0 ∉ ({onlyPos 1, onlyPos 2} : Finset (Signs 5)) by decide),
    Finset.sum_insert (show onlyPos 1 ∉ ({onlyPos 2} : Finset (Signs 5)) by decide),
    Finset.sum_singleton, inr_eq hp ht, inr_eq hp ht, inr_eq hp ht]
  ring

/-- The upper bound from the two lenses of walls `j, k`. -/
theorem phi_upper {h j k : Fin 3} (hhj : h ≠ j) (hjk : j ≠ k) (hhk : h ≠ k) :
    ∑ i, p.width i + ∑ e ∈ livePairs p.pole p.width, inradius (cell p.pole p.width e) ≤
      π / 2 + p.width 0 + p.width 1 + p.width (hw h) + radius p.pole p.width (onlyPos k) := by
  rw [phi_eq hp ht, Fin.sum_univ_five]
  have hl := lens_pair hp ht hhj hjk hhk
  have hw3 := perm3_sum hhj hjk hhk (fun m => p.width (hw m))
  have hr3 := perm3_sum hhj hjk hhk (fun m => radius p.pole p.width (onlyPos m))
  have e2 : p.width 2 = p.width (hw 0) := rfl
  have e3 : p.width 3 = p.width (hw 1) := rfl
  have e4 : p.width 4 = p.width (hw 2) := rfl
  linarith

/-- The lower bound: some cosine at most `1/50` puts the sorted parameters in the lens branch. -/
theorem phi_lower {h : Fin 3} (hz : p.z h ≤ 1 / 50) :
    π / 2 ≤ ∑ i, p.width i + ∑ e ∈ livePairs p.pole p.width, inradius (cell p.pole p.width e) := by
  obtain ⟨σ, hσ⟩ := exists_sorted p.A
  have hq := Bands.admissible_relabel p hp σ
  have hqt : (13 : ℝ) / 25 ≤ (⟨p.α, p.t, p.A ∘ σ⟩ : Params).t := by
    show 13 / 25 ≤ p.t
    linarith
  have hmax : p.A h ≤ p.A (σ 2) := by
    obtain ⟨m, rfl⟩ := σ.surjective h
    fin_cases m
    · exact hσ.1.trans hσ.2
    · exact hσ.2
    · exact le_rfl
  have hz2 : (⟨p.α, p.t, p.A ∘ σ⟩ : Params).z 2 ≤ 1 / 50 :=
    le_trans (Endpoint.z_antitone p hp hmax) hz
  have key : π / 2 ≤ total (Params.pole ⟨p.α, p.t, p.A ∘ σ⟩) (Params.width ⟨p.α, p.t, p.A ∘ σ⟩) := by
    rw [← width_add_live_eq_total (by norm_num) _ _ (Bands.pole_unit _ hq hqt)
      (Bands.width_nonneg _) (Bands.width_le _)]
    exact lens_strips_proved _ hq ht (Endpoint.z_antitone _ hq hσ.1) (Endpoint.z_antitone _ hq hσ.2)
      (Or.inr hz2)
  rw [total_perm_angles p hp σ] at key
  rw [width_add_live_eq_total (by norm_num) p.pole p.width (Bands.pole_unit p hp (by linarith))
    (Bands.width_nonneg p) (Bands.width_le p)]
  exact key

theorem width0_le : p.width 0 ≤ arcsin √(1 - p.t) :=
  arcsin_inv_le (Lens.norm_v0_pos hp ht) (Lens.normsq_v0 p) (Lens.H_sq hp ht) (Lens.t_lt_one hp ht)

theorem width1_le : p.width 1 ≤ arcsin √(1 - p.t) :=
  arcsin_inv_le (Lens.norm_v1_pos hp ht) (Lens.normsq_v1 p) (Lens.H_sq hp ht) (Lens.t_lt_one hp ht)

/-- `β_h = arctan (s z_h) ≤ s z_h ≤ z_h`. -/
theorem width_hw_le (h : Fin 3) : p.width (hw h) ≤ p.z h := by
  rw [Lens.width_hw hp ht h]
  have hz := Lens.z_pos hp ht h
  have hs := Lens.s_lt hp ht
  have hsz := Lens.sz_pos hp ht h
  exact (arctan_le_self hsz.le).trans (mul_le_of_le_one_left hz.le hs.le)

end Interior

/-! ## Limits -/

/-- `arcsin √f → 0` when `f → 0`. -/
theorem tendsto_arcsin_sqrt {f : ℕ → ℝ} (hf : Tendsto f atTop (nhds 0)) :
    Tendsto (fun n => arcsin √(f n)) atTop (nhds 0) := by
  have hc : Continuous (fun y : ℝ => arcsin √y) := continuous_arcsin.comp continuous_sqrt
  have := (hc.tendsto 0).comp hf
  simpa [Function.comp_def] using this

/-- Squeeze to zero. -/
theorem squeeze0 {g b : ℕ → ℝ} (h0 : ∀ᶠ n in atTop, 0 ≤ g n) (hle : ∀ᶠ n in atTop, g n ≤ b n)
    (hb : Tendsto b atTop (nhds 0)) : Tendsto g atTop (nhds 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb h0 hle

section Sequence

variable {P : ℕ → Params} (hP : ∀ n, (P n).Admissible)
  (ht : Tendsto (fun n => (P n).t) atTop (nhds 1))

include ht in
theorem ev_interior : ∀ᶠ n in atTop, 63 / 64 ≤ (P n).t :=
  ht.eventually (eventually_ge_nhds (by norm_num))

include hP ht in
theorem tendsto_width0 : Tendsto (fun n => (P n).width 0) atTop (nhds 0) := by
  have h1 : Tendsto (fun n => 1 - (P n).t) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ht
  refine squeeze0 (Eventually.of_forall fun n => Bands.width_nonneg (P n) 0) ?_
    (tendsto_arcsin_sqrt h1)
  filter_upwards [ev_interior ht] with n hn
  exact width0_le (hP n) hn

include hP ht in
theorem tendsto_width1 : Tendsto (fun n => (P n).width 1) atTop (nhds 0) := by
  have h1 : Tendsto (fun n => 1 - (P n).t) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ht
  refine squeeze0 (Eventually.of_forall fun n => Bands.width_nonneg (P n) 1) ?_
    (tendsto_arcsin_sqrt h1)
  filter_upwards [ev_interior ht] with n hn
  exact width1_le (hP n) hn

include hP ht in
theorem tendsto_width_hw {h : Fin 3} (hzh : Tendsto (fun n => (P n).z h) atTop (nhds 0)) :
    Tendsto (fun n => (P n).width (hw h)) atTop (nhds 0) := by
  refine squeeze0 (Eventually.of_forall fun n => Bands.width_nonneg (P n) (hw h)) ?_ hzh
  filter_upwards [ev_interior ht] with n hn
  exact width_hw_le (hP n) hn h

include hP ht in
theorem tendsto_kcell {h j k : Fin 3} (hhj : h ≠ j) (hjk : j ≠ k) (hhk : h ≠ k) {x V : ℝ}
    (hx : 0 ≤ x) (hxle : x ≤ V) (hzh : Tendsto (fun n => (P n).z h) atTop (nhds 0))
    (hzj : Tendsto (fun n => (P n).z j) atTop (nhds x))
    (hzk : Tendsto (fun n => (P n).z k) atTop (nhds V)) :
    Tendsto (fun n => inradius (cell (P n).pole (P n).width (onlyPos k))) atTop (nhds 0) := by
  have hB1 : Tendsto (fun n => 1 - (P n).t + 4 * (P n).z h) atTop (nhds (1 - 1 + 4 * 0)) :=
    ((tendsto_const_nhds (x := (1 : ℝ))).sub ht).add (hzh.const_mul 4)
  have hB2 : Tendsto (fun n => 2 * max 0 ((P n).z j ^ 2 - (P n).z k ^ 2)) atTop
      (nhds (2 * max 0 (x ^ 2 - V ^ 2))) :=
    ((tendsto_const_nhds (x := (0 : ℝ))).max ((hzj.pow 2).sub (hzk.pow 2))).const_mul 2
  have hm : max 0 (x ^ 2 - V ^ 2) = 0 := max_eq_left (sub_nonpos.2 (pow_le_pow_left₀ hx hxle 2))
  have hB : Tendsto (fun n => 1 - (P n).t + 4 * (P n).z h +
      2 * max 0 ((P n).z j ^ 2 - (P n).z k ^ 2)) atTop (nhds 0) := by
    have := hB1.add hB2
    rw [hm] at this
    simpa using this
  refine squeeze0 (Eventually.of_forall fun n => inradius_nonneg _) ?_ (tendsto_arcsin_sqrt hB)
  filter_upwards [ev_interior ht] with n hn
  rw [inr_eq (hP n) hn]
  exact kcell_radius (hP n) hn hhj hjk hhk

end Sequence

/-! ## The two coverage theorems -/

/-- Section 6, the four limits. -/
theorem cov_seq_proved (P : ℕ → Params) (hP : ∀ n, (P n).Admissible) (h j k : Fin 3) (hhj : h ≠ j)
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
    Filter.Tendsto (fun n => (P n).width (hw h)) Filter.atTop (nhds 0) := by
  refine ⟨?_, tendsto_kcell hP ht hhj hjk hhk hx hxle hzh hzj hzk, ?_, tendsto_width_hw hP ht hzh⟩
  · have hneg : Tendsto (fun n => -(P n).z h) atTop (nhds 0) := by simpa using hzh.neg
    exact hneg.congr fun n => (nd_eq (P n) (hP n).A_sum hhj hjk hhk).symm
  · filter_upwards [ev_interior ht] with n hn
    rw [inr_eq (hP n) hn, inr_eq (hP n) hn]
    exact lens_pair (hP n) hn hhj hjk hhk

/-- Section 6, the limit `Φ → π/2`. -/
theorem cov_seq_limit_proved (P : ℕ → Params) (hP : ∀ n, (P n).Admissible) (h j k : Fin 3)
    (hhj : h ≠ j) (hhk : h ≠ k) (hjk : j ≠ k) (x V : ℝ) (hx : 0 ≤ x) (hxle : x ≤ V)
    (ht : Filter.Tendsto (fun n => (P n).t) Filter.atTop (nhds 1))
    (hzh : Filter.Tendsto (fun n => (P n).z h) Filter.atTop (nhds 0))
    (hzj : Filter.Tendsto (fun n => (P n).z j) Filter.atTop (nhds x))
    (hzk : Filter.Tendsto (fun n => (P n).z k) Filter.atTop (nhds V)) :
    Filter.Tendsto (fun n => ∑ i, (P n).width i +
        ∑ e ∈ livePairs (P n).pole (P n).width, inradius (cell (P n).pole (P n).width e))
      Filter.atTop (nhds (π / 2)) := by
  have hlow : ∀ᶠ n in atTop, π / 2 ≤ ∑ i, (P n).width i +
      ∑ e ∈ livePairs (P n).pole (P n).width, inradius (cell (P n).pole (P n).width e) := by
    filter_upwards [ev_interior ht, hzh.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 50))]
      with n hn hz
    exact phi_lower (hP n) hn hz
  have hup : ∀ᶠ n in atTop, ∑ i, (P n).width i +
      ∑ e ∈ livePairs (P n).pole (P n).width, inradius (cell (P n).pole (P n).width e) ≤
        π / 2 + (P n).width 0 + (P n).width 1 + (P n).width (hw h) +
          inradius (cell (P n).pole (P n).width (onlyPos k)) := by
    filter_upwards [ev_interior ht] with n hn
    rw [inr_eq (hP n) hn (onlyPos k)]
    exact phi_upper (hP n) hn hhj hjk hhk
  have hlim : Tendsto (fun n => π / 2 + (P n).width 0 + (P n).width 1 + (P n).width (hw h) +
      inradius (cell (P n).pole (P n).width (onlyPos k))) atTop (nhds (π / 2)) := by
    have := ((((tendsto_const_nhds (x := π / 2)).add (tendsto_width0 hP ht)).add
      (tendsto_width1 hP ht)).add (tendsto_width_hw hP ht hzh)).add
      (tendsto_kcell hP ht hhj hjk hhk hx hxle hzh hzj hzk)
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim hlow hup

end FiveZones.Coverage.Seq
