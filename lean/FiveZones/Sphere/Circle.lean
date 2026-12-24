/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Sphere.Clearance
public import SphericalZones.LowRank
public import SphericalZones.PlanarExit
public import SphericalZones.Opening
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Section 6, "Beyond the contact hypotheses": equality on the circle

On the unit circle, zones with pairwise disjoint interiors give `total = π / 2`.

* `π / 2 ≤ total` is the companion circle inequality `circle_bound`.
* For `total ≤ π / 2` we place pairwise disjoint open arcs on the circle: two arcs of half-length
  `β i` inside the open zone `i` (centered at the two unit vectors perpendicular to `u i`), and for
  every sign an arc of half-length `radius e` inside its cell (an attained inscribed cap). Disjoint
  open arcs of half-lengths `r k ≤ π` satisfy `∑ k, 2 * r k ≤ 2 * π`; we prove this by integrating
  the indicator functions of their parameter sets over one period. -/

@[expose] public section
noncomputable section
namespace FiveZones

open Real Set SphericalZones InnerProductGeometry MeasureTheory
open scoped RealInnerProductSpace BigOperators

variable {d : ℕ}

/-! ## Arc lengths on a parametrized great circle -/

/-- The parameters of the great circle `F` that land in an open cap. -/
theorem frame_preimage_openCap (F : Frame d) {x : Vec d} (hx : ‖x‖ = 1) (r : ℝ) :
    F.pt ⁻¹' openCap x r = {t | arccos ⟪x, F.pt t⟫ < r} := by
  ext t
  simp [openCap, angle, hx, F.unit]

theorem measurableSet_frame_preimage_openCap (F : Frame d) {x : Vec d} (hx : ‖x‖ = 1) (r : ℝ) :
    MeasurableSet (F.pt ⁻¹' openCap x r) := by
  rw [frame_preimage_openCap F hx]
  exact (isOpen_lt (Real.continuous_arccos.comp (continuous_const.inner F.continuous_pt))
    continuous_const).measurableSet

theorem intervalIntegrable_indicator_one {S : Set ℝ} (hS : MeasurableSet S) (a b : ℝ) :
    IntervalIntegrable (S.indicator fun _ => (1 : ℝ)) volume a b :=
  intervalIntegrable_iff.mpr
    ((intervalIntegrable_iff.mp (intervalIntegrable_const (c := (1 : ℝ)))).indicator hS)

theorem frame_indicator_periodic (F : Frame d) (S : Set (Vec d)) :
    Function.Periodic (fun t => (F.pt ⁻¹' S).indicator (fun _ => (1 : ℝ)) t) (2 * π) := by
  intro t
  have h : F.pt (t + 2 * π) = F.pt t := by simp [Frame.pt]
  have hmem : t + 2 * π ∈ F.pt ⁻¹' S ↔ t ∈ F.pt ⁻¹' S := by simp only [Set.mem_preimage, h]
  by_cases ht : t ∈ F.pt ⁻¹' S
  · simp only [Set.indicator_of_mem ht, Set.indicator_of_mem (hmem.mpr ht)]
  · simp only [Set.indicator_of_notMem ht, Set.indicator_of_notMem (fun h' => ht (hmem.mp h'))]

/-- Over one period, the parameters of an open cap of radius `r ≤ π` have length `2 * r`. -/
theorem integral_frame_openCap (F : Frame d) {x : Vec d} (hxF : x ∈ F.plane) (hx : ‖x‖ = 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hrπ : r ≤ π) :
    ∫ t in (-π)..π, (F.pt ⁻¹' openCap x r).indicator (fun _ => (1 : ℝ)) t = 2 * r := by
  obtain ⟨s, rfl, -⟩ := F.param 0 hxF hx
  have h1 := (frame_indicator_periodic F (openCap (F.pt s) r)).intervalIntegral_add_eq (-π) (s - π)
  rw [show -π + 2 * π = π by ring, show s - π + 2 * π = s + π by ring] at h1
  rw [h1]
  have heq : EqOn (fun t => (F.pt ⁻¹' openCap (F.pt s) r).indicator (fun _ => (1 : ℝ)) t)
      (fun t => (Ioo (s - r) (s + r)).indicator (fun _ => (1 : ℝ)) t) (uIcc (s - π) (s + π)) := by
    intro t ht
    rw [uIcc_of_le (by linarith [pi_pos])] at ht
    have hts : |t - s| ≤ π := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hmem : t ∈ F.pt ⁻¹' openCap (F.pt s) r ↔ t ∈ Ioo (s - r) (s + r) := by
      simp only [Set.mem_preimage, openCap, Set.mem_ofPred_eq, F.unit, true_and,
        F.angle_abs hts, Set.mem_Ioo, abs_lt]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    by_cases h : t ∈ Ioo (s - r) (s + r)
    · simp only [Set.indicator_of_mem h, Set.indicator_of_mem (hmem.mpr h)]
    · simp only [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun h' => h (hmem.mp h'))]
  have hsub : Ioo (s - r) (s + r) ⊆ Ioc (s - π) (s + π) :=
    Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc (by linarith) (by linarith))
  rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_of_le (by linarith [pi_pos]),
    integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    Set.inter_eq_left.mpr hsub, setIntegral_const, smul_eq_mul, mul_one,
    Real.volume_real_Ioo_of_le (by linarith)]
  ring

/-- Pairwise disjoint open caps of radii in `[0, π]` on a great circle have radii summing to at
most `π`: their arcs have total length at most `2 * π`. -/
theorem sum_radii_le_pi {ι : Type*} [Fintype ι] (F : Frame d) (hF : ∀ v : Vec d, v ∈ F.plane)
    (x : ι → Vec d) (r : ι → ℝ) (hx : ∀ k, ‖x k‖ = 1) (hr0 : ∀ k, 0 ≤ r k)
    (hrπ : ∀ k, r k ≤ π)
    (hdisj : Pairwise fun k l => Disjoint (openCap (x k) (r k)) (openCap (x l) (r l))) :
    ∑ k, r k ≤ π := by
  classical
  let f : ι → ℝ → ℝ := fun k t => (F.pt ⁻¹' openCap (x k) (r k)).indicator (fun _ => (1 : ℝ)) t
  have hint (k : ι) : IntervalIntegrable (f k) volume (-π) π :=
    intervalIntegrable_indicator_one (measurableSet_frame_preimage_openCap F (hx k) (r k)) _ _
  have hle (t : ℝ) : ∑ k, f k t ≤ 1 := by
    by_cases h : ∃ k, F.pt t ∈ openCap (x k) (r k)
    · obtain ⟨k, hk⟩ := h
      rw [Finset.sum_eq_single k]
      · simp only [f, Set.indicator_of_mem (show t ∈ F.pt ⁻¹' openCap (x k) (r k) from hk),
          le_refl]
      · intro l _ hlk
        have hl : t ∉ F.pt ⁻¹' openCap (x l) (r l) := fun hl =>
          Set.disjoint_left.mp (hdisj hlk) hl hk
        simp only [f, Set.indicator_of_notMem hl]
      · intro hk'
        exact absurd (Finset.mem_univ k) hk'
    · simp only [not_exists] at h
      have hz : ∀ k, f k t = 0 := fun k =>
        Set.indicator_of_notMem (show t ∉ F.pt ⁻¹' openCap (x k) (r k) from h k) _
      simp only [hz, Finset.sum_const_zero]
      norm_num
  have hsumint : IntervalIntegrable (fun t => ∑ k, f k t) volume (-π) π := by
    have := IntervalIntegrable.sum Finset.univ (fun k _ => hint k)
    rwa [Finset.sum_fn] at this
  have h1 : ∫ t in (-π)..π, ∑ k, f k t = ∑ k, 2 * r k := by
    rw [intervalIntegral.integral_finsetSum (fun k _ => hint k)]
    exact Finset.sum_congr rfl fun k _ => integral_frame_openCap F (hF _) (hx k) (hr0 k) (hrπ k)
  have h2 : ∫ t in (-π)..π, ∑ k, f k t ≤ ∫ _ in (-π)..π, (1 : ℝ) :=
    intervalIntegral.integral_mono_on (by linarith [pi_pos]) hsumint intervalIntegrable_const
      (fun t _ => hle t)
  rw [h1, intervalIntegral.integral_const, smul_eq_mul, mul_one, ← Finset.mul_sum] at h2
  linarith

/-! ## Zones, cells and caps -/

/-- The open zone `i` restricted to the unit sphere. -/
def openZone {n : ℕ} (u : Fin n → Vec d) (β : Fin n → ℝ) (i : Fin n) : Set (Vec d) :=
  {x | ‖x‖ = 1 ∧ |⟪u i, x⟫| < sin (β i)}

theorem frame_parseval (F : Frame d) {y : Vec d} (hy : y ∈ F.plane) :
    ⟪F.a, y⟫ ^ 2 + ⟪F.b, y⟫ ^ 2 = ‖y‖ ^ 2 := by
  obtain ⟨c, c', rfl⟩ := Submodule.mem_span_pair.mp hy
  have haa : ⟪F.a, F.a⟫ = 1 := by rw [real_inner_self_eq_norm_sq, F.ha]; norm_num
  have hbb : ⟪F.b, F.b⟫ = 1 := by rw [real_inner_self_eq_norm_sq, F.hb]; norm_num
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    haa, hbb, real_inner_comm F.a F.b, F.orth]
  ring

/-- An open cap of radius `β < π / 2` about `± F.b` lies in the open zone of pole `F.a`. -/
theorem openCap_subset_zone (F : Frame d) (hF : ∀ v : Vec d, v ∈ F.plane) {w : Vec d}
    (hw : w = F.b ∨ w = -F.b) {β : ℝ} (hb : 0 < β) (hL : β < π / 2) :
    openCap w β ⊆ {x : Vec d | ‖x‖ = 1 ∧ |⟪F.a, x⟫| < sin β} := by
  rintro y ⟨hy, hang⟩
  refine ⟨hy, ?_⟩
  have hw1 : ‖w‖ = 1 := by rcases hw with rfl | rfl <;> simp [F.hb]
  have hsq : ⟪w, y⟫ ^ 2 = ⟪F.b, y⟫ ^ 2 := by
    rcases hw with rfl | rfl
    · rfl
    · rw [inner_neg_left, neg_sq]
  have hpar := frame_parseval F (hF y)
  rw [hy] at hpar
  have hcos : cos β < ⟪w, y⟫ := by
    rw [inner_eq_cos_angle_of_norm_eq_one hw1 hy]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (angle_nonneg _ _) (by linarith [pi_pos]) hang
  have hcpos : 0 < cos β := Real.cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hL⟩
  have hspos : 0 < sin β := Real.sin_pos_of_pos_of_lt_pi hb (by linarith [pi_pos])
  have h1 : cos β ^ 2 < ⟪w, y⟫ ^ 2 := by nlinarith
  have h2 : ⟪F.a, y⟫ ^ 2 < sin β ^ 2 := by nlinarith [sin_sq_add_cos_sq β]
  exact abs_lt_of_sq_lt_sq h2 hspos.le

theorem openCap_neg_disjoint {w : Vec d} {β : ℝ} (hL : β < π / 2) :
    Disjoint (openCap w β) (openCap (-w) β) := by
  rw [Set.disjoint_left]
  rintro y ⟨_, h1⟩ ⟨_, h2⟩
  rw [angle_neg_left] at h2
  linarith [pi_pos]

theorem cell_disjoint_of_ne {n : ℕ} (u : Fin n → Vec d) (β : Fin n → ℝ)
    (hs : ∀ i, 0 ≤ sin (β i)) {e e' : Signs n} (h : e ≠ e') :
    Disjoint (cell u β e) (cell u β e') := by
  rw [Set.disjoint_left]
  rintro y ⟨_, hy⟩ ⟨_, hy'⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  have key : oriented u e' i = -oriented u e i := by
    unfold oriented
    cases he : e i <;> cases he' : e' i <;> simp [he, he'] at hi ⊢
  have h1 := hy i
  have h2 := hy' i
  rw [key, inner_neg_left] at h2
  linarith [hs i]

theorem cell_disjoint_openZone {n : ℕ} (u : Fin n → Vec d) (β : Fin n → ℝ) (e : Signs n)
    (i : Fin n) : Disjoint (cell u β e) (openZone u β i) := by
  rw [Set.disjoint_left]
  rintro y ⟨_, hy⟩ ⟨_, hz⟩
  have h1 := hy i
  have h2 : ⟪oriented u e i, y⟫ ≤ |⟪u i, y⟫| := by
    unfold oriented
    split
    · exact le_abs_self _
    · rw [inner_neg_left]
      exact neg_le_abs _
  linarith

/-! ## The circle equality -/

theorem circle_total_le {n : ℕ} (hn : 1 ≤ n) (u : Fin n → Vec 2) (β : Fin n → ℝ)
    (hu : ∀ i, ‖u i‖ = 1) (hb : ∀ i, 0 < β i) (hL : ∀ i, β i < π / 2)
    (hdisj : ∀ i j, i ≠ j → Disjoint (openZone u β i) (openZone u β j)) :
    total u β ≤ π / 2 := by
  have hb' : ∀ i, 0 ≤ β i := fun i => (hb i).le
  have hL' : ∀ i, β i ≤ π / 2 := fun i => (hL i).le
  have hframe (i : Fin n) : ∃ F : Frame 2, F.a = u i ∧ ∀ v : Vec 2, v ∈ F.plane := by
    obtain ⟨F, hF, hW⟩ := frame_extends (by decide : 2 ≤ 2) (W := ⊤) (by simp)
      (Submodule.mem_top : u i ∈ (⊤ : Submodule ℝ (Vec 2))) (hu i)
    exact ⟨F, hF, fun v => hW Submodule.mem_top⟩
  choose G hGa hGp using hframe
  have hcap (e : Signs n) : ∃ x : Vec 2, ‖x‖ = 1 ∧ openCap x (radius u β e) ⊆ cell u β e :=
    exists_cap_radius (by decide) hn u β hu hb' hL' e
  choose X hX1 hXc using hcap
  let ctr : (Fin n × Bool) ⊕ Signs n → Vec 2 :=
    Sum.elim (fun p => if p.2 then (G p.1).b else -(G p.1).b) X
  let rad : (Fin n × Bool) ⊕ Signs n → ℝ := Sum.elim (fun p => β p.1) (radius u β)
  have hzone (i : Fin n) (b : Bool) :
      openCap (if b then (G i).b else -(G i).b) (β i) ⊆ openZone u β i := by
    have h := openCap_subset_zone (G i) (hGp i) (w := if b then (G i).b else -(G i).b)
      (by cases b <;> simp) (hb i) (hL i)
    rw [hGa i] at h
    exact h
  have hsub : ∀ k, openCap (ctr k) (rad k) ⊆
      Sum.elim (fun p : Fin n × Bool => openZone u β p.1) (fun e => cell u β e) k := by
    rintro (⟨i, b⟩ | e)
    · exact hzone i b
    · exact hXc e
  have hpair : Pairwise fun k l => Disjoint (openCap (ctr k) (rad k)) (openCap (ctr l) (rad l)) := by
    rintro (⟨i, b⟩ | e) (⟨j, c⟩ | e') hkl
    · by_cases hij : i = j
      · subst hij
        have hbc : b ≠ c := fun h => hkl (by rw [h])
        cases b <;> cases c
        · exact absurd rfl hbc
        · exact (openCap_neg_disjoint (w := (G i).b) (hL i)).symm
        · exact openCap_neg_disjoint (w := (G i).b) (hL i)
        · exact absurd rfl hbc
      · exact (hdisj i j hij).mono (hsub (Sum.inl (i, b))) (hsub (Sum.inl (j, c)))
    · exact (cell_disjoint_openZone u β e' i).symm.mono (hsub (Sum.inl (i, b))) (hsub (Sum.inr e'))
    · exact (cell_disjoint_openZone u β e j).mono (hsub (Sum.inr e)) (hsub (Sum.inl (j, c)))
    · have hs : ∀ i, 0 ≤ sin (β i) := fun i =>
        Real.sin_nonneg_of_nonneg_of_le_pi (hb' i) (by linarith [hL i, pi_pos])
      exact (cell_disjoint_of_ne u β hs (fun h => hkl (by rw [h]))).mono
        (hsub (Sum.inr e)) (hsub (Sum.inr e'))
  have hctr1 : ∀ k, ‖ctr k‖ = 1 := by
    rintro (⟨i, b⟩ | e)
    · cases b <;> simp [ctr, (G i).hb]
    · exact hX1 e
  have hrad0 : ∀ k, 0 ≤ rad k := by
    rintro (⟨i, b⟩ | e)
    · exact hb' i
    · exact radius_nonneg u β e
  have hradπ : ∀ k, rad k ≤ π := by
    rintro (⟨i, b⟩ | e)
    · show β i ≤ π
      linarith [hL i, pi_pos]
    · show radius u β e ≤ π
      have h := radius_add_le (u := u) (e := e) hL' ⟨0, hn⟩
      unfold L at h
      linarith [hb' ⟨0, hn⟩, pi_pos]
  have hsum := sum_radii_le_pi (G ⟨0, hn⟩) (hGp _) ctr rad hctr1 hrad0 hradπ hpair
  rw [Fintype.sum_sum_type] at hsum
  simp only [rad, Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type, Fintype.sum_bool,
    Finset.sum_add_distrib] at hsum
  unfold total
  linarith

theorem circle_equality_proved {n : ℕ} (hn : 1 ≤ n) (u : Fin n → Vec 2) (β : Fin n → ℝ)
    (hu : ∀ i, ‖u i‖ = 1) (hb : ∀ i, 0 < β i) (hL : ∀ i, β i < π / 2)
    (hdisj : ∀ i j, i ≠ j → Disjoint {x : Vec 2 | ‖x‖ = 1 ∧ |⟪u i, x⟫| < sin (β i)}
      {x : Vec 2 | ‖x‖ = 1 ∧ |⟪u j, x⟫| < sin (β j)}) :
    total u β = π / 2 := by
  have hb' : ∀ i, 0 ≤ β i := fun i => (hb i).le
  have hL' : ∀ i, β i ≤ L := fun i => (hL i).le
  apply le_antisymm (circle_total_le hn u β hu hb hL hdisj)
  have h := (geometric_iff_signed (by decide : 2 ≤ 2) hn hu hb' hL').2.2.mp
    (circle_bound hn u hu hb' hL')
  unfold L at h
  exact h

end FiveZones
