/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Class.Path
public import FiveZones.Class.FrameT
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-! # The test instance (nonvacuity)

The symmetric endpoint `α = 1/10`, `t = 2/3` with the equilateral triangle, in the coordinates
`(e₀, e₁, V)`: scaled poles `v₁ = (5, √3, 0)`, `v₂ = (5, -√3, 0)`, `v_h = (-1, 0, √6 n_h)`
with `n_h = (1,0), (-1/2, √3/2), (-1/2, -√3/2)`. Every sign pair is classified by an explicit
certificate: a strict witness (live), a unit weak witness that is also a convex combination of the
signed scaled poles (tangent), or a convex combination of norm below one (absent). The half-widths
sum to `2 arctan (1/√27) + 3 arctan (1/√6) < π/2`. -/

@[expose] public section
noncomputable section
namespace FiveZones.Class

open Real SphericalZones FiveZones
open scoped RealInnerProductSpace BigOperators

/-! ## Certificates -/

section Cert

variable {d n : ℕ} {u : Fin n → Vec d} {β : Fin n → ℝ}

theorem norm_one_of_inner {x : Vec d} (h : ⟪x, x⟫ = 1) : ‖x‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, h, Real.sqrt_one]

theorem live_of_cert (hs : ∀ i, 0 < sin (β i)) {e : Signs n} (x : Vec d) (hx : ⟪x, x⟫ = 1)
    (hw : ∀ i, 1 < ⟪sw u β e i, x⟫) : Live u β e := by
  rw [live_iff hs]; exact ⟨x, norm_one_of_inner hx, hw⟩

theorem not_live_of_cert (hs : ∀ i, 0 < sin (β i)) {e : Signs n} (l : Fin n → ℝ)
    (hl : ∀ i, 0 ≤ l i) (hl1 : ∑ i, l i = 1) (hy : ‖∑ i, l i • sw u β e i‖ ≤ 1) :
    ¬ Live u β e := by
  rw [live_iff hs]
  rintro ⟨x, hx, hw⟩
  obtain ⟨k, hk⟩ : ∃ k, 0 < l k := by
    by_contra h
    push Not at h
    have : ∑ i, l i ≤ 0 := Finset.sum_nonpos fun i _ => h i
    linarith
  have h1 : 1 < ⟪∑ i, l i • sw u β e i, x⟫ := by
    rw [sum_inner]
    simp only [real_inner_smul_left]
    calc (1 : ℝ) = ∑ i, l i * 1 := by simp [hl1]
      _ < ∑ i, l i * ⟪sw u β e i, x⟫ :=
        Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hw i).le (hl i))
          ⟨k, Finset.mem_univ _, mul_lt_mul_of_pos_left (hw k) hk⟩
  have h2 := real_inner_le_norm (∑ i, l i • sw u β e i) x
  rw [hx, mul_one] at h2
  linarith

theorem absent_of_cert (hs : ∀ i, 0 < sin (β i)) {e : Signs n} (l : Fin n → ℝ)
    (hl : ∀ i, 0 ≤ l i) (hl1 : ∑ i, l i = 1)
    (hy : ⟪∑ i, l i • sw u β e i, ∑ i, l i • sw u β e i⟫ < 1) : Absent u β e := by
  unfold Absent
  rw [weak_iff hs]
  rintro ⟨x, hx, hw⟩
  have h1 : 1 ≤ ⟪∑ i, l i • sw u β e i, x⟫ := by
    rw [sum_inner]
    simp only [real_inner_smul_left]
    calc (1 : ℝ) = ∑ i, l i * 1 := by simp [hl1]
      _ ≤ ∑ i, l i * ⟪sw u β e i, x⟫ :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hw i) (hl i)
  have h2 := real_inner_le_norm (∑ i, l i • sw u β e i) x
  rw [hx, mul_one] at h2
  have h3 : ‖∑ i, l i • sw u β e i‖ < 1 := by
    rw [norm_eq_sqrt_real_inner]
    exact (Real.sqrt_lt' one_pos).mpr (by simpa using hy)
  linarith

theorem tangent_of_cert (hs : ∀ i, 0 < sin (β i)) {e : Signs n} (x : Vec d) (hx : ⟪x, x⟫ = 1)
    (hw : ∀ i, 1 ≤ ⟪sw u β e i, x⟫) (l : Fin n → ℝ) (hl : ∀ i, 0 ≤ l i) (hl1 : ∑ i, l i = 1)
    (hy : ∑ i, l i • sw u β e i = x) : Tangent u β e :=
  ⟨not_live_of_cert hs l hl hl1 (by rw [hy, norm_one_of_inner hx]),
    ⟨x, norm_one_of_inner hx, fun i => by have := hw i; rwa [inner_sw, one_le_div (hs i)] at this⟩⟩

theorem cls_live {e : Signs 5} {u : Fin 5 → Vec d} {β : Fin 5 → ℝ} (h : Live u β e)
    (hc : CL e) : (Live u β e ↔ CL e) ∧ (Tangent u β e ↔ ¬ CL e ∧ ¬ CA e) :=
  ⟨iff_of_true h hc, iff_of_false (fun ht => ht.1 h) (fun h' => h'.1 hc)⟩

theorem cls_tangent {e : Signs 5} {u : Fin 5 → Vec d} {β : Fin 5 → ℝ} (h : Tangent u β e)
    (hc : ¬ CL e) (ha : ¬ CA e) : (Live u β e ↔ CL e) ∧ (Tangent u β e ↔ ¬ CL e ∧ ¬ CA e) :=
  ⟨iff_of_false h.1 hc, iff_of_true h ⟨hc, ha⟩⟩

theorem cls_absent {e : Signs 5} {u : Fin 5 → Vec d} {β : Fin 5 → ℝ} (h : Absent u β e)
    (hc : ¬ CL e) (ha : CA e) : (Live u β e ↔ CL e) ∧ (Tangent u β e ↔ ¬ CL e ∧ ¬ CA e) :=
  ⟨iff_of_false (fun hl => h (weak_of_live hl)) hc,
    iff_of_false (fun ht => h ht.2) (fun h' => h'.2 ha)⟩

end Cert

/-! ## The instance -/

theorem inner4 (a0 a1 a2 a3 b0 b1 b2 b3 : ℝ) :
    ⟪(!₂[a0, a1, a2, a3] : Vec 4), !₂[b0, b1, b2, b3]⟫ =
      a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3 := by
  simp [PiLp.inner_apply, Fin.sum_univ_four]
  ring

theorem sq_sqrt_two : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
theorem sq_sqrt_three : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
theorem one_lt_sqrt_two : 1 < √2 := by
  rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- The scaled poles of the instance. -/
def tv : Fin 5 → Vec 4 :=
  ![!₂[5, √3, 0, 0], !₂[5, -√3, 0, 0], !₂[-1, 0, √2 * √3, 0],
    !₂[-1, 0, -(√2 * √3) / 2, 3 * √2 / 2], !₂[-1, 0, -(√2 * √3) / 2, -(3 * √2) / 2]]

theorem tv_sq : ∀ i, ⟪tv i, tv i⟫ = if i.val < 2 then 28 else 7 := by
  refine fin5_cases ?_ ?_ ?_ ?_ ?_ <;>
    simp only [tv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, inner4] <;>
    norm_num <;> ring_nf <;> norm_num [sq_sqrt_two, sq_sqrt_three]

theorem tv_gt (i : Fin 5) : 1 < ⟪tv i, tv i⟫ := by rw [tv_sq]; split <;> norm_num

theorem tr_gt (i : Fin 5) : 1 < √⟪tv i, tv i⟫ := by
  rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (tv_gt i)

theorem tr_inv (i : Fin 5) : 0 < (√⟪tv i, tv i⟫)⁻¹ ∧ (√⟪tv i, tv i⟫)⁻¹ < 1 := by
  have h := tr_gt i
  have h0 : (0 : ℝ) < √⟪tv i, tv i⟫ := by linarith
  have h1 := mul_inv_cancel₀ h0.ne'
  have h2 := inv_pos.mpr h0
  exact ⟨h2, by nlinarith⟩

/-- The unit poles and half-widths of the instance. -/
def tu (i : Fin 5) : Vec 4 := (√⟪tv i, tv i⟫)⁻¹ • tv i
def tβ (i : Fin 5) : ℝ := arcsin (√⟪tv i, tv i⟫)⁻¹

theorem tsin (i : Fin 5) : sin (tβ i) = (√⟪tv i, tv i⟫)⁻¹ :=
  Real.sin_arcsin (by linarith [(tr_inv i).1]) (tr_inv i).2.le

theorem ths (i : Fin 5) : 0 < sin (tβ i) := by rw [tsin]; exact (tr_inv i).1

theorem tβ_pos (i : Fin 5) : 0 < tβ i := Real.arcsin_pos.mpr (tr_inv i).1

theorem tβ_lt (i : Fin 5) : tβ i < π / 2 := Real.arcsin_lt_pi_div_two.mpr (tr_inv i).2

theorem tu_norm (i : Fin 5) : ‖tu i‖ = 1 := by
  have h0 : (0 : ℝ) < √⟪tv i, tv i⟫ := by linarith [tr_gt i]
  rw [tu, norm_smul, norm_inv, Real.norm_of_nonneg h0.le, norm_eq_sqrt_real_inner,
    inv_mul_cancel₀ h0.ne']

/-- The signed scaled poles of the instance are `± v_i`. -/
theorem tsw (e : Signs 5) (i : Fin 5) : sw tu tβ e i = if e i then tv i else -tv i := by
  have h0 : (0 : ℝ) < √⟪tv i, tv i⟫ := by linarith [tr_gt i]
  have hn : ‖tv i‖ ≠ 0 := by rw [norm_eq_sqrt_real_inner]; exact h0.ne'
  by_cases h : e i = true <;>
    simp [sw, oriented, tu, h, tsin, smul_smul, mul_inv_cancel₀ hn]

/-! ## Sample certificates -/

theorem cA2 : Tangent tu tβ ![true, true, false, true, true] := by
  refine tangent_of_cert ths !₂[1 / 5, 0, -(2 / 5) * (√2 * √3), 0] ?_ ?_
    ![1 / 10, 1 / 10, 0, 2 / 5, 2 / 5] ?_ ?_ ?_
  · rw [inner4]; ring_nf; norm_num [sq_sqrt_two, sq_sqrt_three]
  · refine fin5_cases ?_ ?_ ?_ ?_ ?_ <;> simp [tsw, tv, inner4] <;> ring_nf <;>
      norm_num [sq_sqrt_two, sq_sqrt_three]
  · refine fin5_cases ?_ ?_ ?_ ?_ ?_ <;> norm_num
  · simp [Fin.sum_univ_five]; norm_num
  · simp only [Fin.sum_univ_five, tsw]
    ext j; fin_cases j <;> simp [tv] <;> ring

theorem cG : Absent tu tβ ![true, false, true, true, true] := by
  refine absent_of_cert ths ![1 / 8, 1 / 8, 1 / 4, 1 / 4, 1 / 4] ?_ ?_ ?_
  · refine fin5_cases ?_ ?_ ?_ ?_ ?_ <;> norm_num
  · simp [Fin.sum_univ_five]; norm_num
  · have hy : ∑ i, (![1 / 8, 1 / 8, 1 / 4, 1 / 4, 1 / 4] : Fin 5 → ℝ) i •
        sw tu tβ ![true, false, true, true, true] i = !₂[-3 / 4, √3 / 4, 0, 0] := by
      simp only [Fin.sum_univ_five, tsw]
      ext j; fin_cases j <;> simp [tv] <;> ring
    rw [hy, inner4]; ring_nf; norm_num [sq_sqrt_two, sq_sqrt_three]

theorem cD4 : Live tu tβ ![true, true, false, false, true] := by
  refine live_of_cert ths !₂[1 / 2, 0, -(√3 / 4), -(3 / 4)] ?_ ?_
  · rw [inner4]; ring_nf; norm_num [sq_sqrt_two, sq_sqrt_three]
  · have h := one_lt_sqrt_two
    refine fin5_cases ?_ ?_ ?_ ?_ ?_ <;> simp [tsw, tv, inner4] <;> ring_nf <;>
      norm_num [sq_sqrt_two, sq_sqrt_three] <;> nlinarith

/-! ## The remaining certificates -/

/-- A tangent certificate checked coordinate by coordinate. -/
macro "tangent_cert" x:term "," l:term : tactic => `(tactic| (
  refine tangent_of_cert ths $x ?_ ?_ $l ?_ ?_ ?_
  · rw [inner4] <;> (try ring_nf) <;> norm_num [sq_sqrt_two, sq_sqrt_three]
  · refine fin5_cases ?_ ?_ ?_ ?_ ?_ <;> simp [tsw, tv, inner4] <;> (try ring_nf) <;>
      norm_num [sq_sqrt_two, sq_sqrt_three]
  · refine fin5_cases ?_ ?_ ?_ ?_ ?_ <;> norm_num
  · simp [Fin.sum_univ_five] <;> norm_num
  · simp only [Fin.sum_univ_five, tsw]
    ext j; fin_cases j <;> simp [tv] <;> ring))

/-- An absent certificate for the sign `S`: the convex combination `y` and its squared norm. -/
macro "absent_cert" S:term "," y:term "," l:term : tactic => `(tactic| (
  refine absent_of_cert ths $l ?_ ?_ ?_
  · refine fin5_cases ?_ ?_ ?_ ?_ ?_ <;> norm_num
  · simp [Fin.sum_univ_five] <;> norm_num
  · have hy : ∑ i, ($l : Fin 5 → ℝ) i • sw tu tβ $S i = $y := by
      simp only [Fin.sum_univ_five, tsw]
      ext j; fin_cases j <;> simp [tv] <;> ring
    rw [hy, inner4] <;> (try ring_nf) <;> norm_num [sq_sqrt_two, sq_sqrt_three]))

/-- A live certificate. -/
macro "live_cert" x:term : tactic => `(tactic| (
  refine live_of_cert ths $x ?_ ?_
  · rw [inner4] <;> (try ring_nf) <;> norm_num [sq_sqrt_two, sq_sqrt_three]
  · have h := one_lt_sqrt_two
    refine fin5_cases ?_ ?_ ?_ ?_ ?_ <;> simp [tsw, tv, inner4] <;> (try ring_nf) <;>
      norm_num [sq_sqrt_two, sq_sqrt_three] <;> nlinarith))

theorem cF : Absent tu tβ ![true, true, true, true, true] := by
  absent_cert ![true, true, true, true, true], !₂[0, 0, 0, 0],
    ![1 / 12, 1 / 12, 5 / 18, 5 / 18, 5 / 18]

theorem cH : Absent tu tβ ![true, false, false, false, false] := by
  absent_cert ![true, false, false, false, false], !₂[3 / 4, √3 / 4, 0, 0],
    ![1 / 8, 1 / 8, 1 / 4, 1 / 4, 1 / 4]

theorem cE : Tangent tu tβ ![true, true, false, false, false] := by
  tangent_cert !₂[1, 0, 0, 0], ![0, 0, 1 / 3, 1 / 3, 1 / 3]

theorem cA3 : Tangent tu tβ ![true, true, true, false, true] := by
  tangent_cert !₂[1 / 5, 0, (√2 * √3) / 5, -(3 * √2) / 5], ![1 / 10, 1 / 10, 2 / 5, 0, 2 / 5]

theorem cA4 : Tangent tu tβ ![true, true, true, true, false] := by
  tangent_cert !₂[1 / 5, 0, (√2 * √3) / 5, (3 * √2) / 5], ![1 / 10, 1 / 10, 2 / 5, 2 / 5, 0]

theorem cB2 : Tangent tu tβ ![true, false, false, true, true] := by
  tangent_cert !₂[0, √3 / 3, -(√2 * √3) / 3, 0], ![7 / 30, 1 / 10, 0, 1 / 3, 1 / 3]

theorem cB3 : Tangent tu tβ ![true, false, true, false, true] := by
  tangent_cert !₂[0, √3 / 3, (√2 * √3) / 6, -(√2 / 2)], ![7 / 30, 1 / 10, 1 / 3, 0, 1 / 3]

theorem cB4 : Tangent tu tβ ![true, false, true, true, false] := by
  tangent_cert !₂[0, √3 / 3, (√2 * √3) / 6, √2 / 2], ![7 / 30, 1 / 10, 1 / 3, 1 / 3, 0]

theorem cC2 : Tangent tu tβ ![true, false, true, false, false] := by
  tangent_cert !₂[0, √3 / 3, (√2 * √3) / 3, 0], ![1 / 10, 7 / 30, 0, 1 / 3, 1 / 3]

theorem cC3 : Tangent tu tβ ![true, false, false, true, false] := by
  tangent_cert !₂[0, √3 / 3, -(√2 * √3) / 6, √2 / 2], ![1 / 10, 7 / 30, 1 / 3, 0, 1 / 3]

theorem cC4 : Tangent tu tβ ![true, false, false, false, true] := by
  tangent_cert !₂[0, √3 / 3, -(√2 * √3) / 6, -(√2 / 2)], ![1 / 10, 7 / 30, 1 / 3, 1 / 3, 0]

theorem cD2 : Live tu tβ ![true, true, true, false, false] := by
  live_cert !₂[1 / 2, 0, √3 / 2, 0]

theorem cD3 : Live tu tβ ![true, true, false, true, false] := by
  live_cert !₂[1 / 2, 0, -(√3 / 4), 3 / 4]

/-- **The classification of the instance.** -/
theorem tclass (e : Signs 5) (he : e 0 = true) :
    (Live tu tβ e ↔ CL e) ∧ (Tangent tu tβ e ↔ ¬ CL e ∧ ¬ CA e) := by
  have he' : e = ![true, e 1, e 2, e 3, e 4] := by funext i; fin_cases i <;> simp [he]
  rw [he']
  generalize e 1 = b1
  generalize e 2 = b2
  generalize e 3 = b3
  generalize e 4 = b4
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4
  exacts [cls_absent cH (by decide) (by decide), cls_tangent cC4 (by decide) (by decide),
    cls_tangent cC3 (by decide) (by decide), cls_tangent cB2 (by decide) (by decide),
    cls_tangent cC2 (by decide) (by decide), cls_tangent cB3 (by decide) (by decide),
    cls_tangent cB4 (by decide) (by decide), cls_absent cG (by decide) (by decide),
    cls_tangent cE (by decide) (by decide), cls_live cD4 (by decide),
    cls_live cD3 (by decide), cls_tangent cA2 (by decide) (by decide),
    cls_live cD2 (by decide), cls_tangent cA3 (by decide) (by decide),
    cls_tangent cA4 (by decide) (by decide), cls_absent cF (by decide) (by decide)]

theorem tlive_card : (livePairs tu tβ).card = 3 := by
  classical
  have h : livePairs tu tβ = pairReps.filter CL := by
    unfold livePairs
    exact Finset.filter_congr fun e he => (tclass e (by simpa [pairReps] using he)).1
  rw [h]; decide +kernel

theorem ttan_card : (tangentPairs tu tβ).card = 10 := by
  classical
  have h : tangentPairs tu tβ = pairReps.filter (fun e => ¬ CL e ∧ ¬ CA e) := by
    unfold tangentPairs
    exact Finset.filter_congr fun e he => (tclass e (by simpa [pairReps] using he)).2
  rw [h]; decide +kernel

/-! ## Rank and independence -/

theorem tv_mem (i : Fin 5) : tv i ∈ Submodule.span ℝ (Set.range tv) :=
  Submodule.subset_span (Set.mem_range_self i)

theorem tspan_tv : Submodule.span ℝ (Set.range tv) = ⊤ := by
  have h3 : √3 ≠ 0 := by positivity
  have h2 : √2 ≠ 0 := by positivity
  have k0 : (EuclideanSpace.single 0 1 : Vec 4) ∈ Submodule.span ℝ (Set.range tv) := by
    rw [show (EuclideanSpace.single 0 1 : Vec 4) = (1 / 10 : ℝ) • (tv 0 + tv 1) by
      ext j; fin_cases j <;> simp [tv]; norm_num]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _ (tv_mem 0) (tv_mem 1))
  have k1 : (EuclideanSpace.single 1 1 : Vec 4) ∈ Submodule.span ℝ (Set.range tv) := by
    rw [show (EuclideanSpace.single 1 1 : Vec 4) = (1 / (2 * √3)) • (tv 0 - tv 1) by
      ext j; fin_cases j <;> simp [tv]; field_simp; norm_num]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (tv_mem 0) (tv_mem 1))
  have k2 : (EuclideanSpace.single 2 1 : Vec 4) ∈ Submodule.span ℝ (Set.range tv) := by
    rw [show (EuclideanSpace.single 2 1 : Vec 4) =
        (1 / (√2 * √3)) • (tv 2 + (1 / 10 : ℝ) • (tv 0 + tv 1)) by
      ext j; fin_cases j <;> simp [tv] <;> field_simp; norm_num]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _ (tv_mem 2)
      (Submodule.smul_mem _ _ (Submodule.add_mem _ (tv_mem 0) (tv_mem 1))))
  have k3 : (EuclideanSpace.single 3 1 : Vec 4) ∈ Submodule.span ℝ (Set.range tv) := by
    rw [show (EuclideanSpace.single 3 1 : Vec 4) = (1 / (3 * √2)) • (tv 3 - tv 4) by
      ext j; fin_cases j <;> simp [tv]; field_simp; norm_num]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (tv_mem 3) (tv_mem 4))
  have key : ∀ a : Fin 4, (EuclideanSpace.single a 1 : Vec 4) ∈ Submodule.span ℝ (Set.range tv) := by
    intro a
    fin_cases a
    exacts [k0, k1, k2, k3]
  rw [eq_top_iff, ← span_singles, Submodule.span_le]
  rintro _ ⟨a, rfl⟩
  exact key a

theorem tv_eq (i : Fin 5) : tv i = (√⟪tv i, tv i⟫) • tu i := by
  have h0 : √⟪tv i, tv i⟫ ≠ 0 := by linarith [tr_gt i]
  rw [tu, smul_smul, mul_inv_cancel₀ h0, one_smul]

theorem tspan : Submodule.span ℝ (Set.range tu) = ⊤ := by
  rw [eq_top_iff, ← tspan_tv, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  rw [tv_eq]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

theorem trank : Module.finrank ℝ (Submodule.span ℝ (Set.range tu)) = 4 := by
  rw [tspan, finrank_top, finrank_euclideanSpace_fin]

/-- The dependence `3 (v₁ + v₂) + 10 ∑ v_h = 0`. -/
theorem tdep : ∑ i, (![3, 3, 10, 10, 10] : Fin 5 → ℝ) i • tv i = 0 := by
  simp only [Fin.sum_univ_five]
  ext j; fin_cases j <;> simp [tv] <;> ring

theorem tfour (s : Finset (Fin 5)) (hs : s.card = 4) :
    LinearIndependent ℝ (fun i : s => tu i) := by
  obtain ⟨k, hk⟩ : ∃ k, k ∉ s := by
    by_contra h
    push Not at h
    rw [Finset.eq_univ_of_forall h] at hs
    simp at hs
  have hmem : ∀ i, i ≠ k → i ∈ s := by
    have hsub : s ⊆ Finset.univ.erase k := fun i hi =>
      Finset.mem_erase.mpr ⟨fun h => hk (h ▸ hi), Finset.mem_univ _⟩
    have heq : s = Finset.univ.erase k := Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, hs])
    intro i hi
    rw [heq]; exact Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩
  set W := Submodule.span ℝ (Set.range (fun i : s => tu i))
  have hv : ∀ i, i ≠ k → tv i ∈ W := fun i hi => by
    rw [tv_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hmem i hi⟩, rfl⟩)
  set c : Fin 5 → ℝ := ![3, 3, 10, 10, 10]
  have hc : c k ≠ 0 := by fin_cases k <;> norm_num [c]
  have hsplit := Finset.add_sum_erase Finset.univ (fun i => c i • tv i) (Finset.mem_univ k)
  rw [tdep] at hsplit
  have hk' : tv k ∈ W := by
    have e : tv k = (c k)⁻¹ • -(∑ i ∈ Finset.univ.erase k, c i • tv i) := by
      rw [← smul_right_inj hc, smul_smul, mul_inv_cancel₀ hc, one_smul]
      exact eq_neg_of_add_eq_zero_left hsplit
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.sum_mem _ fun i hi =>
      Submodule.smul_mem _ _ (hv i (Finset.ne_of_mem_erase hi))))
  have htop : ⊤ ≤ W := by
    rw [← tspan_tv, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    by_cases hi : i = k
    · subst hi; exact hk'
    · exact hv i hi
  exact linearIndependent_of_top_le_span_of_card_eq_finrank htop (by
    rw [finrank_euclideanSpace_fin, Fintype.card_coe, hs])

/-! ## The half-widths -/

theorem eq_of_sq_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 = b ^ 2) : a = b := by
  rw [← Real.sqrt_sq ha, ← Real.sqrt_sq hb, h]

theorem arcsin_inv_sqrt {c x : ℝ} (hc : 1 < c) (hx : 0 < x)
    (h : x ^ 2 / (1 + x ^ 2) = 1 / c) : arcsin (√c)⁻¹ = arctan x := by
  rw [Real.arctan_eq_arcsin]
  congr 1
  have h1 : 0 < 1 + x ^ 2 := by positivity
  refine eq_of_sq_eq (by positivity) (div_nonneg hx.le (Real.sqrt_nonneg _)) ?_
  rw [inv_pow, Real.sq_sqrt (by linarith), div_pow, Real.sq_sqrt h1.le, h, one_div]

theorem tβ_01 (i : Fin 5) (hi : i.val < 2) : tβ i = arctan (√3 / 9) := by
  have h := tv_sq i
  simp only [hi, ↓reduceIte] at h
  rw [tβ, h]
  refine arcsin_inv_sqrt (by norm_num) (by positivity) ?_
  rw [div_pow, sq_sqrt_three]; norm_num

theorem tβ_h (i : Fin 5) (hi : 2 ≤ i.val) : tβ i = arctan (√2 * √3 / 6) := by
  have h := tv_sq i
  simp only [show ¬ i.val < 2 by omega, ↓reduceIte] at h
  rw [tβ, h]
  refine arcsin_inv_sqrt (by norm_num) (by positivity) ?_
  rw [div_pow, mul_pow, sq_sqrt_two, sq_sqrt_three]; norm_num

theorem arctan_add_of {x y z : ℝ} (h : x * y < 1) (hz : (x + y) / (1 - x * y) = z) :
    arctan x + arctan y = arctan z := by
  rw [Real.arctan_add h, hz]

theorem tsum : ∑ i, tβ i < π / 2 := by
  have h2 := sq_sqrt_two
  have h3 := sq_sqrt_three
  have p2 : 0 < √2 := by positivity
  have p3 : 0 < √3 := by positivity
  have l2 : √2 < 3 / 2 := by nlinarith
  simp only [Fin.sum_univ_five]
  rw [tβ_01 0 (by decide), tβ_01 1 (by decide), tβ_h 2 (by decide), tβ_h 3 (by decide),
    tβ_h 4 (by decide)]
  have a2 : arctan (√3 / 9) + arctan (√3 / 9) = arctan (3 * √3 / 13) :=
    arctan_add_of (by ring_nf; nlinarith) (by field_simp; ring_nf; norm_num [h3])
  have b2 : arctan (√2 * √3 / 6) + arctan (√2 * √3 / 6) = arctan (2 * (√2 * √3) / 5) :=
    arctan_add_of (by ring_nf; nlinarith) (by field_simp; ring_nf; norm_num [h2, h3])
  have b3 : arctan (2 * (√2 * √3) / 5) + arctan (√2 * √3 / 6) = arctan (17 * (√2 * √3) / 18) :=
    arctan_add_of (by ring_nf; nlinarith) (by field_simp; ring_nf; norm_num [h2, h3])
  have hlt : (3 * √3 / 13) * (17 * (√2 * √3) / 18) < 1 := by ring_nf; nlinarith
  calc arctan (√3 / 9) + arctan (√3 / 9) + arctan (√2 * √3 / 6) + arctan (√2 * √3 / 6) +
        arctan (√2 * √3 / 6)
      = arctan (3 * √3 / 13) + arctan (17 * (√2 * √3) / 18) := by rw [a2, add_assoc, add_assoc,
        ← add_assoc (arctan (√2 * √3 / 6)), b2, b3]
    _ = arctan ((3 * √3 / 13 + 17 * (√2 * √3) / 18) /
          (1 - (3 * √3 / 13) * (17 * (√2 * √3) / 18))) := Real.arctan_add hlt
    _ < π / 2 := Real.arctan_lt_pi_div_two _

/-- **Nonvacuity** (exact statement of `FiveZones.hypotheses_nonvacuous`). -/
theorem hypotheses_nonvacuous_proof :
    ∃ u : Fin 5 → Vec 4, ∃ β : Fin 5 → ℝ, (∀ i, ‖u i‖ = 1) ∧ (∀ i, 0 < β i) ∧
      (∀ i, β i < π / 2) ∧ Module.finrank ℝ (Submodule.span ℝ (Set.range u)) = 4 ∧
      (∀ s : Finset (Fin 5), s.card = 4 → LinearIndependent ℝ (fun i : s => u i)) ∧
      (livePairs u β).card = 3 ∧ (tangentPairs u β).card = 10 ∧ ∑ i, β i < π / 2 :=
  ⟨tu, tβ, tu_norm, tβ_pos, tβ_lt, trank, tfour, tlive_card, ttan_card, tsum⟩

end FiveZones.Class
