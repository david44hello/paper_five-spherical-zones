/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Direction.BranchData
public import FiveZones.Direction.Triangle
public import FiveZones.Direction.Slack

/-! # Section 3.5, choosing a common direction: the row `common_direction`

`common_direction_of` proves the statement `common_direction` of `FiveZones/Paper/Statements.lean`
from Lemma 3.2 (`h32`, the exact type of `lemma_3_2`) and the computer check A.2.

Route (Sections 3.3 and 3.5, Appendix A.2). If the half-widths reach `π/2` we are done.
Otherwise the branch map (`clipped_branch`, `interior_branch`) puts the family into the program's
box, so `Checks.SliceCheck` says `W = β₁ + β₂ + F ≥ π/2` (impossible here, since the horizontal
half-widths sum to at least `F`), or the domain conditions and three positive slacks hold. The
slacks are the pairwise tests (3.1) (`slice_dirs`), so the three angular intervals have a common
unit direction `m = (c, σ, 0, 0)` (`common_planar`). At the trial radius `r* = π/2 - W` the
distinguished excesses are at most `p = β₂ + (7/20) β₁` and the limiting horizontal one is at most
`π/2 - p - F - r*`. Monotonicity in the radius (`excess_mono`, `L ≤ r*`), the bound
`E(z) ≤ z² E(1)` (`excess_le`) and `∑ cos² A_h ≤ 1` give the hypotheses of Lemma 3.2. -/

@[expose] public section
noncomputable section
namespace FiveZones.Direction

open Real Set SphericalZones FiveZones
open scoped RealInnerProductSpace BigOperators

theorem inradius_nonneg' {d : ℕ} (C : Set (Vec d)) : 0 ≤ inradius C := by
  apply Real.sSup_nonneg
  rintro r (rfl | ⟨hr, _⟩)
  · exact le_rfl
  · exact hr.le

/-- The three pairwise tests suffice for three intervals. -/
theorem common_planar3 (a b d : Fin 3 → ℝ) (hab : ∀ i, a i ^ 2 + b i ^ 2 = 1)
    (ha : ∀ i, 0 < a i) (hd0 : ∀ i, 0 ≤ d i) (hd1 : ∀ i, d i ≤ 1)
    (t01 : d 0 * d 1 ≤ a 0 * a 1 + b 0 * b 1 + √(1 - d 0 ^ 2) * √(1 - d 1 ^ 2))
    (t02 : d 0 * d 2 ≤ a 0 * a 2 + b 0 * b 2 + √(1 - d 0 ^ 2) * √(1 - d 2 ^ 2))
    (t12 : d 1 * d 2 ≤ a 1 * a 2 + b 1 * b 2 + √(1 - d 1 ^ 2) * √(1 - d 2 ^ 2)) :
    ∃ c σ : ℝ, c ^ 2 + σ ^ 2 = 1 ∧ ∀ i, d i ≤ a i * c + b i * σ := by
  apply common_planar a b d hab ha hd0 hd1
  have diag : ∀ i, d i * d i ≤ a i * a i + b i * b i + √(1 - d i ^ 2) * √(1 - d i ^ 2) := by
    intro i
    have h1 := hab i
    have h2 : 0 ≤ 1 - d i ^ 2 := by nlinarith [hd0 i, hd1 i]
    have h3 := mul_self_sqrt h2
    nlinarith [hd0 i, hd1 i]
  have t10 : d 1 * d 0 ≤ a 1 * a 0 + b 1 * b 0 + √(1 - d 1 ^ 2) * √(1 - d 0 ^ 2) := by
    rw [mul_comm (d 1), mul_comm (a 1), mul_comm (b 1), mul_comm (√(1 - d 1 ^ 2))]
    exact t01
  have t20 : d 2 * d 0 ≤ a 2 * a 0 + b 2 * b 0 + √(1 - d 2 ^ 2) * √(1 - d 0 ^ 2) := by
    rw [mul_comm (d 2), mul_comm (a 2), mul_comm (b 2), mul_comm (√(1 - d 2 ^ 2))]
    exact t02
  have t21 : d 2 * d 1 ≤ a 2 * a 1 + b 2 * b 1 + √(1 - d 2 ^ 2) * √(1 - d 1 ^ 2) := by
    rw [mul_comm (d 2), mul_comm (a 2), mul_comm (b 2), mul_comm (√(1 - d 2 ^ 2))]
    exact t12
  intro i j
  fin_cases i <;> fin_cases j
  all_goals first
    | exact diag _
    | exact t01
    | exact t02
    | exact t12
    | exact t10
    | exact t20
    | exact t21

/-- Either branch: the program's data at the family's parameters. -/
theorem branch_data (hS : Checks.SliceCheck) {p : Params} (hp : p.Admissible)
    (ha1 : 1 / 10 ≤ p.α) (ha2 : p.α ≤ 7 / 20) (ht1 : 1 / 1600 ≤ p.t) :
    ∃ D : Checks.SliceData, D.OK ∧ BranchOK p D ∧ 0 < X1 p ∧ 0 < X2 p ∧ p.t ≤ Mf p ∧
      SigmaOK p := by
  by_cases htj : p.t ≤ p.tj
  · obtain ⟨x, hx0, hx1, hok⟩ := clipped_branch hp ha1 ha2 htj ht1
    exact ⟨_, hS.1 p.α x ha1 ha2 hx0 hx1, hok, (clip_X_pos hp ha1 ha2 htj).1,
      (clip_X_pos hp ha1 ha2 htj).2, clip_t_le_Mf hp ha1 ha2 htj, clipped_sigma hp ha1 ha2 htj⟩
  · replace htj : p.tj < p.t := lt_of_not_ge htj
    obtain ⟨h, hh0, hh1, hok⟩ := interior_branch hp ha1 ha2 htj
    exact ⟨_, hS.2 p.α h ha1 ha2 hh0 hh1, hok, (int_X_pos hp ha1 ha2 htj).1,
      (int_X_pos hp ha1 ha2 htj).2, (int_Mf hp ha1 ha2 htj).ge, interior_sigma hp ha1 ha2 htj⟩

/-- A unit vector of the plane has scalar product at most `1` with another. -/
theorem dot_le_one {a b c σ : ℝ} (hab : a ^ 2 + b ^ 2 = 1) (hcσ : c ^ 2 + σ ^ 2 = 1) :
    a * c + b * σ ≤ 1 := by
  linarith [sq_nonneg (a - c), sq_nonneg (b - σ)]

theorem hw_ne (h : Fin 3) : ¬ (hw h = 0 ∨ hw h = 1) := by
  fin_cases h <;> decide

/-- An arcsine bound: `x ≤ C q`, `C = sin a`, `a ∈ [-π/2, π/2]` give `arcsin (x / q) ≤ a`. -/
theorem arcsin_div_le {x q a : ℝ} (hq : 0 < q) (hx : x ≤ sin a * q) (ha1 : -(π / 2) ≤ a)
    (ha2 : a ≤ π / 2) : arcsin (x / q) ≤ a := by
  calc arcsin (x / q) ≤ arcsin (sin a) := arcsin_le_arcsin (by rw [div_le_iff₀ hq]; exact hx)
    _ = a := arcsin_sin ha1 ha2

end FiveZones.Direction

namespace FiveZones

open Real Set SphericalZones FiveZones.Direction
open scoped RealInnerProductSpace BigOperators

/-- **Section 3.5** (`common_direction`), with Lemma 3.2 as the hypothesis `h32`: for
`1/10 ≤ α ≤ 7/20` and `t ≥ 1/1600` the inequality (1.1) holds, given the computer check A.2. -/
theorem common_direction_of
    (h32 : ∀ (p : Params) (hp : p.Admissible) (m : Vec 4) (hm : ‖m‖ = 1)
      (hm2 : m 2 = 0) (hm3 : m 3 = 0) (hm0 : 0 < ⟪p.pole 0, m⟫) (hm1 : 0 < ⟪p.pole 1, m⟫)
      (hL : ∑ i, p.width i < π / 2),
      let L := π / 2 - ∑ i, p.width i
      let q : Fin 5 → ℝ := fun i =>
        if i = 0 ∨ i = 1 then ⟪p.pole i, m⟫
        else √(⟪p.pole i, m⟫ ^ 2 + p.pole i 2 ^ 2 + p.pole i 3 ^ 2)
      let b' : Fin 5 → ℝ := fun i => arcsin (sin (p.width i + L) / q i) - L
      (∀ i, sin (p.width i + L) ≤ q i) →
      max (b' 0) (b' 1) + ∑ h, b' (hw h) ≤ ∑ i, p.width i →
      π / 2 ≤ ∑ i, p.width i + ∑ e ∈ livePairs p.pole p.width, inradius (cell p.pole p.width e))
    (hS : Checks.SliceCheck) (p : Params) (hp : p.Admissible)
    (hα : 1 / 10 ≤ p.α) (hα' : p.α ≤ 7 / 20) (ht : 1 / 1600 ≤ p.t) :
    π / 2 ≤ ∑ i, p.width i + ∑ e ∈ livePairs p.pole p.width, inradius (cell p.pole p.width e) := by
  have hlive : 0 ≤ ∑ e ∈ livePairs p.pole p.width, inradius (cell p.pole p.width e) :=
    Finset.sum_nonneg fun e _ => inradius_nonneg' _
  by_cases hB0 : π / 2 ≤ ∑ i, p.width i
  · linarith
  have hB : ∑ i, p.width i < π / 2 := lt_of_not_ge hB0
  obtain ⟨D, hOK, ⟨hu1, hu2, hu12, hb1, hb2, hM, hF⟩, hX1, hX2, htM, σb, hσb, hMσ⟩ :=
    branch_data hS hp hα hα' ht
  -- basic facts
  have hs := s_pos hp
  have hs2 := s_sq hp
  have hsM : p.s ^ 2 ≤ Mf p := by rw [hs2]; exact htM
  have hMpos : 0 < Mf p := lt_of_lt_of_le hp.t_pos htM
  have hN1 := N1_pos hp
  have hN2 := N2_pos hp
  have hβ1 : 0 < p.width 0 := by
    rw [width0]
    exact arcsin_pos.mpr (div_pos one_pos hN1)
  have hβ2 : 0 < p.width 1 := by
    rw [width1]
    exact arcsin_pos.mpr (div_pos one_pos hN2)
  have hFF : Ff p = bz p.s (Mf p) 1 := rfl
  have hF0 : 0 ≤ Ff p := bz_nonneg hs zero_le_one
  have hFlt : Ff p < π / 2 := bz_lt hs hsM zero_le_one
  -- the horizontal walls
  have h2 : hw 0 = 2 := rfl
  have h3 : hw 1 = 3 := rfl
  have h4 : hw 2 = 4 := rfl
  have hsum5 : ∑ i, p.width i = p.width 0 + p.width 1 +
      (p.width (hw 0) + p.width (hw 1) + p.width (hw 2)) := by
    rw [Fin.sum_univ_five, h2, h3, h4]
    ring
  have hz : ∀ h, 0 < p.z h := z_pos hp
  obtain ⟨hcos1, hcos2⟩ := triangle_cos p.A hp.A_pos hp.A_lt hp.A_sum
  have hz2 : p.z 0 ^ 2 + p.z 1 ^ 2 + p.z 2 ^ 2 ≤ 1 := hcos2
  have hSF : Ff p ≤ p.width (hw 0) + p.width (hw 1) + p.width (hw 2) := by
    rw [width_hw hp 0, width_hw hp 1, width_hw hp 2]
    exact sum_bz_ge hs hsM p.z (fun h => (hz h).le) hcos1
  -- the certificate
  rcases hOK with hbad | ⟨hdom, h12, h01, h02⟩
  · rw [hb1, hb2, hF] at hbad
    linarith
  have hDF : 0 ≤ D.F := by rw [hF]; exact hF0
  have hDb1 : 0 ≤ D.b1 := by rw [hb1]; exact hβ1.le
  have hDb2 : 0 ≤ D.b2 := by rw [hb2]; exact hβ2.le
  have hDM : 0 < D.M := by rw [hM]; exact hMpos
  obtain ⟨d0, d1, d2, ⟨hd00, hd01⟩, ⟨hd10, hd11⟩, ⟨hd20, hd21⟩, t12, t01, t02, hN1x, hN2x,
    hcp, hCb, hCb1, hCp, hCp1⟩ := slice_dirs D hdom h12 h01 h02 hDF hDb1 hDb2 hDM
  -- the common direction
  obtain ⟨c, σ, hcσ, hdir⟩ := common_planar3 ![1, X1 p / N1 p, X2 p / N2 p]
    ![0, p.H / N1 p, -(p.H / N2 p)] ![d0, d1, d2]
    (by
      intro i
      fin_cases i
      · simp
      · exact unit0 hp
      · exact unit1 hp)
    (by
      intro i
      fin_cases i
      · simp
      · exact div_pos hX1 hN1
      · exact div_pos hX2 hN2)
    (by
      intro i
      fin_cases i
      · exact hd00
      · exact hd10.le
      · exact hd20.le)
    (by
      intro i
      fin_cases i
      · exact hd01
      · exact hd11
      · exact hd21)
    (by
      show d0 * d1 ≤ 1 * (X1 p / N1 p) + 0 * (p.H / N1 p) + √(1 - d0 ^ 2) * √(1 - d1 ^ 2)
      rw [hu1] at t01
      linarith)
    (by
      show d0 * d2 ≤ 1 * (X2 p / N2 p) + 0 * (-(p.H / N2 p)) + √(1 - d0 ^ 2) * √(1 - d2 ^ 2)
      rw [hu2] at t02
      linarith)
    (by
      show d1 * d2 ≤ X1 p / N1 p * (X2 p / N2 p) + p.H / N1 p * (-(p.H / N2 p)) +
        √(1 - d1 ^ 2) * √(1 - d2 ^ 2)
      rw [hu12] at t12
      exact t12)
  have hc0 : d0 ≤ 1 * c + 0 * σ := hdir 0
  have hq0d : d1 ≤ X1 p / N1 p * c + p.H / N1 p * σ := hdir 1
  have hq1d : d2 ≤ X2 p / N2 p * c + -(p.H / N2 p) * σ := hdir 2
  have hc : d0 ≤ c := by linarith
  -- the direction `m = (c, σ, 0, 0)`
  have hm : ‖(!₂[c, σ, 0, 0] : Vec 4)‖ = 1 := by
    rw [norm_vec4, show c ^ 2 + σ ^ 2 + (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 = 1 by rw [← hcσ]; ring,
      sqrt_one]
  have hm2 : (!₂[c, σ, 0, 0] : Vec 4) 2 = 0 := vec4_apply2 _ _ _ _
  have hm3 : (!₂[c, σ, 0, 0] : Vec 4) 3 = 0 := vec4_apply3 _ _ _ _
  have hi0 := inner_pole0 (p := p) c σ
  have hi1 := inner_pole1 (p := p) c σ
  have hq0pos : 0 < ⟪p.pole 0, (!₂[c, σ, 0, 0] : Vec 4)⟫ := by rw [hi0]; linarith
  have hq1pos : 0 < ⟪p.pole 1, (!₂[c, σ, 0, 0] : Vec 4)⟫ := by rw [hi1]; linarith
  have hq0le : ⟪p.pole 0, (!₂[c, σ, 0, 0] : Vec 4)⟫ ≤ 1 := by
    rw [hi0]
    exact dot_le_one (unit0 hp) hcσ
  have hq1le : ⟪p.pole 1, (!₂[c, σ, 0, 0] : Vec 4)⟫ ≤ 1 := by
    rw [hi1]
    exact dot_le_one (unit1 hp) hcσ
  -- radii
  have hW : p.width 0 + p.width 1 + Ff p ≤ ∑ i, p.width i := by rw [hsum5]; linarith
  have hr0 : 0 < π / 2 - (p.width 0 + p.width 1 + Ff p) := by linarith
  have hL0 : 0 < π / 2 - ∑ i, p.width i := by linarith
  have hLr : π / 2 - ∑ i, p.width i ≤ π / 2 - (p.width 0 + p.width 1 + Ff p) := by linarith
  -- the program's cosines in the family's terms
  have hN1F : D.N1 = cos (Ff p + p.width 1) := by
    show cos (D.F + D.b2) = _
    rw [hF, hb2]
  have hN2F : D.N2 = cos (Ff p + p.width 0) := by
    show cos (D.F + D.b1) = _
    rw [hF, hb1]
  have hCbF : D.Cb = cos (Ff p + (1 - 7 / 20) * p.width 0) := by
    show cos (D.F + (1 - Checks.SliceData.lam) * D.b1) = _
    rw [hF, hb1]
    rfl
  have hCpF : D.Cp = cos (p.width 1 + 7 / 20 * p.width 0) := by
    show cos (D.b2 + Checks.SliceData.lam * D.b1) = _
    rw [hb1, hb2]
    rfl
  -- distinguished walls at the trial radius `r*`
  have hdist : ∀ (β q N : ℝ), 0 ≤ β → 0 < q → q ≤ 1 →
      sin (β + (π / 2 - (p.width 0 + p.width 1 + Ff p))) = N → N ≤ q * D.Cb →
      β + (π / 2 - (p.width 0 + p.width 1 + Ff p)) ≤ π / 2 →
      sin (β + (π / 2 - ∑ i, p.width i)) ≤ q ∧
        arcsin (sin (β + (π / 2 - ∑ i, p.width i)) / q) - (π / 2 - ∑ i, p.width i) ≤
          p.width 1 + 7 / 20 * p.width 0 := by
    intro β q N hβ hq hq1 hsin hNq hπ
    have hadm : sin (β + (π / 2 - (p.width 0 + p.width 1 + Ff p))) ≤ q := by
      rw [hsin]
      exact hNq.trans (mul_le_of_le_one_right hq.le hCb1)
    refine ⟨le_trans (sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hπ
      (by linarith)) hadm, ?_⟩
    have hmono := excess_mono hq hq1 hβ hL0.le hLr hπ hadm
    have hbound : arcsin (sin (β + (π / 2 - (p.width 0 + p.width 1 + Ff p))) / q) ≤
        (π / 2 - (p.width 0 + p.width 1 + Ff p)) + (p.width 1 + 7 / 20 * p.width 0) := by
      refine arcsin_div_le hq ?_ (by linarith [pi_pos]) (by linarith)
      rw [hsin]
      have e : sin ((π / 2 - (p.width 0 + p.width 1 + Ff p)) +
          (p.width 1 + 7 / 20 * p.width 0)) = D.Cb := by
        rw [hCbF, ← sin_pi_div_two_sub]
        congr 1
        ring
      rw [e]
      linarith [mul_comm q D.Cb]
    linarith
  have hd0 := hdist (p.width 0) _ D.N1 hβ1.le hq0pos hq0le
    (by rw [hN1F, ← cos_pi_div_two_sub]; congr 1; ring)
    (hN1x _ (by rw [hi0]; exact hq0d)) (by linarith)
  have hd1 := hdist (p.width 1) _ D.N2 hβ2.le hq1pos hq1le
    (by rw [hN2F, ← cos_pi_div_two_sub]; congr 1; ring)
    (hN2x _ (by rw [hi1]; exact hq1d)) (by linarith)
  -- the horizontal walls
  have hv0 : 0 ≤ c ^ 2 := sq_nonneg c
  have hv1 : c ^ 2 ≤ 1 := by linarith [sq_nonneg σ]
  have hFr : bz p.s (Mf p) 1 + (π / 2 - (p.width 0 + p.width 1 + Ff p)) < π / 2 := by
    rw [← hFF]
    linarith
  have hsinFr : sin (Ff p + (π / 2 - (p.width 0 + p.width 1 + Ff p))) =
      cos (p.width 0 + p.width 1) := by
    rw [← sin_pi_div_two_sub]
    congr 1
    ring
  have hc12 : 0 ≤ cos (p.width 0 + p.width 1) :=
    cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith⟩
  have hqCp : cos (p.width 0 + p.width 1) ≤ qz (Mf p) (c ^ 2) 1 * D.Cp := by
    have h := hcp c hc
    rw [hM, hb1, hb2] at h
    have hq0 : 0 ≤ qz (Mf p) (c ^ 2) 1 := (qz_pos hMpos.le hv0).le
    apply le_of_sq_le_sq_of_nonneg hc12 (mul_nonneg hq0 hCp.le)
    have hqsq : qz (Mf p) (c ^ 2) 1 ^ 2 = (1 + c ^ 2 * (Mf p * 1 ^ 2)) / (1 + Mf p * 1 ^ 2) := by
      unfold qz
      exact sq_sqrt (div_nonneg
        (by have := mul_nonneg hv0 (mul_nonneg hMpos.le (sq_nonneg (1 : ℝ))); linarith)
        (by have := mul_nonneg hMpos.le (sq_nonneg (1 : ℝ)); linarith))
    rw [mul_pow, hqsq]
    have hpos : 0 < 1 + Mf p * 1 ^ 2 := by
      have := mul_nonneg hMpos.le (sq_nonneg (1 : ℝ))
      linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
    simp only [one_pow, mul_one]
    linarith
  have hadmF : sin (bz p.s (Mf p) 1 + (π / 2 - (p.width 0 + p.width 1 + Ff p))) ≤
      qz (Mf p) (c ^ 2) 1 := by
    rw [← hFF, hsinFr]
    have hq0 : 0 ≤ qz (Mf p) (c ^ 2) 1 := (qz_pos hMpos.le hv0).le
    exact hqCp.trans (mul_le_of_le_one_right hq0 hCp1)
  have hK := K_of_sigma (r := π / 2 - (p.width 0 + p.width 1 + Ff p)) hs hsM
    (fun y hy => hσb (y + (π / 2 - (p.width 0 + p.width 1 + Ff p))) (by linarith [hy.1])
      (by rw [← hFF] at hy; linarith [hy.2])) hMσ
  -- the limiting horizontal excess
  set E1 := arcsin (sin (bz p.s (Mf p) 1 + (π / 2 - (p.width 0 + p.width 1 + Ff p))) /
      qz (Mf p) (c ^ 2) 1) - bz p.s (Mf p) 1 - (π / 2 - (p.width 0 + p.width 1 + Ff p))
    with hE1
  have hE1le : E1 ≤ π / 2 - (p.width 1 + 7 / 20 * p.width 0) - Ff p -
      (π / 2 - (p.width 0 + p.width 1 + Ff p)) := by
    have hqpos := qz_pos (z := 1) hMpos.le hv0
    have : arcsin (sin (bz p.s (Mf p) 1 + (π / 2 - (p.width 0 + p.width 1 + Ff p))) /
        qz (Mf p) (c ^ 2) 1) ≤ π / 2 - (p.width 1 + 7 / 20 * p.width 0) := by
      refine arcsin_div_le hqpos ?_ (by linarith [pi_pos]) (by linarith)
      rw [← hFF, hsinFr, sin_pi_div_two_sub, ← hCpF]
      linarith [mul_comm (qz (Mf p) (c ^ 2) 1) D.Cp]
    rw [hE1]
    linarith [hFF]
  have hE1nn : 0 ≤ E1 := by
    have hqpos := qz_pos (z := 1) hMpos.le hv0
    have hq1 := qz_le_one (M := Mf p) (z := 1) hMpos.le hv0 hv1
    have hsin0 : 0 ≤ sin (bz p.s (Mf p) 1 + (π / 2 - (p.width 0 + p.width 1 + Ff p))) :=
      sin_nonneg_of_nonneg_of_le_pi (by rw [← hFF]; linarith) (by linarith [pi_pos])
    have h1 : sin (bz p.s (Mf p) 1 + (π / 2 - (p.width 0 + p.width 1 + Ff p))) ≤
        sin (bz p.s (Mf p) 1 + (π / 2 - (p.width 0 + p.width 1 + Ff p))) /
          qz (Mf p) (c ^ 2) 1 := by
      rw [le_div_iff₀ hqpos]
      exact mul_le_of_le_one_right hsin0 hq1
    have h2 := arcsin_le_arcsin h1
    rw [arcsin_sin (by rw [← hFF]; linarith [pi_pos]) hFr.le] at h2
    rw [hE1]
    linarith
  have hhor : ∀ h : Fin 3,
      sin (bz p.s (Mf p) (p.z h) + (π / 2 - ∑ i, p.width i)) ≤ qz (Mf p) (c ^ 2) (p.z h) ∧
      arcsin (sin (bz p.s (Mf p) (p.z h) + (π / 2 - ∑ i, p.width i)) /
          qz (Mf p) (c ^ 2) (p.z h)) - (π / 2 - ∑ i, p.width i) ≤
        bz p.s (Mf p) (p.z h) + p.z h ^ 2 * E1 := by
    intro h
    have hz0 := hz h
    have hz1 := z_le_one (p := p) h
    have hb0 := bz_nonneg (M := Mf p) hs hz0.le
    have hb1' := bz_mono hs hsM hz0.le hz1
    have hqpos := qz_pos (z := p.z h) hMpos.le hv0
    have hq1 := qz_le_one (M := Mf p) (z := p.z h) hMpos.le hv0 hv1
    have hπ : bz p.s (Mf p) (p.z h) + (π / 2 - (p.width 0 + p.width 1 + Ff p)) ≤ π / 2 := by
      rw [← hFF] at hb1'
      linarith
    have hadmz : sin (bz p.s (Mf p) (p.z h) + (π / 2 - (p.width 0 + p.width 1 + Ff p))) ≤
        qz (Mf p) (c ^ 2) (p.z h) :=
      calc sin (bz p.s (Mf p) (p.z h) + (π / 2 - (p.width 0 + p.width 1 + Ff p)))
          ≤ sin (bz p.s (Mf p) 1 + (π / 2 - (p.width 0 + p.width 1 + Ff p))) :=
            sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hFr.le (by linarith)
        _ ≤ qz (Mf p) (c ^ 2) 1 := hadmF
        _ ≤ qz (Mf p) (c ^ 2) (p.z h) := qz_one_le hMpos.le hv0 hv1 hz0.le hz1
    refine ⟨le_trans (sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hπ
      (by linarith)) hadmz, ?_⟩
    have hmono := excess_mono hqpos hq1 hb0 hL0.le hLr hπ hadmz
    have hex := excess_le hs hsM hr0.le hv0 hv1 hFr hadmF hK hz0 hz1
    rw [← hE1] at hex
    linarith
  -- the hypotheses of Lemma 3.2
  let L : ℝ := π / 2 - ∑ i, p.width i
  let q : Fin 5 → ℝ := fun i =>
    if i = 0 ∨ i = 1 then ⟪p.pole i, (!₂[c, σ, 0, 0] : Vec 4)⟫
    else √(⟪p.pole i, (!₂[c, σ, 0, 0] : Vec 4)⟫ ^ 2 + p.pole i 2 ^ 2 + p.pole i 3 ^ 2)
  let b' : Fin 5 → ℝ := fun i => arcsin (sin (p.width i + L) / q i) - L
  have hq0 : q 0 = ⟪p.pole 0, (!₂[c, σ, 0, 0] : Vec 4)⟫ := if_pos (Or.inl rfl)
  have hq1 : q 1 = ⟪p.pole 1, (!₂[c, σ, 0, 0] : Vec 4)⟫ := if_pos (Or.inr rfl)
  have hqh : ∀ h, q (hw h) = qz (Mf p) (c ^ 2) (p.z h) := by
    intro h
    show (if hw h = 0 ∨ hw h = 1 then _ else _) = _
    rw [if_neg (hw_ne h), q_hw hp h c σ]
  have hfirst : ∀ i, sin (p.width i + L) ≤ q i := by
    intro i
    fin_cases i
    · show sin (p.width 0 + L) ≤ q 0
      rw [hq0]
      exact hd0.1
    · show sin (p.width 1 + L) ≤ q 1
      rw [hq1]
      exact hd1.1
    · show sin (p.width (hw 0) + L) ≤ q (hw 0)
      rw [hqh 0, width_hw hp 0]
      exact (hhor 0).1
    · show sin (p.width (hw 1) + L) ≤ q (hw 1)
      rw [hqh 1, width_hw hp 1]
      exact (hhor 1).1
    · show sin (p.width (hw 2) + L) ≤ q (hw 2)
      rw [hqh 2, width_hw hp 2]
      exact (hhor 2).1
  have hsecond : max (b' 0) (b' 1) + ∑ h, b' (hw h) ≤ ∑ i, p.width i := by
    have hb'0 : b' 0 ≤ p.width 1 + 7 / 20 * p.width 0 := by
      show arcsin (sin (p.width 0 + L) / q 0) - L ≤ _
      rw [hq0]
      exact hd0.2
    have hb'1 : b' 1 ≤ p.width 1 + 7 / 20 * p.width 0 := by
      show arcsin (sin (p.width 1 + L) / q 1) - L ≤ _
      rw [hq1]
      exact hd1.2
    have hb'h : ∀ h, b' (hw h) ≤ p.width (hw h) + p.z h ^ 2 * E1 := by
      intro h
      show arcsin (sin (p.width (hw h) + L) / q (hw h)) - L ≤ _
      rw [hqh h, width_hw hp h]
      exact (hhor h).2
    rw [Fin.sum_univ_three]
    have hmax : max (b' 0) (b' 1) ≤ p.width 1 + 7 / 20 * p.width 0 := max_le hb'0 hb'1
    have i0 := hb'h 0
    have i1 := hb'h 1
    have i2 := hb'h 2
    have hzE : (p.z 0 ^ 2 + p.z 1 ^ 2 + p.z 2 ^ 2) * E1 ≤ E1 := mul_le_of_le_one_left hE1nn hz2
    rw [hsum5]
    linarith
  exact h32 p hp (!₂[c, σ, 0, 0]) hm hm2 hm3 hq0pos hq1pos hB hfirst hsecond

end FiveZones
