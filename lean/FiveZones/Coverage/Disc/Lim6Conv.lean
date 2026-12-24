/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Coverage.Disc.Lim6Cell

/-! # Section 6: the family converges to the limit arrangement

At `t = 3/5` (interior branch, `H₀ = 1/α`) each scaled pole is a positive multiple of a vector
`gw i (α, A₀, A₁, A₂)` that depends continuously on `(α, A₀, A₁, A₂)` up to and including the limit
point `(0, π/4, π/4, π/2)`:

* `v₀ = (1/α) (1/2 + δ, α H, 0, 0)`, `v₁ = (B(α), -H, 0, 0)` with
  `B(α) = (1/2 - δ)/α = (3 + 8α)/(1 + √(1 - 6α - 16α²))`;
* `v_{2+h} = (1/(s z_h)) (-s z_h, 0, n_h)`.

So the unit poles `gw/|gw|` and the half-widths `arcsin (k/|gw|)` are continuous there, and their
values at the limit point are the limit poles `U6` and half-widths `β6`. -/

@[expose] public section
noncomputable section
namespace FiveZones.Coverage.Disc

open Real Set Filter Topology SphericalZones FiveZones FiveZones.Discussion
open scoped RealInnerProductSpace BigOperators

/-- The parameters `(α, A₀, A₁, A₂)`. -/
abbrev Q4 := ℝ × ℝ × ℝ × ℝ

def q0 : Q4 := (0, π / 4, π / 4, π / 2)

def sC : ℝ := √(3 / 5)
def HC : ℝ := 1 / √(1 - 3 / 5)
def QQ (α : ℝ) : ℝ := (1 - 4 * α ^ 2 - (1 + 2 * α) ^ 2 * (3 / 5)) / (1 - 3 / 5)
def DD (α : ℝ) : ℝ := (1 / 2) * √(QQ α)
def BB (α : ℝ) : ℝ := (3 + 8 * α) / (1 + √(QQ α))

/-- A literal vector as a combination of the coordinate vectors (continuous in its entries). -/
def lit4 (a b c d : ℝ) : Vec 4 :=
  a • (!₂[1, 0, 0, 0] : Vec 4) + b • (!₂[0, 1, 0, 0] : Vec 4) + c • (!₂[0, 0, 1, 0] : Vec 4) +
    d • (!₂[0, 0, 0, 1] : Vec 4)

theorem lit4_eq (a b c d : ℝ) : lit4 a b c d = !₂[a, b, c, d] := by
  ext i
  fin_cases i <;> simp [lit4]

def gw0 (q : Q4) : Vec 4 := lit4 (1 / 2 + DD q.1) (q.1 * HC) 0 0
def gw1 (q : Q4) : Vec 4 := lit4 (BB q.1) (-HC) 0 0
def gw2 (q : Q4) : Vec 4 := lit4 (-(sC * cos q.2.1)) 0 (-1) 0
def gw3 (q : Q4) : Vec 4 := lit4 (-(sC * cos q.2.2.1)) 0 (cos q.2.2.2) (sin q.2.2.2)
def gw4 (q : Q4) : Vec 4 := lit4 (-(sC * cos q.2.2.2)) 0 (cos q.2.2.1) (-sin q.2.2.1)

def gw : Fin 5 → Q4 → Vec 4 := ![gw0, gw1, gw2, gw3, gw4]

def kk : Fin 5 → Q4 → ℝ :=
  ![fun q => q.1, fun _ => 1, fun q => sC * cos q.2.1, fun q => sC * cos q.2.2.1,
    fun q => sC * cos q.2.2.2]

/-- The unit poles and half-widths as functions of the parameters. -/
def PP (i : Fin 5) (q : Q4) : Vec 4 := ‖gw i q‖⁻¹ • gw i q
def WW (i : Fin 5) (q : Q4) : ℝ := arcsin (kk i q / ‖gw i q‖)

/-! ## Continuity -/

theorem continuous_lit4 {a b c d : Q4 → ℝ} (ha : Continuous a) (hb : Continuous b)
    (hc : Continuous c) (hd : Continuous d) :
    Continuous fun q => lit4 (a q) (b q) (c q) (d q) := by
  unfold lit4
  exact (((ha.smul continuous_const).add (hb.smul continuous_const)).add
    (hc.smul continuous_const)).add (hd.smul continuous_const)

theorem continuous_QQ : Continuous QQ := by
  unfold QQ; fun_prop

theorem continuous_DD : Continuous DD :=
  continuous_const.mul (Real.continuous_sqrt.comp continuous_QQ)

theorem continuous_BB : Continuous BB := by
  unfold BB
  refine Continuous.div (by fun_prop) (continuous_const.add
    (Real.continuous_sqrt.comp continuous_QQ)) (fun α => ?_)
  show (1 : ℝ) + √(QQ α) ≠ 0
  have := Real.sqrt_nonneg (QQ α)
  positivity

theorem continuous_gw (i : Fin 5) : Continuous (gw i) := by
  fin_cases i
  · show Continuous fun q : Q4 => lit4 (1 / 2 + DD q.1) (q.1 * HC) 0 0
    exact continuous_lit4 (continuous_const.add (continuous_DD.comp continuous_fst))
      (continuous_fst.mul continuous_const) continuous_const continuous_const
  · show Continuous fun q : Q4 => lit4 (BB q.1) (-HC) 0 0
    exact continuous_lit4 (continuous_BB.comp continuous_fst) continuous_const continuous_const
      continuous_const
  · show Continuous fun q : Q4 => lit4 (-(sC * cos q.2.1)) 0 (-1) 0
    exact continuous_lit4 (by fun_prop) continuous_const continuous_const continuous_const
  · show Continuous fun q : Q4 => lit4 (-(sC * cos q.2.2.1)) 0 (cos q.2.2.2) (sin q.2.2.2)
    exact continuous_lit4 (by fun_prop) continuous_const (by fun_prop) (by fun_prop)
  · show Continuous fun q : Q4 => lit4 (-(sC * cos q.2.2.2)) 0 (cos q.2.2.1) (-sin q.2.2.1)
    exact continuous_lit4 (by fun_prop) continuous_const (by fun_prop) (by fun_prop)

theorem continuous_kk (i : Fin 5) : Continuous (kk i) := by
  fin_cases i
  · exact continuous_fst
  · exact continuous_const
  · show Continuous fun q : Q4 => sC * cos q.2.1; fun_prop
  · show Continuous fun q : Q4 => sC * cos q.2.2.1; fun_prop
  · show Continuous fun q : Q4 => sC * cos q.2.2.2; fun_prop

theorem continuousAt_PP (i : Fin 5) (hne : gw i q0 ≠ 0) : ContinuousAt (PP i) q0 := by
  have hc := continuous_gw i
  exact ((hc.norm.continuousAt).inv₀ (norm_ne_zero_iff.mpr hne)).smul hc.continuousAt

theorem continuousAt_WW (i : Fin 5) (hne : gw i q0 ≠ 0) : ContinuousAt (WW i) q0 := by
  have hc := continuous_gw i
  exact ContinuousAt.comp (g := arcsin) Real.continuous_arcsin.continuousAt
    ((continuous_kk i).continuousAt.div hc.norm.continuousAt (norm_ne_zero_iff.mpr hne))

/-! ## The values at the limit point -/

theorem QQ_eq (α : ℝ) : QQ α = 1 - 6 * α - 16 * α ^ 2 := by unfold QQ; ring

theorem DD_zero : DD 0 = 1 / 2 := by
  rw [DD, QQ_eq]; norm_num

theorem BB_zero : BB 0 = b6 := by
  rw [BB, QQ_eq, b6]; norm_num

theorem HC_eq : HC = H6 := by
  rw [HC, H6, show (1 : ℝ) - 3 / 5 = (5 / 2)⁻¹ by norm_num, Real.sqrt_inv, one_div, inv_inv]

theorem sC_pos : 0 < sC := Real.sqrt_pos.mpr (by norm_num)

theorem sC_cos_quarter : sC * cos (π / 4) = f6 := by
  rw [Real.cos_pi_div_four, f6]
  have h1 : 0 ≤ sC * (√2 / 2) := by have := sC_pos; positivity
  rw [← Real.sqrt_sq h1]
  congr 1
  rw [mul_pow, div_pow, sC, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
  norm_num

theorem sqrt2_half : √2 / 2 = 1 / √2 := by
  have hs : (0 : ℝ) < √2 := by positivity
  rw [div_eq_div_iff (by norm_num) hs.ne', Real.mul_self_sqrt (by norm_num)]
  ring

theorem norm_lit_one : ‖(!₂[1, 0, 0, 0] : Vec 4)‖ = 1 := by
  rw [norm_vec4]; norm_num

theorem norm_lit_bH : ‖(!₂[b6, -H6, 0, 0] : Vec 4)‖ = √(b6 ^ 2 + H6 ^ 2) := by
  rw [norm_vec4]; congr 1; ring

theorem norm_lit_four : ‖(!₂[0, 0, √2 / 2, -(√2 / 2)] : Vec 4)‖ = 1 := by
  rw [norm_vec4]
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  rw [show (0 : ℝ) ^ 2 + 0 ^ 2 + (√2 / 2) ^ 2 + (-(√2 / 2)) ^ 2 = 1 by
    rw [neg_sq, div_pow, h]; norm_num]
  exact Real.sqrt_one

theorem gw_q0_0 : gw 0 q0 = !₂[1, 0, 0, 0] := by
  show lit4 (1 / 2 + DD 0) (0 * HC) 0 0 = _
  rw [lit4_eq, DD_zero]; norm_num

theorem gw_q0_1 : gw 1 q0 = !₂[b6, -H6, 0, 0] := by
  show lit4 (BB 0) (-HC) 0 0 = _
  rw [lit4_eq, BB_zero, HC_eq]

theorem gw_q0_2 : gw 2 q0 = !₂[-f6, 0, -1, 0] := by
  show lit4 (-(sC * cos (π / 4))) 0 (-1) 0 = _
  rw [lit4_eq, sC_cos_quarter]

theorem gw_q0_3 : gw 3 q0 = !₂[-f6, 0, 0, 1] := by
  show lit4 (-(sC * cos (π / 4))) 0 (cos (π / 2)) (sin (π / 2)) = _
  rw [lit4_eq, sC_cos_quarter, Real.cos_pi_div_two, Real.sin_pi_div_two]

theorem gw_q0_4 : gw 4 q0 = !₂[0, 0, √2 / 2, -(√2 / 2)] := by
  show lit4 (-(sC * cos (π / 2))) 0 (cos (π / 4)) (-sin (π / 4)) = _
  rw [lit4_eq, Real.cos_pi_div_two, Real.cos_pi_div_four, Real.sin_pi_div_four, mul_zero,
    neg_zero]

theorem gw_q0_norm_pos (i : Fin 5) : 0 < ‖gw i q0‖ := by
  fin_cases i
  · exact (show 0 < ‖gw 0 q0‖ by rw [gw_q0_0, norm_lit_one]; norm_num)
  · exact (show 0 < ‖gw 1 q0‖ by rw [gw_q0_1, norm_lit_bH]; exact W6_pos)
  · exact (show 0 < ‖gw 2 q0‖ by rw [gw_q0_2, hw_lit2]; exact N6_pos)
  · exact (show 0 < ‖gw 3 q0‖ by rw [gw_q0_3, hw_lit3']; exact N6_pos)
  · exact (show 0 < ‖gw 4 q0‖ by rw [gw_q0_4, norm_lit_four]; norm_num)

theorem gw_q0_ne (i : Fin 5) : gw i q0 ≠ 0 := norm_pos_iff.mp (gw_q0_norm_pos i)

theorem PP_q0 (i : Fin 5) : PP i q0 = U6 i := by
  fin_cases i
  · show ‖gw 0 q0‖⁻¹ • gw 0 q0 = !₂[1, 0, 0, 0]
    rw [gw_q0_0, norm_lit_one, inv_one, one_smul]
  · show ‖gw 1 q0‖⁻¹ • gw 1 q0 = (√(b6 ^ 2 + H6 ^ 2))⁻¹ • !₂[b6, -H6, 0, 0]
    rw [gw_q0_1, norm_lit_bH]
  · show ‖gw 2 q0‖⁻¹ • gw 2 q0 = (√(1 + f6 ^ 2))⁻¹ • !₂[-f6, 0, -1, 0]
    rw [gw_q0_2, hw_lit2]
  · show ‖gw 3 q0‖⁻¹ • gw 3 q0 = (√(1 + f6 ^ 2))⁻¹ • !₂[-f6, 0, 0, 1]
    rw [gw_q0_3, hw_lit3']
  · show ‖gw 4 q0‖⁻¹ • gw 4 q0 = !₂[0, 0, 1 / √2, -1 / √2]
    rw [gw_q0_4, norm_lit_four, inv_one, one_smul, sqrt2_half, neg_div]

theorem WW_q0 (i : Fin 5) : WW i q0 = β6 i := by
  fin_cases i
  · show arcsin (0 / ‖gw 0 q0‖) = 0
    rw [zero_div, Real.arcsin_zero]
  · show arcsin (1 / ‖gw 1 q0‖) = arcsin (1 / √(b6 ^ 2 + H6 ^ 2))
    rw [gw_q0_1, norm_lit_bH]
  · show arcsin (sC * cos (π / 4) / ‖gw 2 q0‖) = arctan f6
    rw [gw_q0_2, hw_lit2, sC_cos_quarter, Real.arctan_eq_arcsin]
  · show arcsin (sC * cos (π / 4) / ‖gw 3 q0‖) = arctan f6
    rw [gw_q0_3, hw_lit3', sC_cos_quarter, Real.arctan_eq_arcsin]
  · show arcsin (sC * cos (π / 2) / ‖gw 4 q0‖) = 0
    rw [Real.cos_pi_div_two, mul_zero, zero_div, Real.arcsin_zero]

/-! ## The family is `PP`, `WW` at its parameters -/

theorem normalize_smul' {c : ℝ} (hc : 0 < c) (w : Vec 4) :
    ‖c • w‖⁻¹ • (c • w) = ‖w‖⁻¹ • w := by
  rw [norm_smul, Real.norm_of_nonneg hc.le, smul_smul, mul_inv, mul_comm c⁻¹, mul_assoc,
    inv_mul_cancel₀ hc.ne', mul_one]

theorem inv_norm_smul' {c : ℝ} (hc : 0 < c) (w : Vec 4) : 1 / ‖c • w‖ = c⁻¹ / ‖w‖ := by
  rw [norm_smul, Real.norm_of_nonneg hc.le, one_div, mul_inv, div_eq_mul_inv]

theorem BB_eq {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1 / 100) : (1 / 2 - DD α) * (1 / α) = BB α := by
  have hQ : 0 ≤ QQ α := by rw [QQ_eq]; nlinarith
  have hS2 : √(QQ α) ^ 2 = 1 - 6 * α - 16 * α ^ 2 := by rw [Real.sq_sqrt hQ, QQ_eq]
  have hS0 := Real.sqrt_nonneg (QQ α)
  have h1S : (0 : ℝ) < 1 + √(QQ α) := by linarith
  have hα0 : α ≠ 0 := hα.ne' 
  rw [DD, BB, eq_div_iff h1S.ne']
  have : (1 / 2 - 1 / 2 * √(QQ α)) * (1 / α) * (1 + √(QQ α)) =
      (1 - √(QQ α) ^ 2) / (2 * α) := by
    field_simp; ring
  rw [this, hS2]
  field_simp; ring

theorem smul_lit (k a b c d : ℝ) : k • (!₂[a, b, c, d] : Vec 4) = !₂[k * a, k * b, k * c, k * d] := by
  ext i
  fin_cases i <;> simp

theorem lit_congr {a b c d a' b' c' d' : ℝ} (h1 : a = a') (h2 : b = b') (h3 : c = c')
    (h4 : d = d') : (!₂[a, b, c, d] : Vec 4) = !₂[a', b', c', d'] := by
  rw [h1, h2, h3, h4]

/-- The parameters of a member of the family. -/
def qOf (p : Params) : Q4 := (p.α, p.A 0, p.A 1, p.A 2)

theorem cos_pos_of_adm {p : Params} (hp : p.Admissible) (h : Fin 3) : 0 < cos (p.A h) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [hp.A_pos h, Real.pi_pos], hp.A_lt h⟩

theorem fam_eq (p : Params) (hp : p.Admissible) (ht : p.t = 3 / 5) (hα : p.α ≤ 1 / 100)
    (i : Fin 5) : p.pole i = PP i (qOf p) ∧ p.width i = WW i (qOf p) := by
  obtain ⟨α, t, A⟩ := p
  dsimp only at ht hα
  subst ht
  set p : Params := ⟨α, 3 / 5, A⟩ with hpdef
  have hα0 : 0 < α := hp.α_pos
  have hgt : p.tj < p.t := lt_trans (Params.tj_lt_half hp) (by norm_num : (1 : ℝ) / 2 < 3 / 5)
  have hH0 : p.H0 = 1 / α := Params.H0_of_gt hp hgt
  have hδ : p.δ = DD α := Params.δ_of_gt hgt
  have hα' : α ≠ 0 := hα0.ne'
  have hz : ∀ h, 0 < sC * cos (A h) := fun h => mul_pos sC_pos (cos_pos_of_adm hp h)
  -- the horizontal walls
  have hhor : ∀ (h : Fin 3) (n1 n2 : ℝ),
      (!₂[-(α * p.H0), 0, n1 / (sC * cos (A h)), n2 / (sC * cos (A h))] : Vec 4) =
        (1 / (sC * cos (A h))) • lit4 (-(sC * cos (A h))) 0 n1 n2 := by
    intro h n1 n2
    have hzh := (hz h).ne'
    rw [lit4_eq, hH0, smul_lit]
    apply lit_congr
    · rw [mul_neg, one_div_mul_cancel hzh, mul_one_div_cancel hα']
    · ring
    · ring
    · ring
  fin_cases i
  · have hsp : p.scaledPole 0 = (1 / α) • gw 0 (qOf p) := by
      show (!₂[(1 / 2 + p.δ) * p.H0, HC, 0, 0] : Vec 4) =
        (1 / α) • lit4 (1 / 2 + DD α) (α * HC) 0 0
      rw [lit4_eq, hδ, hH0, smul_lit]
      apply lit_congr
      · ring
      · field_simp
      · ring
      · ring
    refine ⟨?_, ?_⟩
    · show ‖p.scaledPole 0‖⁻¹ • p.scaledPole 0 = _
      rw [hsp, normalize_smul' (one_div_pos.mpr hα0)]; rfl
    · show arcsin (1 / ‖p.scaledPole 0‖) = arcsin (α / ‖gw 0 (qOf p)‖)
      rw [hsp, inv_norm_smul' (one_div_pos.mpr hα0), one_div, inv_inv]
  · have hsp : p.scaledPole 1 = gw 1 (qOf p) := by
      show (!₂[(1 / 2 - p.δ) * p.H0, -HC, 0, 0] : Vec 4) = lit4 (BB α) (-HC) 0 0
      rw [lit4_eq, hδ, hH0, BB_eq hα0 hα]
    refine ⟨?_, ?_⟩
    · show ‖p.scaledPole 1‖⁻¹ • p.scaledPole 1 = _
      rw [hsp]; rfl
    · show arcsin (1 / ‖p.scaledPole 1‖) = arcsin (1 / ‖gw 1 (qOf p)‖)
      rw [hsp]
  · have hsp : p.scaledPole 2 = (1 / (sC * cos (A 0))) • gw 2 (qOf p) :=
      hhor 0 (-1) 0
    refine ⟨?_, ?_⟩
    · show ‖p.scaledPole 2‖⁻¹ • p.scaledPole 2 = _
      rw [hsp, normalize_smul' (one_div_pos.mpr (hz 0))]; rfl
    · show arcsin (1 / ‖p.scaledPole 2‖) = arcsin (sC * cos (A 0) / ‖gw 2 (qOf p)‖)
      rw [hsp, inv_norm_smul' (one_div_pos.mpr (hz 0)), one_div, inv_inv]
  · have hsp : p.scaledPole 3 = (1 / (sC * cos (A 1))) • gw 3 (qOf p) :=
      hhor 1 (cos (A 2)) (sin (A 2))
    refine ⟨?_, ?_⟩
    · show ‖p.scaledPole 3‖⁻¹ • p.scaledPole 3 = _
      rw [hsp, normalize_smul' (one_div_pos.mpr (hz 1))]; rfl
    · show arcsin (1 / ‖p.scaledPole 3‖) = arcsin (sC * cos (A 1) / ‖gw 3 (qOf p)‖)
      rw [hsp, inv_norm_smul' (one_div_pos.mpr (hz 1)), one_div, inv_inv]
  · have hsp : p.scaledPole 4 = (1 / (sC * cos (A 2))) • gw 4 (qOf p) :=
      hhor 2 (cos (A 1)) (-sin (A 1))
    refine ⟨?_, ?_⟩
    · show ‖p.scaledPole 4‖⁻¹ • p.scaledPole 4 = _
      rw [hsp, normalize_smul' (one_div_pos.mpr (hz 2))]; rfl
    · show arcsin (1 / ‖p.scaledPole 4‖) = arcsin (sC * cos (A 2) / ‖gw 4 (qOf p)‖)
      rw [hsp, inv_norm_smul' (one_div_pos.mpr (hz 2)), one_div, inv_inv]

/-! ## The convergence statement -/

theorem conv6 : ∀ ε > 0, ∃ η > 0, ∀ p : Params, p.Admissible → p.t = 3 / 5 → p.α < η →
    |p.A 2 - π / 2| < η → |p.A 0 - π / 4| < η → |p.A 1 - π / 4| < η →
    ∀ i, ‖p.pole i - U6 i‖ < ε ∧ |p.width i - β6 i| < ε := by
  intro ε hε
  have hev : ∀ᶠ q in 𝓝 q0, ∀ i, dist (PP i q) (PP i q0) < ε ∧ dist (WW i q) (WW i q0) < ε := by
    rw [Filter.eventually_all]
    intro i
    exact (Metric.tendsto_nhds.mp (continuousAt_PP i (gw_q0_ne i)).tendsto ε hε).and
      (Metric.tendsto_nhds.mp (continuousAt_WW i (gw_q0_ne i)).tendsto ε hε)
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨min η (1 / 100), lt_min hη (by norm_num), ?_⟩
  intro p hp ht hα hA2 hA0 hA1 i
  have hα0 := hp.α_pos
  have hη1 : min η (1 / 100) ≤ η := min_le_left _ _
  have hη2 : min η (1 / 100) ≤ 1 / 100 := min_le_right _ _
  have hd : dist (qOf p) q0 < η := by
    simp only [qOf, q0, Prod.dist_eq, Real.dist_eq]
    refine max_lt ?_ (max_lt ?_ (max_lt ?_ ?_))
    · rw [sub_zero, abs_of_pos hα0]; exact lt_of_lt_of_le hα hη1
    · exact lt_of_lt_of_le hA0 hη1
    · exact lt_of_lt_of_le hA1 hη1
    · exact lt_of_lt_of_le hA2 hη1
  obtain ⟨h1, h2⟩ := hball hd i
  obtain ⟨e1, e2⟩ := fam_eq p hp ht (lt_of_lt_of_le hα hη2).le i
  rw [PP_q0, dist_eq_norm] at h1
  rw [WW_q0, Real.dist_eq] at h2
  rw [e1, e2]
  exact ⟨h1, h2⟩

end FiveZones.Coverage.Disc
