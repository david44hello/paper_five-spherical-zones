/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Coverage.EqA.Clip

/-! # Coverage EqA: Section 4.2, the clipped branch at a point, its monotonicity, and `sin β₁/s`

`cov_eq42_point`: `I = (1+2α)/(3+2α)`, `s tan U = 2t/√(C-4t) ≤ 1`, `sin U/s = 2/√C`, the closed
forms of `m²` and `K`. `cov_eq42_monotone`: the closed forms on the whole clipped branch are
monotone. `cov_eq42_width1`: `sin β₁/s ≥ α/√(m² + α²t/(1-t))` (since `0 ≤ ν ≤ 1`) and the row
constants of the fourth column of Table 2. -/

@[expose] public section
noncomputable section
namespace FiveZones
namespace Coverage
namespace EqA

open Real Set SphericalZones Equal

/-! ### `cov_eq42_point` -/

theorem m_sq (p : Params) (ht : 0 ≤ p.t) :
    (p.s * p.α * p.H0) ^ 2 = p.t * (p.α * p.H0) ^ 2 := by
  rw [show p.s * p.α * p.H0 = p.s * (p.α * p.H0) by ring, mul_pow, s_sq p ht]

theorem norm_one_eq (p : Params) : ‖p.scaledPole 1‖ = √(fN2 p) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_scaledPole_one]
  rfl

theorem pole_one_zero (p : Params) : p.pole 1 0 = ‖p.scaledPole 1‖⁻¹ * cb p := rfl

/-- `2/√3 + 4α/(3√3) ≤ 2/√C` for `0 ≤ α`, with `C = (1-2α)(3+2α) > 0`. -/
theorem V_lower {α C : ℝ} (hα : 0 ≤ α) (hC : 0 < C) (hCe : C = (1 - 2 * α) * (3 + 2 * α)) :
    2 / √3 + 4 * α / (3 * √3) ≤ 2 / √C := by
  have h3 : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hCs : 0 < √C := Real.sqrt_pos.mpr hC
  have key : √C * (3 + 2 * α) ≤ 3 * √3 := by
    have h1 : (√C * (3 + 2 * α)) ^ 2 ≤ (3 * √3) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hC.le, Real.sq_sqrt (by norm_num), hCe]
      nlinarith [pow_nonneg hα 2, pow_nonneg hα 3, pow_nonneg hα 4]
    have h2 : 0 ≤ √C * (3 + 2 * α) := by positivity
    have h4 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq h2, Real.sqrt_sq (by positivity)] at h4
  have hl : 2 / √3 + 4 * α / (3 * √3) = 2 * (3 + 2 * α) / (3 * √3) := by
    field_simp
    ring
  rw [hl, div_le_div_iff₀ (by positivity) hCs]
  nlinarith

theorem cov_eq42_point_proved (p : Params) (hp : p.Admissible) (hα : p.α ≤ 1 / 10)
    (ht : p.t ≤ p.tj) :
    let U := π / 2 - p.width 1
    let m := p.s * p.α * p.H0
    let I := m * (p.pole 1 0 / p.s) * cos U
    I = (1 + 2 * p.α) / (3 + 2 * p.α) ∧ 1 / 3 ≤ I ∧ I ≤ 1 / 3 + 4 * p.α / 9 ∧
    p.s * tan U = 2 * p.t / √(p.C - 4 * p.t) ∧ p.s * tan U ≤ 1 ∧
    sin U / p.s = 2 / √p.C ∧ 2 / √3 + 4 * p.α / (3 * √3) ≤ sin U / p.s ∧
    m ^ 2 = (1 - 2 * p.α) ^ 2 * (1 - p.t) / (p.C - 4 * p.t) ∧
    m ^ 2 - p.t = (1 - 2 * p.α - 2 * p.t) ^ 2 / (p.C - 4 * p.t) := by
  intro U m I
  have W : CW p := ⟨hp.α_pos, hp.α_lt, hp.t_pos, ht⟩
  have A : ClipA p := ⟨hp.α_pos, hα, hp.t_pos, ht⟩
  have hs := s_pos p hp.t_pos
  have ht1 := W.t_lt_one
  have hN := N2_pos p hp.t_pos ht1
  have hNs : 0 < √(fN2 p) := Real.sqrt_pos.mpr hN
  have hU : U = arctan (fc2 p) := W.U_eq
  have hcos : cos U = 1 / √(fN2 p) := by rw [hU, cos_arctan, ← N2_eq p hp.t_pos ht1]
  have hsin : sin U = fc2 p / √(fN2 p) := by rw [hU, sin_arctan, ← N2_eq p hp.t_pos ht1]
  have hm2 : m ^ 2 = p.t * (p.α * p.H0) ^ 2 := m_sq p hp.t_pos.le
  have hI : I = (1 + 2 * p.α) / (3 + 2 * p.α) := by
    rw [← A.I_eq]
    show p.s * p.α * p.H0 * (p.pole 1 0 / p.s) * cos U = p.α * p.H0 * cb p / fN2 p
    rw [pole_one_zero, hcos, norm_one_eq]
    calc p.s * p.α * p.H0 * ((√(fN2 p))⁻¹ * cb p / p.s) * (1 / √(fN2 p))
        = p.α * p.H0 * cb p / (√(fN2 p) * √(fN2 p)) := by field_simp
      _ = p.α * p.H0 * cb p / fN2 p := by rw [Real.mul_self_sqrt hN.le]
  have hα0 := hp.α_pos
  have hT : p.s * tan U = 2 * p.t / √(p.C - 4 * p.t) := W.sTanU
  have hω := W.om_pos
  have hT1 : 2 * p.t / √(p.C - 4 * p.t) ≤ 1 := by
    rw [div_le_one (Real.sqrt_pos.mpr hω), Real.le_sqrt (by linarith [hp.t_pos]) hω.le,
      CW.C_eq]
    have h2t := W.two_t
    have hsq : (2 * p.t) ^ 2 ≤ (1 - 2 * p.α) ^ 2 :=
      pow_le_pow_left₀ (by linarith [hp.t_pos]) h2t 2
    nlinarith [mul_nonneg (show 0 ≤ 1 - 2 * p.α by linarith) hα0.le]
  have hV : sin U / p.s = 2 / √p.C := by
    have h1 : sin U / p.s = fV p := by
      rw [hsin]
      unfold fV
      rw [div_div, mul_comm (√(fN2 p))]
    have h2 : fV p = 2 / √p.C := by
      rw [← Real.sqrt_sq A.V_nonneg, A.V_sq, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 4),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    rw [h1, h2]
  refine ⟨hI, ?_, ?_, hT, hT.trans_le hT1, hV, ?_, ?_, ?_⟩
  · rw [hI, le_div_iff₀ (by linarith)]
    linarith
  · rw [hI, div_le_iff₀ (by linarith)]
    nlinarith
  · rw [hV]
    exact V_lower hα0.le A.C_pos CW.C_eq
  · rw [hm2]; exact W.m2_eq
  · rw [hm2]; exact W.K_eq

/-! ### `cov_eq42_monotone` -/

section Mono

variable (A : Fin 3 → ℝ)

theorem cw_of {α t : ℝ} (h0 : 0 < α) (h1 : α < 1 / 2) (ht : t ∈ Ioc 0 ((1 - 2 * α) / 2)) :
    CW ⟨α, t, A⟩ := ⟨h0, h1, ht.1, ht.2⟩

theorem sTanU_fam {α t : ℝ} (h0 : 0 < α) (h1 : α < 1 / 2) (ht : t ∈ Ioc 0 ((1 - 2 * α) / 2)) :
    (⟨α, t, A⟩ : Params).s * tan (π / 2 - (⟨α, t, A⟩ : Params).width 1) =
      2 * t / √((1 - 2 * α) * (3 + 2 * α) - 4 * t) := by
  have W := cw_of A h0 h1 ht
  have := W.sTanU
  rw [CW.C_eq] at this
  exact this

theorem m2_fam {α t : ℝ} (h0 : 0 < α) (h1 : α < 1 / 2) (ht : t ∈ Ioc 0 ((1 - 2 * α) / 2)) :
    t * (α * (⟨α, t, A⟩ : Params).H0) ^ 2 =
      (1 - 2 * α) ^ 2 * (1 - t) / ((1 - 2 * α) * (3 + 2 * α) - 4 * t) := by
  have W := cw_of A h0 h1 ht
  have := W.m2_eq
  rw [CW.C_eq] at this
  exact this

theorem K_fam {α t : ℝ} (h0 : 0 < α) (h1 : α < 1 / 2) (ht : t ∈ Ioc 0 ((1 - 2 * α) / 2)) :
    t * (α * (⟨α, t, A⟩ : Params).H0) ^ 2 - t =
      (1 - 2 * α - 2 * t) ^ 2 / ((1 - 2 * α) * (3 + 2 * α) - 4 * t) := by
  have W := cw_of A h0 h1 ht
  have := W.K_eq
  rw [CW.C_eq] at this
  exact this

theorem om_fam {α t : ℝ} (h0 : 0 < α) (h1 : α < 1 / 2) (ht : t ∈ Ioc 0 ((1 - 2 * α) / 2)) :
    0 < (1 - 2 * α) * (3 + 2 * α) - 4 * t := by
  have W := cw_of (fun _ => 0) h0 h1 ht
  have := W.om_pos
  rw [CW.C_eq] at this
  exact this

theorem mono_sTanU {α : ℝ} (h0 : 0 < α) (h1 : α < 1 / 2) :
    MonotoneOn (fun t => (⟨α, t, A⟩ : Params).s * tan (π / 2 - (⟨α, t, A⟩ : Params).width 1))
      (Ioc 0 ((1 - 2 * α) / 2)) := by
  intro a ha b hb hab
  simp only
  rw [sTanU_fam A h0 h1 ha, sTanU_fam A h0 h1 hb]
  have hωb := om_fam h0 h1 hb
  apply div_le_div₀ (by linarith [hb.1]) (by linarith) (Real.sqrt_pos.mpr hωb)
  exact Real.sqrt_le_sqrt (by linarith)

theorem mono_m2 {α : ℝ} (h0 : 0 < α) (h1 : α < 1 / 2) :
    MonotoneOn (fun t => t * (α * (⟨α, t, A⟩ : Params).H0) ^ 2) (Ioc 0 ((1 - 2 * α) / 2)) := by
  intro a ha b hb hab
  simp only
  rw [m2_fam A h0 h1 ha, m2_fam A h0 h1 hb,
    div_le_div_iff₀ (om_fam h0 h1 ha) (om_fam h0 h1 hb)]
  have key : (1 - 2 * α) ^ 2 * (1 - b) * ((1 - 2 * α) * (3 + 2 * α) - 4 * a) -
      (1 - 2 * α) ^ 2 * (1 - a) * ((1 - 2 * α) * (3 + 2 * α) - 4 * b) =
      (1 - 2 * α) ^ 2 * (1 + 2 * α) ^ 2 * (b - a) := by ring
  have : 0 ≤ (1 - 2 * α) ^ 2 * (1 + 2 * α) ^ 2 * (b - a) :=
    mul_nonneg (by positivity) (by linarith)
  linarith

theorem m2_junction {α : ℝ} (h0 : 0 < α) (h1 : α < 1 / 2) :
    (1 - 2 * α) / 2 * (α * (⟨α, (1 - 2 * α) / 2, A⟩ : Params).H0) ^ 2 = (1 - 2 * α) / 2 := by
  have hmem : (1 - 2 * α) / 2 ∈ Ioc 0 ((1 - 2 * α) / 2) := ⟨by linarith, le_rfl⟩
  rw [m2_fam A h0 h1 hmem]
  have he : 1 - 2 * α ≠ 0 := by linarith
  have hd : (1 - 2 * α) * (3 + 2 * α) - 4 * ((1 - 2 * α) / 2) = (1 - 2 * α) * (1 + 2 * α) := by
    ring
  rw [hd, div_eq_iff (mul_ne_zero he (by linarith))]
  ring

theorem anti_K_t {α : ℝ} (h0 : 0 < α) (h1 : α < 1 / 2) :
    AntitoneOn (fun t => t * (α * (⟨α, t, A⟩ : Params).H0) ^ 2 - t)
      (Ioc 0 ((1 - 2 * α) / 2)) := by
  intro a ha b hb hab
  simp only
  rw [K_fam A h0 h1 ha, K_fam A h0 h1 hb,
    div_le_div_iff₀ (om_fam h0 h1 hb) (om_fam h0 h1 ha)]
  -- with `x = 1-2α-2a ≥ y = 1-2α-2b ≥ 0` and `D = (1-2α)(1+2α)`
  have hx : 0 ≤ 1 - 2 * α - 2 * b := by linarith [hb.2]
  have hD : 0 ≤ (1 - 2 * α) * (1 + 2 * α) := mul_nonneg (by linarith) (by linarith)
  have key : (1 - 2 * α - 2 * a) ^ 2 * ((1 - 2 * α) * (3 + 2 * α) - 4 * b) -
      (1 - 2 * α - 2 * b) ^ 2 * ((1 - 2 * α) * (3 + 2 * α) - 4 * a) =
      (2 * (b - a)) * ((1 - 2 * α) * (1 + 2 * α) * ((1 - 2 * α - 2 * a) + (1 - 2 * α - 2 * b)) +
        2 * (1 - 2 * α - 2 * a) * (1 - 2 * α - 2 * b)) := by ring
  have : 0 ≤ (2 * (b - a)) * ((1 - 2 * α) * (1 + 2 * α) *
      ((1 - 2 * α - 2 * a) + (1 - 2 * α - 2 * b)) +
        2 * (1 - 2 * α - 2 * a) * (1 - 2 * α - 2 * b)) := by
    apply mul_nonneg (by linarith)
    apply add_nonneg (mul_nonneg hD (by linarith))
    apply mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hx
  linarith

theorem mem_of_alpha {t α : ℝ} (ht0 : 0 < t) (hα : α ∈ Ioc 0 ((1 - 2 * t) / 2)) :
    0 < α ∧ α < 1 / 2 ∧ t ∈ Ioc 0 ((1 - 2 * α) / 2) :=
  ⟨hα.1, by linarith [hα.2], ht0, by linarith [hα.2]⟩

theorem anti_m2_α {t : ℝ} (ht0 : 0 < t) :
    AntitoneOn (fun α => t * (α * (⟨α, t, A⟩ : Params).H0) ^ 2) (Ioc 0 ((1 - 2 * t) / 2)) := by
  intro a ha b hb hab
  obtain ⟨ha0, ha1, hta⟩ := mem_of_alpha ht0 ha
  obtain ⟨hb0, hb1, htb⟩ := mem_of_alpha ht0 hb
  simp only
  rw [m2_fam A ha0 ha1 hta, m2_fam A hb0 hb1 htb,
    div_le_div_iff₀ (om_fam hb0 hb1 htb) (om_fam ha0 ha1 hta)]
  -- `e₁ = 1-2a ≥ e₂ = 1-2b ≥ 2t`
  have ht1 : 0 ≤ 1 - t := by linarith [htb.2]
  have k1 : 0 ≤ (1 - 2 * a - t) * (1 - 2 * b - t) - t ^ 2 := by
    have h1 : t ≤ 1 - 2 * a - t := by linarith [hta.2]
    have h2 : t ≤ 1 - 2 * b - t := by linarith [htb.2]
    nlinarith [mul_le_mul h1 h2 ht0.le (by linarith)]
  have key : (1 - 2 * a) ^ 2 * (1 - t) * ((1 - 2 * b) * (3 + 2 * b) - 4 * t) -
      (1 - 2 * b) ^ 2 * (1 - t) * ((1 - 2 * a) * (3 + 2 * a) - 4 * t) =
      (1 - t) * (4 * (2 * (b - a))) * ((1 - 2 * a - t) * (1 - 2 * b - t) - t ^ 2) := by ring
  have : 0 ≤ (1 - t) * (4 * (2 * (b - a))) * ((1 - 2 * a - t) * (1 - 2 * b - t) - t ^ 2) :=
    mul_nonneg (mul_nonneg ht1 (by linarith)) k1
  linarith

theorem anti_K_α {t : ℝ} (ht0 : 0 < t) :
    AntitoneOn (fun α => t * (α * (⟨α, t, A⟩ : Params).H0) ^ 2 - t)
      (Ioc 0 ((1 - 2 * t) / 2)) := by
  intro a ha b hb hab
  have := anti_m2_α A ht0 ha hb hab
  simp only at this ⊢
  linarith

theorem deriv_ratio (α t : ℝ) (h1 : α < 1 / 2) :
    HasDerivAt (fun α => ((1 - 2 * α) * (3 + 2 * α) - 4 * t) / (1 - 2 * α) ^ 2)
      (8 * (1 - 2 * α - 2 * t) / (1 - 2 * α) ^ 3) α := by
  have he : 1 - 2 * α ≠ 0 := by linarith
  have hA : HasDerivAt (fun x : ℝ => 1 - 2 * x) (-2) α := by
    simpa using ((hasDerivAt_id α).const_mul 2).const_sub 1
  have hB : HasDerivAt (fun x : ℝ => 3 + 2 * x) 2 α := by
    simpa using ((hasDerivAt_id α).const_mul 2).const_add 3
  have hnum : HasDerivAt (fun x : ℝ => (1 - 2 * x) * (3 + 2 * x) - 4 * t)
      (-2 * (3 + 2 * α) + (1 - 2 * α) * 2) α := (hA.mul hB).sub_const (4 * t)
  have hden : HasDerivAt (fun x : ℝ => (1 - 2 * x) ^ 2) (2 * (1 - 2 * α) * (-2)) α := by
    have hAA : HasDerivAt (fun x : ℝ => (1 - 2 * x) * (1 - 2 * x))
        (-2 * (1 - 2 * α) + (1 - 2 * α) * (-2)) α := hA.mul hA
    convert hAA using 1
    · funext x
      ring
    · ring
  refine (hnum.div hden (pow_ne_zero 2 he)).congr_deriv ?_
  field_simp
  ring

end Mono

theorem cov_eq42_monotone_proved (A : Fin 3 → ℝ) :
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
        (8 * (1 - 2 * α - 2 * t) / (1 - 2 * α) ^ 3) α := by
  intro fam sTanU m2
  refine ⟨fun α h0 h1 => ⟨mono_sTanU A h0 h1, mono_m2 A h0 h1, m2_junction A h0 h1,
    anti_K_t A h0 h1⟩, fun t ht0 _ => ⟨anti_m2_α A ht0, anti_K_α A ht0⟩,
    fun α t h1 => deriv_ratio α t h1⟩

/-! ### `cov_eq42_width1` -/

/-- `k α < α / √Q` as soon as `0 < Q < 1/k²`. -/
theorem lt_alpha_div {α Q k : ℝ} (hα : 0 < α) (hk : 0 < k) (hQ0 : 0 < Q) (hQ : Q < 1 / k ^ 2) :
    k * α < α / √Q := by
  have h := (Real.sqrt_lt' (one_div_pos.2 hk)).2 (by rwa [div_pow, one_pow])
  have h2 : k * √Q < 1 := by
    rw [lt_div_iff₀ hk] at h
    linarith
  rw [lt_div_iff₀ (Real.sqrt_pos.2 hQ0)]
  nlinarith

theorem cov_eq42_width1_proved (p : Params) (hp : p.Admissible) (hα : p.α ≤ 1 / 10)
    (ht : p.t ≤ p.tj) :
    let m := p.s * p.α * p.H0
    p.α / √(m ^ 2 + p.α ^ 2 * p.t / (1 - p.t)) ≤ sin (p.width 0) / p.s ∧
    (p.t ≤ 1 / 4 → 160 / 100 * p.α < p.α / √(m ^ 2 + p.α ^ 2 * p.t / (1 - p.t))) ∧
    (1 / 4 ≤ p.t → p.t ≤ 2 / 5 → m ^ 2 ≤ 3 / 7 ∧ 151 / 100 * p.α < sin (p.width 0) / p.s) ∧
    (2 / 5 ≤ p.t → m ^ 2 ≤ 1 / 2 ∧ 14 / 10 * p.α < p.width 0 / p.s) := by
  intro m
  have W : CW p := ⟨hp.α_pos, hp.α_lt, hp.t_pos, ht⟩
  have hα0 := hp.α_pos
  have ht0 := hp.t_pos
  have ht1 := W.t1
  have h2t := W.two_t
  have hs := s_pos p ht0
  have hω := W.om_pos
  have hm2 : m ^ 2 = p.t * (p.α * p.H0) ^ 2 := m_sq p ht0.le
  have hm2' : m ^ 2 = (1 - 2 * p.α) ^ 2 * (1 - p.t) / ((1 - 2 * p.α) * (3 + 2 * p.α) - 4 * p.t) := by
    rw [hm2, W.m2_eq, CW.C_eq]
  have hω' : 0 < (1 - 2 * p.α) * (3 + 2 * p.α) - 4 * p.t := by rw [← CW.C_eq]; exact hω
  set Q := m ^ 2 + p.α ^ 2 * p.t / (1 - p.t) with hQ
  have hE : 0 < p.α ^ 2 * p.t / (1 - p.t) := by positivity
  have hQ0 : 0 < Q := by rw [hQ]; positivity
  -- `sin β₁ = 1/|v₁|`
  have hv : 1 < ‖p.scaledPole 0‖ := by
    apply one_lt_of_sq (norm_nonneg _)
    rw [normsq0 p W.t_lt_one]
    have := sq_nonneg (ca p); have := fE_pos p ht0 W.t_lt_one
    positivity
  have hv0 : 0 < ‖p.scaledPole 0‖ := by linarith
  have hsin : sin (p.width 0) = 1 / ‖p.scaledPole 0‖ := by
    show sin (arcsin (1 / ‖p.scaledPole 0‖)) = _
    have h1 : 1 / ‖p.scaledPole 0‖ ≤ 1 := by rw [div_le_one hv0]; exact hv.le
    have h0 : -1 ≤ 1 / ‖p.scaledPole 0‖ := by
      have : 0 < 1 / ‖p.scaledPole 0‖ := by positivity
      linarith
    exact sin_arcsin h0 h1
  -- `0 ≤ ν ≤ 1`
  have hν0 := W.ν_nonneg
  have hν1 : ClipA.ν p ≤ 1 := by
    unfold ClipA.ν
    rw [div_le_one (mul_pos W.e_pos ht1)]
    show p.α * (1 + 2 * p.α) * p.t ≤ (1 - 2 * p.α) * (1 - p.t)
    have h1 : p.α * (1 + 2 * p.α) ≤ 1 / 10 * (6 / 5) :=
      mul_le_mul hα (by linarith) (by linarith) (by norm_num)
    have h2 : p.t ≤ 1 / 2 := by linarith
    have h3 : p.α * (1 + 2 * p.α) * p.t ≤ 1 / 10 * (6 / 5) * (1 / 2) :=
      mul_le_mul h1 h2 ht0.le (by norm_num)
    have h4 : 4 / 5 * (1 / 2) ≤ (1 - 2 * p.α) * (1 - p.t) :=
      mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
    linarith
  have hlow : p.α / √Q ≤ sin (p.width 0) / p.s := by
    rw [hsin, div_div, div_le_div_iff₀ (Real.sqrt_pos.2 hQ0) (mul_pos hv0 hs), one_mul]
    apply Real.le_sqrt_of_sq_le
    have hn : ‖p.scaledPole 0‖ ^ 2 = (1 - ClipA.ν p) ^ 2 * p.H0 ^ 2 + 1 / (1 - p.t) := by
      rw [norm_sq_scaledPole_zero, W.ca_eq, W.H_sq]
      ring
    have hss : p.s ^ 2 = p.t := s_sq p ht0.le
    have e1 : (p.α * (‖p.scaledPole 0‖ * p.s)) ^ 2 =
        p.α ^ 2 * p.t * (1 - ClipA.ν p) ^ 2 * p.H0 ^ 2 + p.α ^ 2 * p.t / (1 - p.t) := by
      rw [mul_pow, mul_pow, hn, hss]
      field_simp
    rw [e1, hQ, hm2]
    have hX : 0 ≤ p.α ^ 2 * p.t * p.H0 ^ 2 := by positivity
    have hνν : (1 - ClipA.ν p) ^ 2 ≤ 1 := by
      have : (1 - ClipA.ν p) ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      linarith
    have h5 := mul_le_mul_of_nonneg_left hνν hX
    linarith
  have hαsq : p.α ^ 2 ≤ 1 / 100 := by
    have := pow_le_pow_left₀ hα0.le hα 2
    norm_num at this ⊢
    linarith
  have he1 : (1 - 2 * p.α) ^ 2 ≤ 1 := by
    have : (1 - 2 * p.α) ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    linarith
  have hαt := mul_le_mul_of_nonneg_right hαsq ht0.le
  refine ⟨hlow, ?_, ?_, ?_⟩
  · -- first row
    intro h14
    apply lt_alpha_div hα0 (by norm_num) hQ0
    have hm : m ^ 2 ≤ 3 / 8 := by
      rw [hm2', div_le_iff₀ hω']
      have k1 := mul_nonneg (show 0 ≤ 1 / 4 - p.t by linarith)
          (show 0 ≤ 12 - 8 * (1 - 2 * p.α) ^ 2 by linarith)
      have k2 := mul_nonneg (show 0 ≤ 3 * (1 - 2 * p.α) - 1 by linarith)
          (show 0 ≤ 1 - (1 - 2 * p.α) by linarith)
      linarith
    have hr : p.α ^ 2 * p.t / (1 - p.t) ≤ 1 / 300 := by
      rw [div_le_iff₀ ht1]
      linarith
    rw [hQ, show (1 : ℝ) / (160 / 100) ^ 2 = 25 / 64 by norm_num]
    linarith
  · -- second row
    intro h14 h25
    have hm : m ^ 2 ≤ 3 / 7 := by
      rw [hm2', div_le_iff₀ hω']
      have k1 := mul_nonneg (show 0 ≤ 2 / 5 - p.t by linarith)
          (show 0 ≤ 12 - 7 * (1 - 2 * p.α) ^ 2 by linarith)
      have k2 := mul_nonneg (show 0 ≤ 3 * (1 - 2 * p.α) - 2 by linarith)
          (show 0 ≤ 1 - (1 - 2 * p.α) by linarith)
      linarith
    refine ⟨hm, lt_of_lt_of_le ?_ hlow⟩
    apply lt_alpha_div hα0 (by norm_num) hQ0
    have hr : p.α ^ 2 * p.t / (1 - p.t) ≤ 1 / 150 := by
      rw [div_le_iff₀ ht1]
      linarith
    rw [hQ, show (1 : ℝ) / (151 / 100) ^ 2 = 10000 / 22801 by norm_num]
    linarith
  · -- third row
    intro h25
    have hm : m ^ 2 ≤ 1 / 2 := by
      rw [hm2', div_le_iff₀ hω']
      have he2t : 0 ≤ 1 - 2 * p.α - 2 * p.t := by linarith
      have k1 := mul_nonneg (mul_nonneg (show 0 ≤ 1 - 2 * p.α by linarith) he2t)
          (show 0 ≤ 1 - (1 - 2 * p.α) / 2 by linarith)
      have k2 := mul_nonneg (show 0 ≤ 1 - (1 - 2 * p.α) by linarith) hω'.le
      linarith
    refine ⟨hm, ?_⟩
    have hw0 : 0 ≤ p.width 0 := Real.arcsin_nonneg.mpr (by positivity)
    have hsw : sin (p.width 0) / p.s ≤ p.width 0 / p.s :=
      div_le_div_of_nonneg_right (Real.sin_le hw0) hs.le
    refine lt_of_lt_of_le (lt_of_lt_of_le ?_ hlow) hsw
    apply lt_alpha_div hα0 (by norm_num) hQ0
    have hr : p.α ^ 2 * p.t / (1 - p.t) ≤ 1 / 100 := by
      rw [div_le_iff₀ ht1]
      have : p.t ≤ 1 - p.t := by linarith
      linarith
    rw [hQ, show (1 : ℝ) / (14 / 10) ^ 2 = 100 / 196 by norm_num]
    linarith

end EqA
end Coverage
end FiveZones
