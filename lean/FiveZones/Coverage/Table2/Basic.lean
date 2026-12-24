/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Coverage.EqA.Interp
public import FiveZones.Coverage.EqB.RowF

/-! # Coverage Table2: Section 4.2, Table 2 — shared lemmas

The columns `K`, `c` and `(U - β₁)/s` of Table 2 follow from the row bounds `RowB` of the main
proof (`Equal/Inst.lean`), whose deficit constants `1.2311, 1.2947, 1.3511, 1.3515` are below the
table's `1.240, 1.307, 1.353`; the `K` entries `1/3` and `1/8` of the first two rows are proved
here from the closed form `K = (1 - 2α - 2t)²/(C - 4t)`. The `y` columns follow the paper:
`y ≤ Y(θ) = tan ((s/2) max {0, D₀ - J(θ)})/s` with `Y` convex on `[0, π/4]` and `[π/4, π/3]`
(`EqA.cov_eq42_ybound_proved`), the row lower bounds on `F` (`EqB.cov_eq42_rowF_proved`) at
`π/2, π/4, π/6`, the monotonicity of `tan (s X/2)/s` in `s`, and a certified bound on `tan`. -/

@[expose] public section
noncomputable section
namespace FiveZones
namespace Coverage
namespace Table2

open Real Set SphericalZones Equal

/-- `K = m² - t`. -/
def T2K (p : Params) : ℝ := p.t * (p.α * p.H0) ^ 2 - p.t

/-- `F(x) = β/s` for a horizontal wall with `z = sin x`. -/
def T2F (p : Params) (x : ℝ) : ℝ := arctan (p.s * sin x / √(1 + T2K p * sin x ^ 2)) / p.s

/-- The interpolation bound `J(θ)` of Section 4.2. -/
def T2J (p : Params) (θ : ℝ) : ℝ :=
  if θ ≤ π / 4 then T2F p (π / 2 - θ) + T2F p θ else 2 * T2F p (π / 2 - θ) + T2F p (2 * θ - π / 2)

/-- `Y(θ) = tan ((s/2) max {0, D₀ - J(θ)})/s`. -/
def T2Y (p : Params) (D₀ θ : ℝ) : ℝ := tan (p.s / 2 * max 0 (D₀ - T2J p θ)) / p.s

/-! ### Small real-number lemmas -/

theorem t2_sqrt_le {x q : ℝ} (hq : 0 ≤ q) (h : x ≤ q ^ 2) : √x ≤ q := by
  calc √x ≤ √(q ^ 2) := Real.sqrt_le_sqrt h
    _ = q := Real.sqrt_sq hq

theorem t2_le_div_sqrt {a b c : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a) (hb : 0 < b)
    (h : c ^ 2 * b ≤ a ^ 2) : c ≤ a / √b := by
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hb)]
  calc c * √b = √(c ^ 2 * b) := by
        rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
    _ ≤ √(a ^ 2) := Real.sqrt_le_sqrt h
    _ = a := Real.sqrt_sq ha

/-- A certified upper bound for `tan` on `[0, 1]`: `sin q ≤ q - q³/6 + q⁵/120` over
`cos q ≥ 1 - q²/2 + q⁴/24 - q⁶/720 > 0`. -/
theorem t2_tan_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    tan q ≤ (q - q ^ 3 / 6 + q ^ 5 / 120) / (1 - q ^ 2 / 2 + q ^ 4 / 24 - q ^ 6 / 720) := by
  have hq2 : q ^ 2 ≤ 1 := by nlinarith
  have hq6 : q ^ 6 ≤ 1 := by
    have e : q ^ 6 = (q ^ 2) ^ 3 := by ring
    rw [e]
    exact pow_le_one₀ (sq_nonneg q) hq2
  have hq4 : 0 ≤ q ^ 4 := by positivity
  have hQ : 0 < 1 - q ^ 2 / 2 + q ^ 4 / 24 - q ^ 6 / 720 := by linarith
  have hc := cos_ge6 hq0
  have hs := sin_le5 hq0
  have hsin0 : 0 ≤ sin q := sin_nonneg_of_nonneg_of_le_pi hq0 (by linarith [pi_gt_three])
  rw [tan_eq_sin_div_cos]
  calc sin q / cos q ≤ sin q / (1 - q ^ 2 / 2 + q ^ 4 / 24 - q ^ 6 / 720) :=
        div_le_div_of_nonneg_left hsin0 hQ hc
    _ ≤ _ := div_le_div_of_nonneg_right hs hQ.le

/-- Evaluating `Y`: if `D₀ - J ≤ X ≤ 1.4` and `s ≤ s_q ≤ 1`, then
`tan ((s/2) max {0, D₀ - J})/s ≤ tan (s_q X/2)/s_q`. -/
theorem t2_Yval_le {s D₀ J X sq yq : ℝ} (hs : 0 < s) (hsq : s ≤ sq) (hsq1 : sq ≤ 1)
    (hJ : D₀ - J ≤ X) (hX0 : 0 ≤ X) (hX1 : X ≤ 14 / 10) (htan : tan (sq * X / 2) ≤ yq * sq) :
    tan (s / 2 * max 0 (D₀ - J)) / s ≤ yq := by
  have hsq0 : 0 < sq := hs.trans_le hsq
  have hM : max 0 (D₀ - J) ≤ X := max_le hX0 hJ
  have hM0 : 0 ≤ max 0 (D₀ - J) := le_max_left _ _
  have hs1 : s ≤ 1 := hsq.trans hsq1
  have hX7 : s * X / 2 ≤ 1 := by
    have := mul_le_mul hs1 hX1 hX0 (by norm_num : (0 : ℝ) ≤ 1)
    linarith
  have hle : s / 2 * max 0 (D₀ - J) ≤ s * X / 2 := by
    have := mul_le_mul_of_nonneg_left hM (by positivity : (0 : ℝ) ≤ s / 2)
    linarith
  have h1 : tan (s / 2 * max 0 (D₀ - J)) ≤ tan (s * X / 2) :=
    EqA.tan_mono_01 ⟨by positivity, hle.trans hX7⟩ ⟨by positivity, hX7⟩ hle
  have h2 : tan (s * X / 2) / s ≤ tan (sq * X / 2) / sq :=
    EqA.tan_scale_mono ⟨hX0, hX1⟩ ⟨hs, hs1⟩ ⟨hsq0, hsq1⟩ hsq
  have h3 : tan (sq * X / 2) / sq ≤ yq := by
    rw [div_le_iff₀ hsq0]
    exact htan
  calc tan (s / 2 * max 0 (D₀ - J)) / s ≤ tan (s * X / 2) / s :=
        div_le_div_of_nonneg_right h1 hs.le
    _ ≤ tan (sq * X / 2) / sq := h2
    _ ≤ yq := h3

/-! ### Interpolation between the nodes `0, π/4, π/3` -/

theorem t2_chord {Y : ℝ → ℝ} (hc1 : ConvexOn ℝ (Icc 0 (π / 4)) Y)
    (hc2 : ConvexOn ℝ (Icc (π / 4) (π / 3)) Y) {y₀ y₄₅ : ℝ} (h0 : Y 0 ≤ y₀)
    (h45 : Y (π / 4) ≤ y₄₅) (h60 : Y (π / 3) ≤ y₄₅) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ3 : θ ≤ π / 3) :
    (θ ≤ π / 4 → Y θ ≤ y₀ + (y₄₅ - y₀) * (4 * θ / π)) ∧ (π / 4 ≤ θ → Y θ ≤ y₄₅) := by
  have hpi := pi_pos
  constructor
  · intro hθ
    have hl0 : 0 ≤ 4 * θ / π := by positivity
    have hl1 : 4 * θ / π ≤ 1 := by
      rw [div_le_one hpi]
      linarith
    have hm0 : (0 : ℝ) ∈ Icc 0 (π / 4) := ⟨le_rfl, by linarith⟩
    have hm1 : π / 4 ∈ Icc 0 (π / 4) := ⟨by linarith, le_rfl⟩
    have key := hc1.2 hm0 hm1 (by linarith : 0 ≤ 1 - 4 * θ / π) hl0 (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add] at key
    have e : 4 * θ / π * (π / 4) = θ := by
      field_simp
    rw [e] at key
    have k1 := mul_le_mul_of_nonneg_left h0 (by linarith : 0 ≤ 1 - 4 * θ / π)
    have k2 := mul_le_mul_of_nonneg_left h45 hl0
    nlinarith
  · intro hθ
    have hm0 : 0 ≤ (θ - π / 4) / (π / 12) := div_nonneg (by linarith) (by positivity)
    have hm1 : (θ - π / 4) / (π / 12) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    have hn0 : π / 4 ∈ Icc (π / 4) (π / 3) := ⟨le_rfl, by linarith⟩
    have hn1 : π / 3 ∈ Icc (π / 4) (π / 3) := ⟨by linarith, le_rfl⟩
    have key := hc2.2 hn0 hn1 (by linarith : 0 ≤ 1 - (θ - π / 4) / (π / 12)) hm0 (by ring)
    simp only [smul_eq_mul] at key
    have e : (1 - (θ - π / 4) / (π / 12)) * (π / 4) + (θ - π / 4) / (π / 12) * (π / 3) = θ := by
      field_simp
      ring
    rw [e] at key
    have k1 := mul_le_mul_of_nonneg_left h45 (by linarith : 0 ≤ 1 - (θ - π / 4) / (π / 12))
    have k2 := mul_le_mul_of_nonneg_left h60 hm0
    nlinarith

/-! ### The values of `J` at the nodes -/

theorem t2_F_zero (p : Params) : T2F p 0 = 0 := by simp [T2F]

theorem t2_J_zero (p : Params) : T2J p 0 = T2F p (π / 2) := by
  have hpi := pi_pos
  have hc : (0 : ℝ) ≤ π / 4 := by linarith
  unfold T2J
  simp only [hc, ↓reduceIte, t2_F_zero, sub_zero, add_zero]

theorem t2_J_45 (p : Params) : T2J p (π / 4) = 2 * T2F p (π / 4) := by
  have hc : π / 4 ≤ π / 4 := le_rfl
  unfold T2J
  simp only [hc, ↓reduceIte]
  rw [show π / 2 - π / 4 = π / 4 by ring]
  ring

theorem t2_J_60 (p : Params) : T2J p (π / 3) = 3 * T2F p (π / 6) := by
  have hpi := pi_pos
  have hc : ¬ (π / 3 ≤ π / 4) := not_le.mpr (by linarith)
  unfold T2J
  simp only [hc, ↓reduceIte]
  rw [show π / 2 - π / 3 = π / 6 by ring, show 2 * (π / 3) - π / 2 = π / 6 by ring]
  ring

/-! ### The `y` columns from the node values -/

/-- With the deficit bound `D₀`, the node values of `Y` give the two `y` claims of a row. -/
theorem t2_y_row (p : Params) (hp : p.Admissible) {D₀ y₀ y₄₅ : ℝ} (hD₀ : 0 ≤ D₀)
    (hD₀' : D₀ ≤ 14 / 10) (hD : π / 2 - p.width 1 - p.width 0 ≤ D₀ * p.s) (h : Fin 3)
    (hmax : ∀ j, p.z j ≤ p.z h) (h0 : T2Y p D₀ 0 ≤ y₀) (h45 : T2Y p D₀ (π / 4) ≤ y₄₅)
    (h60 : T2Y p D₀ (π / 3) ≤ y₄₅) :
    0 < π / 2 - ∑ i, p.width i →
      (p.A h ≤ π / 4 →
        tan ((π / 2 - ∑ i, p.width i) / 2) / p.s ≤ y₀ + (y₄₅ - y₀) * (4 * p.A h / π)) ∧
      (π / 4 ≤ p.A h → tan ((π / 2 - ∑ i, p.width i) / 2) / p.s ≤ y₄₅) := by
  intro hL
  have hyb : (0 < π / 2 - ∑ i, p.width i →
      tan ((π / 2 - ∑ i, p.width i) / 2) / p.s ≤ T2Y p D₀ (p.A h)) ∧
      ConvexOn ℝ (Icc 0 (π / 4)) (T2Y p D₀) ∧ ConvexOn ℝ (Icc (π / 4) (π / 3)) (T2Y p D₀) ∧
      ∀ X ∈ Icc (0 : ℝ) (14 / 10), MonotoneOn (fun s => tan (s * X / 2) / s) (Ioc 0 1) :=
    EqA.cov_eq42_ybound_proved p hp D₀ hD₀ hD₀' hD h hmax
  obtain ⟨hY, hc1, hc2, -⟩ := hyb
  have hAle : ∀ j, p.A h ≤ p.A j := fun j => EqA.A_le_of_z p hp (hmax j)
  have hA3 : p.A h ≤ π / 3 := by
    have := hp.A_sum
    linarith [hAle 0, hAle 1, hAle 2]
  have hci := t2_chord hc1 hc2 h0 h45 h60 (hp.A_pos h).le hA3
  have hy := hY hL
  exact ⟨fun hθ => hy.trans (hci.1 hθ), fun hθ => hy.trans (hci.2 hθ)⟩

/-! ### The deficit and `c` in the main proof's variables -/

/-- `U - β₁ = arctan c₂ - arctan (1/c₁)`. -/
theorem t2_deficit_eq (p : Params) (hp : p.Admissible) :
    π / 2 - p.width 1 - p.width 0 = arctan (fc2 p) - arctan (1 / fc1 p) := by
  have h0 := arcsin_inv_eq (EqB.one_lt_v hp 0)
  rw [normsq0 p (EqB.t_lt_one hp)] at h0
  have hE := fE_pos p hp.t_pos (EqB.t_lt_one hp)
  have hc1 : 0 < fc1 p := by
    unfold fc1
    exact Real.sqrt_pos.mpr (by positivity)
  have hw0 : p.width 0 = π / 2 - arctan (fc1 p) := h0
  rw [EqB.U_eq hp, hw0, one_div, arctan_inv_of_pos hc1]

theorem t2_tj_of {p : Params} (hα : p.α ≤ 1 / 10) (ht : p.t ≤ 2 / 5) : p.t ≤ p.tj := by
  unfold Params.tj Params.e
  linarith

/-! ### `K` in the first two rows -/

theorem t2_K_row1 (p : Params) (hp : p.Admissible) (hα : p.α ≤ 1 / 10) (ht : p.t ≤ 1 / 4) :
    p.t * (p.α * p.H0) ^ 2 - p.t ≤ 1 / 3 := by
  have A : ClipA p := EqB.clipA hp hα (t2_tj_of hα (by linarith))
  show fK p ≤ 1 / 3
  rw [A.K_eq, div_le_iff₀ A.om_pos, A.C_eq, A.e_eq]
  have ha := A.α0
  have ht0 := A.t0
  nlinarith [mul_nonneg ha.le (by linarith : (0 : ℝ) ≤ 1 - 2 * p.α),
    mul_nonneg ht0.le (by linarith : (0 : ℝ) ≤ 2 - 6 * p.α - 3 * p.t)]

theorem t2_K_row2 (p : Params) (hp : p.Admissible) (hα : p.α ≤ 1 / 10) (ht1 : 1 / 4 ≤ p.t)
    (ht2 : p.t ≤ 2 / 5) : p.t * (p.α * p.H0) ^ 2 - p.t ≤ 125 / 1000 := by
  have A : ClipA p := EqB.clipA hp hα (t2_tj_of hα ht2)
  show fK p ≤ 125 / 1000
  rw [A.K_eq, div_le_iff₀ A.om_pos, A.C_eq, A.e_eq]
  have ha := A.α0
  nlinarith [mul_nonneg ha.le (by linarith : (0 : ℝ) ≤ 1 / 10 - p.α),
    mul_nonneg (by linarith : (0 : ℝ) ≤ p.t - 1 / 4) (by linarith : (0 : ℝ) ≤ 1 / 10 - p.α),
    mul_nonneg (by linarith : (0 : ℝ) ≤ p.t - 1 / 4) (by linarith : (0 : ℝ) ≤ 2 / 5 - p.t)]

/-! ### `s` in each row -/

theorem t2_s_le {p : Params} {t₁ sq : ℝ} (hsq : 0 ≤ sq) (ht : p.t ≤ t₁) (h : t₁ ≤ sq ^ 2) :
    p.s ≤ sq :=
  t2_sqrt_le hsq (ht.trans h)

theorem t2_sin45_sq : sin (π / 4) ^ 2 = 1 / 2 := by
  rw [sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem t2_sin45_nonneg : 0 ≤ sin (π / 4) := by
  rw [sin_pi_div_four]
  positivity

end Table2
end Coverage
end FiveZones
