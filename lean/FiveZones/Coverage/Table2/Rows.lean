/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Coverage.Table2.Basic

/-! # Coverage Table2: the three rows of Table 2 (`cov_eq42_table2`)

Per row: the main proof's row bound (`rowB_rC1`, `rowB_rC2`, `rowB_rC3` on the clipped branch,
`rowB_rI1` on the interior branch `t_j < t ≤ 1/2`) gives `c` and `U - β₁ ≤ D₀ s` with
`D₀ = 1.2311, 1.2947, 1.3515`; the row lower bounds on `F` give `J` at `0, π/4, π/3`; the node
values of `Y` then bound `y` by convex interpolation (`t2_y_row`). -/

@[expose] public section
noncomputable section
namespace FiveZones
namespace Coverage
namespace Table2

open Real Set SphericalZones Equal

/-- One row of Table 2, exactly as the body of `row` in `cov_eq42_table2`. -/
def T2Row (t₀ t₁ Kb cb Db y₀ y₄₅ : ℝ) : Prop :=
  ∀ p : Params, p.Admissible → p.α ≤ 1 / 10 → t₀ ≤ p.t → p.t ≤ t₁ →
    p.t * (p.α * p.H0) ^ 2 - p.t ≤ Kb ∧ cos (π / 2 - p.width 1) ≤ cb ∧
    π / 2 - p.width 1 - p.width 0 ≤ Db * p.s ∧
    ∀ h, (∀ j, p.z j ≤ p.z h) → 0 < π / 2 - ∑ i, p.width i →
      (p.A h ≤ π / 4 →
        tan ((π / 2 - ∑ i, p.width i) / 2) / p.s ≤ y₀ + (y₄₅ - y₀) * (4 * p.A h / π)) ∧
      (π / 4 ≤ p.A h → tan ((π / 2 - ∑ i, p.width i) / 2) / p.s ≤ y₄₅)

/-- The row lower bounds on `F` (`EqB.cov_eq42_rowF_proved`), with `F = T2F p`. -/
theorem t2_rowF (p : Params) (hp : p.Admissible) (hα : p.α ≤ 1 / 10) :
    (p.t ≤ 1 / 4 → p.t * (p.α * p.H0) ^ 2 ≤ 375 / 1000 ∧
      ∀ x ∈ Icc 0 (π / 2), sin x / √(1 + 375 / 1000 * sin x ^ 2) ≤ T2F p x) ∧
    (1 / 4 ≤ p.t → p.t ≤ 2 / 5 → p.t * (p.α * p.H0) ^ 2 ≤ 3 / 7 ∧ (3 / 7 : ℝ) < 43 / 100 ∧
      ∀ x ∈ Icc 0 (π / 2),
        sin x / √(1 + 43 / 100 * sin x ^ 2) +
          25 / 100 * (sin x / √(1 + 43 / 100 * sin x ^ 2)) ^ 3 / 6 ≤ T2F p x) ∧
    (2 / 5 ≤ p.t → p.t ≤ 1 / 2 → ∀ x ∈ Icc 0 (π / 2),
      arctan (sin x / √(2 * (1 + 30 / 1000 * sin x ^ 2))) / √(1 / 2) ≤ T2F p x) ∧
    (p.t ≤ 13 / 25 → (∀ h, p.A h = π / 3) → π / 2 ≤ ∑ i, p.width i) :=
  EqB.cov_eq42_rowF_proved p hp hα

/-! ### First row: `F ≥ z/√(1 + 0.375 z²)` -/

section Row1

variable (p : Params) (hp : p.Admissible) (hα : p.α ≤ 1 / 10) (ht : p.t ≤ 1 / 4)
include hp hα ht

theorem t2_F1_90 : 8528 / 10000 ≤ T2F p (π / 2) := by
  have hpi := pi_pos
  have h := ((t2_rowF p hp hα).1 ht).2 (π / 2) ⟨by linarith, le_rfl⟩
  rw [sin_pi_div_two] at h
  exact le_trans (t2_le_div_sqrt (by norm_num) (by norm_num) (by norm_num) (by norm_num)) h

theorem t2_F1_45 : 62 / 100 ≤ T2F p (π / 4) := by
  have hpi := pi_pos
  have h := ((t2_rowF p hp hα).1 ht).2 (π / 4) ⟨by linarith, by linarith⟩
  refine le_trans (t2_le_div_sqrt (by norm_num) t2_sin45_nonneg (by positivity) ?_) h
  rw [t2_sin45_sq]
  norm_num

theorem t2_F1_60 : 45 / 100 ≤ T2F p (π / 6) := by
  have hpi := pi_pos
  have h := ((t2_rowF p hp hα).1 ht).2 (π / 6) ⟨by linarith, by linarith⟩
  rw [sin_pi_div_six] at h
  exact le_trans (t2_le_div_sqrt (by norm_num) (by norm_num) (by norm_num) (by norm_num)) h

theorem t2_Y1 :
    T2Y p (12311 / 10000) 0 ≤ 196 / 1000 ∧ T2Y p (12311 / 10000) (π / 4) ≤ 0 ∧
      T2Y p (12311 / 10000) (π / 3) ≤ 0 := by
  have hs := s_pos p hp.t_pos
  have hsq : p.s ≤ 1 / 2 := t2_s_le (by norm_num) ht (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · unfold T2Y
    refine t2_Yval_le hs hsq (by norm_num) (X := 3783 / 10000) ?_ (by norm_num) (by norm_num) ?_
    · rw [t2_J_zero]
      linarith [t2_F1_90 p hp hα ht]
    · exact (t2_tan_le (by norm_num) (by norm_num)).trans (by norm_num)
  · unfold T2Y
    refine t2_Yval_le hs hsq (by norm_num) (X := 0) ?_ le_rfl (by norm_num) (by norm_num)
    rw [t2_J_45]
    linarith [t2_F1_45 p hp hα ht]
  · unfold T2Y
    refine t2_Yval_le hs hsq (by norm_num) (X := 0) ?_ le_rfl (by norm_num) (by norm_num)
    rw [t2_J_60]
    linarith [t2_F1_60 p hp hα ht]

end Row1

/-! ### Second row: `F ≥ f + 0.25 f³/6`, `f = z/√(1 + 0.43 z²)` -/

section Row2

variable (p : Params) (hp : p.Admissible) (hα : p.α ≤ 1 / 10) (ht1 : 1 / 4 ≤ p.t)
  (ht2 : p.t ≤ 2 / 5)
include hp hα ht1 ht2

theorem t2_F2_90 : 8605 / 10000 ≤ T2F p (π / 2) := by
  have hpi := pi_pos
  have h := ((t2_rowF p hp hα).2.1 ht1 ht2).2.2 (π / 2) ⟨by linarith, le_rfl⟩
  rw [sin_pi_div_two] at h
  have hf : (8362 / 10000 : ℝ) ≤ 1 / √(1 + 43 / 100 * 1 ^ 2) :=
    t2_le_div_sqrt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hf3 := pow_le_pow_left₀ (by norm_num) hf 3
  nlinarith

theorem t2_F2_45 : 648 / 1000 ≤ T2F p (π / 4) := by
  have hpi := pi_pos
  have h := ((t2_rowF p hp hα).2.1 ht1 ht2).2.2 (π / 4) ⟨by linarith, by linarith⟩
  have hf : (6414 / 10000 : ℝ) ≤ sin (π / 4) / √(1 + 43 / 100 * sin (π / 4) ^ 2) := by
    refine t2_le_div_sqrt (by norm_num) t2_sin45_nonneg (by positivity) ?_
    rw [t2_sin45_sq]
    norm_num
  have hf3 := pow_le_pow_left₀ (by norm_num) hf 3
  nlinarith

theorem t2_F2_60 : 45 / 100 ≤ T2F p (π / 6) := by
  have hpi := pi_pos
  have h := ((t2_rowF p hp hα).2.1 ht1 ht2).2.2 (π / 6) ⟨by linarith, by linarith⟩
  rw [sin_pi_div_six] at h
  have hf : (45 / 100 : ℝ) ≤ 1 / 2 / √(1 + 43 / 100 * (1 / 2) ^ 2) :=
    t2_le_div_sqrt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hf3 := pow_nonneg (show (0 : ℝ) ≤ 1 / 2 / √(1 + 43 / 100 * (1 / 2) ^ 2) by positivity) 3
  nlinarith

theorem t2_Y2 :
    T2Y p (12947 / 10000) 0 ≤ 227 / 1000 ∧ T2Y p (12947 / 10000) (π / 4) ≤ 3 / 1000 ∧
      T2Y p (12947 / 10000) (π / 3) ≤ 3 / 1000 := by
  have hs := s_pos p hp.t_pos
  have hsq : p.s ≤ 6325 / 10000 := t2_s_le (by norm_num) ht2 (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · unfold T2Y
    refine t2_Yval_le hs hsq (by norm_num) (X := 4342 / 10000) ?_ (by norm_num) (by norm_num) ?_
    · rw [t2_J_zero]
      linarith [t2_F2_90 p hp hα ht1 ht2]
    · exact (t2_tan_le (by norm_num) (by norm_num)).trans (by norm_num)
  · unfold T2Y
    refine t2_Yval_le hs hsq (by norm_num) (X := 0) ?_ le_rfl (by norm_num) (by norm_num)
    rw [t2_J_45]
    linarith [t2_F2_45 p hp hα ht1 ht2]
  · unfold T2Y
    refine t2_Yval_le hs hsq (by norm_num) (X := 0) ?_ le_rfl (by norm_num) (by norm_num)
    rw [t2_J_60]
    linarith [t2_F2_60 p hp hα ht1 ht2]

end Row2

/-! ### Third row: `F ≥ arctan (z/√(2(1 + 0.030 z²)))/√0.5` -/

section Row3

variable (p : Params) (hp : p.Admissible) (hα : p.α ≤ 1 / 10) (ht1 : 2 / 5 ≤ p.t)
  (ht2 : p.t ≤ 1 / 2)
include hp hα ht1 ht2

/-- `F(x) ≥ AL(c)/0.70711` whenever `c ≤ z/√(2(1 + 0.030 z²))`, `z = sin x`. -/
theorem t2_F3 {x c : ℝ} (hx : x ∈ Icc 0 (π / 2)) (hc : 0 ≤ c)
    (hcv : c ^ 2 * (2 * (1 + 30 / 1000 * sin x ^ 2)) ≤ sin x ^ 2) :
    AL c / (70711 / 100000) ≤ T2F p x := by
  have hpi := pi_pos
  have h := (t2_rowF p hp hα).2.2.1 ht1 ht2 x hx
  have hsx : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [hx.2])
  have hv : c ≤ sin x / √(2 * (1 + 30 / 1000 * sin x ^ 2)) :=
    t2_le_div_sqrt hc hsx (by positivity) hcv
  have ha1 : AL c ≤ arctan c := AL_le_arctan hc
  have ha2 : arctan c ≤ arctan (sin x / √(2 * (1 + 30 / 1000 * sin x ^ 2))) :=
    arctan_le_arctan_iff.mpr hv
  have harc0 : 0 ≤ arctan (sin x / √(2 * (1 + 30 / 1000 * sin x ^ 2))) :=
    arctan_nonneg.mpr (hc.trans hv)
  have hsq : √(1 / 2 : ℝ) ≤ 70711 / 100000 := t2_sqrt_le (by norm_num) (by norm_num)
  have hsq0 : 0 < √(1 / 2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have s1 : arctan (sin x / √(2 * (1 + 30 / 1000 * sin x ^ 2))) / (70711 / 100000) ≤
      arctan (sin x / √(2 * (1 + 30 / 1000 * sin x ^ 2))) / √(1 / 2) :=
    div_le_div_of_nonneg_left harc0 hsq0 hsq
  have s2 : AL c / (70711 / 100000) ≤
      arctan (sin x / √(2 * (1 + 30 / 1000 * sin x ^ 2))) / (70711 / 100000) :=
    div_le_div_of_nonneg_right (ha1.trans ha2) (by norm_num)
  exact s2.trans (s1.trans h)

theorem t2_F3_90 : 8598 / 10000 ≤ T2F p (π / 2) := by
  have hpi := pi_pos
  have h := t2_F3 p hp hα ht1 ht2 (x := π / 2) (c := 6967 / 10000) ⟨by linarith, le_rfl⟩
    (by norm_num) (by rw [sin_pi_div_two]; norm_num)
  have hn : (8598 / 10000 : ℝ) ≤ AL (6967 / 10000) / (70711 / 100000) := by norm_num [AL]
  linarith

theorem t2_F3_45 : 6513 / 10000 ≤ T2F p (π / 4) := by
  have hpi := pi_pos
  have h := t2_F3 p hp hα ht1 ht2 (x := π / 4) (c := 4962 / 10000) ⟨by linarith, by linarith⟩
    (by norm_num) (by rw [t2_sin45_sq]; norm_num)
  have hn : (6513 / 10000 : ℝ) ≤ AL (4962 / 10000) / (70711 / 100000) := by norm_num [AL]
  linarith

theorem t2_F3_60 : 47 / 100 ≤ T2F p (π / 6) := by
  have hpi := pi_pos
  have h := t2_F3 p hp hα ht1 ht2 (x := π / 6) (c := 352 / 1000) ⟨by linarith, by linarith⟩
    (by norm_num) (by rw [sin_pi_div_six]; norm_num)
  have hn : (47 / 100 : ℝ) ≤ AL (352 / 1000) / (70711 / 100000) := by norm_num [AL]
  linarith

theorem t2_Y3 :
    T2Y p (2703 / 2000) 0 ≤ 250 / 1000 ∧ T2Y p (2703 / 2000) (π / 4) ≤ 27 / 1000 ∧
      T2Y p (2703 / 2000) (π / 3) ≤ 27 / 1000 := by
  have hs := s_pos p hp.t_pos
  have hsq : p.s ≤ 7072 / 10000 := t2_s_le (by norm_num) ht2 (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · unfold T2Y
    refine t2_Yval_le hs hsq (by norm_num) (X := 4917 / 10000) ?_ (by norm_num) (by norm_num) ?_
    · rw [t2_J_zero]
      linarith [t2_F3_90 p hp hα ht1 ht2]
    · exact (t2_tan_le (by norm_num) (by norm_num)).trans (by norm_num)
  · unfold T2Y
    refine t2_Yval_le hs hsq (by norm_num) (X := 489 / 10000) ?_ (by norm_num) (by norm_num) ?_
    · rw [t2_J_45]
      linarith [t2_F3_45 p hp hα ht1 ht2]
    · exact (t2_tan_le (by norm_num) (by norm_num)).trans (by norm_num)
  · unfold T2Y
    refine t2_Yval_le hs hsq (by norm_num) (X := 0) ?_ le_rfl (by norm_num) (by norm_num)
    rw [t2_J_60]
    linarith [t2_F3_60 p hp hα ht1 ht2]

end Row3

/-! ### The three rows -/

theorem t2_row1 : T2Row 0 (1 / 4) (1 / 3) 1 (1240 / 1000) (196 / 1000) 0 := by
  intro p hp hα _ ht
  have A : ClipA p := EqB.clipA hp hα (t2_tj_of hα (by linarith))
  have B := rowB_rC1 A ht
  have hs := s_pos p hp.t_pos
  have hG : arctan (fc2 p) - arctan (1 / fc1 p) ≤ p.s * (12311 / 10000) := B.G
  have hD : π / 2 - p.width 1 - p.width 0 ≤ 12311 / 10000 * p.s := by
    rw [t2_deficit_eq p hp]
    linarith
  obtain ⟨hY0, hY45, hY60⟩ := t2_Y1 p hp hα ht
  refine ⟨t2_K_row1 p hp hα ht, cos_le_one _, by linarith, fun h hmax => ?_⟩
  exact t2_y_row p hp (by norm_num) (by norm_num) hD h hmax hY0 hY45 hY60

theorem t2_row2 :
    T2Row (1 / 4) (2 / 5) (125 / 1000) (817 / 1000) (1307 / 1000) (227 / 1000) (3 / 1000) := by
  intro p hp hα ht1 ht2
  have A : ClipA p := EqB.clipA hp hα (t2_tj_of hα ht2)
  have B := rowB_rC2 A ht1 ht2
  have hs := s_pos p hp.t_pos
  have hc : fcc p ≤ 1633 / 2000 := B.cc
  have hG : arctan (fc2 p) - arctan (1 / fc1 p) ≤ p.s * (12947 / 10000) := B.G
  have hD : π / 2 - p.width 1 - p.width 0 ≤ 12947 / 10000 * p.s := by
    rw [t2_deficit_eq p hp]
    linarith
  obtain ⟨hY0, hY45, hY60⟩ := t2_Y2 p hp hα ht1 ht2
  refine ⟨t2_K_row2 p hp hα ht1 ht2, by rw [EqB.cos_U hp]; linarith, by linarith,
    fun h hmax => ?_⟩
  exact t2_y_row p hp (by norm_num) (by norm_num) hD h hmax hY0 hY45 hY60

theorem t2_row3 :
    T2Row (2 / 5) (1 / 2) (30 / 1000) (684 / 1000) (1353 / 1000) (250 / 1000) (27 / 1000) := by
  intro p hp hα ht1 ht2
  have hs := s_pos p hp.t_pos
  have key : fK p ≤ 30 / 1000 ∧ fcc p ≤ 684 / 1000 ∧
      arctan (fc2 p) - arctan (1 / fc1 p) ≤ p.s * (2703 / 2000) := by
    by_cases hcl : p.t ≤ p.tj
    · have A : ClipA p := EqB.clipA hp hα hcl
      have B := rowB_rC3 A ht1
      have hK : fK p ≤ 287 / 10000 := B.K
      have hc : fcc p ≤ 427 / 625 := B.cc
      have hG : arctan (fc2 p) - arctan (1 / fc1 p) ≤ p.s * (13511 / 10000) := B.G
      exact ⟨by linarith, by linarith, by linarith⟩
    · have A : InterA p := ⟨hp.α_pos, hα, not_le.mp hcl, hp.t_le, by linarith⟩
      have B := rowB_rI1 A ht2
      have hK : fK p ≤ 0 := B.K
      have hc : fcc p ≤ 49 / 80 := B.cc
      have hG : arctan (fc2 p) - arctan (1 / fc1 p) ≤ p.s * (2703 / 2000) := B.G
      exact ⟨by linarith, by linarith, hG⟩
  obtain ⟨hK, hc, hG⟩ := key
  have hD : π / 2 - p.width 1 - p.width 0 ≤ 2703 / 2000 * p.s := by
    rw [t2_deficit_eq p hp]
    linarith
  obtain ⟨hY0, hY45, hY60⟩ := t2_Y3 p hp hα ht1 ht2
  refine ⟨hK, by rw [EqB.cos_U hp]; exact hc, by linarith, fun h hmax => ?_⟩
  exact t2_y_row p hp (by norm_num) (by norm_num) hD h hmax hY0 hY45 hY60

/-! ### The coverage statement -/

/-- Section 4.2, Table 2, as stated in `Paper/Coverage.lean`. -/
theorem cov_eq42_table2_proved :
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
  ⟨t2_row1, t2_row2, t2_row3⟩

end Table2
end Coverage
end FiveZones
