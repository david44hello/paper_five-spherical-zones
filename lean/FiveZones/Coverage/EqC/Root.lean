/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Coverage EqC: the smaller root `b(α, E)` (Sections 4.3 and 4.4)

`b(α, E) = (1 - √D)/(2α)` with `D = 1 - 4α(E + α(1 + 2E))` is the smaller root of
`α b² - b + E + α(1 + 2E) = 0`. Rationalising, `b = 2c/(1 + √D)` with `c = E + α(1 + 2E)`;
`c` increases and `D` decreases in both arguments, so `b` increases in both. -/

@[expose] public section
noncomputable section
namespace FiveZones
namespace Coverage
namespace EqC

open Real Set

/-- The discriminant `1 - 4α(E + α(1 + 2E))`. -/
def rootD (α E : ℝ) : ℝ := 1 - 4 * α * (E + α * (1 + 2 * E))

/-- The smaller root `(1 - √D)/(2α)`. -/
def rootB (α E : ℝ) : ℝ := (1 - √(rootD α E)) / (2 * α)

theorem rootD_pos {α E : ℝ} (ha0 : 0 ≤ α) (ha : α ≤ 1 / 10) (hE0 : 0 ≤ E) (hE : E ≤ 13 / 12) :
    0 < rootD α E := by
  unfold rootD
  nlinarith [mul_nonneg (sub_nonneg.2 ha) hE0, mul_nonneg (sub_nonneg.2 ha) ha0,
    mul_nonneg (mul_nonneg (sub_nonneg.2 ha) ha0) hE0, mul_nonneg ha0 (sub_nonneg.2 hE),
    mul_nonneg (mul_nonneg ha0 ha0) (sub_nonneg.2 hE)]

/-- The rationalised form `b = 2c/(1 + √D)`. -/
theorem rootB_eq {α E : ℝ} (ha : 0 < α) (hD : 0 ≤ rootD α E) :
    rootB α E = 2 * (E + α * (1 + 2 * E)) / (1 + √(rootD α E)) := by
  have hs := Real.sq_sqrt hD
  have h1 : 0 < 1 + √(rootD α E) := by positivity
  unfold rootB
  rw [div_eq_div_iff (by positivity) h1.ne']
  unfold rootD at hs ⊢
  linear_combination (-1 : ℝ) * hs

theorem rootB_mono_α {E : ℝ} (hE1 : 2 / 3 ≤ E) (hE2 : E ≤ 13 / 12) :
    MonotoneOn (fun α => rootB α E) (Ioc 0 (1 / 10)) := by
  intro a ha b hb hab
  have hE0 : 0 ≤ E := by linarith
  have hDa := rootD_pos ha.1.le ha.2 hE0 hE2
  have hDb := rootD_pos hb.1.le hb.2 hE0 hE2
  simp only
  rw [rootB_eq ha.1 hDa.le, rootB_eq hb.1 hDb.le]
  have hDab : rootD b E ≤ rootD a E := by
    unfold rootD
    nlinarith [mul_nonneg (sub_nonneg.2 hab) hE0, mul_nonneg (sub_nonneg.2 hab) ha.1.le,
      mul_nonneg (mul_nonneg (sub_nonneg.2 hab) ha.1.le) hE0, mul_nonneg (sub_nonneg.2 hab) hb.1.le,
      mul_nonneg (mul_nonneg (sub_nonneg.2 hab) hb.1.le) hE0]
  apply div_le_div₀ (by nlinarith [hb.1]) (by nlinarith) (by positivity)
  linarith [Real.sqrt_le_sqrt hDab]

theorem rootB_mono_E {α : ℝ} (ha : 0 < α) :
    MonotoneOn (rootB α) (Icc (2 / 3) (13 / 12)) := by
  intro a ha' b hb hab
  have hDab : rootD α b ≤ rootD α a := by
    unfold rootD; nlinarith [mul_nonneg ha.le (sub_nonneg.2 hab), mul_nonneg (mul_nonneg ha.le ha.le) (sub_nonneg.2 hab)]
  unfold rootB
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith [Real.sqrt_le_sqrt hDab]

theorem rootB_junction {α : ℝ} (ha : 0 < α) (ha1 : α ≤ 1 / 10) :
    rootB α ((1 - 2 * α) / (1 + 2 * α)) = 1 := by
  have h2 : (1 + 2 * α) ≠ 0 := by positivity
  have hD : rootD α ((1 - 2 * α) / (1 + 2 * α)) = (1 - 2 * α) ^ 2 := by
    unfold rootD; field_simp; ring
  unfold rootB
  rw [hD, Real.sqrt_sq (by linarith)]
  field_simp
  ring

theorem rootB_corner : rootB (1 / 10) 1 = (1 - √(48 / 100)) / (20 / 100) := by
  unfold rootB rootD; norm_num

theorem rootB_corner_lt : (1 - √(48 / 100)) / (20 / 100) < (1536 / 1000 : ℝ) := by
  have h := (Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 6928 / 10000)).2
    (by norm_num : (6928 / 10000 : ℝ) ^ 2 < 48 / 100)
  rw [div_lt_iff₀ (by norm_num)]
  linarith

theorem rootB_far : rootB (1 / 10) (13 / 12) < 1684 / 1000 := by
  have hD : rootD (1 / 10) (13 / 12) = 44 / 100 := by unfold rootD; norm_num
  have h := (Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 6632 / 10000)).2
    (by norm_num : (6632 / 10000 : ℝ) ^ 2 < 44 / 100)
  unfold rootB
  rw [hD, div_lt_iff₀ (by norm_num)]
  linarith

/-- Sections 4.3 and 4.4: the smaller root. -/
theorem cov_eq43_root_proved :
    let bb : ℝ → ℝ → ℝ := fun α E => (1 - √(1 - 4 * α * (E + α * (1 + 2 * E)))) / (2 * α)
    (∀ E ∈ Icc (2 / 3 : ℝ) (13 / 12), MonotoneOn (fun α => bb α E) (Ioc 0 (1 / 10))) ∧
    (∀ α ∈ Ioc (0 : ℝ) (1 / 10), MonotoneOn (bb α) (Icc (2 / 3) (13 / 12))) ∧
    (∀ α ∈ Ioc (0 : ℝ) (1 / 10), bb α ((1 - 2 * α) / (1 + 2 * α)) = 1) ∧
    bb (1 / 10) 1 = (1 - √(48 / 100)) / (20 / 100) ∧ (1 - √(48 / 100)) / (20 / 100) < (1536 / 1000 : ℝ) ∧
    bb (1 / 10) (13 / 12) < 1684 / 1000 :=
  ⟨fun _ hE => rootB_mono_α hE.1 hE.2, fun _ ha => rootB_mono_E ha.1,
    fun _ ha => rootB_junction ha.1 ha.2, rootB_corner, rootB_corner_lt, rootB_far⟩

end EqC
end Coverage
end FiveZones
