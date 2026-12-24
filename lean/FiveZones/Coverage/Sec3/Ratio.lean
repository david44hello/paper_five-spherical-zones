/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Proof of Lemma 3.2: the ratio `sin (β + r) / sin (b' + r)`

* `cov_ratio_mono_proved`: for `0 < β ≤ b'`, `b' + L ≤ π/2` the ratio is nondecreasing on `[0, L]`.
  Cross-multiplying, the difference is `sin (b' - β) sin (r₂ - r₁) ≥ 0`.
* `cov_ratio_at_L_proved`: with `b' = arcsin (sin (β + L) / q) - L` and `sin (β + L) ≤ q ≤ 1`,
  `b' ≥ β` (since `sin (β + L) / q ≥ sin (β + L)`), `b' + L ≤ π/2`, and the ratio at `L` is `q`. -/

@[expose] public section
noncomputable section
namespace FiveZones.Coverage.Sec3

open Real Set

/-- The product-to-sum identity behind the monotonicity of the ratio. -/
theorem sin_cross_sub (β b r₁ r₂ : ℝ) :
    sin (β + r₂) * sin (b + r₁) - sin (β + r₁) * sin (b + r₂) = sin (b - β) * sin (r₂ - r₁) := by
  simp only [sin_add, sin_sub]
  ring

/-- `sin x ≥ 0` on `[0, π/2]`. -/
theorem sin_nonneg_of_le_half_pi {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ π / 2) : 0 ≤ sin x :=
  sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [pi_pos])

/-- Proof of Lemma 3.2: for `0 < β ≤ b'` and `b' + L ≤ π/2` the ratio
`sin (β + r) / sin (b' + r)` is nondecreasing on `[0, L]`. -/
theorem cov_ratio_mono_proved {β b' L : ℝ} (hβ : 0 < β) (hb : β ≤ b') (hL : 0 ≤ L)
    (hb' : b' + L ≤ π / 2) :
    MonotoneOn (fun r => sin (β + r) / sin (b' + r)) (Icc 0 L) := by
  intro r₁ hr₁ r₂ hr₂ h12
  obtain ⟨hr₁0, hr₁L⟩ := hr₁
  obtain ⟨hr₂0, hr₂L⟩ := hr₂
  have hpos : ∀ r, 0 ≤ r → r ≤ L → 0 < sin (b' + r) := fun r h0 h1 =>
    sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  have hd1 := hpos r₁ hr₁0 hr₁L
  have hd2 := hpos r₂ hr₂0 hr₂L
  have hs1 : 0 ≤ sin (b' - β) := sin_nonneg_of_le_half_pi (by linarith) (by linarith)
  have hs2 : 0 ≤ sin (r₂ - r₁) := sin_nonneg_of_le_half_pi (by linarith) (by linarith)
  have key := sin_cross_sub β b' r₁ r₂
  show sin (β + r₁) / sin (b' + r₁) ≤ sin (β + r₂) / sin (b' + r₂)
  rw [div_le_div_iff₀ hd1 hd2]
  nlinarith [mul_nonneg hs1 hs2]

/-- Proof of Lemma 3.2: with `b' = arcsin (sin (β + L) / q) - L` and
`sin (β + L) ≤ q ≤ 1`, one has `b' ≥ β`, `b' + L ≤ π/2`, and the ratio at `r = L` equals `q`. -/
theorem cov_ratio_at_L_proved {β L q : ℝ} (hβ : 0 < β) (hL : 0 ≤ L) (hβL : β + L ≤ π / 2)
    (hq : sin (β + L) ≤ q) (hq1 : q ≤ 1) :
    β ≤ arcsin (sin (β + L) / q) - L ∧ arcsin (sin (β + L) / q) - L + L ≤ π / 2 ∧
      sin (β + L) / sin (arcsin (sin (β + L) / q) - L + L) = q := by
  have hS : 0 < sin (β + L) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  have hq0 : 0 < q := lt_of_lt_of_le hS hq
  have hy1 : sin (β + L) / q ≤ 1 := by rw [div_le_one hq0]; exact hq
  have hy0 : 0 < sin (β + L) / q := div_pos hS hq0
  have hle : sin (β + L) ≤ sin (β + L) / q := le_div_self hS.le hq0 hq1
  have h1 : arcsin (sin (β + L)) = β + L := arcsin_sin (by linarith [pi_pos]) hβL
  have hmono := arcsin_le_arcsin hle
  refine ⟨by linarith, by linarith [arcsin_le_pi_div_two (sin (β + L) / q)], ?_⟩
  rw [sub_add_cancel, sin_arcsin (by linarith) hy1]
  field_simp
