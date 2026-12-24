/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Defs
import Mathlib.Tactic.Linarith

/-! # The longitudinal coefficients (Section 2.1)

If `b₁, b₂` lie in the span of `v₁, v₂` and are dual to them, write `b₂ = a' v₁ + c' v₂`. Then
`⟪b₁, b₂⟫ = a'` and `⟪b₂, b₂⟫ = c' > 0`, while `0 = ⟪v₁, b₂⟫ = a' |v₁|² + c' ⟪v₁, v₂⟫`. So
`⟪b₁, b₂⟫ < 0` forces `c' ⟪v₁, v₂⟫ = -a' |v₁|² > 0`, hence `⟪v₁, v₂⟫ > 0`, and both
`⟪v_i, v₁ + v₂⟫ = |v_i|² + ⟪v₁, v₂⟫` are positive. -/

@[expose] public section
noncomputable section
namespace FiveZones.Coverage.Sec

open Real SphericalZones
open scoped RealInnerProductSpace

variable {d : ℕ}

/-- **Section 2.1, the longitudinal coefficients** (exact statement of `FiveZones.cov_dual`). -/
theorem cov_dual_proved (v₁ v₂ b₁ b₂ : Vec d)
    (hb₁ : b₁ ∈ Submodule.span ℝ {v₁, v₂}) (hb₂ : b₂ ∈ Submodule.span ℝ {v₁, v₂})
    (h11 : ⟪v₁, b₁⟫ = 1) (h12 : ⟪v₁, b₂⟫ = 0) (h21 : ⟪v₂, b₁⟫ = 0) (h22 : ⟪v₂, b₂⟫ = 1)
    (hneg : ⟪b₁, b₂⟫ < 0) : 0 < ⟪v₁, v₂⟫ ∧ 0 < ⟪v₁, v₁ + v₂⟫ ∧ 0 < ⟪v₂, v₁ + v₂⟫ := by
  obtain ⟨a', c', hb2⟩ := Submodule.mem_span_pair.mp hb₂
  -- `⟪b₁, b₂⟫ = a'` and `⟪b₂, b₂⟫ = c'`
  have e1 : ⟪b₁, b₂⟫ = a' := by
    rw [← hb2, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm v₁ b₁, real_inner_comm v₂ b₁, h11, h21]
    ring
  have e2 : ⟪b₂, b₂⟫ = c' := by
    nth_rewrite 1 [← hb2]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, h12, h22]
    ring
  have e3 : a' * ⟪v₁, v₁⟫ + c' * ⟪v₁, v₂⟫ = 0 := by
    rw [← h12, ← hb2, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  -- positivity of the squared norms
  have hv1 : 0 < ⟪v₁, v₁⟫ := real_inner_self_pos.mpr (by rintro rfl; simp at h11)
  have hv2 : 0 < ⟪v₂, v₂⟫ := real_inner_self_pos.mpr (by rintro rfl; simp at h22)
  have hc' : 0 < c' := by
    rw [← e2]; exact real_inner_self_pos.mpr (by rintro rfl; simp at h22)
  have ha' : a' < 0 := by rw [← e1]; exact hneg
  have hprod : 0 < c' * ⟪v₁, v₂⟫ := by nlinarith [mul_pos (neg_pos.mpr ha') hv1]
  have hg : 0 < ⟪v₁, v₂⟫ := pos_of_mul_pos_right hprod hc'.le
  refine ⟨hg, ?_, ?_⟩
  · rw [inner_add_right]; linarith
  · rw [inner_add_right, real_inner_comm v₁ v₂]; linarith

end FiveZones.Coverage.Sec
