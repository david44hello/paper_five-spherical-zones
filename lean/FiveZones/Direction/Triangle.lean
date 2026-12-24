/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Direction.Excess

/-! # The acute triangle and the horizontal half-width sum

* `triangle_cos`: for an acute triangle `∑ cos A_h ≥ 1` and `∑ cos² A_h = 1 - 2 ∏ cos A_h ≤ 1`
  (Section 3.3).
* `sum_bz_ge`: if the cosines sum to at least one, the horizontal half-widths sum to at least
  `F = b(1)` (Section 3, opening, in the weak form needed here). -/

@[expose] public section
noncomputable section
namespace FiveZones.Direction

open Real Set

theorem triangle_cos (A : Fin 3 → ℝ) (hpos : ∀ h, 0 < A h) (hlt : ∀ h, A h < π / 2)
    (hsum : A 0 + A 1 + A 2 = π) :
    1 ≤ cos (A 0) + cos (A 1) + cos (A 2) ∧
      cos (A 0) ^ 2 + cos (A 1) ^ 2 + cos (A 2) ^ 2 ≤ 1 := by
  have hA2 : A 2 = π - (A 0 + A 1) := by linarith
  have hc2 : cos (A 2) = sin (A 0) * sin (A 1) - cos (A 0) * cos (A 1) := by
    rw [hA2, cos_pi_sub, cos_add]
    ring
  have c0 : 0 < cos (A 0) := cos_pos_of_mem_Ioo ⟨by linarith [hpos 0, pi_pos], hlt 0⟩
  have c1 : 0 < cos (A 1) := cos_pos_of_mem_Ioo ⟨by linarith [hpos 1, pi_pos], hlt 1⟩
  have c2 : 0 < cos (A 2) := cos_pos_of_mem_Ioo ⟨by linarith [hpos 2, pi_pos], hlt 2⟩
  have s0 : 0 < sin (A 0) := sin_pos_of_pos_of_lt_pi (hpos 0) (by linarith [hlt 0, pi_pos])
  have s1 : 0 < sin (A 1) := sin_pos_of_pos_of_lt_pi (hpos 1) (by linarith [hlt 1, pi_pos])
  have p0 := sin_sq_add_cos_sq (A 0)
  have p1 := sin_sq_add_cos_sq (A 1)
  have e0 := cos_le_one (A 0)
  have e1 := cos_le_one (A 1)
  constructor
  · have h0 : 1 - cos (A 0) ≤ sin (A 0) := by nlinarith
    have h1 : 1 - cos (A 1) ≤ sin (A 1) := by nlinarith
    have := mul_le_mul h0 h1 (by linarith) s0.le
    rw [hc2]
    nlinarith
  · have hid : cos (A 0) ^ 2 + cos (A 1) ^ 2 + cos (A 2) ^ 2 =
        1 - 2 * cos (A 0) * cos (A 1) * cos (A 2) := by
      rw [hc2]
      linear_combination (sin (A 1)) ^ 2 * p0 + (1 - cos (A 0) ^ 2) * p1
    have := mul_pos (mul_pos c0 c1) c2
    linarith

/-- `arctan` is subadditive on `[0, ∞)`. -/
theorem arctan_add_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    arctan (x + y) ≤ arctan x + arctan y := by
  rcases lt_or_ge (x * y) 1 with hxy | hxy
  · rw [arctan_add hxy]
    apply arctan_strictMono.monotone
    have h1 : 0 < 1 - x * y := by linarith
    rw [le_div_iff₀ h1]
    nlinarith [mul_nonneg (mul_nonneg hx hy) (add_nonneg hx hy)]
  · have hx0 : 0 < x := by
      rcases hx.lt_or_eq with h | h
      · exact h
      · rw [← h, zero_mul] at hxy
        linarith
    have h1 : arctan x⁻¹ ≤ arctan y := by
      apply arctan_strictMono.monotone
      rw [inv_eq_one_div, div_le_iff₀ hx0]
      linarith [mul_comm x y]
    rw [arctan_inv_of_pos hx0] at h1
    have := arctan_lt_pi_div_two (x + y)
    linarith

/-- `φ (z) = s z / √(1 + κ z²)`, the tangent of the horizontal half-width. -/
def phiz (s κ z : ℝ) : ℝ := s * z / √(1 + κ * z ^ 2)

theorem phiz_nonneg {s κ z : ℝ} (hs : 0 ≤ s) (hz : 0 ≤ z) : 0 ≤ phiz s κ z :=
  div_nonneg (mul_nonneg hs hz) (sqrt_nonneg _)

theorem phiz_add_le {s κ a b : ℝ} (hs : 0 ≤ s) (hκ : 0 ≤ κ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    phiz s κ (a + b) ≤ phiz s κ a + phiz s κ b := by
  unfold phiz
  have hA : 0 < √(1 + κ * a ^ 2) := sqrt_pos.mpr (by positivity)
  have hB : 0 < √(1 + κ * b ^ 2) := sqrt_pos.mpr (by positivity)
  have hAB : 0 < √(1 + κ * (a + b) ^ 2) := sqrt_pos.mpr (by positivity)
  have i1 : √(1 + κ * a ^ 2) ≤ √(1 + κ * (a + b) ^ 2) := by
    apply sqrt_le_sqrt
    have : a ^ 2 ≤ (a + b) ^ 2 := by nlinarith
    nlinarith
  have i2 : √(1 + κ * b ^ 2) ≤ √(1 + κ * (a + b) ^ 2) := by
    apply sqrt_le_sqrt
    have : b ^ 2 ≤ (a + b) ^ 2 := by nlinarith
    nlinarith
  have e : s * (a + b) / √(1 + κ * (a + b) ^ 2) =
      s * a / √(1 + κ * (a + b) ^ 2) + s * b / √(1 + κ * (a + b) ^ 2) := by ring
  rw [e]
  exact add_le_add (div_le_div_of_nonneg_left (by positivity) hA i1)
    (div_le_div_of_nonneg_left (by positivity) hB i2)

theorem bz_eq_arctan {s M z : ℝ} (hs : 0 < s) (hsM : s ^ 2 ≤ M) (hz : 0 ≤ z) :
    bz s M z = arctan (phiz s (M - s ^ 2) z) := by
  have hμ := one_add_Mz_pos hsM z
  have hk : 0 < 1 + (M - s ^ 2) * z ^ 2 := by
    have := mul_nonneg (sub_nonneg.mpr hsM) (sq_nonneg z)
    linarith
  rw [arctan_eq_arcsin]
  unfold bz phiz
  congr 1
  have e : 1 + (s * z / √(1 + (M - s ^ 2) * z ^ 2)) ^ 2 =
      (1 + M * z ^ 2) / (1 + (M - s ^ 2) * z ^ 2) := by
    rw [div_pow, sq_sqrt hk.le, eq_div_iff hk.ne', add_mul, div_mul_cancel₀ _ hk.ne']
    ring
  rw [e, sqrt_div hμ.le]
  have h1 := (sqrt_pos.mpr hk).ne'
  rw [div_div_div_cancel_right₀ h1]

/-- If the cosines sum to at least one, the horizontal half-widths sum to at least `b(1)`. -/
theorem sum_bz_ge {s M : ℝ} (hs : 0 < s) (hsM : s ^ 2 ≤ M) (z : Fin 3 → ℝ)
    (hz : ∀ h, 0 ≤ z h) (hsum : 1 ≤ z 0 + z 1 + z 2) :
    bz s M 1 ≤ bz s M (z 0) + bz s M (z 1) + bz s M (z 2) := by
  have hκ : 0 ≤ M - s ^ 2 := sub_nonneg.mpr hsM
  have h12 : 0 ≤ z 1 + z 2 := add_nonneg (hz 1) (hz 2)
  have hall : 0 ≤ z 0 + (z 1 + z 2) := add_nonneg (hz 0) h12
  calc bz s M 1 ≤ bz s M (z 0 + (z 1 + z 2)) :=
        bz_mono hs hsM zero_le_one (by linarith)
    _ = arctan (phiz s (M - s ^ 2) (z 0 + (z 1 + z 2))) := bz_eq_arctan hs hsM hall
    _ ≤ arctan (phiz s (M - s ^ 2) (z 0) +
          (phiz s (M - s ^ 2) (z 1) + phiz s (M - s ^ 2) (z 2))) := by
        apply arctan_strictMono.monotone
        have a1 := phiz_add_le hs.le hκ (hz 0) h12
        have a2 := phiz_add_le (s := s) hs.le hκ (hz 1) (hz 2)
        linarith
    _ ≤ arctan (phiz s (M - s ^ 2) (z 0)) +
          arctan (phiz s (M - s ^ 2) (z 1) + phiz s (M - s ^ 2) (z 2)) :=
        arctan_add_le (phiz_nonneg hs.le (hz 0))
          (add_nonneg (phiz_nonneg hs.le (hz 1)) (phiz_nonneg hs.le (hz 2)))
    _ ≤ arctan (phiz s (M - s ^ 2) (z 0)) + (arctan (phiz s (M - s ^ 2) (z 1)) +
          arctan (phiz s (M - s ^ 2) (z 2))) := by
        have := arctan_add_le (phiz_nonneg (κ := M - s ^ 2) hs.le (hz 1))
          (phiz_nonneg (κ := M - s ^ 2) hs.le (hz 2))
        linarith
    _ = bz s M (z 0) + bz s M (z 1) + bz s M (z 2) := by
        rw [bz_eq_arctan hs hsM (hz 0), bz_eq_arctan hs hsM (hz 1), bz_eq_arctan hs hsM (hz 2)]
        ring

end FiveZones.Direction
