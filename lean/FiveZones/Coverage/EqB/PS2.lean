/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Coverage.EqB.Basic
public import FiveZones.Coverage.EqB.YCover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Section 4.2, the remaining horizontal walls: `P` and (S2)

The bound on `y = tan (L/2)/s` is taken from the subinterval parameters of `Equal/Rows.lean`
(`YCover.lean`): on the subinterval of `z_h = cos θ` the parameter `Y` satisfies the deficit
inequality, hence `L < 2 arctan (s Y)` and `y < Y`; and `Y ≤ 1/4`, `3 Y √(1 + K) ≤ z_h`. This
gives `y ≤ 1/4` and `√(1 + K) y ≤ cos θ / 3`, i.e. `P₀ ≤ cos θ` (`cov_eq42_P_proved`). Then (S2)
(`cov_eq42_S2_proved`) follows the paper's two cases on the sign of `P v - W z`. -/

@[expose] public section
noncomputable section
namespace FiveZones.Coverage.EqB

open Real Set SphericalZones Equal
open scoped BigOperators

/-! ### The widest wall -/

theorem A_le_of_zmax {p : Params} (hp : p.Admissible) {h : Fin 3} (hmax : ∀ j, p.z j ≤ p.z h)
    (j : Fin 3) : p.A h ≤ p.A j := by
  by_contra hlt
  push_neg at hlt
  have := cos_lt_cos_of_nonneg_of_le_pi (hp.A_pos j).le (by linarith [hp.A_lt h, pi_pos]) hlt
  have := hmax j
  unfold Params.z at this
  linarith

theorem A_le_third {p : Params} (hp : p.Admissible) {h : Fin 3} (hmax : ∀ j, p.z j ≤ p.z h) :
    p.A h ≤ π / 3 := by
  have := hp.A_sum
  have h0 := A_le_of_zmax hp hmax 0
  have h1 := A_le_of_zmax hp hmax 1
  have h2 := A_le_of_zmax hp hmax 2
  linarith

theorem tri3 : ∀ h : Fin 3, ∃ j k : Fin 3, h ≠ j ∧ h ≠ k ∧ j ≠ k := by decide

/-! ### The bound on `y` -/

/-- From a row parameter `Y` (with the deficit inequality) to the bounds on `y`. -/
theorem ybound_row (p : Params) (hp : p.Admissible) (c : RowC) (B : RowB p c)
    (hL : ∑ i, p.width i < π / 2) (h : Fin 3) (hmax : ∀ j, p.z j ≤ p.z h)
    (hcov : ∃ Y, Good p (p.z h) (sin (p.A h)) Y ∧ Y ≤ 1 / 4 ∧
      9 * Y ^ 2 * (1 + c.K) ≤ p.z h ^ 2) :
    0 < tan ((π / 2 - ∑ i, p.width i) / 2) / p.s ∧
      tan ((π / 2 - ∑ i, p.width i) / 2) / p.s ≤ 1 / 4 ∧
      √(1 + fK p) * (tan ((π / 2 - ∑ i, p.width i) / 2) / p.s) ≤ p.z h / 3 := by
  obtain ⟨Y, hG, hY1, hY2⟩ := hcov
  obtain ⟨hY0, _, _, _, _, _, _, _, hLY⟩ := hG
  have ht1 := B.t1
  have hs := B.s0
  obtain ⟨j, k, hj, hk, hjk⟩ := tri3 h
  have R : Tri p h j k := tri_of p hp hj hk hjk (A_le_of_zmax hp hmax j) (A_le_of_zmax hp hmax k)
  have hdef := deficit_lt p hp ht1 R B.K0 Y hLY
  set L := π / 2 - ∑ i, p.width i with hLdef
  have hL0 : 0 < L := by linarith
  have hwid : 0 ≤ ∑ i, p.width i := Finset.sum_nonneg (fun i _ => width_nonneg hp i)
  have hL2 : L / 2 < π / 2 := by linarith [pi_pos]
  have harc := arctan_lt_pi_div_two (p.s * Y)
  have harc' := neg_pi_div_two_lt_arctan (p.s * Y)
  have htan : tan (L / 2) < p.s * Y := by
    have := strictMonoOn_tan ⟨by linarith [pi_pos], hL2⟩ ⟨harc', harc⟩
      (show L / 2 < arctan (p.s * Y) by linarith)
    rwa [tan_arctan] at this
  have htan0 : 0 < tan (L / 2) := tan_pos_of_pos_of_lt_pi_div_two (by linarith) hL2
  have hyY : tan (L / 2) / p.s < Y := by rw [div_lt_iff₀ hs]; linarith
  have hy0 : 0 < tan (L / 2) / p.s := div_pos htan0 hs
  refine ⟨hy0, by linarith, ?_⟩
  -- `√(1 + K) y ≤ √(1 + K_row) Y ≤ z_h/3`
  have hK1 : √(1 + fK p) ≤ √(1 + c.K) := Real.sqrt_le_sqrt (by linarith [B.K])
  have hz0 : 0 ≤ p.z h := (z_pos hp h).le
  have hc0 : 0 ≤ 1 + c.K := by linarith [B.K0, B.K]
  have h3 : 3 * (√(1 + c.K) * Y) ≤ p.z h := by
    apply le_of_sq_le_sq' hz0
    rw [mul_pow, mul_pow, Real.sq_sqrt hc0]
    linarith
  have h4 : √(1 + fK p) * (tan (L / 2) / p.s) ≤ √(1 + c.K) * Y :=
    mul_le_mul hK1 hyY.le hy0.le (Real.sqrt_nonneg _)
  linarith

set_option maxHeartbeats 1000000 in
/-- On the clipped branch: `0 < y ≤ 1/4` and `√(1 + K) y ≤ cos θ / 3`. -/
theorem ybound (p : Params) (hp : p.Admissible) (hα : p.α ≤ 1 / 10) (ht : p.t ≤ p.tj)
    (hL : ∑ i, p.width i < π / 2) (h : Fin 3) (hmax : ∀ j, p.z j ≤ p.z h) :
    0 < tan ((π / 2 - ∑ i, p.width i) / 2) / p.s ∧
      tan ((π / 2 - ∑ i, p.width i) / 2) / p.s ≤ 1 / 4 ∧
      √(1 + fK p) * (tan ((π / 2 - ∑ i, p.width i) / 2) / p.s) ≤ p.z h / 3 := by
  have A := clipA hp hα ht
  have hA3 := A_le_third hp hmax
  have hA0 := hp.A_pos h
  have hz12 : 1 / 2 ≤ p.z h := by
    have := cos_le_cos_of_nonneg_of_le_pi hA0.le (by linarith [pi_pos]) hA3
    rw [cos_pi_div_three] at this
    exact this
  have hz1 : p.z h ≤ 1 := cos_le_one _
  have hσ0 : 0 ≤ sin (p.A h) := sin_nonneg_of_nonneg_of_le_pi hA0.le (by linarith [pi_pos])
  have hzσ : p.z h ^ 2 + sin (p.A h) ^ 2 = 1 := cos_sq_add_sin_sq (p.A h)
  by_cases h1 : p.t ≤ 1 / 4
  · have B := rowB_rC1 A h1
    exact ybound_row p hp rC1 B hL h hmax (ycover_rC1 p B hz12 hz1 hσ0 hzσ)
  by_cases h2 : p.t ≤ 2 / 5
  · have B := rowB_rC2 A (by linarith) h2
    exact ybound_row p hp rC2 B hL h hmax (ycover_rC2 p B hz12 hz1 hσ0 hzσ)
  · have B := rowB_rC3 A (by linarith)
    exact ybound_row p hp rC3 B hL h hmax (ycover_rC3 p B hz12 hz1 hσ0 hzσ)

/-! ### `P` -/

/-- Section 4.2, the remaining horizontal walls: with `h` a widest wall, `θ = A_h`,
`y = tan (L/2)/s`, `W = I(1 + s tan U y)`, `P = (1 - W) cos θ + √(1 + K cos² θ) y`:
`W < 1` and `0 < P ≤ P₀ = (2/3) cos θ + √(1 + K) y ≤ cos θ`. -/
theorem cov_eq42_P_proved (p : Params) (hp : p.Admissible) (hα : p.α ≤ 1 / 10) (ht : p.t ≤ p.tj)
    (hL : ∑ i, p.width i < π / 2) (h : Fin 3) (hmax : ∀ j, p.z j ≤ p.z h) :
    let U := π / 2 - p.width 1
    let y := tan ((π / 2 - ∑ i, p.width i) / 2) / p.s
    let K := p.t * (p.α * p.H0) ^ 2 - p.t
    let I := (p.s * p.α * p.H0) * (p.pole 1 0 / p.s) * cos U
    let W := I * (1 + p.s * tan U * y)
    let θ := p.A h
    W < 1 ∧ 0 < (1 - W) * cos θ + √(1 + K * cos θ ^ 2) * y ∧
    (1 - W) * cos θ + √(1 + K * cos θ ^ 2) * y ≤ 2 / 3 * cos θ + √(1 + K) * y ∧
    2 / 3 * cos θ + √(1 + K) * y ≤ cos θ := by
  intro U y K I W θ
  have A := clipA hp hα ht
  have hI : I = fI p := I_eq' hp
  have hg : p.s * tan U = fg p := sTanU hp
  have hyb : 0 < y ∧ y ≤ 1 / 4 ∧ √(1 + K) * y ≤ cos θ / 3 := ybound p hp hα ht hL h hmax
  obtain ⟨hy0, hy1, hyz⟩ := hyb
  have hW : W = fI p * (1 + fg p * y) := by
    show I * (1 + p.s * tan U * y) = _
    rw [hI, hg]
  have hI1 := I_lo A
  have hI2 := I_hi A
  have hg0 := A.g_nonneg
  have hg1 := g_le_one A
  have hα0 := A.α0
  have hgy : fg p * y ≤ y := by nlinarith
  have hgy0 : 0 ≤ fg p * y := mul_nonneg hg0 hy0.le
  have hW13 : 1 / 3 ≤ W := by rw [hW]; nlinarith
  have hW1 : W < 1 := by
    rw [hW]
    have : fI p * (1 + fg p * y) ≤ (1 / 3 + 4 * p.α / 9) * (1 + y) := by
      apply mul_le_mul hI2 (by linarith) (by linarith) (by linarith)
    nlinarith
  have hc0 : 0 < cos θ := z_pos hp h
  have hc1 : cos θ ≤ 1 := cos_le_one _
  have hK : 0 ≤ K := K_nonneg A
  have hsq : √(1 + K * cos θ ^ 2) ≤ √(1 + K) := by
    apply Real.sqrt_le_sqrt
    have : cos θ ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hs0 : 0 ≤ √(1 + K * cos θ ^ 2) := Real.sqrt_nonneg _
  refine ⟨hW1, ?_, ?_, ?_⟩
  · have : 0 < (1 - W) * cos θ := mul_pos (by linarith) hc0
    have : 0 ≤ √(1 + K * cos θ ^ 2) * y := mul_nonneg hs0 hy0.le
    linarith
  · have : (1 - W) * cos θ ≤ 2 / 3 * cos θ := by nlinarith
    have : √(1 + K * cos θ ^ 2) * y ≤ √(1 + K) * y := mul_le_mul_of_nonneg_right hsq hy0.le
    linarith
  · linarith

/-! ### (S2) -/

/-- The case analysis of (S1): if `sx = sθ c' - cθ s'` (with `x + x' = θ`), `0 ≤ P ≤ cθ`, the
first two terms are bounded in either sign case, and `y r ≤ b c'`, then `R ≤ a + b + δ`. -/
theorem R_bound {sx sx' cx' sθ cθ P W y r a b δ : ℝ} (hcx : 0 < cx')
    (hid : sx = sθ * cx' - cθ * sx') (hP0 : 0 ≤ P) (hPc : P ≤ cθ) (hW0 : 0 ≤ W)
    (hsx : 0 ≤ sx) (hsx' : 0 ≤ sx') (hδ : 0 ≤ δ)
    (hA : sθ * cx' ≤ a * cx') (hB : (1 + W) * sx ≤ (a + δ) * cx') (hr : y * r ≤ b * cx') :
    (sx + |P * sx' - W * sx| + y * r) / cx' ≤ a + b + δ := by
  rw [div_le_iff₀ hcx]
  rcases le_or_gt 0 (P * sx' - W * sx) with hpos | hneg
  · rw [abs_of_nonneg hpos]
    have h1 : (P - cθ) * sx' ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hsx'
    have h2 : 0 ≤ W * sx := mul_nonneg hW0 hsx
    have h3 : 0 ≤ δ * cx' := mul_nonneg hδ hcx.le
    nlinarith
  · rw [abs_of_neg hneg]
    have h1 : 0 ≤ P * sx' := mul_nonneg hP0 hsx'
    nlinarith

set_option maxHeartbeats 2000000 in
/-- Section 4.2, (S2): with `h` a widest wall, `θ = A_h`, `j, k` the other two walls and
`R_i` the right side of (S1), `R_i ≤ T + 5α/9` with `T` the two printed expressions; hence (S2)
gives `√(P² + R_i²) + c y < V`. -/
theorem cov_eq42_S2_proved (p : Params) (hp : p.Admissible) (hα : p.α ≤ 1 / 10)
    (ht : p.t ≤ p.tj) (hL : ∑ i, p.width i < π / 2) (h j k : Fin 3) (hhj : h ≠ j) (hhk : h ≠ k)
    (hjk : j ≠ k) (hmax : ∀ m, p.z m ≤ p.z h) :
    let U := π / 2 - p.width 1
    let y := tan ((π / 2 - ∑ i, p.width i) / 2) / p.s
    let K := p.t * (p.α * p.H0) ^ 2 - p.t
    let I := (p.s * p.α * p.H0) * (p.pole 1 0 / p.s) * cos U
    let W := I * (1 + p.s * tan U * y)
    let θ := p.A h
    let P := (1 - W) * cos θ + √(1 + K * cos θ ^ 2) * y
    let P₀ := 2 / 3 * cos θ + √(1 + K) * y
    let T : ℝ := if θ ≤ π / 4 then (4 + y) / 3 * sin θ + y * √(1 + K * sin θ ^ 2) / cos θ
      else (4 + y) / (3 * √2) + y * √(2 + K)
    let R : Fin 3 → ℝ := fun i =>
      (sin (π / 2 - p.A i) + |P * sin (θ - (π / 2 - p.A i)) - W * sin (π / 2 - p.A i)| +
        y * √(1 + K * sin (π / 2 - p.A i) ^ 2)) / √(1 - sin (θ - (π / 2 - p.A i)) ^ 2)
    (∀ i ∈ ({j, k} : Set (Fin 3)), R i ≤ T + 5 * p.α / 9) ∧
    (√(P₀ ^ 2 + T ^ 2) + cos U * y < 2 / √3 →
      ∀ i ∈ ({j, k} : Set (Fin 3)), √(P ^ 2 + R i ^ 2) + cos U * y < sin U / p.s) := by
  intro U y K I W θ P P₀ T R
  have A := clipA hp hα ht
  have hα0 := A.α0
  have hPfacts := cov_eq42_P_proved p hp hα ht hL h hmax
  have hW1 : W < 1 := hPfacts.1
  have hP0 : 0 < P := hPfacts.2.1
  have hPP : P ≤ P₀ := hPfacts.2.2.1
  have hP0c : P₀ ≤ cos θ := hPfacts.2.2.2
  have hyb : 0 < y ∧ y ≤ 1 / 4 ∧ √(1 + K) * y ≤ cos θ / 3 := ybound p hp hα ht hL h hmax
  obtain ⟨hy0, hy1, _⟩ := hyb
  have hK : 0 ≤ K := K_nonneg A
  have hal := cov_eq42_allowance_proved p hp hα ht
  have hWa : 1 + W ≤ (4 + y) / 3 + 4 * p.α / 9 * (1 + y) := (hal.1 y ⟨hy0.le, hy1⟩).1
  have hWb : 4 * p.α / 9 * (1 + y) ≤ 5 * p.α / 9 := (hal.1 y ⟨hy0.le, hy1⟩).2
  have hδV : 5 * p.α / 9 < sin U / p.s - 2 / √3 := hal.2.1
  have hW0 : 0 ≤ W := by
    have hI : I = fI p := I_eq' hp
    have hg : p.s * tan U = fg p := sTanU hp
    have hW : W = fI p * (1 + fg p * y) := by
      show I * (1 + p.s * tan U * y) = _
      rw [hI, hg]
    rw [hW]
    have := I_lo A; have := A.g_nonneg
    have : 0 ≤ fg p * y := mul_nonneg A.g_nonneg hy0.le
    nlinarith
  have hPc : P ≤ cos θ := hPP.trans hP0c
  have hδ : (0 : ℝ) ≤ 5 * p.α / 9 := by linarith
  have hθ0 : 0 < θ := hp.A_pos h
  have hθ3 : θ ≤ π / 3 := A_le_third hp hmax
  have hcθ : 0 < cos θ := z_pos hp h
  have hsθ0 : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi hθ0.le (by linarith [pi_pos])
  have hsθ1 : sin θ ≤ 1 := sin_le_one θ
  -- part 1: `R_i ≤ T + 5α/9`
  have part1 : ∀ i ∈ ({j, k} : Set (Fin 3)), R i ≤ T + 5 * p.α / 9 := by
    intro i hi
    -- the other index `o`
    have hi' : i = j ∨ i = k := hi
    obtain ⟨o, hsum⟩ : ∃ o : Fin 3, p.A h + p.A i + p.A o = π := by
      rcases hi' with hi' | hi'
      · rw [hi']; exact ⟨k, A_sum_perm p hp.A_sum h j k hhj hhk hjk⟩
      · rw [hi']; exact ⟨j, A_sum_perm p hp.A_sum h k j hhk hhj hjk.symm⟩
    -- angles `x = π/2 - A_i`, `x' = π/2 - A_o = θ - x`
    set x := π / 2 - p.A i with hx
    set x' := π / 2 - p.A o with hx'
    have hθx : θ - x = x' := by
      show p.A h - (π / 2 - p.A i) = π / 2 - p.A o
      linarith
    have hAi := A_le_of_zmax hp hmax i
    have hAo := A_le_of_zmax hp hmax o
    have hx0 : 0 < x := by linarith [hp.A_lt i]
    have hx'0 : 0 < x' := by linarith [hp.A_lt o]
    have hxθ : x ≤ π / 2 - θ := by show π / 2 - p.A i ≤ π / 2 - p.A h; linarith
    have hx'θ : x' ≤ π / 2 - θ := by show π / 2 - p.A o ≤ π / 2 - p.A h; linarith
    have hxx : x + x' = θ := by linarith
    have hcx : 0 < cos x' := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
    have hsx : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi hx0.le (by linarith [pi_pos])
    have hsx' : 0 ≤ sin x' := sin_nonneg_of_nonneg_of_le_pi hx'0.le (by linarith [pi_pos])
    have hden : √(1 - sin x' ^ 2) = cos x' := by
      rw [show 1 - sin x' ^ 2 = cos x' ^ 2 by linarith [sin_sq_add_cos_sq x'],
        Real.sqrt_sq hcx.le]
    have hid : sin x = sin θ * cos x' - cos θ * sin x' := by
      rw [← sin_sub, show θ - x' = x by linarith]
    have hR : R i = (sin x + |P * sin x' - W * sin x| + y * √(1 + K * sin x ^ 2)) / cos x' := by
      show (sin (π / 2 - p.A i) + |P * sin (θ - (π / 2 - p.A i)) - W * sin (π / 2 - p.A i)| +
        y * √(1 + K * sin (π / 2 - p.A i) ^ 2)) / √(1 - sin (θ - (π / 2 - p.A i)) ^ 2) = _
      rw [← hx, hθx, hden]
    rw [hR]
    by_cases hθ4 : θ ≤ π / 4
    · -- `T = (4 + y)/3 sin θ + y √(1 + K sin² θ)/cos θ`
      have hT : T = (4 + y) / 3 * sin θ + y * √(1 + K * sin θ ^ 2) / cos θ := if_pos hθ4
      rw [hT]
      have hsxθ : sin x ≤ sin θ :=
        sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith [pi_pos])
          (by linarith)
      have hcxθ : cos θ ≤ cos x' :=
        cos_le_cos_of_nonneg_of_le_pi hx'0.le (by linarith [pi_pos]) (by linarith)
      have hr1 : √(1 + K * sin x ^ 2) ≤ √(1 + K * sin θ ^ 2) := by
        apply Real.sqrt_le_sqrt
        have : sin x ^ 2 ≤ sin θ ^ 2 := pow_le_pow_left₀ hsx hsxθ 2
        nlinarith
      have hr0 : 0 ≤ √(1 + K * sin θ ^ 2) := Real.sqrt_nonneg _
      have e : y * √(1 + K * sin θ ^ 2) / cos θ = y * (√(1 + K * sin θ ^ 2) / cos θ) := by ring
      rw [e]
      apply R_bound hcx hid hP0.le hPc hW0 hsx hsx' hδ
      · have : sin θ ≤ (4 + y) / 3 * sin θ := by nlinarith
        exact mul_le_mul_of_nonneg_right this hcx.le
      · have h1 : sin x ≤ sin θ * cos x' := by
          rw [hid]; nlinarith [mul_nonneg hcθ.le hsx']
        have h2 : (1 + W) * sin x ≤ (1 + W) * (sin θ * cos x') :=
          mul_le_mul_of_nonneg_left h1 (by linarith)
        have h3 : (1 + W) * (sin θ * cos x') ≤
            ((4 + y) / 3 + 5 * p.α / 9) * (sin θ * cos x') :=
          mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hsθ0 hcx.le)
        have h4 : 5 * p.α / 9 * (sin θ * cos x') ≤ 5 * p.α / 9 * cos x' := by
          apply mul_le_mul_of_nonneg_left _ hδ
          nlinarith
        nlinarith
      · have h1 : √(1 + K * sin x ^ 2) * cos θ ≤ √(1 + K * sin θ ^ 2) * cos x' :=
          mul_le_mul hr1 hcxθ hcθ.le hr0
        have h2 : √(1 + K * sin x ^ 2) ≤ √(1 + K * sin θ ^ 2) / cos θ * cos x' := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hcθ]; exact h1
        have := mul_le_mul_of_nonneg_left h2 hy0.le
        linarith
    · -- `T = (4 + y)/(3√2) + y √(2 + K)`
      have hT : T = (4 + y) / (3 * √2) + y * √(2 + K) := if_neg hθ4
      rw [hT]
      push_neg at hθ4
      have hr2 : (0 : ℝ) < √2 := by positivity
      have hr22 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hr2u : √2 ≤ 141422 / 100000 := sqrt_le_of (by norm_num) (by norm_num)
      have hr2l : (141421 / 100000 : ℝ) ≤ √2 := le_sqrt_of (by norm_num) (by norm_num)
      -- `sin θ ≥ √2/2`, `sin x ≤ √2/2`, `cos x' ≥ √2/2`
      have hsθ4 : √2 / 2 ≤ sin θ := by
        rw [← sin_pi_div_four]
        exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith [pi_pos])
          hθ4.le
      have hsx4 : sin x ≤ √2 / 2 := by
        rw [← sin_pi_div_four]
        exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith [pi_pos])
          (by linarith)
      have hcx4 : √2 / 2 ≤ cos x' := by
        rw [← cos_pi_div_four]
        exact cos_le_cos_of_nonneg_of_le_pi hx'0.le (by linarith [pi_pos]) (by linarith)
      apply R_bound hcx hid hP0.le hPc hW0 hsx hsx' hδ
      · -- `sin θ ≤ √3/2 < 4/(3√2)`
        have hs3 : sin θ ≤ √3 / 2 := by
          rw [← sin_pi_div_three]
          exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith [pi_pos])
            hθ3
        have h3u : √3 ≤ 17321 / 10000 := sqrt_le_of (by norm_num) (by norm_num)
        have hsθu : sin θ ≤ 17321 / 20000 := by linarith
        have hm := mul_le_mul hsθu hr2u hr2.le (by norm_num)
        have : sin θ ≤ (4 + y) / (3 * √2) := by
          rw [le_div_iff₀ (by positivity)]
          nlinarith
        exact mul_le_mul_of_nonneg_right this hcx.le
      · -- `2 sin θ sin x = cos x' - cos (θ + x) ≤ cos x'`
        have hcos : 0 ≤ cos (θ + x) :=
          cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith⟩
        have hprod : 2 * sin θ * sin x = cos x' - cos (θ + x) := by
          rw [← hθx, cos_sub, cos_add]; ring
        have h1 : √2 * sin x ≤ cos x' := by
          have := mul_le_mul_of_nonneg_right hsθ4 hsx
          nlinarith
        have hv : (4 + y) / (3 * √2) * √2 = (4 + y) / 3 := by
          rw [div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by norm_num)]; ring
        have hv0 : 0 ≤ (4 + y) / (3 * √2) := by positivity
        have h2 : ((4 + y) / (3 * √2) + 5 * p.α / 9) * (√2 * sin x) ≤
            ((4 + y) / (3 * √2) + 5 * p.α / 9) * cos x' :=
          mul_le_mul_of_nonneg_left h1 (by linarith)
        have h3 : 5 * p.α / 9 * sin x ≤ 5 * p.α / 9 * (√2 * sin x) :=
          mul_le_mul_of_nonneg_left (by nlinarith) hδ
        have h4 : (1 + W) * sin x ≤ ((4 + y) / 3 + 5 * p.α / 9) * sin x :=
          mul_le_mul_of_nonneg_right (by linarith) hsx
        have e : ((4 + y) / (3 * √2) + 5 * p.α / 9) * (√2 * sin x) =
            (4 + y) / (3 * √2) * √2 * sin x + 5 * p.α / 9 * (√2 * sin x) := by ring
        rw [hv] at e
        nlinarith
      · -- `√(1 + K sin² x) ≤ √(2 + K) cos x'`
        have h1 : √(1 + K * sin x ^ 2) ≤ √(2 + K) * cos x' := by
          rw [← Real.sqrt_sq hcx.le, ← Real.sqrt_mul (show (0 : ℝ) ≤ 2 + K by linarith)]
          apply Real.sqrt_le_sqrt
          have hs2 : sin x ^ 2 ≤ 1 / 2 := by
            have := pow_le_pow_left₀ hsx hsx4 2
            rw [div_pow, hr22] at this; norm_num at this; linarith
          have hc2 : 1 / 2 ≤ cos x' ^ 2 := by
            have := pow_le_pow_left₀ (by positivity) hcx4 2
            rw [div_pow, hr22] at this; norm_num at this; linarith
          nlinarith [mul_le_mul_of_nonneg_left hs2 hK,
            mul_le_mul_of_nonneg_left hc2 (by linarith : (0 : ℝ) ≤ 2 + K)]
        have := mul_le_mul_of_nonneg_left h1 hy0.le
        linarith
  refine ⟨part1, ?_⟩
  -- part 2
  intro hS2 i hi
  have hRi := part1 i hi
  have hR0 : 0 ≤ R i := by
    show 0 ≤ (sin (π / 2 - p.A i) + |P * sin (θ - (π / 2 - p.A i)) - W * sin (π / 2 - p.A i)| +
        y * √(1 + K * sin (π / 2 - p.A i) ^ 2)) / √(1 - sin (θ - (π / 2 - p.A i)) ^ 2)
    apply div_nonneg _ (Real.sqrt_nonneg _)
    have h1 : 0 ≤ sin (π / 2 - p.A i) := by
      rw [sin_pi_div_two_sub]; exact (z_pos hp i).le
    have h2 := abs_nonneg (P * sin (θ - (π / 2 - p.A i)) - W * sin (π / 2 - p.A i))
    have h3 : 0 ≤ y * √(1 + K * sin (π / 2 - p.A i) ^ 2) := mul_nonneg hy0.le (Real.sqrt_nonneg _)
    linarith
  have hP2 : P ^ 2 ≤ P₀ ^ 2 := pow_le_pow_left₀ hP0.le hPP 2
  have hR2 : R i ^ 2 ≤ (T + 5 * p.α / 9) ^ 2 := pow_le_pow_left₀ hR0 hRi 2
  have h1 : √(P ^ 2 + R i ^ 2) ≤ √(P₀ ^ 2 + (T + 5 * p.α / 9) ^ 2) :=
    Real.sqrt_le_sqrt (by linarith)
  have h2 := hal.2.2 P₀ T (5 * p.α / 9) hδ
  linarith

end FiveZones.Coverage.EqB
