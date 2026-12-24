/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Collar.Poles
public import FiveZones.Transfer.Fit
public import FiveZones.Bridge

/-! # Section 5.5: a uniform estimate on the remaining rectangle (row `collar`)

For `63/64 ≤ t` and a triangle with `π/2 - A_c = yAngle u v c` on `[1/8, 1] × [1/32, 1]`, the
computer check A.4 (`Checks.EndpointCheck`) evaluated at `t = 1` yields the inequality (1.1) at `t`:

* the horizontal half-widths drop from `arctan z_c` to `arctan (s z_c)`, by at most `(1-s)/(1+s)`
  each, and the two distinguished half-widths make up the loss (`sum_arctan_le`);
* each horizontal unit pole moves along its meridian by exactly that loss, so a certified clearance
  at `t = 1` remains a clearance at `t` (`horiz_clear`);
* the distinguished unit poles have `e₀` coefficient at least `63/√4033` and half-width at most
  `arctan (1/63)`, which is the program's distinguished test (`dist_clear`). -/

@[expose] public section
noncomputable section
namespace FiveZones

open Real Set SphericalZones
open scoped RealInnerProductSpace BigOperators

namespace Collar

/-- A statement about all five walls: the two distinguished ones and the three horizontal ones. -/
theorem fin5_cases (P : Fin 5 → Prop) (h0 : P 0) (h1 : P 1) (hh : ∀ c : Fin 3, P (hw c)) :
    ∀ i, P i := by
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact hh 0
  · exact hh 1
  · exact hh 2

theorem cellSign_hw (c c' : Fin 3) : Checks.cellSign c (hw c') = Checks.endSign c c' := by
  fin_cases c <;> fin_cases c' <;> simp [Checks.cellSign, Checks.endSign, hw]

theorem endSign_sq (c c' : Fin 3) : Checks.endSign c c' ^ 2 = 1 := by
  unfold Checks.endSign
  split_ifs <;> norm_num

/-- A distinguished wall with scaled pole `(A, K)`, `K² = H²`, clears the program's center. -/
theorem dist_clear {A K H r : ℝ} (Y : Vec 3) (hA : 63 ≤ A) (hH : 1 ≤ H) (hK2 : K ^ 2 = H ^ 2)
    (h63 : 63 * H ≤ 8 * A) (hY0 : 0 < Y 0)
    (hd : r + arctan (1 / 63) ≤ arcsin (63 / √4033 * Y 0 / ‖Y‖)) :
    r + arcsin (1 / ‖(!₂[A, K, 0, 0] : Vec 4)‖) ≤
      arcsin (⟪‖(!₂[A, K, 0, 0] : Vec 4)‖⁻¹ • (!₂[A, K, 0, 0] : Vec 4), embed Y⟫ / ‖Y‖) := by
  have hYpos := norm_pos3 Y hY0
  rw [norm_dist, hK2, real_inner_smul_left, embed, inner4]
  have hw := arcsin_le_arctan hA (by nlinarith : 1 ≤ H ^ 2)
  have hc := coef_ge (by linarith : 0 ≤ A) (by linarith : 0 < H) h63
  have harg : 63 / √4033 * Y 0 / ‖Y‖ ≤
      (√(A ^ 2 + H ^ 2))⁻¹ * (A * Y 0 + K * 0 + 0 * Y 1 + 0 * Y 2) / ‖Y‖ := by
    rw [show (√(A ^ 2 + H ^ 2))⁻¹ * (A * Y 0 + K * 0 + 0 * Y 1 + 0 * Y 2) =
      A / √(A ^ 2 + H ^ 2) * Y 0 by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc hY0.le) hYpos.le
  linarith [arcsin_le_arcsin harg]

/-- The five poles of the family are unit vectors. -/
theorem pole_unit (p : Params) (hp : p.Admissible) (ht : 63 / 64 ≤ p.t) : ∀ i, ‖p.pole i‖ = 1 := by
  have hpos : ∀ i, 0 < ‖p.scaledPole i‖ := by
    obtain ⟨_, _, _, hH1⟩ := dist_bounds p hp ht
    have hH : 0 < p.H := by linarith
    refine fin5_cases _ ?_ ?_ (fun c => ?_)
    · rw [show p.scaledPole 0 = !₂[(1 / 2 + p.δ) * p.H0, p.H, 0, 0] from rfl, norm_dist]
      exact sqrt_pos.mpr (by positivity)
    · rw [show p.scaledPole 1 = !₂[(1 / 2 - p.δ) * p.H0, -p.H, 0, 0] from rfl, norm_dist, neg_sq]
      exact sqrt_pos.mpr (by positivity)
    · rw [scaledPole_hw, norm_horizPole p hp ht c]
      exact div_pos (sqrt_pos.mpr (by positivity)) (mul_pos (s_bounds p hp ht).1 (z_pos p hp c))
  intro i
  rw [Params.pole, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hpos i).ne']

variable (p : Params) (hp : p.Admissible) (ht : 63 / 64 ≤ p.t) {u v : ℝ}
  (hy : ∀ c, π / 2 - p.A c = Checks.yAngle u v c)
include hp ht hy

/-- A horizontal wall: the clearance certified at `t = 1` persists at `t` (Section 5.5). -/
theorem horiz_clear (c c' : Fin 3) (Y : Vec 3) (r : ℝ) (hr : 0 < r) (hY0 : 0 < Y 0)
    (hh : r + arctan (sin (Checks.yAngle u v c')) ≤
      arcsin (Checks.endSign c c' * ⟪Checks.endPole u v c', Y⟫ / ‖Y‖)) :
    r + p.width (hw c') ≤
      arcsin (Checks.cellSign c (hw c') * ⟪p.pole (hw c'), embed Y⟫ / ‖embed Y‖) := by
  rw [sin_yAngle p hy c', inner_endPole p hy c' Y] at hh
  rw [cellSign_hw, inner_pole_hw p hp ht c' Y, norm_embed, width_hw p hp ht c']
  obtain ⟨hs, _, hs1, _⟩ := s_bounds p hp ht
  have hz := z_pos p hp c'
  have hn := n_sq p c'
  have hnorm : Y 0 ^ 2 + (p.n₁ c' * Y 1 + p.n₂ c' * Y 2) ^ 2 ≤ ‖Y‖ ^ 2 := by
    have hid : (p.n₁ c' * Y 1 + p.n₂ c' * Y 2) ^ 2 + (p.n₁ c' * Y 2 - p.n₂ c' * Y 1) ^ 2 =
        Y 1 ^ 2 + Y 2 ^ 2 := by
      linear_combination (Y 1 ^ 2 + Y 2 ^ 2) * hn
    rw [norm_sq3]
    nlinarith [sq_nonneg (p.n₁ c' * Y 2 - p.n₂ c' * Y 1)]
  exact meridian (norm_pos3 Y hY0) hnorm (endSign_sq c c')
    (arctan_nonneg.mpr (by positivity)) (arctan_mono (by nlinarith))
    (arctan_lt_pi_div_two _).le hr.le hh

/-- All five walls: a center certified by the endpoint program for the cell `onlyPos c` gives a
clearance at `t` for every pole. -/
theorem clearance (c : Fin 3) (Y : Vec 3) (r : ℝ) (hr : 0 < r) (hY0 : 0 < Y 0)
    (hd : r + arctan (1 / 63) ≤ arcsin (63 / √4033 * Y 0 / ‖Y‖))
    (hh : ∀ i, r + arctan (sin (Checks.yAngle u v i)) ≤
      arcsin (Checks.endSign c i * ⟪Checks.endPole u v i, Y⟫ / ‖Y‖)) :
    ∀ i, r + p.width i ≤ arcsin (Checks.cellSign c i * ⟪p.pole i, embed Y⟫ / ‖embed Y‖) := by
  obtain ⟨hK, hB63, hBA, hH1⟩ := dist_bounds p hp ht
  have hcs0 : Checks.cellSign c 0 = 1 := by simp [Checks.cellSign]
  have hcs1 : Checks.cellSign c 1 = 1 := by simp [Checks.cellSign]
  refine fin5_cases _ ?_ ?_ (fun c' => horiz_clear p hp ht hy c c' Y r hr hY0 (hh c'))
  · rw [hcs0, one_mul, norm_embed, Params.width, Params.pole,
      show p.scaledPole 0 = !₂[(1 / 2 + p.δ) * p.H0, p.H, 0, 0] from rfl]
    exact dist_clear Y (by linarith) hH1 rfl (by linarith) hY0 hd
  · rw [hcs1, one_mul, norm_embed, Params.width, Params.pole,
      show p.scaledPole 1 = !₂[(1 / 2 - p.δ) * p.H0, -p.H, 0, 0] from rfl]
    exact dist_clear Y (by linarith) hH1 (neg_sq _) hK hY0 hd

/-- `∑ arctan z_c ≤ ∑ β_i`: the horizontal losses are covered by the two distinguished half-widths
(Section 5.5). -/
theorem sum_arctan_le : ∑ c, arctan (sin (Checks.yAngle u v c)) ≤ ∑ i, p.width i := by
  rw [Fin.sum_univ_three, Fin.sum_univ_five, sin_yAngle p hy 0, sin_yAngle p hy 1,
    sin_yAngle p hy 2]
  have w2 : p.width 2 = arctan (p.s * p.z 0) := width_hw p hp ht 0
  have w3 : p.width 3 = arctan (p.s * p.z 1) := width_hw p hp ht 1
  have w4 : p.width 4 = arctan (p.s * p.z 2) := width_hw p hp ht 2
  rw [w2, w3, w4]
  obtain ⟨hs, _, hs1, _⟩ := s_bounds p hp ht
  have l0 := arctan_loss hs hs1 (z_pos p hp 0).le (cos_le_one _)
  have l1 := arctan_loss hs hs1 (z_pos p hp 1).le (cos_le_one _)
  have l2 := arctan_loss hs hs1 (z_pos p hp 2).le (cos_le_one _)
  have hd := dist_width_sum p hp ht
  have h3 := three_loss p hp ht
  linarith

end Collar

open Collar in
/-- **Section 5.5 with computer check A.4**: for `63/64 ≤ t` and a triangle in the
rectangle `[1/8, 1] × [1/32, 1]`, the inequality (1.1) holds. -/
theorem collar_proved (hE : Checks.EndpointCheck) (p : Params) (hp : p.Admissible) (ht : 63 / 64 ≤ p.t)
    (u v : ℝ) (hu : 1 / 8 ≤ u) (hu' : u ≤ 1) (hv : 1 / 32 ≤ v) (hv' : v ≤ 1)
    (hy : ∀ c, π / 2 - p.A c = Checks.yAngle u v c) :
    π / 2 ≤ ∑ i, p.width i + ∑ e ∈ livePairs p.pole p.width, inradius (cell p.pole p.width e) := by
  have hb : ∀ i, 0 ≤ p.width i := fun i => arcsin_nonneg.mpr (by positivity)
  have hL : ∀ i, p.width i ≤ π / 2 := fun i => arcsin_le_pi_div_two _
  have hsum := sum_arctan_le p hp ht hy
  rcases hE u v hu hu' hv hv' with h | ⟨S, Y, r, hcert, hgt⟩
  · have := live_sum_nonneg p.pole p.width
    linarith
  · have hunit : ∀ i, ‖p.pole i‖ = 1 := pole_unit p hp ht
    rw [width_add_live_eq_total (by norm_num) p.pole p.width hunit hb hL]
    have htot := total_ge_of_certified p.pole p.width hunit hb S (fun c => embed (Y c)) r
      (fun c hc => ⟨(hcert c hc).1, clearance p hp ht hy c (Y c) (r c) (hcert c hc).1
        (hcert c hc).2.1 (hcert c hc).2.2.1 (hcert c hc).2.2.2⟩)
    linarith

end FiveZones
