/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Coverage.Sec5.Dist
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Section 5.5: the uniform estimate near `t = 1`

The horizontal losses `δ_i = arctan z_i - arctan (s z_i) = arctan ((1 - s) z_i/(1 + s z_i²))` satisfy
`∑ δ_i ≤ (1 - s) ∑ z_i/(1 + s z_i²) ≤ 3(1 - t)/(1 + s)² < 0.757 (1 - t)`, using that
`z/(1 + s z²)` is monotone on `[0, 1]`; `b ≥ E`; and each distinguished unit pole has `e₀`
coefficient `A/√(A² + H²) ≥ t/√(1 - t + t²)` and half-width `arctan (1/√(A² + E)) ≤ arctan (1/E)`
(`A ≥ E`). -/

@[expose] public section
noncomputable section
namespace FiveZones.Coverage.Sec5

open Real Set SphericalZones

/-- One horizontal loss: `arctan z - arctan (s z) ≤ (1 - s) (z/(1 + s z²))`. -/
theorem loss_le {s z : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hz : 0 ≤ z) (_hz1 : z ≤ 1) :
    arctan z - arctan (s * z) ≤ (1 - s) * (z / (1 + s * z ^ 2)) := by
  have hden : 0 < 1 + s * z ^ 2 := by have := mul_nonneg hs.le (sq_nonneg z); linarith
  have hq0 : 0 ≤ (1 - s) * z / (1 + s * z ^ 2) :=
    div_nonneg (mul_nonneg (by linarith) hz) hden.le
  have hprod : s * z * ((1 - s) * z / (1 + s * z ^ 2)) < 1 := by
    rw [show s * z * ((1 - s) * z / (1 + s * z ^ 2)) = (s * z ^ 2 - s ^ 2 * z ^ 2) /
      (1 + s * z ^ 2) by ring, div_lt_one hden]
    nlinarith [mul_nonneg (sq_nonneg s) (sq_nonneg z)]
  have hne : 1 - s * z * ((1 - s) * z / (1 + s * z ^ 2)) ≠ 0 := by linarith
  have hval : (s * z + (1 - s) * z / (1 + s * z ^ 2)) /
      (1 - s * z * ((1 - s) * z / (1 + s * z ^ 2))) = z := by
    rw [div_eq_iff hne]
    field_simp
    ring
  have hadd := arctan_add hprod
  rw [hval] at hadd
  have hle := arctan_le_self hq0
  rw [show (1 - s) * (z / (1 + s * z ^ 2)) = (1 - s) * z / (1 + s * z ^ 2) by ring]
  linarith

/-- `z/(1 + s z²) ≤ 1/(1 + s)` on `[0, 1]`. -/
theorem frac_le {s z : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (_hz : 0 ≤ z) (hz1 : z ≤ 1) :
    z / (1 + s * z ^ 2) ≤ 1 / (1 + s) := by
  have hden : 0 < 1 + s * z ^ 2 := by have := mul_nonneg hs.le (sq_nonneg z); linarith
  rw [div_le_div_iff₀ hden (by linarith)]
  have hsz : s * z ≤ 1 := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 hz1) (sub_nonneg.2 hsz)]

/-- `z/(1 + s z²)` is monotone on `[0, 1]` for `0 < s ≤ 1`. -/
theorem frac_mono {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    MonotoneOn (fun z => z / (1 + s * z ^ 2)) (Icc 0 1) := by
  intro a ha b hb hab
  simp only [Set.mem_Icc] at ha hb
  show a / (1 + s * a ^ 2) ≤ b / (1 + s * b ^ 2)
  have hda : 0 < 1 + s * a ^ 2 := by have := mul_nonneg hs.le (sq_nonneg a); linarith
  have hdb : 0 < 1 + s * b ^ 2 := by have := mul_nonneg hs.le (sq_nonneg b); linarith
  rw [div_le_div_iff₀ hda hdb]
  have hab1 : a * b ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.2 ha.2) hb.1]
  have hsab : s * a * b ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hs1) (mul_nonneg ha.1 hb.1)]
  nlinarith [mul_nonneg (sub_nonneg.2 hab) (sub_nonneg.2 hsab)]

/-- The `e₀` coefficient of a distinguished unit pole: `t/√(1 - t + t²) ≤ A/√(A² + H²)` for
`A ≥ t/(1 - t)` and `H² = 1/(1 - t)`. -/
theorem coef_le {A H t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hH : H ^ 2 = 1 / (1 - t))
    (hA : t / (1 - t) ≤ A) : t / √(1 - t + t ^ 2) ≤ A / √(A ^ 2 + H ^ 2) := by
  have hw : 0 < 1 - t := by linarith
  have hA0 : 0 < A := lt_of_lt_of_le (div_pos ht0 hw) hA
  have hX : 0 < 1 - t + t ^ 2 := by nlinarith
  have hY : 0 < A ^ 2 + H ^ 2 := by nlinarith [sq_nonneg H, pow_pos hA0 2]
  rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hX) (Real.sqrt_pos.mpr hY)]
  apply le_of_sq_le (mul_nonneg hA0.le (Real.sqrt_nonneg _))
  rw [mul_pow, mul_pow, Real.sq_sqrt hY.le, Real.sq_sqrt hX.le, hH]
  have hAt : t ≤ A * (1 - t) := by rwa [div_le_iff₀ hw] at hA
  have h1 : t ^ 2 ≤ (A * (1 - t)) ^ 2 := by nlinarith
  have h2 : t ^ 2 * (1 / (1 - t)) ≤ A ^ 2 * (1 - t) := by
    rw [mul_one_div, div_le_iff₀ hw]
    nlinarith
  nlinarith

theorem pole0_apply (p : Params) :
    p.pole 0 0 = (1 / 2 + p.δ) * p.H0 / √(((1 / 2 + p.δ) * p.H0) ^ 2 + p.H ^ 2) := by
  rw [Params.pole, PiLp.smul_apply, smul_eq_mul,
    show p.scaledPole 0 = !₂[(1 / 2 + p.δ) * p.H0, p.H, 0, 0] from rfl, Collar.norm_dist,
    inv_mul_eq_div]
  rfl

theorem pole1_apply (p : Params) :
    p.pole 1 0 = (1 / 2 - p.δ) * p.H0 / √(((1 / 2 - p.δ) * p.H0) ^ 2 + p.H ^ 2) := by
  rw [Params.pole, PiLp.smul_apply, smul_eq_mul,
    show p.scaledPole 1 = !₂[(1 / 2 - p.δ) * p.H0, -p.H, 0, 0] from rfl, Collar.norm_dist,
    neg_sq, inv_mul_eq_div]
  rfl

theorem cov_collar_proved (p : Params) (hp : p.Admissible) (ht : 63 / 64 ≤ p.t) :
    let w := 1 - p.t
    let E := p.t / (1 - p.t)
    ∑ h, (arctan (p.z h) - p.width (hw h)) ≤ (1 - p.s) * ∑ h, p.z h / (1 + p.s * p.z h ^ 2) ∧
    (1 - p.s) * ∑ h, p.z h / (1 + p.s * p.z h ^ 2) ≤ 3 * w / (1 + p.s) ^ 2 ∧
    3 * w / (1 + p.s) ^ 2 < 757 / 1000 * w ∧
    MonotoneOn (fun z => z / (1 + p.s * z ^ 2)) (Icc 0 1) ∧
    E ≤ (1 / 2 - p.δ) * p.H0 ∧
    ∀ i ∈ ({0, 1} : Finset (Fin 5)),
      p.t / √(1 - p.t + p.t ^ 2) ≤ p.pole i 0 ∧ p.width i ≤ arctan (1 / E) := by
  dsimp only
  have hwp := w_pos hp ht
  have ht1 := Lens.t_lt_one hp ht
  have hs := Lens.s_pos hp ht
  have hs1 := Lens.s_lt hp ht
  have hsge := Lens.s_ge hp ht
  have hs2 := Lens.s_sq hp ht
  have hE := E_pos hp ht
  have hEb := E_le_b hp ht
  have hba := b_le_a hp ht
  have hz0 := fun h => (Lens.z_pos hp ht h).le
  have hz1 := fun h => Lens.z_le_one hp ht h
  -- the horizontal losses
  have hloss : ∑ h, (arctan (p.z h) - p.width (hw h)) ≤
      (1 - p.s) * ∑ h, p.z h / (1 + p.s * p.z h ^ 2) := by
    rw [Fin.sum_univ_three, Fin.sum_univ_three, Lens.width_hw hp ht 0, Lens.width_hw hp ht 1,
      Lens.width_hw hp ht 2]
    have l0 := loss_le hs hs1.le (hz0 0) (hz1 0)
    have l1 := loss_le hs hs1.le (hz0 1) (hz1 1)
    have l2 := loss_le hs hs1.le (hz0 2) (hz1 2)
    linarith
  have hthree : (1 - p.s) * ∑ h, p.z h / (1 + p.s * p.z h ^ 2) ≤ 3 * (1 - p.t) / (1 + p.s) ^ 2 := by
    rw [Fin.sum_univ_three]
    have f0 := frac_le hs hs1.le (hz0 0) (hz1 0)
    have f1 := frac_le hs hs1.le (hz0 1) (hz1 1)
    have f2 := frac_le hs hs1.le (hz0 2) (hz1 2)
    have h3 : p.z 0 / (1 + p.s * p.z 0 ^ 2) + p.z 1 / (1 + p.s * p.z 1 ^ 2) +
        p.z 2 / (1 + p.s * p.z 2 ^ 2) ≤ 3 * (1 / (1 + p.s)) := by linarith
    have h1s : (1 + p.s) ≠ 0 := (by linarith : (0 : ℝ) < 1 + p.s).ne'
    calc (1 - p.s) * (p.z 0 / (1 + p.s * p.z 0 ^ 2) + p.z 1 / (1 + p.s * p.z 1 ^ 2) +
          p.z 2 / (1 + p.s * p.z 2 ^ 2)) ≤ (1 - p.s) * (3 * (1 / (1 + p.s))) :=
          mul_le_mul_of_nonneg_left h3 (by linarith)
      _ = 3 * (1 - p.t) / (1 + p.s) ^ 2 := by
        rw [← hs2]
        field_simp
        ring
  have h757 : 3 * (1 - p.t) / (1 + p.s) ^ 2 < 757 / 1000 * (1 - p.t) := by
    rw [div_lt_iff₀ (by positivity)]
    have k0 : (249 / 125 : ℝ) ≤ 1 + p.s := by linarith
    have k : 3 < 757 / 1000 * (1 + p.s) ^ 2 := by
      linarith [mul_le_mul k0 k0 (by norm_num) (by linarith)]
    linarith [mul_lt_mul_of_pos_left k hwp]
  refine ⟨hloss, hthree, h757, frac_mono hs hs1.le, hEb, ?_⟩
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  have hH := Lens.H_sq hp ht
  rcases hi with rfl | rfl
  · have hEa : p.t / (1 - p.t) ≤ (1 / 2 + p.δ) * p.H0 := by linarith
    obtain ⟨-, hT⟩ := tan_dist_bounds hp ht hEa
    rw [← tan_width0 hp ht] at hT
    refine ⟨?_, ?_⟩
    · rw [pole0_apply p]
      exact coef_le hp.t_pos ht1 hH hEa
    · rw [← arctan_tan_width0 hp ht]
      exact arctan_mono (hT.trans (one_div_le_one_div_of_le hE hEa))
  · obtain ⟨-, hT⟩ := tan_dist_bounds hp ht hEb
    rw [← tan_width1 hp ht] at hT
    refine ⟨?_, ?_⟩
    · rw [pole1_apply p]
      exact coef_le hp.t_pos ht1 hH hEb
    · rw [← arctan_tan_width1 hp ht]
      exact arctan_mono (hT.trans (one_div_le_one_div_of_le hE hEb))

end FiveZones.Coverage.Sec5
