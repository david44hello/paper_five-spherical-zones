/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.SmallCap.Main
public import FiveZones.FamilyFacts.Facts
public import FiveZones.Lift.Lemma32
public import FiveZones.Coverage.Cap.Trig
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! # Coverage `cov_cap`: the printed estimates of Section 3.4

In the regime `1/10 ≤ α ≤ 7/20`, `0 < t ≤ 1/1600` (`SmallCap.Regime`), with `X = H₀²`,
`a = 1/2 - δ`, `Y = 1/(1-t)`, `D = C - 4t`:

* `|v₂|² - 1 = 4t/D`, hence `tan U = 2s/√D` and `U = arctan (2s/√D) < 2s` (`tan_U`, `U_eq`).
* Signed latitude (`arcsin_g_le`): `|v_i · v₂| ≤ 1 + R_i` with `R_i² ≤ (|v_i|²-1)(|v₂|²-1)`, namely
  `R₁ = (1-a) a X + (Y - 1)` and `R_h = α a X`, so `|arcsin g_i| ≤ U + β_i` (`abs_arcsin_inner_le`).
* With `B < π/2` this is `< 2U`, so `|g_i| ≤ sin 2U`, `ℓ_i ≥ cos 2U`, and the budget follows from
  `plank_excess` and `x - x³/6 ≤ sin x`.
* `f₁` lies in `𝓔`; the horizontal unit pole has `𝓥`-part `≥ 5/7` in square since
  `5 α² X ≤ 2/(t z_h²)`; normalizing after the tangent projection divides it by `ℓ_h ≤ 1`, so
  `|f₁ · f_h|² ≤ 1 - 5/7 = 2/7` by Cauchy-Schwarz in `𝓔`. -/

@[expose] public section
noncomputable section
namespace FiveZones.Coverage.Cap

open Real SphericalZones
open scoped RealInnerProductSpace BigOperators

/-- A coordinate of the plank normal `f_i`. -/
theorem ff_apply (u : Fin 5 → Vec 4) (i : Fin 5) (j : Fin 4) :
    SmallCap.ff u i j = (SmallCap.ll u i)⁻¹ * (u i j - ⟪u i, u 1⟫ * u 1 j) := by
  simp [SmallCap.ff, SmallCap.tproj]

/-- A coordinate of a unit pole. -/
theorem pole_apply (p : Params) (i : Fin 5) (j : Fin 4) :
    p.pole i j = ‖p.scaledPole i‖⁻¹ * p.scaledPole i j := by
  simp [Params.pole]

section Regime

variable {p : Params} (R : SmallCap.Regime p)
include R

theorem pole_norm (i : Fin 5) : ‖p.pole i‖ = 1 := SmallCap.norm_pole p (R.N_ge i)

theorem g_sq_le {i : Fin 5} (hi : i ≠ 1) : ⟪p.pole i, p.pole 1⟫ ^ 2 ≤ 1 / 100 := by
  rcases FamilyFacts.fin5_cases i with rfl | rfl | ⟨h, rfl⟩
  · exact R.g0_sq
  · exact absurd rfl hi
  · exact R.gh_sq h

theorem ll_pos {i : Fin 5} (hi : i ≠ 1) : 0 < SmallCap.ll p.pole i := by
  have h1 := SmallCap.ll_sq (pole_norm R) i
  have h2 := g_sq_le R hi
  have h3 := SmallCap.ll_nonneg p.pole i
  unfold SmallCap.gg at h1
  nlinarith

/-- Signed latitude: `|arcsin g_i| ≤ U + β_i` (Section 3.4). -/
theorem arcsin_g_le {i : Fin 5} (hi : i ≠ 1) :
    |arcsin ⟪p.pole i, p.pole 1⟫| ≤ π / 2 - p.width 1 + p.width i := by
  have hX := SmallCap.X_ge R.α_ge R.α_le R.t_pos R.t_le
  have ha0 := SmallCap.aq_nonneg R.α_ge R.α_le R.t_pos R.t_le
  have ha1 := SmallCap.aq_le R.α_ge R.α_le R.t_pos R.t_le
  have hY := R.Y_ge
  rcases FamilyFacts.fin5_cases i with rfl | rfl | ⟨h, rfl⟩
  · have hAa : 0 ≤ (1 - SmallCap.aq p.α p.t) * SmallCap.aq p.α p.t * SmallCap.Xq p.α p.t :=
      mul_nonneg (mul_nonneg (by linarith) ha0) (by linarith)
    have hR0 : 0 ≤ (1 - SmallCap.aq p.α p.t) * SmallCap.aq p.α p.t * SmallCap.Xq p.α p.t +
        (1 / (1 - p.t) - 1) := by linarith
    have hR2 : ((1 - SmallCap.aq p.α p.t) * SmallCap.aq p.α p.t * SmallCap.Xq p.α p.t +
        (1 / (1 - p.t) - 1)) ^ 2 ≤ (‖p.scaledPole 0‖ ^ 2 - 1) * (‖p.scaledPole 1‖ ^ 2 - 1) := by
      rw [R.N0sq, R.N1sq]
      have := mul_nonneg (mul_nonneg (sq_nonneg (1 - 2 * SmallCap.aq p.α p.t))
        (by linarith : (0 : ℝ) ≤ SmallCap.Xq p.α p.t)) (by linarith : (0 : ℝ) ≤ 1 / (1 - p.t) - 1)
      nlinarith [this]
    have hvw : |⟪p.scaledPole 0, p.scaledPole 1⟫| ≤ 1 +
        ((1 - SmallCap.aq p.α p.t) * SmallCap.aq p.α p.t * SmallCap.Xq p.α p.t +
          (1 / (1 - p.t) - 1)) := by
      rw [R.I01, abs_le]
      constructor <;> linarith
    exact abs_arcsin_inner_le R.N0_ge R.N1_ge hR0 hR2 hvw
  · exact absurd rfl hi
  · have hαX : 0 ≤ p.α ^ 2 * SmallCap.Xq p.α p.t := mul_nonneg (sq_nonneg _) (by linarith)
    have haX : 0 ≤ SmallCap.aq p.α p.t ^ 2 * SmallCap.Xq p.α p.t :=
      mul_nonneg (sq_nonneg _) (by linarith)
    have hR0 : 0 ≤ p.α * SmallCap.aq p.α p.t * SmallCap.Xq p.α p.t :=
      mul_nonneg (mul_nonneg R.adm.α_pos.le ha0) (by linarith)
    have hK := R.K_ge h
    have ht1 : 1 ≤ 1 / p.t := by rw [le_div_iff₀ R.t_pos]; linarith [R.t_le]
    have hR2 : (p.α * SmallCap.aq p.α p.t * SmallCap.Xq p.α p.t) ^ 2 ≤
        (‖p.scaledPole (hw h)‖ ^ 2 - 1) * (‖p.scaledPole 1‖ ^ 2 - 1) := by
      rw [R.Nhsq, R.N1sq]
      have hP : p.α ^ 2 * SmallCap.Xq p.α p.t ≤
          p.α ^ 2 * SmallCap.Xq p.α p.t + 1 / (p.t * p.z h ^ 2) - 1 := by linarith
      have hQ : SmallCap.aq p.α p.t ^ 2 * SmallCap.Xq p.α p.t ≤
          SmallCap.aq p.α p.t ^ 2 * SmallCap.Xq p.α p.t + 1 / (1 - p.t) - 1 := by linarith
      calc (p.α * SmallCap.aq p.α p.t * SmallCap.Xq p.α p.t) ^ 2 =
            (p.α ^ 2 * SmallCap.Xq p.α p.t) * (SmallCap.aq p.α p.t ^ 2 * SmallCap.Xq p.α p.t) := by
            ring
        _ ≤ _ := mul_le_mul hP hQ haX (hαX.trans hP)
    have hvw : |⟪p.scaledPole (hw h), p.scaledPole 1⟫| ≤
        1 + p.α * SmallCap.aq p.α p.t * SmallCap.Xq p.α p.t := by
      rw [R.Ih1, abs_neg, abs_of_nonneg hR0]
      linarith
    exact abs_arcsin_inner_le (R.Nh_ge h) R.N1_ge hR0 hR2 hvw

theorem N1sq_sub_one : ‖p.scaledPole 1‖ ^ 2 - 1 = 4 * p.t / (p.C - 4 * p.t) := by
  have hD := R.Dq_ge'
  have ht1 : 1 - p.t ≠ 0 := by intro h; linarith [R.t_le]
  have hD0 : SmallCap.Dq p.α p.t ≠ 0 := by intro h; linarith
  rw [R.N1sq, SmallCap.a2X R.α_ge R.α_le R.t_pos R.t_le, R.C_sub]
  field_simp
  unfold SmallCap.Dq
  ring

theorem tan_U : tan (π / 2 - p.width 1) = 2 * p.s / √(p.C - 4 * p.t) := by
  have hN0 : 0 < ‖p.scaledPole 1‖ := by linarith [R.N1_gt]
  have hNne : ‖p.scaledPole 1‖ ≠ 0 := hN0.ne'
  have hsin : sin (p.width 1) = 1 / ‖p.scaledPole 1‖ := SmallCap.sin_width p R.N1_ge
  have hsinpos : 0 < sin (p.width 1) := by rw [hsin]; positivity
  have hcos0 : 0 ≤ cos (p.width 1) :=
    cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos, SmallCap.width_nonneg p 1], SmallCap.width_le p 1⟩
  have hD : 0 < p.C - 4 * p.t := by rw [R.C_sub]; linarith [R.Dq_ge']
  have hs := R.s_pos
  rw [tan_eq_sin_div_cos, sin_pi_div_two_sub, cos_pi_div_two_sub]
  apply (pow_left_inj₀ (div_nonneg hcos0 hsinpos.le)
    (div_nonneg (by linarith) (Real.sqrt_nonneg _)) two_ne_zero).mp
  rw [div_pow, div_pow, cos_sq', hsin, mul_pow, Real.sq_sqrt hD.le, R.ssq]
  have h1 : (1 - (1 / ‖p.scaledPole 1‖) ^ 2) / (1 / ‖p.scaledPole 1‖) ^ 2 =
      ‖p.scaledPole 1‖ ^ 2 - 1 := by
    field_simp
  rw [h1, N1sq_sub_one R]
  ring

theorem U_eq : π / 2 - p.width 1 = arctan (2 * p.s / √(p.C - 4 * p.t)) := by
  rw [← tan_U R, arctan_tan (by linarith [R.U_pos, pi_pos])
    (by linarith [Params.width_pos R.adm 1])]

theorem U_lt : π / 2 - p.width 1 < 2 * p.s := by
  rw [U_eq R]
  have hs := R.s_pos
  have hD : 1 < √(p.C - 4 * p.t) := by
    rw [Real.lt_sqrt (by norm_num), R.C_sub]; nlinarith [R.Dq_ge']
  calc arctan (2 * p.s / √(p.C - 4 * p.t)) < 2 * p.s / √(p.C - 4 * p.t) :=
        arctan_lt_self (div_pos (by linarith) (by linarith))
    _ < 2 * p.s := div_lt_self (by linarith) hD

/-- `5 α² X ≤ 2 / (t z_h²)`. -/
theorem five_αX (h : Fin 3) :
    5 * (p.α ^ 2 * SmallCap.Xq p.α p.t) ≤ 2 * (1 / (p.t * p.z h ^ 2)) := by
  have hM := SmallCap.tαX_le R.α_ge R.α_le R.t_pos R.t_le
  have ht := R.t_pos
  have hKt := R.K_ge h
  have : 5 * (p.α ^ 2 * SmallCap.Xq p.α p.t) ≤ 2 * (1 / p.t) := by
    rw [show 2 * (1 / p.t) = 2 / p.t by ring, le_div_iff₀ ht]
    linarith
  linarith

/-- The horizontal unit pole has `𝓥`-part at least `5/7` in square. -/
theorem pole_hw_vert (h : Fin 3) : 5 / 7 ≤ p.pole (hw h) 2 ^ 2 + p.pole (hw h) 3 ^ 2 := by
  have hn := FamilyFacts.norm_sq_vec4 (p.pole (hw h))
  rw [pole_norm R] at hn
  have h0 : p.pole (hw h) 0 = ‖p.scaledPole (hw h)‖⁻¹ * (-(p.α * p.H0)) := by
    rw [pole_apply, SmallCap.sph p h]
    rfl
  have h1 : p.pole (hw h) 1 = 0 := by
    rw [pole_apply, show p.scaledPole (hw h) 1 = 0 by rw [SmallCap.sph p h]; rfl, mul_zero]
  have hN := R.Nh_ge h
  have hNsq := R.Nhsq h
  have h52 := five_αX R h
  have hu0 : p.pole (hw h) 0 ^ 2 ≤ 2 / 7 := by
    rw [h0, mul_pow, inv_pow, neg_sq, mul_pow, R.H0sq,
      inv_mul_le_iff₀ (pow_pos (by linarith) 2), hNsq]
    linarith
  rw [h1] at hn
  nlinarith

/-- `|f₁ · f_h| ≤ √(2/7)` (Section 3.4). -/
theorem f_inner_le (h : Fin 3) :
    |⟪SmallCap.ff p.pole 0, SmallCap.ff p.pole (hw h)⟫| ≤ √(2 / 7) := by
  have hl0 := ll_pos R (i := 0) (by decide)
  have hlh := ll_pos R (hw_ne_one h)
  have hn0 := SmallCap.norm_ff hl0
  have hnh := SmallCap.norm_ff hlh
  have hf02 : SmallCap.ff p.pole 0 2 = 0 := by
    rw [ff_apply, Params.pole_zero_two, Params.pole_one_two]; ring
  have hf03 : SmallCap.ff p.pole 0 3 = 0 := by
    rw [ff_apply, Params.pole_zero_three, Params.pole_one_three]; ring
  have hfh2 : SmallCap.ff p.pole (hw h) 2 = (SmallCap.ll p.pole (hw h))⁻¹ * p.pole (hw h) 2 := by
    rw [ff_apply, Params.pole_one_two]; ring
  have hfh3 : SmallCap.ff p.pole (hw h) 3 = (SmallCap.ll p.pole (hw h))⁻¹ * p.pole (hw h) 3 := by
    rw [ff_apply, Params.pole_one_three]; ring
  have hs0 := FamilyFacts.norm_sq_vec4 (SmallCap.ff p.pole 0)
  rw [hn0, hf02, hf03] at hs0
  have hsh := FamilyFacts.norm_sq_vec4 (SmallCap.ff p.pole (hw h))
  rw [hnh] at hsh
  have hinner := FamilyFacts.inner_vec4 (SmallCap.ff p.pole 0) (SmallCap.ff p.pole (hw h))
  rw [hf02, hf03] at hinner
  have hℓsq := SmallCap.ll_sq (pole_norm R) (hw h)
  have hℓ1 : SmallCap.ll p.pole (hw h) ≤ 1 := by
    nlinarith [sq_nonneg (SmallCap.gg p.pole (hw h))]
  have hinv : 1 ≤ (SmallCap.ll p.pole (hw h))⁻¹ := (one_le_inv₀ hlh).mpr hℓ1
  have hinv2 : 1 ≤ (SmallCap.ll p.pole (hw h))⁻¹ ^ 2 := by nlinarith
  have hvert : 5 / 7 ≤ SmallCap.ff p.pole (hw h) 2 ^ 2 + SmallCap.ff p.pole (hw h) 3 ^ 2 := by
    rw [hfh2, hfh3, mul_pow, mul_pow, ← mul_add]
    have := mul_le_mul hinv2 (pole_hw_vert R h) (by norm_num) (by positivity)
    linarith
  apply Real.abs_le_sqrt
  rw [hinner]
  set a := SmallCap.ff p.pole 0 0
  set b := SmallCap.ff p.pole 0 1
  set c := SmallCap.ff p.pole (hw h) 0
  set d := SmallCap.ff p.pole (hw h) 1
  have hab : a ^ 2 + b ^ 2 = 1 := by linarith
  have e : (a * c + b * d) ^ 2 + (a * d - b * c) ^ 2 = (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
    ring
  rw [hab, one_mul] at e
  nlinarith [sq_nonneg (a * d - b * c)]

end Regime

/-- **`cov_cap`** (Section 3.4, the printed estimates). -/
theorem cov_cap_proved (p : Params) (hp : p.Admissible) (hα : 1 / 10 ≤ p.α) (hα' : p.α ≤ 7 / 20)
    (ht : p.t ≤ 1 / 1600) :
    let U := π / 2 - p.width 1
    let g : Fin 5 → ℝ := fun i => ⟪p.pole i, p.pole 1⟫
    let tp : Fin 5 → Vec 4 := fun i => p.pole i - g i • p.pole 1
    let ℓ : Fin 5 → ℝ := fun i => ‖tp i‖
    let f : Fin 5 → Vec 4 := fun i => (ℓ i)⁻¹ • tp i
    let w : Fin 5 → ℝ := fun i => (sin (p.width i) + |g i| * (1 - cos U) / 2) / ℓ i
    let M := p.t * (p.α * p.H0) ^ 2
    p.t ≤ p.tj ∧ 111 / 100 ≤ p.C ∧ U = arctan (2 * p.s / √(p.C - 4 * p.t)) ∧ U < 2 * p.s ∧
    2 * p.s ≤ 1 / 20 ∧
    (∑ i, p.width i < π / 2 → ∑ i ∈ Finset.univ.erase 1, p.width i < U) ∧
    (∀ i, i ≠ 1 → |arcsin (g i)| ≤ U + p.width i ∧ 0 < ℓ i) ∧
    (∑ i, p.width i < π / 2 → ∀ i, i ≠ 1 → U + p.width i < 2 * U) ∧
    (∑ i, p.width i < π / 2 →
      U - sin U + ∑ i ∈ Finset.univ.erase 1, (w i - p.width i) ≤
        U ^ 3 / 6 + U * (1 / cos (2 * U) - 1) + 2 * tan (2 * U) * (1 - cos U)) ∧
    U ^ 3 / 6 + U * (1 / cos (2 * U) - 1) + 2 * tan (2 * U) * (1 - cos U) < 5 * U ^ 3 ∧
    M ≤ p.e / 2 ∧ p.e / 2 ≤ 2 / 5 ∧
    p.t * ‖p.scaledPole 0‖ ^ 2 ≤ M / p.α ^ 2 + p.t / (1 - p.t) ∧
    M / p.α ^ 2 + p.t / (1 - p.t) < 41 ∧ 15 / 100 * p.s < sin (p.width 0) ∧
    (∃ h, 1 / 2 ≤ p.z h) ∧
    (∀ h, 1 / 2 ≤ p.z h → p.s / (2 * √(14 / 10)) ≤ sin (p.width (hw h))) ∧
    15 / 100 * p.s < p.s / (2 * √(14 / 10)) ∧
    f 0 2 = 0 ∧ f 0 3 = 0 ∧
    (∀ h, 1 / √(14 / 10) ≤ √(p.pole (hw h) 2 ^ 2 + p.pole (hw h) 3 ^ 2)) ∧
    (∀ h, |⟪f 0, f (hw h)⟫| ≤ √(2 / 7)) ∧ √(2 / 7) < (54 / 100 : ℝ) ∧
    (∀ h, 1 / 2 ≤ p.z h → 69 / 1000 * p.s <
      min (sin (p.width 0)) (sin (p.width (hw h))) * (1 - |⟪f 0, f (hw h)⟫|)) ∧
    10 * U ^ 3 < 80 * p.s ^ 3 ∧ 80 * p.s ^ 3 ≤ 5 / 100 * p.s := by
  intro U g tp ℓ f w M
  have R : SmallCap.Regime p := ⟨hp, hα, hα', ht⟩
  have hs := R.s_pos
  have hα0 : p.α ≠ 0 := R.adm.α_pos.ne'
  have hX := SmallCap.X_ge R.α_ge R.α_le R.t_pos R.t_le
  -- the cap radius
  have hUpos : 0 < U := R.U_pos
  have c3 : U = arctan (2 * p.s / √(p.C - 4 * p.t)) := U_eq R
  have c4 : U < 2 * p.s := U_lt R
  have c5 : 2 * p.s ≤ 1 / 20 := by linarith [R.s_le]
  have hU20 : U ≤ 1 / 20 := by linarith
  have c2 : 111 / 100 ≤ p.C := by
    show 111 / 100 ≤ p.e * (4 - p.e)
    rw [show p.e = 1 - 2 * p.α from rfl]
    nlinarith [SmallCap.α_sq_le R.α_ge R.α_le R.t_pos R.t_le]
  -- the four other half-widths
  have hsplit : ∑ i, p.width i = p.width 1 + ∑ i ∈ Finset.univ.erase 1, p.width i :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ 1)).symm
  have c6 : ∑ i, p.width i < π / 2 → ∑ i ∈ Finset.univ.erase 1, p.width i < U := by
    intro hB
    show _ < π / 2 - p.width 1
    linarith
  have c7 : ∀ i, i ≠ 1 → |arcsin (g i)| ≤ U + p.width i ∧ 0 < ℓ i :=
    fun i hi => ⟨arcsin_g_le R hi, ll_pos R hi⟩
  have c8 : ∑ i, p.width i < π / 2 → ∀ i, i ≠ 1 → U + p.width i < 2 * U := by
    intro hB i hi
    have h1 := c6 hB
    have h2 : p.width i ≤ ∑ j ∈ Finset.univ.erase 1, p.width j :=
      Finset.single_le_sum (fun j _ => SmallCap.width_nonneg p j)
        (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
    linarith
  -- the budget
  have hc2U : 0 < cos (2 * U) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [two_le_pi]⟩
  have hcard : (Finset.univ.erase (1 : Fin 5)).card = 4 := by decide
  have c9 : ∑ i, p.width i < π / 2 →
      U - sin U + ∑ i ∈ Finset.univ.erase 1, (w i - p.width i) ≤
        U ^ 3 / 6 + U * (1 / cos (2 * U) - 1) + 2 * tan (2 * U) * (1 - cos U) := by
    intro hB
    have hterm : ∀ i ∈ Finset.univ.erase (1 : Fin 5), w i - p.width i ≤
        p.width i * (1 / cos (2 * U) - 1) + tan (2 * U) * (1 - cos U) / 2 := by
      intro i hi
      have hi1 : i ≠ 1 := Finset.ne_of_mem_erase hi
      have h2U : |arcsin (g i)| ≤ 2 * U := (arcsin_g_le R hi1).trans (c8 hB i hi1).le
      have hg1 : |g i| ≤ 1 := by
        have := abs_real_inner_le_norm (p.pole i) (p.pole 1)
        rwa [pole_norm R i, pole_norm R 1, one_mul] at this
      have hgs := abs_le_sin_of_abs_arcsin_le hg1 (by linarith [two_le_pi]) h2U
      exact plank_excess (sin_nonneg_of_nonneg_of_le_pi (SmallCap.width_nonneg p i)
          (by linarith [SmallCap.width_le p i, pi_pos])) (sin_le (SmallCap.width_nonneg p i)) hgs
        (SmallCap.ll_nonneg p.pole i) (SmallCap.ll_sq (pole_norm R) i) hc2U
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, hcard, nsmul_eq_mul] at hsum
    push_cast at hsum
    have hsec : 0 ≤ 1 / cos (2 * U) - 1 := by
      rw [sub_nonneg, le_div_iff₀ hc2U, one_mul]; exact cos_le_one _
    have h1 := mul_le_mul_of_nonneg_right (c6 hB).le hsec
    have h2 := sin_ge_sub_cube hUpos.le
    linarith
  have c10 : U ^ 3 / 6 + U * (1 / cos (2 * U) - 1) + 2 * tan (2 * U) * (1 - cos U) < 5 * U ^ 3 :=
    cubic_budget hUpos hU20
  -- `M`, `|v₁|` and the two chosen walls
  have c11 : M ≤ p.e / 2 := by
    show p.t * (p.α * p.H0) ^ 2 ≤ p.e / 2
    rw [mul_pow, R.H0sq, SmallCap.tαX R.α_ge R.α_le R.t_pos R.t_le,
      div_le_iff₀ (by linarith [R.Dq_ge'] : (0 : ℝ) < SmallCap.Dq p.α p.t)]
    unfold SmallCap.Dq
    rw [show p.e = 1 - 2 * p.α from rfl]
    have he : 3 / 10 ≤ 1 - 2 * p.α := by linarith
    have h12 := mul_le_mul he (show (12 / 10 : ℝ) ≤ 1 + 2 * p.α by linarith) (by norm_num)
      (by linarith)
    have het : 0 ≤ (1 - 2 * p.α) * p.t := mul_nonneg (by linarith) R.t_pos.le
    have hk : 0 ≤ (1 - 2 * p.α) * ((1 - 2 * p.α) * (1 + 2 * p.α) / 2 - 2 * p.t +
        (1 - 2 * p.α) * p.t) := mul_nonneg (by linarith) (by linarith)
    nlinarith [hk]
  have c12 : p.e / 2 ≤ 2 / 5 := by
    show (1 - 2 * p.α) / 2 ≤ 2 / 5
    linarith
  have hMα : M / p.α ^ 2 = p.t * SmallCap.Xq p.α p.t := by
    show p.t * (p.α * p.H0) ^ 2 / p.α ^ 2 = _
    rw [mul_pow, R.H0sq]
    field_simp
  have c13 : p.t * ‖p.scaledPole 0‖ ^ 2 ≤ M / p.α ^ 2 + p.t / (1 - p.t) := by
    rw [hMα, R.N0sq, mul_add, mul_one_div]
    have ha0 := SmallCap.aq_nonneg R.α_ge R.α_le R.t_pos R.t_le
    have ha1 := SmallCap.aq_le R.α_ge R.α_le R.t_pos R.t_le
    have h1 : (1 - SmallCap.aq p.α p.t) ^ 2 ≤ 1 := by nlinarith
    have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ SmallCap.Xq p.α p.t)
    have h3 := mul_le_mul_of_nonneg_left h2 R.t_pos.le
    linarith
  have c14 : M / p.α ^ 2 + p.t / (1 - p.t) < 41 := by
    rw [hMα]
    have h1 := SmallCap.tX_le R.α_ge R.α_le R.t_pos R.t_le
    have h2 : p.t / (1 - p.t) < 1 := by
      rw [div_lt_one (by linarith [R.t_le])]; linarith [R.t_le]
    linarith
  have c15 : 15 / 100 * p.s < sin (p.width 0) := by
    have hN := R.N0_ge
    rw [SmallCap.sin_width p hN, lt_div_iff₀ (by linarith)]
    have hsq : (p.s * ‖p.scaledPole 0‖) ^ 2 < 41 := by
      rw [mul_pow, R.ssq]; linarith
    have hpos : 0 ≤ p.s * ‖p.scaledPole 0‖ := mul_nonneg hs.le (norm_nonneg _)
    have hlt : p.s * ‖p.scaledPole 0‖ < 13 / 2 := by nlinarith
    nlinarith
  have c16 : ∃ h, 1 / 2 ≤ p.z h := SmallCap.exists_wide p hp
  have c17 : ∀ h, 1 / 2 ≤ p.z h → p.s / (2 * √(14 / 10)) ≤ sin (p.width (hw h)) := by
    intro h hz
    have hN := R.Nh_ge h
    rw [SmallCap.sin_width p hN, div_le_div_iff₀ (by positivity) (by linarith), one_mul]
    have hb : p.t * ‖p.scaledPole (hw h)‖ ^ 2 ≤ 22 / 5 := by
      rw [R.Nhsq]
      have hM := SmallCap.tαX_le R.α_ge R.α_le R.t_pos R.t_le
      have ht0 := R.t_pos
      have hzp := R.z_pos h
      have h1 : p.t * (1 / (p.t * p.z h ^ 2)) = 1 / p.z h ^ 2 := by
        rw [one_div, one_div, mul_inv, ← mul_assoc, mul_inv_cancel₀ ht0.ne', one_mul]
      have h2 : 1 / p.z h ^ 2 ≤ 4 := by
        rw [div_le_iff₀ (pow_pos hzp 2)]; nlinarith
      rw [mul_add, h1]
      linarith
    apply (pow_le_pow_iff_left₀ (mul_nonneg hs.le (norm_nonneg _)) (by positivity)
      two_ne_zero).mp
    rw [mul_pow, mul_pow, R.ssq, Real.sq_sqrt (by norm_num)]
    linarith
  have c18 : 15 / 100 * p.s < p.s / (2 * √(14 / 10)) := by
    have hr : √(14 / 10 : ℝ) < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hr0 : 0 < √(14 / 10 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  -- the plank normals
  have c19 : f 0 2 = 0 := by
    show SmallCap.ff p.pole 0 2 = 0
    rw [ff_apply, Params.pole_zero_two, Params.pole_one_two]; ring
  have c20 : f 0 3 = 0 := by
    show SmallCap.ff p.pole 0 3 = 0
    rw [ff_apply, Params.pole_zero_three, Params.pole_one_three]; ring
  have c21 : ∀ h, 1 / √(14 / 10) ≤ √(p.pole (hw h) 2 ^ 2 + p.pole (hw h) 3 ^ 2) := by
    intro h
    apply Real.le_sqrt_of_sq_le
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    linarith [pole_hw_vert R h]
  have c22 : ∀ h, |⟪f 0, f (hw h)⟫| ≤ √(2 / 7) := fun h => f_inner_le R h
  have c23 : √(2 / 7) < (54 / 100 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have c24 : ∀ h, 1 / 2 ≤ p.z h → 69 / 1000 * p.s <
      min (sin (p.width 0)) (sin (p.width (hw h))) * (1 - |⟪f 0, f (hw h)⟫|) := by
    intro h hz
    have hm : 15 / 100 * p.s < min (sin (p.width 0)) (sin (p.width (hw h))) :=
      lt_min c15 (c18.trans_le (c17 h hz))
    have hF : 46 / 100 < 1 - |⟪f 0, f (hw h)⟫| := by linarith [c22 h]
    calc 69 / 1000 * p.s = (15 / 100 * p.s) * (46 / 100) := by ring
      _ < _ := mul_lt_mul'' hm hF (by linarith) (by norm_num)
  have c25 : 10 * U ^ 3 < 80 * p.s ^ 3 := by
    have := pow_lt_pow_left₀ c4 hUpos.le (by norm_num : (3 : ℕ) ≠ 0)
    have e : (2 * p.s) ^ 3 = 8 * p.s ^ 3 := by ring
    linarith
  have c26 : 80 * p.s ^ 3 ≤ 5 / 100 * p.s := by
    have e : p.s ^ 3 = p.s * p.t := by rw [← R.ssq]; ring
    rw [e]
    have := mul_le_mul_of_nonneg_left R.t_le hs.le
    linarith
  refine ⟨R.clipped, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, ?_⟩
  refine ⟨c15, c16, c17, c18, c19, c20, ?_⟩
  exact ⟨c21, c22, c23, c24, c25, c26⟩

end FiveZones.Coverage.Cap
