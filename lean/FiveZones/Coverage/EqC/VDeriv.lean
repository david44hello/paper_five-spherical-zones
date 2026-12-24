/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-! # Coverage EqC: the derivative ratios of `I` and `V` (Sections 4.3 and 4.4)

At `b = 1`, `V = 1/√(t(2 - t))` and `I = (1 - t)/(2 - t)`; their `t`-derivatives are
`-1/(2 - t)²` and `-(1 - t)/(q √q)` with `q = t(2 - t)`, with ratio `t^{3/2}/((1 - t)√(2 - t))`.
At fixed `t`, `I' = (1 + E - b²)/N²`, `V' = (2b/N²)/(2√R)/√t` with `R = (b² + E)/N`, so
`dI/dV = t V (1 + E - b²)/b`, which is at most `√t` because `(x + E)(1 + E - x)² ≤ x(x + 1 + E)`
for `x = b² ≥ 1`. -/

@[expose] public section
noncomputable section
namespace FiveZones
namespace Coverage
namespace EqC

open Real Set

theorem hasDerivAt_Ib (E b : ℝ) (hN : b ^ 2 + 1 + E ≠ 0) :
    HasDerivAt (fun b => b / (b ^ 2 + 1 + E)) ((1 + E - b ^ 2) / (b ^ 2 + 1 + E) ^ 2) b := by
  have h1 : HasDerivAt (fun b : ℝ => b ^ 2 + 1 + E) (2 * b) b :=
    (((hasDerivAt_pow 2 b).add_const 1).add_const E).congr_deriv (by norm_num)
  have h := (hasDerivAt_id' b).div h1 hN
  exact h.congr_deriv (by ring)

theorem hasDerivAt_Vb (E t b : ℝ) (hN : 0 < b ^ 2 + 1 + E) (hR : 0 < b ^ 2 + E) :
    HasDerivAt (fun b => √((b ^ 2 + E) / (b ^ 2 + 1 + E)) / √t)
      (2 * b / (b ^ 2 + 1 + E) ^ 2 / (2 * √((b ^ 2 + E) / (b ^ 2 + 1 + E))) / √t) b := by
  have h0 : HasDerivAt (fun b : ℝ => b ^ 2 + E) (2 * b) b :=
    ((hasDerivAt_pow 2 b).add_const E).congr_deriv (by norm_num)
  have h1 : HasDerivAt (fun b : ℝ => b ^ 2 + 1 + E) (2 * b) b :=
    (((hasDerivAt_pow 2 b).add_const 1).add_const E).congr_deriv (by norm_num)
  have hRd : HasDerivAt (fun b : ℝ => (b ^ 2 + E) / (b ^ 2 + 1 + E))
      (2 * b / (b ^ 2 + 1 + E) ^ 2) b :=
    (h0.div h1 hN.ne').congr_deriv (by field_simp; ring)
  exact (hRd.sqrt (div_pos hR hN).ne').div_const _

/-- `(x + E)(1 + E - x)² ≤ x (x + 1 + E)` for `x ≥ 1`, `0 ≤ E ≤ 13/12`, `x < 1 + E`. -/
theorem ratio_poly {x E : ℝ} (hx : 1 ≤ x) (hE0 : 0 ≤ E) (hE : E ≤ 13 / 12) (hF : 0 < 1 + E - x) :
    (x + E) * (1 + E - x) ^ 2 ≤ x * (x + 1 + E) := by
  have e : (1 + E) * E ^ 2 - (x + E) * (1 + E - x) ^ 2 =
      (x - 1) * ((1 + E) ^ 2 - (1 + E) + x * (1 + E - x)) := by ring
  have h1 : 0 ≤ (x - 1) * ((1 + E) ^ 2 - (1 + E) + x * (1 + E - x)) := by
    apply mul_nonneg (by linarith)
    have : 0 ≤ x * (1 + E - x) := by positivity
    nlinarith
  have h2 : (1 + E) * E ^ 2 ≤ 2 + E := by nlinarith [mul_nonneg hE0 hE0]
  have h3 : 2 + E ≤ x * (x + 1 + E) := by nlinarith
  linarith

theorem t_div_sqrt (t x : ℝ) : t * (x / √t) = √t * x := by
  rw [mul_div_assoc', mul_div_right_comm, Real.div_sqrt]

theorem hasDerivAt_It (t : ℝ) (ht : 2 - t ≠ 0) :
    HasDerivAt (fun t => (1 - t) / (2 - t)) (-1 / (2 - t) ^ 2) t := by
  have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) t := (hasDerivAt_id' t).const_sub 1
  have h2 : HasDerivAt (fun t : ℝ => 2 - t) (-1) t := (hasDerivAt_id' t).const_sub 2
  exact (h1.div h2 ht).congr_deriv (by ring)

theorem hasDerivAt_Vt (t : ℝ) (hq : 0 < t * (2 - t)) :
    HasDerivAt (fun t => 1 / √(t * (2 - t))) (-(1 - t) / (t * (2 - t) * √(t * (2 - t)))) t := by
  have h1 : HasDerivAt (fun t : ℝ => t * (2 - t)) (2 - 2 * t) t :=
    ((hasDerivAt_id' t).mul ((hasDerivAt_id' t).const_sub 2)).congr_deriv (by ring)
  have hs : 0 < √(t * (2 - t)) := Real.sqrt_pos.2 hq
  have h3 := (hasDerivAt_const t (1 : ℝ)).div (h1.sqrt hq.ne') hs.ne'
  refine h3.congr_deriv ?_
  rw [Real.sq_sqrt hq.le]
  field_simp
  ring

/-- The first block: `t ∈ [2/5, 13/25]`, the values at `b = 1` and the `b`-derivative ratio. -/
theorem V_block {t : ℝ} (ht : t ∈ Icc (2 / 5 : ℝ) (13 / 25)) :
    let E := t / (1 - t)
    let I : ℝ → ℝ := fun b => b / (b ^ 2 + 1 + E)
    let V : ℝ → ℝ := fun b => √((b ^ 2 + E) / (b ^ 2 + 1 + E)) / √t
    V 1 = 1 / √(t * (2 - t)) ∧ I 1 = (1 - t) / (2 - t) ∧
    ∀ b, 1 ≤ b → deriv I b / deriv V b = t * V b * (1 + E - b ^ 2) / b ∧
      t * V b * (1 + E - b ^ 2) / b ≤ √t := by
  intro E I V
  have ht0 : 0 < t := by linarith [ht.1]
  have ht1 : 0 < 1 - t := by linarith [ht.2]
  have ht1' : 1 - t ≠ 0 := ht1.ne'
  have ht2 : 2 - t ≠ 0 := by linarith [ht.2]
  have hEdef : E = t / (1 - t) := rfl
  have hE0 : 0 < E := div_pos ht0 ht1
  have hE1 : E ≤ 13 / 12 := by
    rw [hEdef, div_le_iff₀ ht1]; linarith [ht.2]
  refine ⟨?_, ?_, ?_⟩
  · show √((1 ^ 2 + E) / (1 ^ 2 + 1 + E)) / √t = 1 / √(t * (2 - t))
    have e : (1 ^ 2 + E) / (1 ^ 2 + 1 + E) = 1 / (2 - t) := by
      rw [hEdef]; field_simp; ring
    rw [e, Real.sqrt_mul ht0.le, one_div, Real.sqrt_inv]
    have : 0 < √t := Real.sqrt_pos.2 ht0
    have : 0 < √(2 - t) := Real.sqrt_pos.2 (by linarith [ht.2])
    field_simp
  · show 1 / (1 ^ 2 + 1 + E) = (1 - t) / (2 - t)
    rw [hEdef]; field_simp; ring
  · intro b hb
    have hb0 : 0 < b := by linarith
    have hN : 0 < b ^ 2 + 1 + E := by positivity
    have hR : 0 < b ^ 2 + E := by positivity
    have hst : 0 < √t := Real.sqrt_pos.2 ht0
    have hsR : 0 < √((b ^ 2 + E) / (b ^ 2 + 1 + E)) := Real.sqrt_pos.2 (div_pos hR hN)
    show deriv (fun b => b / (b ^ 2 + 1 + E)) b /
        deriv (fun b => √((b ^ 2 + E) / (b ^ 2 + 1 + E)) / √t) b =
        t * (√((b ^ 2 + E) / (b ^ 2 + 1 + E)) / √t) * (1 + E - b ^ 2) / b ∧
      t * (√((b ^ 2 + E) / (b ^ 2 + 1 + E)) / √t) * (1 + E - b ^ 2) / b ≤ √t
    rw [t_div_sqrt]
    refine ⟨?_, ?_⟩
    · rw [(hasDerivAt_Ib E b hN.ne').deriv, (hasDerivAt_Vb E t b hN hR).deriv]
      field_simp
    · set X := √((b ^ 2 + E) / (b ^ 2 + 1 + E)) with hX
      have hX2 : X ^ 2 = (b ^ 2 + E) / (b ^ 2 + 1 + E) := Real.sq_sqrt (div_pos hR hN).le
      have hkey : X * (1 + E - b ^ 2) ≤ b := by
        rcases le_or_gt (1 + E - b ^ 2) 0 with hF | hF
        · have : X * (1 + E - b ^ 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hsR.le hF
          linarith
        · apply le_of_pow_le_pow_left₀ two_ne_zero hb0.le
          rw [mul_pow, hX2, div_mul_eq_mul_div, div_le_iff₀ hN]
          have hb1 : 1 ≤ b ^ 2 := by nlinarith
          have := ratio_poly hb1 hE0.le hE1 hF
          nlinarith
      rw [div_le_iff₀ hb0]
      calc √t * X * (1 + E - b ^ 2) = √t * (X * (1 + E - b ^ 2)) := by ring
        _ ≤ √t * b := mul_le_mul_of_nonneg_left hkey hst.le

theorem It_Vt_ratio {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    deriv (fun t => (1 - t) / (2 - t)) t / deriv (fun t => 1 / √(t * (2 - t))) t =
      t * √t / ((1 - t) * √(2 - t)) := by
  have ht0 := ht.1
  have ht1 : 0 < 1 - t := by linarith [ht.2]
  have ht2 : 0 < 2 - t := by linarith [ht.2]
  have hq : 0 < t * (2 - t) := mul_pos ht0 ht2
  rw [(hasDerivAt_It t ht2.ne').deriv, (hasDerivAt_Vt t hq).deriv, Real.sqrt_mul ht0.le]
  have ha : 0 < √t := Real.sqrt_pos.2 ht0
  have hc : 0 < √(2 - t) := Real.sqrt_pos.2 ht2
  have hc2 : √(2 - t) ^ 2 = 2 - t := Real.sq_sqrt ht2.le
  set a := √t with hadef
  set c := √(2 - t) with hcdef
  rw [← hc2]
  have ha0 : a ≠ 0 := ha.ne'
  have hc0 : c ≠ 0 := hc.ne'
  have ht0' : t ≠ 0 := ht0.ne'
  have ht1' : 1 - t ≠ 0 := ht1.ne'
  field_simp

theorem ratio_lt {t : ℝ} (ht : t ∈ Icc (2 / 5 : ℝ) (1 / 2)) :
    t * √t / ((1 - t) * √(2 - t)) < 58 / 100 := by
  have ht0 : 0 < t := by linarith [ht.1]
  have ht1 : 0 < 1 - t := by linarith [ht.2]
  have ht2 : 0 < 2 - t := by linarith [ht.2]
  have hc : 0 < √(2 - t) := Real.sqrt_pos.2 ht2
  rw [div_lt_iff₀ (by positivity)]
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [mul_pow, Real.sq_sqrt ht0.le, mul_pow, mul_pow, Real.sq_sqrt ht2.le]
  have h1 : t ^ 2 * t ≤ 1 / 8 := by
    have : t ^ 3 ≤ (1 / 2) ^ 3 := pow_le_pow_left₀ ht0.le ht.2 3
    nlinarith
  have h2 : 1 / 4 ≤ (1 - t) ^ 2 := by nlinarith [ht.2]
  have h3 : 3 / 8 ≤ (1 - t) ^ 2 * (2 - t) := by nlinarith [ht.2]
  nlinarith

/-- Sections 4.3 and 4.4: the comparison of `I` and `V`. -/
theorem cov_eq43_V_proved :
    (∀ t ∈ Icc (2 / 5 : ℝ) (13 / 25),
      let E := t / (1 - t)
      let I : ℝ → ℝ := fun b => b / (b ^ 2 + 1 + E)
      let V : ℝ → ℝ := fun b => √((b ^ 2 + E) / (b ^ 2 + 1 + E)) / √t
      V 1 = 1 / √(t * (2 - t)) ∧ I 1 = (1 - t) / (2 - t) ∧
      ∀ b, 1 ≤ b → deriv I b / deriv V b = t * V b * (1 + E - b ^ 2) / b ∧
        t * V b * (1 + E - b ^ 2) / b ≤ √t) ∧
    1 / √((1 / 2 : ℝ) * (2 - 1 / 2)) = 2 / √3 ∧ (1 - (1 / 2 : ℝ)) / (2 - 1 / 2) = 1 / 3 ∧
    (∀ t ∈ Ioo (0 : ℝ) 1,
      deriv (fun t => (1 - t) / (2 - t)) t / deriv (fun t => 1 / √(t * (2 - t))) t =
        t * √t / ((1 - t) * √(2 - t))) ∧
    ∀ t ∈ Icc (2 / 5 : ℝ) (1 / 2), t * √t / ((1 - t) * √(2 - t)) < 58 / 100 := by
  refine ⟨fun t ht => V_block ht, ?_, by norm_num, fun t ht => It_Vt_ratio ht,
    fun t ht => ratio_lt ht⟩
  rw [show (1 / 2 : ℝ) * (2 - 1 / 2) = 3 / 2 ^ 2 by norm_num, Real.sqrt_div' 3 (by norm_num),
    Real.sqrt_sq (by norm_num)]
  have : 0 < √(3 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  field_simp

end EqC
end Coverage
end FiveZones
