/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Equal.Trig
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Data.Fin.VecNotation

/-! # Coverage EqD: the 32 comparisons on `[0, π/4]` (Section 4.4)

Nodes `θ_e = eπ/64`, `Y_e = .260 - .227 e/16`. With `3.14159 < π < 3.1416`, the cosine is
monotone and `cos ≤ cos₈`, `sin ≤ sin₅`, `cos₆ ≤ cos` on `[0, ∞)` (`Equal.Trig`), so the outward
substitutions bound `cos θ_e`, `sin θ_e` above and the denominator `cos θ_{i+1}` below. The 32
substituted comparisons are rational and checked by `norm_num`; monotonicity of the squares of
the (nonnegative) entries transfers them to the true comparisons. -/

@[expose] public section
noncomputable section
namespace FiveZones
namespace Coverage
namespace EqD

open Real Set Equal

def thE (m : Fin 17) : ℝ := (m : ℕ) * π / 64
def YE (m : Fin 17) : ℝ := 260 / 1000 - 227 / 1000 * (m : ℕ) / 16
def cUE (m : Fin 17) : ℝ :=
  let u : ℝ := (m : ℕ) * (314159 / 100000) / 64
  1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320
def sUE (m : Fin 17) : ℝ :=
  let u : ℝ := (m : ℕ) * (314160 / 100000) / 64
  u - u ^ 3 / 6 + u ^ 5 / 120
def cLE (m : Fin 17) : ℝ :=
  let u : ℝ := (m : ℕ) * (314160 / 100000) / 64
  1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720

theorem node_le (m : Fin 17) : ((m : ℕ) : ℝ) ≤ 16 := by
  have h : (m : ℕ) ≤ 16 := Nat.lt_succ_iff.mp m.isLt
  exact_mod_cast h

theorem YE_ge (m : Fin 17) : 33 / 1000 ≤ YE m := by
  unfold YE; have := node_le m; linarith

theorem taylor6_pos {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 79 / 100) :
    0 < 1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 := by
  have h2 : u ^ 2 ≤ 6241 / 10000 := by nlinarith
  have h4 : u ^ 4 ≤ 1 := by nlinarith [sq_nonneg (u ^ 2)]
  have h6 : u ^ 6 ≤ u ^ 2 := by
    have := mul_le_mul_of_nonneg_left h4 (sq_nonneg u)
    nlinarith
  nlinarith [pow_nonneg h0 4]

theorem cLE_pos (m : Fin 17) : 0 < cLE m := by
  unfold cLE
  have := node_le m
  have h0 : (0 : ℝ) ≤ (m : ℕ) := Nat.cast_nonneg _
  exact taylor6_pos (by positivity) (by linarith)

/-- The outward substitutions. -/
theorem bounds (e : Fin 17) : cos (thE e) ≤ cUE e ∧ sin (thE e) ≤ sUE e ∧ cLE e ≤ cos (thE e) := by
  have he := node_le e
  have he0 : (0 : ℝ) ≤ (e : ℕ) := Nat.cast_nonneg _
  have hp1 := pi_gt_d6
  have hp2 := pi_lt_d4
  simp only [thE, cUE, sUE, cLE]
  have hu0 : (0 : ℝ) ≤ (e : ℕ) * (314159 / 100000) / 64 := by positivity
  have hu0' : (0 : ℝ) ≤ (e : ℕ) * (314160 / 100000) / 64 := by positivity
  have hθ0 : (0 : ℝ) ≤ (e : ℕ) * π / 64 := by positivity
  have huθ : ((e : ℕ) : ℝ) * (314159 / 100000) / 64 ≤ (e : ℕ) * π / 64 := by
    have := mul_le_mul_of_nonneg_left (show (314159 / 100000 : ℝ) ≤ π by linarith) he0
    linarith
  have hθu : ((e : ℕ) : ℝ) * π / 64 ≤ (e : ℕ) * (314160 / 100000) / 64 := by
    have := mul_le_mul_of_nonneg_left (show π ≤ (314160 / 100000 : ℝ) by linarith) he0
    linarith
  have hu'π : ((e : ℕ) : ℝ) * (314160 / 100000) / 64 ≤ π / 2 := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · exact (cos_le_cos_of_nonneg_of_le_pi hu0 (by linarith) huθ).trans (cos_le8 hu0)
  · exact (sin_le_sin_of_le_of_le_pi_div_two (by linarith) hu'π hθu).trans (sin_le5 hu0')
  · exact (cos_ge6 hu0').trans (cos_le_cos_of_nonneg_of_le_pi hθ0 (by linarith) hθu)

/-- The 32 substituted (rational) comparisons. -/
theorem cmp_rat : ∀ i : Fin 16, ∀ e ∈ ({i.castSucc, i.succ} : Finset (Fin 17)),
    (668 / 1000 * (cUE e + 31 / 100000) + YE e) ^ 2 +
      ((4 / 3 + 477 / 1000 * YE i.castSucc) * (sUE e + 31 / 100000) + YE e / cLE i.succ) ^ 2 <
      (1153 / 1000 - 578 / 1000 * YE e) ^ 2 := by
  intro i e he
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl <;> fin_cases i <;>
    norm_num [cUE, sUE, cLE, YE, Fin.val_castSucc, Fin.val_succ]

/-- The 32 true comparisons. -/
theorem cmp_true : ∀ i : Fin 16, ∀ e ∈ ({i.castSucc, i.succ} : Finset (Fin 17)),
    (668 / 1000 * (cos (thE e) + 31 / 100000) + YE e) ^ 2 +
      ((4 / 3 + 477 / 1000 * YE i.castSucc) * (sin (thE e) + 31 / 100000) +
        YE e / cos (thE i.succ)) ^ 2 < (1153 / 1000 - 578 / 1000 * YE e) ^ 2 := by
  intro i e he
  have hr := cmp_rat i e he
  obtain ⟨c1, s1, -⟩ := bounds e
  obtain ⟨-, -, l1⟩ := bounds i.succ
  have hYe := YE_ge e
  have hYi := YE_ge i.castSucc
  have hcL := cLE_pos i.succ
  have hθ0 : (0 : ℝ) ≤ thE e := by unfold thE; positivity
  have hθ1 : thE e ≤ π / 2 := by
    unfold thE; have := node_le e; nlinarith [pi_pos]
  have hcos0 : 0 ≤ cos (thE e) :=
    cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [pi_pos]) hθ1
  have hsin0 : 0 ≤ sin (thE e) := sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [pi_pos])
  have hc1 : 0 < cos (thE i.succ) := hcL.trans_le l1
  have hP : 0 ≤ 668 / 1000 * (cos (thE e) + 31 / 100000) + YE e := by linarith
  have hP' : 668 / 1000 * (cos (thE e) + 31 / 100000) + YE e ≤
      668 / 1000 * (cUE e + 31 / 100000) + YE e := by linarith
  have hk : (0 : ℝ) ≤ 4 / 3 + 477 / 1000 * YE i.castSucc := by linarith
  have hT : 0 ≤ (4 / 3 + 477 / 1000 * YE i.castSucc) * (sin (thE e) + 31 / 100000) +
      YE e / cos (thE i.succ) :=
    add_nonneg (mul_nonneg hk (by linarith)) (div_nonneg (by linarith) hc1.le)
  have hT' : (4 / 3 + 477 / 1000 * YE i.castSucc) * (sin (thE e) + 31 / 100000) +
      YE e / cos (thE i.succ) ≤
      (4 / 3 + 477 / 1000 * YE i.castSucc) * (sUE e + 31 / 100000) + YE e / cLE i.succ := by
    have h1 : YE e / cos (thE i.succ) ≤ YE e / cLE i.succ :=
      div_le_div_of_nonneg_left (by linarith) hcL l1
    have h2 := mul_le_mul_of_nonneg_left (show sin (thE e) + 31 / 100000 ≤ sUE e + 31 / 100000
      by linarith) hk
    linarith
  have q1 := pow_le_pow_left₀ hP hP' 2
  have q2 := pow_le_pow_left₀ hT hT' 2
  linarith

theorem pi_allow : (π / 64) ^ 2 / 8 < 31 / 100000 := by
  have h1 := pi_lt_d4
  have h0 := pi_pos
  nlinarith

/-- **Section 4.4, the 32 comparisons.** -/
theorem cov_eq44_comparisons_proved :
    let θ : Fin 17 → ℝ := fun m => (m : ℕ) * π / 64
    let Y : Fin 17 → ℝ := fun m => 260 / 1000 - 227 / 1000 * (m : ℕ) / 16
    let cU : Fin 17 → ℝ := fun m =>
      let u : ℝ := (m : ℕ) * (314159 / 100000) / 64
      1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320
    let sU : Fin 17 → ℝ := fun m =>
      let u : ℝ := (m : ℕ) * (314160 / 100000) / 64
      u - u ^ 3 / 6 + u ^ 5 / 120
    let cL : Fin 17 → ℝ := fun m =>
      let u : ℝ := (m : ℕ) * (314160 / 100000) / 64
      1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720
    (∀ i : Fin 16, ∀ e ∈ ({i.castSucc, i.succ} : Finset (Fin 17)),
      (668 / 1000 * (cos (θ e) + 31 / 100000) + Y e) ^ 2 +
        ((4 / 3 + 477 / 1000 * Y i.castSucc) * (sin (θ e) + 31 / 100000) +
          Y e / cos (θ i.succ)) ^ 2 < (1153 / 1000 - 578 / 1000 * Y e) ^ 2) ∧
    (π / 64) ^ 2 / 8 < 31 / 100000 ∧
    (∀ e : Fin 17, cos (θ e) ≤ cU e ∧ sin (θ e) ≤ sU e ∧ cL e ≤ cos (θ e)) ∧
    (∀ i : Fin 16, ∀ e ∈ ({i.castSucc, i.succ} : Finset (Fin 17)),
      (668 / 1000 * (cU e + 31 / 100000) + Y e) ^ 2 +
        ((4 / 3 + 477 / 1000 * Y i.castSucc) * (sU e + 31 / 100000) +
          Y e / cL i.succ) ^ 2 < (1153 / 1000 - 578 / 1000 * Y e) ^ 2) := by
  intro θ Y cU sU cL
  exact ⟨cmp_true, pi_allow, bounds, cmp_rat⟩

end EqD
end Coverage
end FiveZones
