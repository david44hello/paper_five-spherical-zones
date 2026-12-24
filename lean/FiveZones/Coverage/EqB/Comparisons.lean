/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Equal.Trig
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! # Section 4.2, (S2) below `π/4`: nodes, interpolation, the 24 comparisons

`cov_eq42_comparisons_proved`. The node bounds come from the alternating Taylor bounds of
`Equal/Trig.lean` with `3.141592 < π < 3.141593` (and `sin (π/4) = cos (π/4) = √2/2`). The
interpolation bound uses the convexity of `f x + x²/2` for `f = sin, cos` (second derivative
`1 - f ≥ 0`): on `[a, a + w]` the gap to the chord is at most `λ(1-λ)w²/2 ≤ w²/8`. The 24
comparisons replace each square root by a rational upper bound (a multiple of `.001`, as in the
paper) and are then exact rational inequalities. -/

@[expose] public section
noncomputable section
namespace FiveZones.Coverage.EqB

open Real Set

/-! ### Square-root bounds -/

theorem sqrt_le_of {x q : ℝ} (hq : 0 ≤ q) (h : x ≤ q ^ 2) : √x ≤ q :=
  (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq hq)

theorem le_sqrt_of {x q : ℝ} (hq : 0 ≤ q) (h : q ^ 2 ≤ x) : q ≤ √x :=
  (Real.sqrt_sq hq).symm.trans_le (Real.sqrt_le_sqrt h)

theorem sqrt_lt_of {x q : ℝ} (hq : 0 < q) (h : x < q ^ 2) : √x < q :=
  (Real.sqrt_lt' hq).mpr h

/-! ### Termwise Taylor bounds on an interval of nonnegative reals -/

theorem sin_le_of_mem {x xlo xhi : ℝ} (h0 : 0 ≤ xlo) (h1 : xlo ≤ x) (h2 : x ≤ xhi) :
    sin x ≤ xhi - xlo ^ 3 / 6 + xhi ^ 5 / 120 := by
  have hx : 0 ≤ x := h0.trans h1
  have := Equal.sin_le5 hx
  have a3 : xlo ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ h0 h1 3
  have a5 : x ^ 5 ≤ xhi ^ 5 := pow_le_pow_left₀ hx h2 5
  linarith

theorem cos_le_of_mem {x xlo xhi : ℝ} (h0 : 0 ≤ xlo) (h1 : xlo ≤ x) (h2 : x ≤ xhi) :
    cos x ≤ 1 - xlo ^ 2 / 2 + xhi ^ 4 / 24 - xlo ^ 6 / 720 + xhi ^ 8 / 40320 := by
  have hx : 0 ≤ x := h0.trans h1
  have := Equal.cos_le8 hx
  have a2 : xlo ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ h0 h1 2
  have a4 : x ^ 4 ≤ xhi ^ 4 := pow_le_pow_left₀ hx h2 4
  have a6 : xlo ^ 6 ≤ x ^ 6 := pow_le_pow_left₀ h0 h1 6
  have a8 : x ^ 8 ≤ xhi ^ 8 := pow_le_pow_left₀ hx h2 8
  linarith

theorem cos_ge_of_mem {x xlo xhi : ℝ} (h0 : 0 ≤ xlo) (h1 : xlo ≤ x) (h2 : x ≤ xhi) :
    1 - xhi ^ 2 / 2 + xlo ^ 4 / 24 - xhi ^ 6 / 720 ≤ cos x := by
  have hx : 0 ≤ x := h0.trans h1
  have := Equal.cos_ge6 hx
  have a2 : x ^ 2 ≤ xhi ^ 2 := pow_le_pow_left₀ hx h2 2
  have a4 : xlo ^ 4 ≤ x ^ 4 := pow_le_pow_left₀ h0 h1 4
  have a6 : x ^ 6 ≤ xhi ^ 6 := pow_le_pow_left₀ hx h2 6
  linarith

/-- `k π / 16` lies between `k · 3.141592/16` and `k · 3.141593/16`. -/
theorem node_mem (k : ℕ) :
    (k : ℝ) * (3141592 / 1000000) / 16 ≤ (k : ℝ) * π / 16 ∧
      (k : ℝ) * π / 16 ≤ (k : ℝ) * (3141593 / 1000000) / 16 := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  constructor
  · have := mul_le_mul_of_nonneg_left (show (3141592 / 1000000 : ℝ) ≤ π by norm_num at h1 ⊢; linarith) hk
    linarith
  · have := mul_le_mul_of_nonneg_left (show π ≤ (3141593 / 1000000 : ℝ) by norm_num at h2 ⊢; linarith) hk
    linarith

/-! ### The five nodes -/

theorem node0 : sin (((0 : ℕ) : ℝ) * π / 16) ≤ 0 ∧ cos (((0 : ℕ) : ℝ) * π / 16) ≤ 1 ∧
    (1 : ℝ) ≤ cos (((0 : ℕ) : ℝ) * π / 16) := by
  simp

theorem node1 : sin (((1 : ℕ) : ℝ) * π / 16) ≤ 19510 / 100000 ∧
    cos (((1 : ℕ) : ℝ) * π / 16) ≤ 98079 / 100000 ∧
    (98078 / 100000 : ℝ) ≤ cos (((1 : ℕ) : ℝ) * π / 16) := by
  obtain ⟨h1, h2⟩ := node_mem 1
  have h0 : (0 : ℝ) ≤ ((1 : ℕ) : ℝ) * (3141592 / 1000000) / 16 := by norm_num
  refine ⟨(sin_le_of_mem h0 h1 h2).trans ?_, (cos_le_of_mem h0 h1 h2).trans ?_,
    le_trans ?_ (cos_ge_of_mem h0 h1 h2)⟩ <;> norm_num

theorem node2 : sin (((2 : ℕ) : ℝ) * π / 16) ≤ 38269 / 100000 ∧
    cos (((2 : ℕ) : ℝ) * π / 16) ≤ 92388 / 100000 ∧
    (92387 / 100000 : ℝ) ≤ cos (((2 : ℕ) : ℝ) * π / 16) := by
  obtain ⟨h1, h2⟩ := node_mem 2
  have h0 : (0 : ℝ) ≤ ((2 : ℕ) : ℝ) * (3141592 / 1000000) / 16 := by norm_num
  refine ⟨(sin_le_of_mem h0 h1 h2).trans ?_, (cos_le_of_mem h0 h1 h2).trans ?_,
    le_trans ?_ (cos_ge_of_mem h0 h1 h2)⟩ <;> norm_num

theorem node3 : sin (((3 : ℕ) : ℝ) * π / 16) ≤ 55558 / 100000 ∧
    cos (((3 : ℕ) : ℝ) * π / 16) ≤ 83148 / 100000 ∧
    (83146 / 100000 : ℝ) ≤ cos (((3 : ℕ) : ℝ) * π / 16) := by
  obtain ⟨h1, h2⟩ := node_mem 3
  have h0 : (0 : ℝ) ≤ ((3 : ℕ) : ℝ) * (3141592 / 1000000) / 16 := by norm_num
  refine ⟨(sin_le_of_mem h0 h1 h2).trans ?_, (cos_le_of_mem h0 h1 h2).trans ?_,
    le_trans ?_ (cos_ge_of_mem h0 h1 h2)⟩ <;> norm_num

theorem node4 : sin (((4 : ℕ) : ℝ) * π / 16) ≤ 70711 / 100000 ∧
    cos (((4 : ℕ) : ℝ) * π / 16) ≤ 70711 / 100000 ∧
    (70710 / 100000 : ℝ) ≤ cos (((4 : ℕ) : ℝ) * π / 16) := by
  have e : ((4 : ℕ) : ℝ) * π / 16 = π / 4 := by push_cast; ring
  rw [e, sin_pi_div_four, cos_pi_div_four]
  have hu : √2 ≤ 141422 / 100000 := sqrt_le_of (by norm_num) (by norm_num)
  have hl : (141420 / 100000 : ℝ) ≤ √2 := le_sqrt_of (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-! ### Interpolation between nodes -/

theorem convex_sin_sq : ConvexOn ℝ univ (fun x => sin x + x ^ 2 / 2) := by
  apply convexOn_of_hasDerivWithinAt2_nonneg (f' := fun x => cos x + x)
    (f'' := fun x => 1 - sin x) convex_univ
  · exact (continuous_sin.add ((continuous_pow 2).div_const 2)).continuousOn
  · intro x _
    exact (((hasDerivAt_sin x).add ((hasDerivAt_pow 2 x).div_const 2)).congr_deriv
      (by norm_num)).hasDerivWithinAt
  · intro x _
    exact (((hasDerivAt_cos x).add (hasDerivAt_id' x)).congr_deriv
      (by ring)).hasDerivWithinAt
  · intro x _
    have := sin_le_one x
    show 0 ≤ 1 - sin x
    linarith

theorem convex_cos_sq : ConvexOn ℝ univ (fun x => cos x + x ^ 2 / 2) := by
  apply convexOn_of_hasDerivWithinAt2_nonneg (f' := fun x => -sin x + x)
    (f'' := fun x => 1 - cos x) convex_univ
  · exact (continuous_cos.add ((continuous_pow 2).div_const 2)).continuousOn
  · intro x _
    exact (((hasDerivAt_cos x).add ((hasDerivAt_pow 2 x).div_const 2)).congr_deriv
      (by norm_num)).hasDerivWithinAt
  · intro x _
    exact ((((hasDerivAt_sin x).neg).add (hasDerivAt_id' x)).congr_deriv
      (by ring)).hasDerivWithinAt
  · intro x _
    have := cos_le_one x
    show 0 ≤ 1 - cos x
    linarith

/-- Chord bound: if `f + x²/2` is convex then on `[a, a + w]` the function exceeds its chord by
at most `w²/8`. -/
theorem chord_le {f : ℝ → ℝ} (hf : ConvexOn ℝ univ (fun x => f x + x ^ 2 / 2)) {a w θ : ℝ}
    (hw : 0 < w) (h1 : a ≤ θ) (h2 : θ ≤ a + w) :
    f θ ≤ (1 - (θ - a) / w) * f a + (θ - a) / w * f (a + w) + w ^ 2 / 8 := by
  set l := (θ - a) / w with hl
  have hl0 : 0 ≤ l := div_nonneg (by linarith) hw.le
  have hl1 : l ≤ 1 := by rw [hl, div_le_one hw]; linarith
  have hθ : θ = (1 - l) * a + l * (a + w) := by
    rw [hl]; field_simp; ring
  have key := hf.2 (mem_univ a) (mem_univ (a + w)) (by linarith : 0 ≤ 1 - l) hl0 (by ring)
  simp only [smul_eq_mul] at key
  rw [← hθ] at key
  have e : (1 - l) * (a ^ 2 / 2) + l * ((a + w) ^ 2 / 2) - θ ^ 2 / 2 = l * (1 - l) * w ^ 2 / 2 := by
    rw [hθ]; ring
  have hq : l * (1 - l) * w ^ 2 / 2 ≤ w ^ 2 / 8 := by
    have : l * (1 - l) ≤ 1 / 4 := by nlinarith [sq_nonneg (l - 1 / 2)]
    have hw2 : 0 ≤ w ^ 2 := sq_nonneg w
    nlinarith
  nlinarith

/-! ### The 24 comparisons -/

/-- Replacing the two square roots by upper bounds. -/
theorem mono_cmp {A B Y s1 s2 q1 q2 D E : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hY : 0 ≤ Y) (hD : 0 < D)
    (h1 : s1 ≤ q1) (h2 : s2 ≤ q2) (hs1 : 0 ≤ s1) (hs2 : 0 ≤ s2)
    (h : (A + q1 * Y) ^ 2 + (B + Y * q2 / D) ^ 2 < E) :
    (A + s1 * Y) ^ 2 + (B + Y * s2 / D) ^ 2 < E := by
  have e1 : A + s1 * Y ≤ A + q1 * Y := by nlinarith
  have e2 : Y * s2 / D ≤ Y * q2 / D := div_le_div_of_nonneg_right (by nlinarith) hD.le
  have p1 : 0 ≤ A + s1 * Y := by positivity
  have p2 : 0 ≤ B + Y * s2 / D := by positivity
  have := pow_le_pow_left₀ p1 e1 2
  have := pow_le_pow_left₀ p2 (by linarith : B + Y * s2 / D ≤ B + Y * q2 / D) 2
  linarith

/-- Rational upper bounds for `√(1 + K_r)`. -/
def Q1 : Fin 3 → ℝ := ![231 / 200, 1061 / 1000, 203 / 200]

/-- Rational upper bounds for `√(1 + K_r S_{i+1}²)`. -/
def Q2 : Fin 3 → Fin 4 → ℝ :=
  ![![1007 / 1000, 41 / 40, 1051 / 1000, 1081 / 1000],
    ![1003 / 1000, 101 / 100, 51 / 50, 1031 / 1000],
    ![1001 / 1000, 1003 / 1000, 201 / 200, 126 / 125]]

set_option maxHeartbeats 4000000 in
/-- Section 4.2, (S2) below `π/4`: the node bounds `S_e ≥ sin (eπ/16)`,
`C_e ≥ cos (eπ/16)`, `c_e ≤ cos (eπ/16)`; the allowance `(π/16)²/8 < 0.005` and the interpolation
bound between nodes; the 24 comparisons; and `1.153 < 2/√3`. -/
theorem cov_eq42_comparisons_proved :
    let K : Fin 3 → ℝ := ![1 / 3, 125 / 1000, 30 / 1000]
    let c : Fin 3 → ℝ := ![1, 817 / 1000, 684 / 1000]
    let y₀ : Fin 3 → ℝ := ![196 / 1000, 227 / 1000, 250 / 1000]
    let y₄₅ : Fin 3 → ℝ := ![0, 3 / 1000, 27 / 1000]
    let S : Fin 5 → ℝ := ![0, 19510 / 100000, 38269 / 100000, 55558 / 100000, 70711 / 100000]
    let Cu : Fin 5 → ℝ := ![1, 98079 / 100000, 92388 / 100000, 83148 / 100000, 70711 / 100000]
    let cl : Fin 5 → ℝ := ![1, 98078 / 100000, 92387 / 100000, 83146 / 100000, 70710 / 100000]
    let Y : Fin 3 → Fin 5 → ℝ := fun r e => y₀ r + (y₄₅ r - y₀ r) * (e : ℕ) / 4
    (∀ e : Fin 5, sin ((e : ℕ) * π / 16) ≤ S e ∧ cos ((e : ℕ) * π / 16) ≤ Cu e ∧
      cl e ≤ cos ((e : ℕ) * π / 16)) ∧
    (π / 16) ^ 2 / 8 < 5 / 1000 ∧
    (∀ i : Fin 4, ∀ θ ∈ Icc ((i : ℕ) * π / 16) (((i : ℕ) + 1) * π / 16),
      sin θ ≤ (1 - (θ - (i : ℕ) * π / 16) / (π / 16)) * S i.castSucc +
        (θ - (i : ℕ) * π / 16) / (π / 16) * S i.succ + 5 / 1000 ∧
      cos θ ≤ (1 - (θ - (i : ℕ) * π / 16) / (π / 16)) * Cu i.castSucc +
        (θ - (i : ℕ) * π / 16) / (π / 16) * Cu i.succ + 5 / 1000) ∧
    (∀ r : Fin 3, ∀ i : Fin 4, ∀ e ∈ ({i.castSucc, i.succ} : Finset (Fin 5)),
      (2 / 3 * (Cu e + 5 / 1000) + √(1 + K r) * Y r e) ^ 2 +
        ((4 + Y r i.castSucc) * (S e + 5 / 1000) / 3 +
          Y r e * √(1 + K r * S i.succ ^ 2) / cl i.succ) ^ 2
        < (1153 / 1000 - c r * Y r e) ^ 2) ∧
    (1153 / 1000 : ℝ) < 2 / √3 := by
  intro K c y₀ y₄₅ S Cu cl Y
  -- (a) the nodes
  have hnode : ∀ e : Fin 5, sin ((e : ℕ) * π / 16) ≤ S e ∧ cos ((e : ℕ) * π / 16) ≤ Cu e ∧
      cl e ≤ cos ((e : ℕ) * π / 16) := by
    intro e
    fin_cases e
    · exact node0
    · exact node1
    · exact node2
    · exact node3
    · exact node4
  -- (b) the allowance
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  have hall : (π / 16) ^ 2 / 8 < 5 / 1000 := by nlinarith
  refine ⟨hnode, hall, ?_, ?_, ?_⟩
  -- (c) interpolation
  · intro i θ hθ
    have hw : (0 : ℝ) < π / 16 := by positivity
    have e1 : ((i : ℕ) : ℝ) * π / 16 + π / 16 = (((i : ℕ) : ℝ) + 1) * π / 16 := by ring
    have hθ2 : θ ≤ ((i : ℕ) : ℝ) * π / 16 + π / 16 := by rw [e1]; exact hθ.2
    set l := (θ - ((i : ℕ) : ℝ) * π / 16) / (π / 16) with hl
    have hl0 : 0 ≤ l := div_nonneg (by linarith [hθ.1]) hw.le
    have hl1 : l ≤ 1 := by rw [hl, div_le_one hw]; linarith
    have na := hnode i.castSucc
    have nb := hnode i.succ
    rw [Fin.val_castSucc] at na
    rw [Fin.val_succ] at nb
    push_cast at nb
    have cs := chord_le convex_sin_sq hw hθ.1 hθ2
    have cc := chord_le convex_cos_sq hw hθ.1 hθ2
    rw [e1, ← hl] at cs cc
    constructor
    · have := mul_le_mul_of_nonneg_left na.1 (by linarith : (0 : ℝ) ≤ 1 - l)
      have := mul_le_mul_of_nonneg_left nb.1 hl0
      linarith
    · have := mul_le_mul_of_nonneg_left na.2.1 (by linarith : (0 : ℝ) ≤ 1 - l)
      have := mul_le_mul_of_nonneg_left nb.2.1 hl0
      linarith
  -- (d) the 24 comparisons
  · intro r i e he
    refine mono_cmp (q1 := Q1 r) (q2 := Q2 r i) ?_ ?_ ?_ ?_ (sqrt_le_of ?_ ?_) (sqrt_le_of ?_ ?_)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) ?_ <;>
    fin_cases r <;> fin_cases i <;>
    simp only [Finset.mem_insert, Finset.mem_singleton] at he <;>
    rcases he with rfl | rfl <;>
    norm_num [K, c, y₀, y₄₅, S, Cu, cl, Y, Q1, Q2]
  -- (e)
  · have h3 : √3 < 17321 / 10000 := sqrt_lt_of (by norm_num) (by norm_num)
    have h3' : 0 < √3 := by positivity
    rw [lt_div_iff₀ h3']
    nlinarith

end FiveZones.Coverage.EqB
