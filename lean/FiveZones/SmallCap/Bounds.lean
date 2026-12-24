/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.Definitions
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Algebra.BigOperators.Fin

/-! # Section 3.4: the pair loss and the cubic budget

`pair_loss`: for two plank normals the maximal signed length loses at least
`min (w_a, w_b) (1 - |f_a · f_b|) / 2` against the sum of the half-widths.

`numeric_core`: with `U ≤ 2 s ≤ 1/20`, `g_j² ≤ 1/100`, `ℓ_j² = 1 - g_j²`, two walls
with `sin β ≥ s/7` and `|f_a · f_b| ≤ 14/25`, the plank widths minus that loss stay below
`∑ β_j - U + sin U`. -/

@[expose] public section
noncomputable section
namespace FiveZones.SmallCap

open Real SphericalZones
open scoped RealInnerProductSpace BigOperators

/-- Two signed vectors: the length of `σ_a w_a f_a + σ_b w_b f_b` is at most
`w_a + w_b - min (w_a, w_b) (1 - |f_a · f_b|) / 2`. -/
theorem pair_norm_le {d : ℕ} {fa fb : Vec d} (ha : ‖fa‖ = 1) (hb : ‖fb‖ = 1) {wa wb σa σb : ℝ}
    (hwa : 0 ≤ wa) (hwb : 0 ≤ wb) (hσa : |σa| = 1) (hσb : |σb| = 1) :
    ‖(σa * wa) • fa + (σb * wb) • fb‖ ≤ wa + wb - min wa wb * (1 - |⟪fa, fb⟫|) / 2 := by
  have hκ1 : |⟪fa, fb⟫| ≤ 1 := by
    have := abs_real_inner_le_norm fa fb
    rwa [ha, hb, one_mul] at this
  have hκ0 : 0 ≤ |⟪fa, fb⟫| := abs_nonneg _
  have hnorm : ‖(σa * wa) • fa + (σb * wb) • fb‖ ^ 2 =
      wa ^ 2 + wb ^ 2 + 2 * ((σa * σb) * ⟪fa, fb⟫) * wa * wb := by
    rw [norm_add_sq_real, norm_smul, norm_smul, ha, hb, real_inner_smul_left,
      real_inner_smul_right, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, hσa, hσb,
      abs_of_nonneg hwa, abs_of_nonneg hwb]
    ring
  have hcross : (σa * σb) * ⟪fa, fb⟫ ≤ |⟪fa, fb⟫| := by
    calc (σa * σb) * ⟪fa, fb⟫ ≤ |(σa * σb) * ⟪fa, fb⟫| := le_abs_self _
      _ = |⟪fa, fb⟫| := by rw [abs_mul, abs_mul, hσa, hσb, one_mul, one_mul]
  have hsq : ‖(σa * wa) • fa + (σb * wb) • fb‖ ^ 2 ≤
      wa ^ 2 + wb ^ 2 + 2 * |⟪fa, fb⟫| * wa * wb := by
    rw [hnorm]
    have := mul_le_mul_of_nonneg_right hcross (mul_nonneg hwa hwb)
    nlinarith
  have hm0 : 0 ≤ min wa wb := le_min hwa hwb
  have hma : min wa wb ≤ wa := min_le_left _ _
  have hmb : min wa wb ≤ wb := min_le_right _ _
  have hT0 : 0 ≤ wa + wb - min wa wb * (1 - |⟪fa, fb⟫|) / 2 := by
    have := mul_le_mul_of_nonneg_left (by linarith : 1 - |⟪fa, fb⟫| ≤ 1) hm0
    linarith
  have hmm : (wa + wb) * min wa wb ≤ 2 * wa * wb := by
    rcases le_total wa wb with h | h
    · rw [min_eq_left h]; nlinarith
    · rw [min_eq_right h]; nlinarith
  have hT2 : wa ^ 2 + wb ^ 2 + 2 * |⟪fa, fb⟫| * wa * wb ≤
      (wa + wb - min wa wb * (1 - |⟪fa, fb⟫|) / 2) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hmm (by linarith : (0 : ℝ) ≤ 1 - |⟪fa, fb⟫|)
    nlinarith [sq_nonneg (min wa wb * (1 - |⟪fa, fb⟫|) / 2)]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hT0 two_ne_zero).mp (hsq.trans hT2)

/-- Split a sum over `Fin k` into the two terms at `a ≠ b` and the rest. -/
theorem sum_split_two {M : Type*} [AddCommMonoid M] {k : ℕ} {a b : Fin k} (hab : a ≠ b)
    (g : Fin k → M) :
    ∑ i, g i = g a + g b + ∑ i ∈ (Finset.univ.erase a).erase b, g i := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩),
    add_assoc]

/-- **The pair loss** (Section 3.4). -/
theorem pair_loss {d k : ℕ} (f : Fin k → Vec d) (hf : ∀ i, ‖f i‖ = 1) (w σ : Fin k → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hσ : ∀ i, |σ i| = 1) {a b : Fin k} (hab : a ≠ b) :
    ‖∑ i, (σ i * w i) • f i‖ ≤ ∑ i, w i - min (w a) (w b) * (1 - |⟪f a, f b⟫|) / 2 := by
  classical
  rw [sum_split_two hab (fun i => (σ i * w i) • f i), sum_split_two hab w]
  have hrest : ‖∑ i ∈ (Finset.univ.erase a).erase b, (σ i * w i) • f i‖ ≤
      ∑ i ∈ (Finset.univ.erase a).erase b, w i := by
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    rw [norm_smul, hf i, mul_one, Real.norm_eq_abs, abs_mul, hσ i, one_mul,
      abs_of_nonneg (hw i)]
  have hpair := pair_norm_le (hf a) (hf b) (hw a) (hw b) (hσ a) (hσ b)
  calc ‖(σ a * w a) • f a + (σ b * w b) • f b +
        ∑ i ∈ (Finset.univ.erase a).erase b, (σ i * w i) • f i‖
      ≤ ‖(σ a * w a) • f a + (σ b * w b) • f b‖ +
        ‖∑ i ∈ (Finset.univ.erase a).erase b, (σ i * w i) • f i‖ := norm_add_le _ _
    _ ≤ _ := by linarith

/-- The half-width bound `w ≤ (1007/1000) (S + s/400)` for one plank wall. -/
theorem plank_width_le {s U S1 Sb g ℓ : ℝ} (hs : 0 < s) (hs40 : s ≤ 1 / 40) (hU0 : 0 < U)
    (hU : U ≤ 2 * s) (hS1 : S1 = cos U) (hS0 : 0 ≤ Sb) (hg : g ^ 2 ≤ 1 / 100) (hℓ0 : 0 ≤ ℓ)
    (hℓ : ℓ ^ 2 = 1 - g ^ 2) :
    (Sb + |g| * (1 - S1) / 2) / ℓ ≤ 1007 / 1000 * Sb + 1007 / 1000 * (s / 400) := by
  have hℓlo : 994 / 1000 ≤ ℓ := by nlinarith
  have hgabs : |g| ≤ 1 / 10 := by
    have h1 : |g| ^ 2 ≤ (1 / 10) ^ 2 := by rw [sq_abs]; linarith
    exact (pow_le_pow_iff_left₀ (abs_nonneg g) (by norm_num) two_ne_zero).mp h1
  have hcos1 : 1 - S1 ≤ s / 20 := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := U)
    have h2 : U ^ 2 ≤ (2 * s) * (1 / 20) := by
      nlinarith [mul_le_mul_of_nonneg_left (show U ≤ 1 / 20 by linarith) hU0.le]
    rw [hS1]; linarith
  have hcos0 : 0 ≤ 1 - S1 := by rw [hS1]; linarith [cos_le_one U]
  have hnum : Sb + |g| * (1 - S1) / 2 ≤ Sb + s / 400 := by
    have := mul_le_mul hgabs hcos1 hcos0 (by norm_num)
    linarith
  have hnum0 : 0 ≤ Sb + |g| * (1 - S1) / 2 := by
    have := mul_nonneg (abs_nonneg g) hcos0
    linarith
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left hℓlo (by linarith : (0 : ℝ) ≤ Sb + s / 400)]

/-- The plank half-width is at least `sin β`, since `ℓ ≤ 1`. -/
theorem plank_width_ge {S1 Sb g ℓ U : ℝ} (hS1 : S1 = cos U) (hS0 : 0 ≤ Sb) (hℓ0 : 0 < ℓ)
    (hℓ : ℓ ^ 2 = 1 - g ^ 2) : Sb ≤ (Sb + |g| * (1 - S1) / 2) / ℓ := by
  have hℓ1 : ℓ ≤ 1 := by nlinarith [sq_nonneg g]
  have hcos0 : 0 ≤ 1 - S1 := by rw [hS1]; linarith [cos_le_one U]
  rw [le_div_iff₀ hℓ0]
  have := mul_nonneg (abs_nonneg g) hcos0
  nlinarith [mul_le_mul_of_nonneg_left hℓ1 hS0]

/-- **The cubic budget** (Section 3.4). -/
theorem numeric_core {s U S1 F : ℝ} {bw Sb g ℓ : Fin 4 → ℝ} {a b : Fin 4}
    (hs : 0 < s) (hs40 : s ≤ 1 / 40) (hU0 : 0 < U) (hU : U ≤ 2 * s) (hS1 : S1 = cos U)
    (hSle : ∀ j, Sb j ≤ bw j) (hS0 : ∀ j, 0 ≤ Sb j) (hsum : ∑ j, bw j < U)
    (hg : ∀ j, g j ^ 2 ≤ 1 / 100) (hℓ0 : ∀ j, 0 < ℓ j) (hℓ : ∀ j, ℓ j ^ 2 = 1 - g j ^ 2)
    (hSa : s / 7 ≤ Sb a) (hSb : s / 7 ≤ Sb b) (hF : F ≤ 14 / 25) :
    ∑ j, (Sb j + |g j| * (1 - S1) / 2) / ℓ j -
      min ((Sb a + |g a| * (1 - S1) / 2) / ℓ a) ((Sb b + |g b| * (1 - S1) / 2) / ℓ b) *
        (1 - F) / 2 ≤ ∑ j, bw j - U + sin U := by
  have hw := fun j => plank_width_le hs hs40 hU0 hU hS1 (hS0 j) (hg j) (hℓ0 j).le (hℓ j)
  have hwa := plank_width_ge (U := U) hS1 (hS0 a) (hℓ0 a) (hℓ a)
  have hwb := plank_width_ge (U := U) hS1 (hS0 b) (hℓ0 b) (hℓ b)
  have hmin : s / 7 ≤ min ((Sb a + |g a| * (1 - S1) / 2) / ℓ a)
      ((Sb b + |g b| * (1 - S1) / 2) / ℓ b) := le_min (hSa.trans hwa) (hSb.trans hwb)
  have hloss : s / 7 * (11 / 25) / 2 ≤ min ((Sb a + |g a| * (1 - S1) / 2) / ℓ a)
      ((Sb b + |g b| * (1 - S1) / 2) / ℓ b) * (1 - F) / 2 := by
    have := mul_le_mul hmin (by linarith : (11 / 25 : ℝ) ≤ 1 - F) (by norm_num)
      ((by positivity : (0 : ℝ) ≤ s / 7).trans hmin)
    linarith
  have hsin := Real.sin_gt_sub_cube hU0
  have hU3 : U ^ 3 ≤ (1 / 400) * (2 * s) := by
    have hU2 : U ^ 2 ≤ 1 / 400 := by
      nlinarith [mul_le_mul_of_nonneg_left (show U ≤ 1 / 20 by linarith) hU0.le]
    calc U ^ 3 = U ^ 2 * U := by ring
      _ ≤ (1 / 400) * (2 * s) := mul_le_mul hU2 hU hU0.le (by norm_num)
  have hSsum : ∑ j, Sb j ≤ ∑ j, bw j := Finset.sum_le_sum fun j _ => hSle j
  have hwsum : ∑ j, (Sb j + |g j| * (1 - S1) / 2) / ℓ j ≤
      ∑ j, (1007 / 1000 * Sb j + 1007 / 1000 * (s / 400)) :=
    Finset.sum_le_sum fun j _ => hw j
  simp only [Fin.sum_univ_four] at hwsum hSsum hsum ⊢
  linarith

end FiveZones.SmallCap
