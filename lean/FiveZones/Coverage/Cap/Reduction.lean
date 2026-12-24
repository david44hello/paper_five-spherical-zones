/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Coverage.Cap.Cap
public import FiveZones.Planks.Bang

/-! # Coverage `cov_cap_reduction`: one good pair of planks suffices (Section 3.4)

The route of `small_cap_of` (Section 3.4) with the printed numeric core replaced by the hypothesis
of the reduction. Lemma 3.3 (`lemma_3_3_proved`) bounds `sin U` by the largest signed plank sum plus
the inradii of the complementary regions; the regions lift to spherical cells positive on wall 2
(`rho_le_radius`, `lift_sum_le`). The pair loss for the given pair is at least
`min (sin β_i, sin β_j)(1 - |f_i · f_j|)/2 ≥ 5U³`, while the plank half-widths exceed
`∑ β_i - U + sin U` by at most the cubic budget `< 5U³` (`plank_excess`, `cubic_budget`). -/

@[expose] public section
noncomputable section
namespace FiveZones.Coverage.Cap

open Real Set SphericalZones
open scoped RealInnerProductSpace BigOperators

/-- One plank wall: `w_i - β_i ≤ β_i (sec 2U - 1) + tan 2U (1 - cos U)/2` under `B < π/2`. -/
theorem ww_excess {p : Params} (R : SmallCap.Regime p) (hB : ∑ i, p.width i < π / 2)
    {i : Fin 5} (hi : i ≠ 1) :
    SmallCap.ww p.pole p.width i - p.width i ≤
      p.width i * (1 / cos (2 * (π / 2 - p.width 1)) - 1) +
        tan (2 * (π / 2 - p.width 1)) * (1 - cos (π / 2 - p.width 1)) / 2 := by
  have hUpos := R.U_pos
  have hU20 : π / 2 - p.width 1 ≤ 1 / 20 := by linarith [U_lt R, R.s_le]
  have hc2U : 0 < cos (2 * (π / 2 - p.width 1)) :=
    cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [two_le_pi]⟩
  have hsplit : ∑ k, p.width k = p.width 1 + ∑ k ∈ Finset.univ.erase 1, p.width k :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ 1)).symm
  have hle : p.width i ≤ ∑ k ∈ Finset.univ.erase 1, p.width k :=
    Finset.single_le_sum (fun j _ => SmallCap.width_nonneg p j)
      (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
  have h2U : |arcsin ⟪p.pole i, p.pole 1⟫| ≤ 2 * (π / 2 - p.width 1) := by
    have := arcsin_g_le R hi
    linarith
  have hg1 : |⟪p.pole i, p.pole 1⟫| ≤ 1 := by
    have := abs_real_inner_le_norm (p.pole i) (p.pole 1)
    rwa [pole_norm R i, pole_norm R 1, one_mul] at this
  have hgs := abs_le_sin_of_abs_arcsin_le hg1 (by linarith [two_le_pi]) h2U
  have hS1 : sin (p.width 1) = cos (π / 2 - p.width 1) := (cos_pi_div_two_sub _).symm
  unfold SmallCap.ww
  rw [hS1]
  exact plank_excess (sin_nonneg_of_nonneg_of_le_pi (SmallCap.width_nonneg p i)
      (by linarith [SmallCap.width_le p i, pi_pos])) (sin_le (SmallCap.width_nonneg p i)) hgs
    (SmallCap.ll_nonneg p.pole i) (SmallCap.ll_sq (pole_norm R) i) hc2U

/-- **`cov_cap_reduction`** (Section 3.4, the reduction to one good pair). -/
theorem cov_cap_reduction_proved (p : Params) (hp : p.Admissible) (hα : 1 / 10 ≤ p.α)
    (hα' : p.α ≤ 7 / 20) (ht : p.t ≤ 1 / 1600) (hB : ∑ i, p.width i < π / 2) :
    let U := π / 2 - p.width 1
    let g : Fin 5 → ℝ := fun i => ⟪p.pole i, p.pole 1⟫
    let tp : Fin 5 → Vec 4 := fun i => p.pole i - g i • p.pole 1
    let f : Fin 5 → Vec 4 := fun i => ‖tp i‖⁻¹ • tp i
    (∃ i j : Fin 5, i ≠ 1 ∧ j ≠ 1 ∧ i ≠ j ∧
      10 * U ^ 3 ≤ min (sin (p.width i)) (sin (p.width j)) * (1 - |⟪f i, f j⟫|)) →
    π / 2 ≤ ∑ i, p.width i + ∑ e ∈ livePairs p.pole p.width, inradius (cell p.pole p.width e) := by
  intro U g tp f hpair
  obtain ⟨i, j, hi, hj, hij, hgood⟩ := hpair
  have R : SmallCap.Regime p := ⟨hp, hα, hα', ht⟩
  obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hi
  obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hj
  have hab : a ≠ b := fun h => hij (by rw [h])
  have hgood' : 10 * (π / 2 - p.width 1) ^ 3 ≤
      min (sin (p.width (SmallCap.ιw a))) (sin (p.width (SmallCap.ιw b))) *
        (1 - |⟪SmallCap.ff p.pole (SmallCap.ιw a), SmallCap.ff p.pole (SmallCap.ιw b)⟫|) := hgood
  have hu : ∀ i, ‖p.pole i‖ = 1 := pole_norm R
  have hb : ∀ i, 0 ≤ p.width i := SmallCap.width_nonneg p
  have hL : ∀ i, p.width i ≤ π / 2 := SmallCap.width_le p
  rw [width_add_live_eq_total (by norm_num) p.pole p.width hu hb hL]
  have hℓ : ∀ k, 0 < SmallCap.ll p.pole (SmallCap.ιw k) := fun k => ll_pos R (Fin.succAbove_ne 1 k)
  have hS0 : ∀ k, 0 ≤ sin (p.width (SmallCap.ιw k)) := fun k =>
    sin_nonneg_of_nonneg_of_le_pi (hb _) (by linarith [hL (SmallCap.ιw k), pi_pos])
  have hsplit : ∑ i, p.width i = p.width 1 + ∑ k, p.width (SmallCap.ιw k) :=
    Fin.sum_univ_succAbove _ 1
  have hsum : ∑ k, p.width (SmallCap.ιw k) < π / 2 - p.width 1 := by linarith
  have hw0 : ∀ k, 0 ≤ SmallCap.ww p.pole p.width (SmallCap.ιw k) := by
    intro k
    unfold SmallCap.ww
    apply div_nonneg _ (hℓ k).le
    have := mul_nonneg (abs_nonneg (SmallCap.gg p.pole (SmallCap.ιw k)))
      (sub_nonneg.mpr (sin_le_one (p.width 1)))
    linarith [hS0 k]
  -- the plank widths against the zone half-widths
  have hUpos := R.U_pos
  have hU20 : π / 2 - p.width 1 ≤ 1 / 20 := by linarith [U_lt R, R.s_le]
  have hc2U : 0 < cos (2 * (π / 2 - p.width 1)) :=
    cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [two_le_pi]⟩
  have hsec : 0 ≤ 1 / cos (2 * (π / 2 - p.width 1)) - 1 := by
    rw [sub_nonneg, le_div_iff₀ hc2U, one_mul]; exact cos_le_one _
  have hexcess : ∑ k, (SmallCap.ww p.pole p.width (SmallCap.ιw k) - p.width (SmallCap.ιw k)) ≤
      (∑ k, p.width (SmallCap.ιw k)) * (1 / cos (2 * (π / 2 - p.width 1)) - 1) +
        4 * (tan (2 * (π / 2 - p.width 1)) * (1 - cos (π / 2 - p.width 1)) / 2) := by
    have := Finset.sum_le_sum fun (k : Fin 4) (_ : k ∈ Finset.univ) =>
      ww_excess R hB (Fin.succAbove_ne 1 k)
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at this
    push_cast at this
    exact this
  have hbudget := cubic_budget hUpos hU20
  have hsinU := sin_ge_sub_cube hUpos.le
  have hmul := mul_le_mul_of_nonneg_right hsum.le hsec
  have hwsum : ∑ k, SmallCap.ww p.pole p.width (SmallCap.ιw k) ≤
      ∑ k, p.width (SmallCap.ιw k) - (π / 2 - p.width 1) + sin (π / 2 - p.width 1) +
        ((π / 2 - p.width 1) ^ 3 / 6 + (π / 2 - p.width 1) *
          (1 / cos (2 * (π / 2 - p.width 1)) - 1) + 2 * tan (2 * (π / 2 - p.width 1)) *
            (1 - cos (π / 2 - p.width 1))) := by
    rw [Finset.sum_sub_distrib] at hexcess
    linarith
  -- the pair loss
  have hS1 : sin (p.width 1) = cos (π / 2 - p.width 1) := (cos_pi_div_two_sub _).symm
  have hℓsq : ∀ k, SmallCap.ll p.pole (SmallCap.ιw k) ^ 2 =
      1 - SmallCap.gg p.pole (SmallCap.ιw k) ^ 2 := fun k => SmallCap.ll_sq hu (SmallCap.ιw k)
  have hwge : ∀ k, sin (p.width (SmallCap.ιw k)) ≤ SmallCap.ww p.pole p.width (SmallCap.ιw k) :=
    fun k => SmallCap.plank_width_ge hS1 (hS0 k) (hℓ k) (hℓsq k)
  have hF1 : |⟪SmallCap.ff p.pole (SmallCap.ιw a), SmallCap.ff p.pole (SmallCap.ιw b)⟫| ≤ 1 := by
    have := abs_real_inner_le_norm (SmallCap.ff p.pole (SmallCap.ιw a))
      (SmallCap.ff p.pole (SmallCap.ιw b))
    rwa [SmallCap.norm_ff (hℓ a), SmallCap.norm_ff (hℓ b), one_mul] at this
  have hloss : 10 * (π / 2 - p.width 1) ^ 3 ≤
      min (SmallCap.ww p.pole p.width (SmallCap.ιw a)) (SmallCap.ww p.pole p.width (SmallCap.ιw b)) *
        (1 - |⟪SmallCap.ff p.pole (SmallCap.ιw a), SmallCap.ff p.pole (SmallCap.ιw b)⟫|) :=
    hgood'.trans (mul_le_mul_of_nonneg_right (min_le_min (hwge a) (hwge b)) (by linarith))
  -- Lemma 3.3 on the projected ball
  have hR0 : 0 < cos (p.width 1) := by
    rw [← sin_pi_div_two_sub]
    exact sin_pos_of_pos_of_lt_pi hUpos (by linarith [hb 1, pi_pos])
  have key := lemma_3_3_proved (m := 4) (k := 4) (by norm_num) (cos (p.width 1)) hR0
    (fun k => SmallCap.ff p.pole (SmallCap.ιw k)) (fun k => SmallCap.norm_ff (hℓ k))
    (fun k => SmallCap.cc p.pole p.width (SmallCap.ιw k))
    (fun k => SmallCap.ww p.pole p.width (SmallCap.ιw k)) hw0
  dsimp only at key
  have hρ := Finset.sum_le_sum fun (η : Fin 4 → Bool) (_ : η ∈ Finset.univ) =>
    SmallCap.rho_le_radius (by norm_num) hu hb hL hℓ η
  have hrad := SmallCap.lift_sum_le p.pole p.width
  have hsup : Finset.univ.sup' Finset.univ_nonempty (fun η : Fin 4 → Bool =>
      ‖∑ k, ((if η k then 1 else -1) * SmallCap.ww p.pole p.width (SmallCap.ιw k)) •
        SmallCap.ff p.pole (SmallCap.ιw k)‖) ≤
      ∑ k, p.width (SmallCap.ιw k) - (π / 2 - p.width 1) + sin (π / 2 - p.width 1) := by
    apply Finset.sup'_le
    intro η _
    have hσ : ∀ k, |(if η k then (1 : ℝ) else -1)| = 1 := by
      intro k; split_ifs <;> simp
    have hpl := SmallCap.pair_loss (fun k => SmallCap.ff p.pole (SmallCap.ιw k))
      (fun k => SmallCap.norm_ff (hℓ k)) (fun k => SmallCap.ww p.pole p.width (SmallCap.ιw k))
      (fun k => if η k then (1 : ℝ) else -1) hw0 hσ hab
    linarith
  have hfinal := key.trans (add_le_add hsup (hρ.trans hrad))
  have hcs : cos (p.width 1) = sin (π / 2 - p.width 1) := (sin_pi_div_two_sub _).symm
  unfold total
  linarith

end FiveZones.Coverage.Cap
