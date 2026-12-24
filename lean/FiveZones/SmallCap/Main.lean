/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.SmallCap.Lift
public import FiveZones.SmallCap.Bounds
public import FiveZones.SmallCap.Family
public import FiveZones.Bridge

/-! # Section 3.4: a small cap and four planks

For `1/10 ≤ α ≤ 7/20` and `0 < t ≤ 1/1600` the positive cap of wall 2 (index `1`) has radius
`U = π/2 - β₂ ≤ 2 s ≤ 1/20`. Its orthographic projection is the Euclidean ball of radius
`sin U = cos β₂` in the tangent space at `u₂`; the other four zones project into planks
(`Lift.lean`). Bang's lemma (Lemma 3.3, taken as the hypothesis `h33`) bounds `sin U` by the
largest signed plank sum plus the inradii of the complementary regions. Each region lifts into a
spherical cell of the same inradius whose sign is positive on wall 2, so these cells lie in
distinct antipodal pairs (`lift_sum_le`). The pair loss and the cubic budget (`Bounds.lean`) with
the family estimates (`Family.lean`) give `max |∑ η_i w_i f_i| ≤ ∑_{i≠2} β_i - U + sin U`, hence
`∑ β + ∑ radii ≥ π/2`. -/

@[expose] public section
noncomputable section
namespace FiveZones

open Real Set SphericalZones InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

namespace SmallCap

variable {d : ℕ}

theorem ιw_zero : ιw 0 = 0 := by decide

theorem ιw_succ (h : Fin 3) : ιw h.succ = hw h := by
  revert h; decide

theorem ll_nonneg (u : Fin 5 → Vec d) (i : Fin 5) : 0 ≤ ll u i := norm_nonneg _

theorem ll_sq {u : Fin 5 → Vec d} (hu : ∀ i, ‖u i‖ = 1) (i : Fin 5) :
    ll u i ^ 2 = 1 - gg u i ^ 2 := by
  have h := norm_sq_decomp (hu 1) (u i)
  rw [hu i] at h
  unfold ll gg
  linarith

/-- `⟪f_a, f_b⟫ ℓ_a ℓ_b = u_a · u_b - g_a g_b`. -/
theorem ff_inner {u : Fin 5 → Vec d} (hu : ∀ i, ‖u i‖ = 1) {a b : Fin 5} (ha : 0 < ll u a)
    (hb : 0 < ll u b) : ⟪ff u a, ff u b⟫ * (ll u a * ll u b) = ⟪u a, u b⟫ - gg u a * gg u b := by
  have h := inner_decomp (hu 1) (u a) (u b)
  rw [tproj_pole_eq ha, tproj_pole_eq hb, real_inner_smul_left, real_inner_smul_right] at h
  unfold gg
  rw [h]
  ring

theorem abs_sub_le_sc (x y : ℝ) : |x - y| ≤ |x| + |y| := by
  rw [abs_le]
  constructor <;> linarith [neg_abs_le x, le_abs_self x, neg_abs_le y, le_abs_self y]

/-- The two chosen plank normals are far from parallel: `|f_a · f_b| ≤ 14/25` (Section 3.4). -/
theorem ff_inner_le {u : Fin 5 → Vec d} (hu : ∀ i, ‖u i‖ = 1) {a b : Fin 5} (ha : 0 < ll u a)
    (hb : 0 < ll u b) (hga : gg u a ^ 2 ≤ 1 / 100) (hgb : gg u b ^ 2 ≤ 1 / 100)
    (hκ : ⟪u a, u b⟫ ^ 2 ≤ 2 / 7) : |⟪ff u a, ff u b⟫| ≤ 14 / 25 := by
  have hla := ll_sq hu a
  have hlb := ll_sq hu b
  have hla' : 994 / 1000 ≤ ll u a := by nlinarith
  have hlb' : 994 / 1000 ≤ ll u b := by nlinarith
  have hprod : 988 / 1000 ≤ ll u a * ll u b := by
    have := mul_le_mul hla' hlb' (by norm_num) ha.le
    linarith
  have hκ' : |⟪u a, u b⟫| ≤ 5346 / 10000 := by
    have h1 : |⟪u a, u b⟫| ^ 2 ≤ (5346 / 10000) ^ 2 := by rw [sq_abs]; linarith
    exact (pow_le_pow_iff_left₀ (abs_nonneg _) (by norm_num) two_ne_zero).mp h1
  have hg1 : ∀ x : ℝ, x ^ 2 ≤ 1 / 100 → |x| ≤ 1 / 10 := fun x hx => by
    have h1 : |x| ^ 2 ≤ (1 / 10) ^ 2 := by rw [sq_abs]; linarith
    exact (pow_le_pow_iff_left₀ (abs_nonneg _) (by norm_num) two_ne_zero).mp h1
  have hga' := hg1 _ hga
  have hgb' := hg1 _ hgb
  have hgg : |gg u a * gg u b| ≤ 1 / 100 := by
    rw [abs_mul]
    have := mul_le_mul hga' hgb' (abs_nonneg _) (by norm_num)
    linarith
  have habs : |⟪ff u a, ff u b⟫| * (ll u a * ll u b) ≤ 5446 / 10000 := by
    rw [← abs_of_pos (mul_pos ha hb), ← abs_mul, ff_inner hu ha hb]
    have := abs_sub_le_sc ⟪u a, u b⟫ (gg u a * gg u b)
    linarith
  nlinarith [mul_le_mul_of_nonneg_left hprod (abs_nonneg ⟪ff u a, ff u b⟫)]

/-- The lifted signs are positive on wall 2, so they lie in distinct antipodal pairs:
`∑_η radius (liftSign η) ≤ (∑_e radius e) / 2`. -/
theorem lift_sum_le (u : Fin 5 → Vec d) (β : Fin 5 → ℝ) :
    ∑ η : Fin 4 → Bool, radius u β (liftSign η) ≤ (∑ e : Signs 5, radius u β e) / 2 := by
  classical
  have hinj : Function.Injective liftSign := liftSign_injective
  have hinj' : Function.Injective (fun η => reverseSigns (liftSign η)) := by
    intro a b h
    apply hinj
    have := congrArg reverseSigns h
    simpa using this
  have hdisj : Disjoint (Finset.univ.image liftSign)
      (Finset.univ.image fun η => reverseSigns (liftSign η)) := by
    rw [Finset.disjoint_left]
    intro e he he'
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at he he'
    obtain ⟨η, rfl⟩ := he
    obtain ⟨η', h⟩ := he'
    have := congrFun h 1
    simp [reverseSigns, liftSign_one] at this
  have h1 : ∑ e ∈ Finset.univ.image liftSign, radius u β e = ∑ η, radius u β (liftSign η) :=
    Finset.sum_image (fun x _ y _ hxy => hinj hxy)
  have h2 : ∑ e ∈ Finset.univ.image (fun η => reverseSigns (liftSign η)), radius u β e =
      ∑ η, radius u β (liftSign η) := by
    rw [Finset.sum_image (fun x _ y _ hxy => hinj' hxy)]
    simp only [radius_neg_sign]
  have h3 := Finset.sum_le_univ_sum_of_nonneg (s := Finset.univ.image liftSign ∪
      Finset.univ.image fun η => reverseSigns (liftSign η)) (fun e => radius_nonneg u β e)
  rw [Finset.sum_union hdisj, h1, h2] at h3
  linarith

end SmallCap

open SmallCap in
/-- **Section 3.4, the small cap**, with Lemma 3.3 (Bang's sign choice with
inscribed balls) as the hypothesis `h33`: for `1/10 ≤ α ≤ 7/20` and `0 < t ≤ 1/1600` the
inequality (1.1) holds. -/
theorem small_cap_of
    (h33 : ∀ {m k : ℕ} (hm : 1 ≤ m) (R : ℝ) (hR : 0 < R) (f : Fin k → Vec m)
      (hf : ∀ i, ‖f i‖ = 1)
      (c w : Fin k → ℝ) (hw : ∀ i, 0 ≤ w i),
      let cellClosure : (Fin k → Bool) → Set (Vec m) := fun η =>
        {y | ‖y‖ ≤ R ∧ ∀ i, w i ≤ (if η i then 1 else -1) * (⟪f i, y⟫ - c i)}
      let ρ : (Fin k → Bool) → ℝ := fun η =>
        sSup {r : ℝ | 0 ≤ r ∧ ∃ z, Metric.closedBall z r ⊆ cellClosure η}
      R ≤ (Finset.univ.sup' Finset.univ_nonempty (fun η : Fin k → Bool =>
          ‖∑ i, ((if η i then 1 else -1) * w i) • f i‖)) + ∑ η, ρ η)
    (p : Params) (hp : p.Admissible) (hα : 1 / 10 ≤ p.α) (hα' : p.α ≤ 7 / 20)
    (ht : p.t ≤ 1 / 1600) :
    π / 2 ≤ ∑ i, p.width i + ∑ e ∈ livePairs p.pole p.width, inradius (cell p.pole p.width e) := by
  have R : Regime p := ⟨hp, hα, hα', ht⟩
  have hu : ∀ i, ‖p.pole i‖ = 1 := fun i => norm_pole p (R.N_ge i)
  have hb : ∀ i, 0 ≤ p.width i := width_nonneg p
  have hL : ∀ i, p.width i ≤ π / 2 := width_le p
  rw [width_add_live_eq_total (by norm_num) p.pole p.width hu hb hL]
  by_cases hB : π / 2 ≤ ∑ i, p.width i
  · exact hB.trans (width_sum_le_total _ _)
  push_neg at hB
  -- the four plank walls
  have hg : ∀ j, gg p.pole (ιw j) ^ 2 ≤ 1 / 100 := by
    intro j
    match j with
    | 0 => show ⟪p.pole (ιw 0), p.pole 1⟫ ^ 2 ≤ 1 / 100; rw [ιw_zero]; exact R.g0_sq
    | 1 => show ⟪p.pole (ιw 1), p.pole 1⟫ ^ 2 ≤ 1 / 100
           rw [show (1 : Fin 4) = (0 : Fin 3).succ from rfl, ιw_succ]; exact R.gh_sq 0
    | 2 => show ⟪p.pole (ιw 2), p.pole 1⟫ ^ 2 ≤ 1 / 100
           rw [show (2 : Fin 4) = (1 : Fin 3).succ from rfl, ιw_succ]; exact R.gh_sq 1
    | 3 => show ⟪p.pole (ιw 3), p.pole 1⟫ ^ 2 ≤ 1 / 100
           rw [show (3 : Fin 4) = (2 : Fin 3).succ from rfl, ιw_succ]; exact R.gh_sq 2
  have hℓsq : ∀ j, ll p.pole (ιw j) ^ 2 = 1 - gg p.pole (ιw j) ^ 2 := fun j => ll_sq hu (ιw j)
  have hℓ : ∀ j, 0 < ll p.pole (ιw j) := by
    intro j
    have h1 := hℓsq j
    have h2 := hg j
    have h3 := ll_nonneg p.pole (ιw j)
    nlinarith
  have hS0 : ∀ j, 0 ≤ sin (p.width (ιw j)) := fun j =>
    sin_nonneg_of_nonneg_of_le_pi (hb _) (by linarith [hL (ιw j), pi_pos])
  have hSle : ∀ j, sin (p.width (ιw j)) ≤ p.width (ιw j) := fun j => sin_le (hb _)
  have hsplit : ∑ i, p.width i = p.width 1 + ∑ j, p.width (ιw j) :=
    Fin.sum_univ_succAbove _ 1
  have hsum : ∑ j, p.width (ιw j) < π / 2 - p.width 1 := by linarith
  have hS1 : sin (p.width 1) = cos (π / 2 - p.width 1) := (cos_pi_div_two_sub _).symm
  have hw0 : ∀ j, 0 ≤ ww p.pole p.width (ιw j) := by
    intro j
    unfold ww
    apply div_nonneg _ (hℓ j).le
    have := mul_nonneg (abs_nonneg (gg p.pole (ιw j))) (sub_nonneg.mpr (sin_le_one (p.width 1)))
    linarith [hS0 j]
  -- the pair: wall 1 and a horizontal wall with `z_h ≥ 1/2`
  obtain ⟨h, hz⟩ := exists_wide p hp
  have hab : (0 : Fin 4) ≠ h.succ := (Fin.succ_ne_zero h).symm
  have hSa : p.s / 7 ≤ sin (p.width (ιw 0)) := by rw [ιw_zero]; exact R.sin0
  have hSb : p.s / 7 ≤ sin (p.width (ιw h.succ)) := by rw [ιw_succ]; exact R.sinh h hz
  have hF : |⟪ff p.pole (ιw 0), ff p.pole (ιw h.succ)⟫| ≤ 14 / 25 := by
    apply ff_inner_le hu (hℓ 0) (hℓ h.succ) (hg 0) (hg h.succ)
    rw [ιw_zero, ιw_succ]
    exact R.f0h_sq h
  -- the projected ball and Lemma 3.3
  have hR0 : 0 < cos (p.width 1) := by
    rw [← sin_pi_div_two_sub]
    exact sin_pos_of_pos_of_lt_pi R.U_pos (by linarith [width_nonneg p 1, pi_pos])
  have key := h33 (m := 4) (k := 4) (by norm_num) (cos (p.width 1)) hR0
    (fun j => ff p.pole (ιw j)) (fun j => norm_ff (hℓ j)) (fun j => cc p.pole p.width (ιw j))
    (fun j => ww p.pole p.width (ιw j)) hw0
  dsimp only at key
  have hρ := Finset.sum_le_sum fun (η : Fin 4 → Bool) (_ : η ∈ Finset.univ) =>
    rho_le_radius (by norm_num) hu hb hL hℓ η
  have hrad := lift_sum_le p.pole p.width
  have hsup : Finset.univ.sup' Finset.univ_nonempty (fun η : Fin 4 → Bool =>
      ‖∑ i, ((if η i then 1 else -1) * ww p.pole p.width (ιw i)) • ff p.pole (ιw i)‖) ≤
      ∑ j, p.width (ιw j) - (π / 2 - p.width 1) + sin (π / 2 - p.width 1) := by
    apply Finset.sup'_le
    intro η _
    have hσ : ∀ i, |(if η i then (1 : ℝ) else -1)| = 1 := by
      intro i; split_ifs <;> simp
    exact (pair_loss (fun j => ff p.pole (ιw j)) (fun j => norm_ff (hℓ j))
      (fun j => ww p.pole p.width (ιw j)) (fun i => if η i then (1 : ℝ) else -1) hw0 hσ hab).trans
      (numeric_core (s := p.s) (U := π / 2 - p.width 1) (S1 := sin (p.width 1))
        (F := |⟪ff p.pole (ιw 0), ff p.pole (ιw h.succ)⟫|) (bw := fun j => p.width (ιw j))
        (Sb := fun j => sin (p.width (ιw j))) (g := fun j => gg p.pole (ιw j))
        (ℓ := fun j => ll p.pole (ιw j)) (a := 0) (b := h.succ) R.s_pos R.s_le R.U_pos R.U_le
        hS1 hSle hS0 hsum hg hℓ hℓsq hSa hSb hF)
  have hfinal := key.trans (add_le_add hsup (hρ.trans hrad))
  have hcs : cos (p.width 1) = sin (π / 2 - p.width 1) := (sin_pi_div_two_sub _).symm
  unfold total
  linarith

end FiveZones
