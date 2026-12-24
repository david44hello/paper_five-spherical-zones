/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.Cap
public import SphericalZones.Radius
public import FiveZones.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Data.Fin.Tuple.Basic

/-! # Section 3.4: the projected cap, the planks, and lifting Euclidean cells

Wall `1` (paper wall 2) carries the cap. `tproj x` is the orthogonal projection of `x` to the
tangent space at the cap pole `u 1`. Every other wall `i` gives the plank
`|⟪ff i, y⟫ - cc i| ≤ ww i`: `ff i` is the normalized tangent projection of `u i`,
`ll i` its length, `gg i = ⟪u i, u 1⟫`, and the center `cc i` corresponds to the midpoint
`(1 + sin β₁) / 2 = (1 + cos U) / 2` of the omitted coordinate. A closed Euclidean ball of radius
`r` in a complementary sign region of the projected ball lifts to a spherical ball of radius `r`
in the spherical cell with the same signs and the positive sign on wall `1`. -/

@[expose] public section
noncomputable section
namespace FiveZones.SmallCap

open Real Set SphericalZones InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

variable {d : ℕ} (u : Fin 5 → Vec d) (β : Fin 5 → ℝ)

/-- The cosine `g_i = u_i · u_2` between pole `i` and the cap pole. -/
def gg (i : Fin 5) : ℝ := ⟪u i, u 1⟫

/-- Orthogonal projection to the tangent space at the cap pole. -/
def tproj (x : Vec d) : Vec d := x - ⟪x, u 1⟫ • u 1

/-- The length `ℓ_i` of the tangent projection of pole `i`. -/
def ll (i : Fin 5) : ℝ := ‖tproj u (u i)‖

/-- The unit plank normal `f_i`. -/
def ff (i : Fin 5) : Vec d := (ll u i)⁻¹ • tproj u (u i)

/-- The plank half-width `w_i = [sin β_i + |g_i| (1 - cos U) / 2] / ℓ_i`. -/
def ww (i : Fin 5) : ℝ := (sin (β i) + |gg u i| * (1 - sin (β 1)) / 2) / ll u i

/-- The plank center `c_i = -g_i (1 + cos U) / 2 / ℓ_i`. -/
def cc (i : Fin 5) : ℝ := -(gg u i * ((1 + sin (β 1)) / 2)) / ll u i

/-- The four plank walls `0, 2, 3, 4` (paper walls 1, 3, 4, 5). -/
def ιw : Fin 4 → Fin 5 := Fin.succAbove 1

/-- The spherical sign of a Euclidean sign vector: positive on the cap wall. -/
def liftSign (η : Fin 4 → Bool) : Signs 5 := Fin.insertNth 1 true η

/-- The closed complementary region of sign `η` in the projected ball of radius `cos β₁ = sin U`. -/
def region (η : Fin 4 → Bool) : Set (Vec d) :=
  {y | ‖y‖ ≤ cos (β 1) ∧ ∀ j, ww u β (ιw j) ≤
    (if η j then 1 else -1) * (⟪ff u (ιw j), y⟫ - cc u β (ιw j))}

variable {u β}

theorem liftSign_one (η : Fin 4 → Bool) : liftSign η 1 = true := by
  simp [liftSign]

theorem liftSign_ιw (η : Fin 4 → Bool) (j : Fin 4) : liftSign η (ιw j) = η j := by
  simp [liftSign, ιw]

theorem liftSign_injective : Function.Injective liftSign :=
  Fin.insertNth_right_injective (α := fun _ => Bool) true

theorem inner_tproj_pole (hu1 : ‖u 1‖ = 1) (x : Vec d) : ⟪tproj u x, u 1⟫ = 0 := by
  rw [tproj, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu1]
  ring

/-- `⟪a, y⟫ = ⟪tproj a, tproj y⟫ + ⟪a, u₁⟫ ⟪y, u₁⟫`. -/
theorem inner_decomp (hu1 : ‖u 1‖ = 1) (a y : Vec d) :
    ⟪a, y⟫ = ⟪tproj u a, tproj u y⟫ + ⟪a, u 1⟫ * ⟪y, u 1⟫ := by
  simp only [tproj, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq, hu1, real_inner_comm (u 1) a,
    real_inner_comm (u 1) y]
  ring

theorem norm_sq_decomp (hu1 : ‖u 1‖ = 1) (x : Vec d) :
    ‖x‖ ^ 2 = ‖tproj u x‖ ^ 2 + ⟪x, u 1⟫ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_decomp hu1 x x]
  ring

theorem norm_tproj_le (hu1 : ‖u 1‖ = 1) (x : Vec d) : ‖tproj u x‖ ≤ ‖x‖ := by
  have h := norm_sq_decomp hu1 x
  have h0 : ‖tproj u x‖ ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith [sq_nonneg ⟪x, u 1⟫]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h0

theorem tproj_sub (x y : Vec d) : tproj u x - tproj u y = tproj u (x - y) := by
  simp only [tproj, inner_sub_left, sub_smul]
  abel

theorem inner_tproj_tproj (hu1 : ‖u 1‖ = 1) (a y : Vec d) :
    ⟪tproj u a, tproj u y⟫ = ⟪tproj u a, y⟫ := by
  rw [show tproj u y = y - ⟪y, u 1⟫ • u 1 from rfl, inner_sub_right, real_inner_smul_right,
    inner_tproj_pole hu1]
  ring

theorem norm_ff {i : Fin 5} (hℓ : 0 < ll u i) : ‖ff u i‖ = 1 := by
  rw [ff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hℓ]
  exact inv_mul_cancel₀ hℓ.ne'

theorem tproj_pole_eq {i : Fin 5} (hℓ : 0 < ll u i) : tproj u (u i) = ll u i • ff u i := by
  rw [ff, smul_smul, mul_inv_cancel₀ hℓ.ne', one_smul]

/-- The chord is at most the arc. -/
theorem norm_sub_le_angle {x y : Vec d} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖y - x‖ ≤ angle x y := by
  have hcos : cos (angle x y) = ⟪x, y⟫ := by rw [cos_angle, hx, hy]; simp
  have h1 := Real.one_sub_sq_div_two_le_cos (x := angle x y)
  have hsq : ‖y - x‖ ^ 2 = 2 - 2 * ⟪x, y⟫ := by
    rw [norm_sub_sq_real, hx, hy, real_inner_comm]; ring
  have hθ := angle_nonneg x y
  nlinarith [norm_nonneg (y - x)]

/-- A closed ball inside the region reaches the boundary sphere and the planks by `r`. -/
theorem norm_add_le_of_ball (hu1 : ‖u 1‖ = 1) {η : Fin 4 → Bool} {z : Vec d} {r : ℝ}
    (hr : 0 < r) (hball : Metric.closedBall z r ⊆ region u β η) : ‖z‖ + r ≤ cos (β 1) := by
  by_cases hz0 : z = 0
  · have hmem : r • u 1 ∈ Metric.closedBall z r := by
      rw [Metric.mem_closedBall, hz0, dist_zero_right, norm_smul, hu1, mul_one,
        Real.norm_eq_abs, abs_of_pos hr]
    have h := (hball hmem).1
    rw [norm_smul, hu1, mul_one, Real.norm_eq_abs, abs_of_pos hr] at h
    rw [hz0, norm_zero]
    linarith
  · have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hmem : z + (r / ‖z‖) • z ∈ Metric.closedBall z r := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos hr hzn), div_mul_cancel₀ _ hzn.ne']
    have h := (hball hmem).1
    have heq : z + (r / ‖z‖) • z = (1 + r / ‖z‖) • z := by rw [add_smul, one_smul]
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), add_mul, one_mul,
      div_mul_cancel₀ _ hzn.ne'] at h
    exact h

theorem plank_of_ball (hℓ : ∀ j, 0 < ll u (ιw j)) {η : Fin 4 → Bool} {z : Vec d} {r : ℝ}
    (hr : 0 ≤ r) (hball : Metric.closedBall z r ⊆ region u β η) (j : Fin 4) :
    ww u β (ιw j) + r ≤ (if η j then 1 else -1) * (⟪ff u (ιw j), z⟫ - cc u β (ιw j)) := by
  have hf1 := norm_ff (hℓ j)
  by_cases hη : η j
  · have hmem : z - r • ff u (ιw j) ∈ Metric.closedBall z r := by
      rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, hf1,
        mul_one, Real.norm_eq_abs, abs_of_nonneg hr]
    have h := (hball hmem).2 j
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hf1] at h
    simp only [hη, ite_true, one_pow, mul_one, one_mul] at h ⊢
    linarith
  · have hmem : z + r • ff u (ιw j) ∈ Metric.closedBall z r := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hf1, mul_one,
        Real.norm_eq_abs, abs_of_nonneg hr]
    have h := (hball hmem).2 j
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hf1] at h
    simp only [hη, ite_false, Bool.false_eq_true, one_pow, mul_one] at h ⊢
    linarith

/-- One plank wall: the strict exterior side of the plank forces the spherical sign. -/
theorem wall_ineq {ℓ A D g h S1 w c r sb : ℝ} (hℓ : 0 < ℓ) (hpj : w + r ≤ A - c) (hD : |D| < r)
    (hw : ℓ * w = sb + |g| * (1 - S1) / 2) (hc : ℓ * c = -(g * ((1 + S1) / 2)))
    (hS1h : S1 < h) (hh1 : h ≤ 1) : sb < ℓ * A + ℓ * D + g * h := by
  have h1 : ℓ * (w + r) ≤ ℓ * (A - c) := mul_le_mul_of_nonneg_left hpj hℓ.le
  have h2 : -(ℓ * r) < ℓ * D := by
    have : |ℓ * D| < ℓ * r := by
      rw [abs_mul, abs_of_pos hℓ]; exact mul_lt_mul_of_pos_left hD hℓ
    linarith [neg_abs_le (ℓ * D)]
  have h3 : -(|g| * ((1 - S1) / 2)) ≤ g * (h - (1 + S1) / 2) := by
    have hm : |h - (1 + S1) / 2| ≤ (1 - S1) / 2 := by
      rw [abs_le]; constructor <;> linarith
    have : |g * (h - (1 + S1) / 2)| ≤ |g| * ((1 - S1) / 2) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hm (abs_nonneg g)
    linarith [neg_abs_le (g * (h - (1 + S1) / 2))]
  linarith

/-- **Lifting** (Section 3.4): a closed Euclidean ball of radius `r > 0` in the region of sign `η`
gives a spherical ball of radius `r` in the cell of sign `liftSign η`. -/
theorem lift_fits (hd : 2 ≤ d) (hu : ∀ i, ‖u i‖ = 1) (hb : ∀ i, 0 ≤ β i)
    (hL : ∀ i, β i ≤ π / 2) (hℓ : ∀ j, 0 < ll u (ιw j)) {η : Fin 4 → Bool} {z : Vec d} {r : ℝ}
    (hr : 0 < r) (hball : Metric.closedBall z r ⊆ region u β η) :
    ∃ x, Fits u β (liftSign η) x r := by
  have hu1 := hu 1
  have hS1 : 0 ≤ sin (β 1) := sin_nonneg_of_nonneg_of_le_pi (hb 1) (by linarith [hL 1, pi_pos])
  have hR : 0 ≤ cos (β 1) := cos_nonneg_of_mem_Icc ⟨by linarith [hb 1, pi_pos], hL 1⟩
  have hRS : cos (β 1) ^ 2 + sin (β 1) ^ 2 = 1 := cos_sq_add_sin_sq (β 1)
  have hR1 : cos (β 1) ≤ 1 := cos_le_one _
  have hzR := norm_add_le_of_ball hu1 hr hball
  have hpl := plank_of_ball hℓ hr.le hball
  obtain ⟨zp, hzp⟩ : ∃ zp, zp = tproj u z := ⟨_, rfl⟩
  have hzp_le : ‖zp‖ ≤ ‖z‖ := hzp ▸ norm_tproj_le hu1 z
  have hzp0 : 0 ≤ ‖zp‖ := norm_nonneg _
  have hzp1 : ‖zp‖ ≤ 1 - r := by linarith
  have hzr_sq : r ^ 2 ≤ 1 - ‖zp‖ ^ 2 := by
    nlinarith [mul_le_mul hzp1 hzp1 hzp0 (by linarith : (0 : ℝ) ≤ 1 - r)]
  obtain ⟨hz, hhz⟩ : ∃ hz, hz = √(1 - ‖zp‖ ^ 2) := ⟨_, rfl⟩
  have hz_ge : r ≤ hz := by
    rw [hhz, Real.le_sqrt hr.le (by linarith [sq_nonneg r])]
    exact hzr_sq
  have hz_sq : hz ^ 2 = 1 - ‖zp‖ ^ 2 := by
    rw [hhz]; exact Real.sq_sqrt (by linarith [sq_nonneg r])
  obtain ⟨x, hx⟩ : ∃ x, x = zp + hz • u 1 := ⟨_, rfl⟩
  have hzp_perp : ⟪zp, u 1⟫ = 0 := hzp ▸ inner_tproj_pole hu1 z
  have hxu : ⟪x, u 1⟫ = hz := by
    rw [hx, inner_add_left, hzp_perp, real_inner_smul_left, real_inner_self_eq_norm_sq, hu1]
    ring
  have htx : tproj u x = zp := by
    rw [tproj, hxu, hx, add_sub_cancel_right]
  have hx1 : ‖x‖ = 1 := by
    have h := norm_sq_decomp hu1 x
    rw [htx, hxu, hz_sq] at h
    have h2 : ‖x‖ ^ 2 = 1 := by linarith
    have := norm_nonneg x
    nlinarith
  refine ⟨x, (cap_fits_iff hd hu hb hL hx1 hr).mp ?_⟩
  rintro y ⟨hy1, hyang⟩
  have hyx : ‖y - x‖ < r := (norm_sub_le_angle hx1 hy1).trans_lt hyang
  obtain ⟨yp, hyp⟩ : ∃ yp, yp = tproj u y := ⟨_, rfl⟩
  have hdiff : ‖yp - zp‖ < r := by
    rw [hyp, ← htx, tproj_sub]
    exact (norm_tproj_le hu1 _).trans_lt hyx
  obtain ⟨h, hh⟩ : ∃ h, h = ⟪y, u 1⟫ := ⟨_, rfl⟩
  have hyp_sq : ‖yp‖ ^ 2 = 1 - h ^ 2 := by
    have := norm_sq_decomp hu1 y
    rw [hy1, ← hyp, ← hh] at this
    linarith
  have hyp_lt : ‖yp‖ < cos (β 1) := by
    have := norm_sub_norm_le yp zp
    linarith
  have hh_sq : sin (β 1) ^ 2 < h ^ 2 := by
    have h0 := norm_nonneg yp
    have : ‖yp‖ ^ 2 < cos (β 1) ^ 2 := by
      nlinarith [mul_pos (sub_pos.mpr hyp_lt) (by linarith : 0 < cos (β 1) + ‖yp‖)]
    linarith
  have hh_pos : 0 < h := by
    have h1 : h = hz + ⟪y - x, u 1⟫ := by rw [hh, inner_sub_left, hxu]; ring
    have h2 : -‖y - x‖ ≤ ⟪y - x, u 1⟫ := by
      have := abs_real_inner_le_norm (y - x) (u 1)
      rw [hu1, mul_one] at this
      exact neg_le_of_abs_le this
    linarith
  have hh_gt : sin (β 1) < h := by nlinarith
  have hh_le : h ≤ 1 := by
    have := real_inner_le_norm y (u 1)
    rw [hy1, hu1, mul_one] at this
    rw [hh]; exact this
  refine ⟨hy1, fun i => ?_⟩
  rcases Fin.eq_self_or_eq_succAbove 1 i with rfl | ⟨j, rfl⟩
  · have ho : oriented u (liftSign η) 1 = u 1 := by simp [oriented, liftSign_one]
    rw [ho, real_inner_comm, ← hh]
    exact hh_gt
  · show sin (β (ιw j)) < ⟪oriented u (liftSign η) (ιw j), y⟫
    have hℓj := hℓ j
    have hf1 : ‖ff u (ιw j)‖ = 1 := norm_ff hℓj
    have hfz : ⟪ff u (ιw j), zp⟫ = ⟪ff u (ιw j), z⟫ := by
      rw [ff, real_inner_smul_left, real_inner_smul_left, hzp, inner_tproj_tproj hu1]
    have hdec : ⟪u (ιw j), y⟫ = ll u (ιw j) * ⟪ff u (ιw j), z⟫ +
        ll u (ιw j) * ⟪ff u (ιw j), yp - zp⟫ + gg u (ιw j) * h := by
      rw [inner_decomp hu1 (u (ιw j)) y, tproj_pole_eq hℓj, real_inner_smul_left, ← hyp, ← hh,
        inner_sub_right, hfz, gg]
      ring
    have hD : |⟪ff u (ιw j), yp - zp⟫| < r := by
      have := abs_real_inner_le_norm (ff u (ιw j)) (yp - zp)
      rw [hf1, one_mul] at this
      exact this.trans_lt hdiff
    have hw : ll u (ιw j) * ww u β (ιw j) =
        sin (β (ιw j)) + |gg u (ιw j)| * (1 - sin (β 1)) / 2 := by
      rw [ww, mul_comm, div_mul_cancel₀ _ hℓj.ne']
    have hc : ll u (ιw j) * cc u β (ιw j) = -(gg u (ιw j) * ((1 + sin (β 1)) / 2)) := by
      rw [cc, mul_comm, div_mul_cancel₀ _ hℓj.ne']
    have hpj := hpl j
    have ho : oriented u (liftSign η) (ιw j) = if η j then u (ιw j) else -(u (ιw j)) := by
      simp [oriented, liftSign_ιw]
    rw [ho]
    by_cases hη : η j
    · simp only [hη, ite_true, one_mul] at hpj ⊢
      rw [hdec]
      exact wall_ineq hℓj hpj hD hw hc hh_gt hh_le
    · simp only [hη, ite_false, Bool.false_eq_true, neg_one_mul] at hpj ⊢
      rw [inner_neg_left, hdec]
      have := wall_ineq (A := -⟪ff u (ιw j), z⟫) (D := -⟪ff u (ιw j), yp - zp⟫)
        (g := -gg u (ιw j)) (c := -cc u β (ιw j)) (w := ww u β (ιw j)) (r := r)
        (sb := sin (β (ιw j))) (S1 := sin (β 1)) (h := h) hℓj (by linarith) (by rwa [abs_neg])
        (by rw [abs_neg]; exact hw) (by rw [mul_neg, hc]; ring) hh_gt hh_le
      linarith

/-- The Euclidean inradius of a region is at most the spherical radius of its lifted sign. -/
theorem rho_le_radius (hd : 2 ≤ d) (hu : ∀ i, ‖u i‖ = 1) (hb : ∀ i, 0 ≤ β i)
    (hL : ∀ i, β i ≤ π / 2) (hℓ : ∀ j, 0 < ll u (ιw j)) (η : Fin 4 → Bool) :
    sSup {r : ℝ | 0 ≤ r ∧ ∃ z, Metric.closedBall z r ⊆ region u β η} ≤
      radius u β (liftSign η) := by
  apply Real.sSup_le _ (radius_nonneg _ _ _)
  rintro r ⟨hr0, z, hz⟩
  rcases hr0.lt_or_eq with hr | rfl
  · obtain ⟨x, hx⟩ := lift_fits hd hu hb hL hℓ hr hz
    exact le_radius_of_fits (by norm_num) hx
  · exact radius_nonneg _ _ _

end FiveZones.SmallCap
