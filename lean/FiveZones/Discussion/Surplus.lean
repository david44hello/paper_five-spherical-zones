/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Discussion.Common
public import FiveZones.Bridge

/-! # Section 6: why a uniform positive surplus is impossible

We exhibit, for every `ε > 0`, admissible parameters with `Φ < π/2 + ε`. Take `α = κ`, `t = t_m`
(so `δ = 0` and the two distinguished scaled poles are `(1/(2κ), ± H)`), and the isosceles triangle
`A₀ = A₁ = arccos x`, `A₂ = π - 2 arccos x` with `x = √((1-κ)/2)`, so `cos A₂ = κ`. In the paper's
notation the narrowest wall `h` is the horizontal wall of `A₂` (index 4) and `j, k` are indices
2, 3. Every fitted ball gives scaled readings `|v_i| sin (β_i + r) ≤ ⟪± v_i, X⟫`; a positive
combination of these against an explicit vector bounds `r`:

* cells with opposite distinguished signs: `v₀ - v₁ = (0, 2H, 0, 0)`, so `sin r ≤ 2κH`;
* both `j, k` positive: `2κ(v₀ + v₁) + v_j + v_k = (2x/s)(0, 0, -x, y)`, so `sin r ≤ 1/s - 1`;
* `j, k, h` all negative: `-v_j - v_k - 2κ v_h = (2 + 2κ) e₀`, so `r ≤ β_h`;
* `j, k` of opposite signs: `±(v_j - v_k)` has length `2y/(sx)`, so `1 - cos r ≤ y/(sx) - 1`;
* the remaining pair (`j, k` negative, `h` positive) and its partner (`j` positive) are the two
  lenses of the walls `j, k`; by the triangle inequality for angles their radii sum to at most
  `π/2 - β_j - β_k`.

All error terms are `O(√κ)`. -/

@[expose] public section
noncomputable section
namespace FiveZones
namespace Discussion

open Real Set SphericalZones InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

/-! ## General facts -/

theorem angle_bound {u : Fin 5 → Vec 4} {β : Fin 5 → ℝ} {e : Signs 5} {X : Vec 4} {r : ℝ}
    (h : Fits u β e X r) (i j : Fin 5) :
    angle (oriented u e i) (oriented u e j) ≤ π - β i - β j - 2 * r := by
  have hi := h.2 i
  have hj := h.2 j
  have ht := angle_le_angle_add_angle (oriented u e i) X (oriented u e j)
  rw [angle_comm (oriented u e i) X] at ht
  simp only [SphericalZones.L] at hi hj
  linarith

theorem total_eq_pairReps (u : Fin 5 → Vec 4) (β : Fin 5 → ℝ) :
    total u β = ∑ i, β i + ∑ e ∈ (pairReps : Finset (Signs 5)), radius u β e := by
  unfold total
  congr 1
  rw [sum_signs_eq_pairReps]
  simp_rw [radius_neg_sign]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro e _
  ring

theorem sum_pairReps_eq (f : Signs 5 → ℝ) :
    ∑ e ∈ (pairReps : Finset (Signs 5)), f e =
      ∑ b : Bool × Bool × Bool × Bool, f ![true, b.1, b.2.1, b.2.2.1, b.2.2.2] := by
  refine Finset.sum_nbij' (fun e => (e 1, e 2, e 3, e 4))
    (fun b => ![true, b.1, b.2.1, b.2.2.1, b.2.2.2]) ?_ ?_ ?_ ?_ ?_
  · intro e _
    simp
  · intro b _
    simp [mem_pairReps]
  · intro e he
    have he' : e 0 = true := by simpa [mem_pairReps] using he
    funext k
    fin_cases k <;> simp [he']
  · intro b _
    rfl
  · intro e he
    have he' : e 0 = true := by simpa [mem_pairReps] using he
    congr 1
    funext k
    fin_cases k <;> simp [he']

/-! ## The example -/

def xk (κ : ℝ) : ℝ := √((1 - κ) / 2)
def yk (κ : ℝ) : ℝ := √((1 + κ) / 2)

/-- `α = κ`, `t = t_m`, `A = (arccos x, arccos x, π - 2 arccos x)`. -/
def ex (κ : ℝ) : Params where
  α := κ
  t := (1 - 2 * κ) / (1 + 2 * κ)
  A := ![arccos (xk κ), arccos (xk κ), π - 2 * arccos (xk κ)]

/-- `1/κ`, `1/(s x)`, `1/(s κ)`, `1/s` as atoms. -/
def ik (κ : ℝ) : ℝ := 1 / κ
def wk (κ : ℝ) : ℝ := 1 / ((ex κ).s * xk κ)
def vk (κ : ℝ) : ℝ := 1 / ((ex κ).s * κ)
def sk (κ : ℝ) : ℝ := 1 / (ex κ).s

section Example

variable {κ : ℝ}

theorem xk_sq (hκ : κ ≤ 1 / 10) : xk κ ^ 2 = (1 - κ) / 2 := Real.sq_sqrt (by linarith)
theorem yk_sq (hκ0 : 0 < κ) : yk κ ^ 2 = (1 + κ) / 2 := Real.sq_sqrt (by linarith)
theorem xk_pos (hκ : κ ≤ 1 / 10) : 0 < xk κ := Real.sqrt_pos.mpr (by linarith)
theorem yk_pos (hκ0 : 0 < κ) : 0 < yk κ := Real.sqrt_pos.mpr (by linarith)

theorem xk_lt_one (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 10) : xk κ < 1 := by
  nlinarith [xk_sq hκ, xk_pos hκ]

theorem xy_sum (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 10) : xk κ ^ 2 + yk κ ^ 2 = 1 := by
  rw [xk_sq hκ, yk_sq hκ0]; ring

theorem cos_arccos_xk (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 10) : cos (arccos (xk κ)) = xk κ :=
  Real.cos_arccos (by linarith [xk_pos hκ]) (xk_lt_one hκ0 hκ).le

theorem sin_arccos_xk (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 10) : sin (arccos (xk κ)) = yk κ := by
  rw [Real.sin_arccos, xk_sq hκ]
  unfold yk
  congr 1
  ring

theorem cos_A2 (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 10) : cos (π - 2 * arccos (xk κ)) = κ := by
  rw [Real.cos_pi_sub, Real.cos_two_mul, cos_arccos_xk hκ0 hκ, xk_sq hκ]
  ring

theorem sin_A2 (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 10) :
    sin (π - 2 * arccos (xk κ)) = 2 * xk κ * yk κ := by
  rw [Real.sin_pi_sub, Real.sin_two_mul, sin_arccos_xk hκ0 hκ, cos_arccos_xk hκ0 hκ]
  ring

theorem ex_admissible (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 10) : (ex κ).Admissible where
  α_pos := hκ0
  α_lt := by show κ < 1 / 2; linarith
  t_pos := by
    show 0 < (1 - 2 * κ) / (1 + 2 * κ)
    apply div_pos <;> linarith
  t_le := le_refl _
  A_pos := by
    intro h
    fin_cases h
    · show 0 < arccos (xk κ)
      exact Real.arccos_pos.mpr (xk_lt_one hκ0 hκ)
    · show 0 < arccos (xk κ)
      exact Real.arccos_pos.mpr (xk_lt_one hκ0 hκ)
    · show 0 < π - 2 * arccos (xk κ)
      have := Real.arccos_lt_pi_div_two.mpr (xk_pos hκ)
      linarith
  A_lt := by
    intro h
    fin_cases h
    · show arccos (xk κ) < π / 2
      exact Real.arccos_lt_pi_div_two.mpr (xk_pos hκ)
    · show arccos (xk κ) < π / 2
      exact Real.arccos_lt_pi_div_two.mpr (xk_pos hκ)
    · show π - 2 * arccos (xk κ) < π / 2
      by_contra hc
      push_neg at hc
      have h1 := Real.arccos_nonneg (xk κ)
      have h2 := Real.cos_nonpos_of_pi_div_two_le_of_le hc (by linarith [pi_pos])
      rw [cos_A2 hκ0 hκ] at h2
      linarith
  A_sum := by
    show arccos (xk κ) + arccos (xk κ) + (π - 2 * arccos (xk κ)) = π
    ring

theorem ex_t : (ex κ).t = (1 - 2 * κ) / (1 + 2 * κ) := rfl

theorem ex_tj_lt (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 10) : (ex κ).tj < (ex κ).t := by
  show (1 - 2 * κ) / 2 < (1 - 2 * κ) / (1 + 2 * κ)
  rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
  nlinarith [mul_pos (by linarith : (0 : ℝ) < 1 - 2 * κ) (by linarith : (0 : ℝ) < 1 - 2 * κ)]

theorem ex_tw (hκ0 : 0 < κ) : (ex κ).t * (1 + 2 * κ) = 1 - 2 * κ := by
  rw [ex_t]
  exact div_mul_cancel₀ _ (by linarith)

theorem ex_δ (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 10) : (ex κ).δ = 0 := by
  rw [Params.δ_of_gt (ex_tj_lt hκ0 hκ)]
  have hw := ex_tw hκ0
  have : 1 - 4 * (ex κ).α ^ 2 - (1 + 2 * (ex κ).α) ^ 2 * (ex κ).t = 0 := by
    show 1 - 4 * κ ^ 2 - (1 + 2 * κ) ^ 2 * (ex κ).t = 0
    linear_combination (-(1 + 2 * κ)) * hw
  rw [this, zero_div, Real.sqrt_zero, mul_zero]

theorem ex_H0 (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 10) : (ex κ).H0 = ik κ :=
  Params.H0_of_gt (ex_admissible hκ0 hκ) (ex_tj_lt hκ0 hκ)

theorem ex_ik (hκ0 : 0 < κ) : κ * ik κ = 1 := by
  unfold ik
  field_simp

theorem ex_αH0 (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 10) : (ex κ).α * (ex κ).H0 = 1 := by
  rw [ex_H0 hκ0 hκ]
  exact ex_ik hκ0

theorem ex_s_pos (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 10) : 0 < (ex κ).s :=
  Params.s_pos (ex_admissible hκ0 hκ)

theorem ex_s_sq (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 10) : (ex κ).s ^ 2 = (ex κ).t :=
  Params.s_sq (ex_admissible hκ0 hκ)

theorem ex_t_ge (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 10) : 2 / 3 ≤ (ex κ).t := by
  have hw := ex_tw hκ0
  nlinarith

theorem ex_t_le (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 10) : 1 - (ex κ).t ≤ 4 * κ := by
  have hw := ex_tw hκ0
  have ht1 := Params.t_lt_one (ex_admissible hκ0 hκ)
  nlinarith [mul_le_mul_of_nonneg_left ht1.le hκ0.le]

theorem ex_s_le (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 10) : (ex κ).s ≤ 1 := by
  have h := ex_s_sq hκ0 hκ
  have hs := ex_s_pos hκ0 hκ
  have ht1 := Params.t_lt_one (ex_admissible hκ0 hκ)
  nlinarith

theorem ex_s_ge (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 10) : 2 / 3 ≤ (ex κ).s := by
  have h := ex_s_sq hκ0 hκ
  have ht := ex_t_ge hκ0 hκ
  have hs := ex_s_pos hκ0 hκ
  nlinarith

theorem ex_one_sub_s (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 10) : 1 - (ex κ).s ≤ 4 * κ := by
  have h := ex_s_sq hκ0 hκ
  have hle := ex_s_le hκ0 hκ
  have hs := ex_s_pos hκ0 hκ
  have ht := ex_t_le hκ0 hκ
  nlinarith [mul_le_mul_of_nonneg_left hle hs.le]

theorem ex_z0 (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 10) : (ex κ).z 0 = xk κ := cos_arccos_xk hκ0 hκ
theorem ex_z1 (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 10) : (ex κ).z 1 = xk κ := cos_arccos_xk hκ0 hκ
theorem ex_z2 (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 10) : (ex κ).z 2 = κ := cos_A2 hκ0 hκ

/-! ### The scaled poles -/

theorem ex_v0 (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 10) :
    (ex κ).scaledPole 0 = !₂[1 / 2 * ik κ, (ex κ).H, 0, 0] := by
  rw [Params.scaledPole_zero, ex_δ hκ0 hκ, ex_H0 hκ0 hκ, add_zero]

theorem ex_v1 (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 10) :
    (ex κ).scaledPole 1 = !₂[1 / 2 * ik κ, -(ex κ).H, 0, 0] := by
  rw [Params.scaledPole_one, ex_δ hκ0 hκ, ex_H0 hκ0 hκ, sub_zero]

theorem ex_v2 (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 10) :
    (ex κ).scaledPole 2 = !₂[-1, 0, -wk κ, 0] := by
  show !₂[-((ex κ).α * (ex κ).H0), 0, (ex κ).n₁ 0 / ((ex κ).s * (ex κ).z 0),
    (ex κ).n₂ 0 / ((ex κ).s * (ex κ).z 0)] = _
  rw [ex_αH0 hκ0 hκ, ex_z0 hκ0 hκ]
  have h1 : (ex κ).n₁ 0 = -1 := rfl
  have h2 : (ex κ).n₂ 0 = 0 := rfl
  rw [h1, h2, zero_div, neg_div]
  rfl

theorem ex_v3 (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 10) :
    (ex κ).scaledPole 3 = !₂[-1, 0, κ * wk κ, 2 * xk κ * yk κ * wk κ] := by
  show !₂[-((ex κ).α * (ex κ).H0), 0, (ex κ).n₁ 1 / ((ex κ).s * (ex κ).z 1),
    (ex κ).n₂ 1 / ((ex κ).s * (ex κ).z 1)] = _
  rw [ex_αH0 hκ0 hκ, ex_z1 hκ0 hκ]
  have h1 : (ex κ).n₁ 1 = κ := cos_A2 hκ0 hκ
  have h2 : (ex κ).n₂ 1 = 2 * xk κ * yk κ := sin_A2 hκ0 hκ
  rw [h1, h2]
  unfold wk
  rw [mul_one_div, mul_one_div]

theorem ex_v4 (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 10) :
    (ex κ).scaledPole 4 = !₂[-1, 0, xk κ * vk κ, -(yk κ * vk κ)] := by
  show !₂[-((ex κ).α * (ex κ).H0), 0, (ex κ).n₁ 2 / ((ex κ).s * (ex κ).z 2),
    (ex κ).n₂ 2 / ((ex κ).s * (ex κ).z 2)] = _
  rw [ex_αH0 hκ0 hκ, ex_z2 hκ0 hκ]
  have h1 : (ex κ).n₁ 2 = xk κ := cos_arccos_xk hκ0 hκ
  have h2 : (ex κ).n₂ 2 = -yk κ := by
    show -sin (arccos (xk κ)) = _
    rw [sin_arccos_xk hκ0 hκ]
  rw [h1, h2]
  unfold vk
  rw [mul_one_div, mul_one_div, neg_div]

theorem ex_v_ne (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 10) (i : Fin 5) : (ex κ).scaledPole i ≠ 0 := by
  have hik : 0 < ik κ := by unfold ik; positivity
  fin_cases i
  · show (ex κ).scaledPole 0 ≠ 0
    rw [ex_v0 hκ0 hκ]; exact lit_ne_zero (by positivity)
  · show (ex κ).scaledPole 1 ≠ 0
    rw [ex_v1 hκ0 hκ]; exact lit_ne_zero (by positivity)
  · show (ex κ).scaledPole 2 ≠ 0
    rw [ex_v2 hκ0 hκ]; exact lit_ne_zero (by norm_num)
  · show (ex κ).scaledPole 3 ≠ 0
    rw [ex_v3 hκ0 hκ]; exact lit_ne_zero (by norm_num)
  · show (ex κ).scaledPole 4 ≠ 0
    rw [ex_v4 hκ0 hκ]; exact lit_ne_zero (by norm_num)

/-! ### Relations between the atoms -/

theorem ex_wk_pos (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 10) : 0 < wk κ := by
  have := ex_s_pos hκ0 hκ
  have := xk_pos hκ
  unfold wk; positivity

theorem ex_vk_pos (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 10) : 0 < vk κ := by
  have := ex_s_pos hκ0 hκ
  unfold vk; positivity

theorem ex_wk_x (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 10) : wk κ * xk κ = sk κ := by
  have hs := (ex_s_pos hκ0 hκ).ne'
  have hx := (xk_pos hκ).ne'
  unfold wk sk
  rw [div_mul_eq_mul_div, one_mul, div_eq_div_iff (mul_ne_zero hs hx) hs]
  ring

theorem ex_vk_κ (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 10) : vk κ * κ = sk κ := by
  have hs := (ex_s_pos hκ0 hκ).ne'
  unfold vk sk
  rw [div_mul_eq_mul_div, one_mul, div_eq_div_iff (mul_ne_zero hs hκ0.ne') hs]
  ring

theorem ex_sk_s (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 10) : sk κ * (ex κ).s = 1 := by
  unfold sk
  exact one_div_mul_cancel (ex_s_pos hκ0 hκ).ne'

theorem ex_sk_ge (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 10) : 1 ≤ sk κ := by
  have h := ex_sk_s hκ0 hκ
  have hle := ex_s_le hκ0 hκ
  have hs := ex_s_pos hκ0 hκ
  nlinarith

theorem ex_sk_le (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 10) : sk κ - 1 ≤ 6 * κ := by
  have h := ex_sk_s hκ0 hκ
  have hge := ex_s_ge hκ0 hκ
  have hs := ex_s_pos hκ0 hκ
  have h1 := ex_one_sub_s hκ0 hκ
  have hsk := ex_sk_ge hκ0 hκ
  -- sk - 1 = sk (1 - s) and sk ≤ 3/2
  have hsk2 : sk κ ≤ 3 / 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ sk κ),
    mul_le_mul_of_nonneg_right hsk2 (by linarith : (0 : ℝ) ≤ 4 * κ)]

theorem ex_kwy (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 10) : κ ^ 2 + 4 * xk κ ^ 2 * yk κ ^ 2 = 1 := by
  rw [xk_sq hκ, yk_sq hκ0]; ring

/-! ### The norms -/

theorem ex_N0_sq (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 10) :
    ‖(ex κ).scaledPole 0‖ ^ 2 = (1 / 2 * ik κ) ^ 2 + (ex κ).H ^ 2 := by
  rw [ex_v0 hκ0 hκ, norm_sq_lit]; ring

theorem ex_N1_eq (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 10) :
    ‖(ex κ).scaledPole 1‖ = ‖(ex κ).scaledPole 0‖ := by
  apply eq_of_sq_eq' (norm_nonneg _) (norm_nonneg _)
  rw [ex_N0_sq hκ0 hκ, ex_v1 hκ0 hκ, norm_sq_lit]; ring

theorem ex_N0_ge (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 10) : 1 / 2 * ik κ ≤ ‖(ex κ).scaledPole 0‖ := by
  have h := ex_N0_sq hκ0 hκ
  exact (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (ex κ).H]) (norm_nonneg _)).2

theorem ex_N2_sq (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 10) :
    ‖(ex κ).scaledPole 2‖ ^ 2 = 1 + wk κ ^ 2 := by
  rw [ex_v2 hκ0 hκ, norm_sq_lit]; ring

theorem ex_N3_eq (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 10) :
    ‖(ex κ).scaledPole 3‖ = ‖(ex κ).scaledPole 2‖ := by
  apply eq_of_sq_eq' (norm_nonneg _) (norm_nonneg _)
  rw [ex_N2_sq hκ0 hκ, ex_v3 hκ0 hκ, norm_sq_lit]
  linear_combination (wk κ ^ 2) * ex_kwy hκ0 hκ

theorem ex_N2_ge (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 10) : 1 ≤ ‖(ex κ).scaledPole 2‖ := by
  have h := ex_N2_sq hκ0 hκ
  exact (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (wk κ)]) (norm_nonneg _)).2

theorem ex_N3_ge (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 10) : 1 ≤ ‖(ex κ).scaledPole 3‖ := by
  rw [ex_N3_eq hκ0 hκ]; exact ex_N2_ge hκ0 hκ

theorem ex_N4_sq (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 10) :
    ‖(ex κ).scaledPole 4‖ ^ 2 = 1 + vk κ ^ 2 := by
  rw [ex_v4 hκ0 hκ, norm_sq_lit]
  linear_combination (vk κ ^ 2) * xy_sum hκ0 hκ

theorem ex_N4_ge (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 10) : vk κ ≤ ‖(ex κ).scaledPole 4‖ := by
  have h := ex_N4_sq hκ0 hκ
  exact (abs_le_of_sq_le_sq' (by nlinarith) (norm_nonneg _)).2

theorem ex_N4_ge_one (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 10) : 1 ≤ ‖(ex κ).scaledPole 4‖ := by
  have h := ex_N4_sq hκ0 hκ
  exact (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (vk κ)]) (norm_nonneg _)).2

theorem ex_pole_unit (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 10) (i : Fin 5) : ‖(ex κ).pole i‖ = 1 := by
  show ‖‖(ex κ).scaledPole i‖⁻¹ • (ex κ).scaledPole i‖ = 1
  have hn : 0 < ‖(ex κ).scaledPole i‖ := norm_pos_iff.mpr (ex_v_ne hκ0 hκ i)
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']

theorem ex_width_nonneg (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 10) (i : Fin 5) : 0 ≤ (ex κ).width i :=
  Real.arcsin_nonneg.mpr (by positivity)

theorem ex_width_le (i : Fin 5) : (ex κ).width i ≤ π / 2 := Real.arcsin_le_pi_div_two _

/-! ### The cells -/

variable {e f : Signs 5}

theorem unit_X1 {X : Vec 4} (hX : ‖X‖ = 1) : X 1 ≤ 1 := by
  nlinarith [unit_coords hX, sq_nonneg (X 0), sq_nonneg (X 2), sq_nonneg (X 3),
    sq_nonneg (X 1 - 1)]

theorem unit_X0 {X : Vec 4} (hX : ‖X‖ = 1) : X 0 ≤ 1 := by
  nlinarith [unit_coords hX, sq_nonneg (X 1), sq_nonneg (X 2), sq_nonneg (X 3),
    sq_nonneg (X 0 - 1)]

theorem unit_X23 {X : Vec 4} (hX : ‖X‖ = 1) : X 2 ^ 2 + X 3 ^ 2 ≤ 1 := by
  nlinarith [unit_coords hX, sq_nonneg (X 1), sq_nonneg (X 0)]

/-- Opposite distinguished signs: `sin r ≤ 2κH`. -/
theorem radA (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 10) (he0 : e 0 = true) (he1 : e 1 = false) :
    radius (ex κ).pole (ex κ).width e ≤ 2 * (2 * κ * (ex κ).H) := by
  have hH := Params.H_pos (ex_admissible hκ0 hκ)
  apply radius_le_of_forall (by positivity)
  intro X r hr hfit
  have hv := ex_v_ne hκ0 hκ
  have h0 := wall_sin (v := (ex κ).scaledPole) hv hfit hr.le 0
  have h1 := wall_sin (v := (ex κ).scaledPole) hv hfit hr.le 1
  have hrle := fits_r_le (v := (ex κ).scaledPole) hv hfit hr.le
  have hN0 := ex_N0_ge hκ0 hκ
  rw [ex_N1_eq hκ0 hκ] at h1
  generalize ‖(ex κ).scaledPole 0‖ = N0 at h0 h1 hN0
  rw [oriented_true' he0, ex_v0 hκ0 hκ, inner_lit] at h0
  rw [oriented_false' he1, ex_v1 hκ0 hκ, inner_neg_left, inner_lit] at h1
  have hX1 := unit_X1 hfit.1
  have hs : 0 ≤ sin r := Real.sin_nonneg_of_nonneg_of_le_pi hr.le (by linarith [pi_pos])
  have hik := ex_ik hκ0
  have hm1 := mul_le_mul_of_nonneg_right hN0 hs
  have hm2 := mul_le_mul_of_nonneg_left hX1 hH.le
  have key : 1 / 2 * ik κ * sin r ≤ (ex κ).H := by linarith
  have e1 : 2 * κ * (1 / 2 * ik κ * sin r) = sin r := by
    rw [show 2 * κ * (1 / 2 * ik κ * sin r) = (κ * ik κ) * sin r by ring, hik, one_mul]
  have key2 := mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ 2 * κ)
  rw [e1] at key2
  exact le_two_mul_of_sin_le hr.le hrle key2

/-- Both `j, k` positive with both distinguished signs positive: `sin r ≤ 1/s - 1`. -/
theorem radB78 (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 10) (he0 : e 0 = true) (he1 : e 1 = true)
    (he2 : e 2 = true) (he3 : e 3 = true) :
    radius (ex κ).pole (ex κ).width e ≤ 2 * (sk κ - 1) := by
  have hsk := ex_sk_ge hκ0 hκ
  apply radius_le_of_forall (by linarith)
  intro X r hr hfit
  have hv := ex_v_ne hκ0 hκ
  have h0 := wall_sin (v := (ex κ).scaledPole) hv hfit hr.le 0
  have h1 := wall_sin (v := (ex κ).scaledPole) hv hfit hr.le 1
  have h2 := wall_one (v := (ex κ).scaledPole) hv hfit hr.le 2 (ex_N2_ge hκ0 hκ)
  have h3 := wall_one (v := (ex κ).scaledPole) hv hfit hr.le 3 (ex_N3_ge hκ0 hκ)
  have hrle := fits_r_le (v := (ex κ).scaledPole) hv hfit hr.le
  have hN0 := ex_N0_ge hκ0 hκ
  rw [ex_N1_eq hκ0 hκ] at h1
  generalize ‖(ex κ).scaledPole 0‖ = N0 at h0 h1 hN0
  rw [oriented_true' he0, ex_v0 hκ0 hκ, inner_lit] at h0
  rw [oriented_true' he1, ex_v1 hκ0 hκ, inner_lit] at h1
  rw [oriented_true' he2, ex_v2 hκ0 hκ, inner_lit] at h2
  rw [oriented_true' he3, ex_v3 hκ0 hκ, inner_lit] at h3
  have hs : 0 ≤ sin r := Real.sin_nonneg_of_nonneg_of_le_pi hr.le (by linarith [pi_pos])
  have hik := ex_ik hκ0
  have hx := xk_pos hκ
  have hw := ex_wk_pos hκ0 hκ
  have hcs : -xk κ * X 2 + yk κ * X 3 ≤ 1 :=
    cs2 zero_le_one (by rw [neg_sq, xy_sum hκ0 hκ, one_pow]) (unit_X23 hfit.1)
  have hcsm := mul_le_mul_of_nonneg_left hcs (by positivity : (0 : ℝ) ≤ 2 * xk κ * wk κ)
  have h0' := mul_le_mul_of_nonneg_left h0 (by positivity : (0 : ℝ) ≤ 2 * κ)
  have h1' := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * κ)
  have hNm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hN0 hs)
    (by positivity : (0 : ℝ) ≤ 2 * κ)
  have E1 : κ * ik κ * X 0 = X 0 := by rw [hik, one_mul]
  have E4 : κ * ik κ * sin r = sin r := by rw [hik, one_mul]
  have hx2 : 2 * xk κ ^ 2 = 1 - κ := by rw [xk_sq hκ]; ring
  have E2 : κ * wk κ * X 2 - wk κ * X 2 + 2 * xk κ ^ 2 * wk κ * X 2 = 0 := by
    linear_combination (wk κ * X 2) * hx2
  have hxw := ex_wk_x hκ0 hκ
  have key : sin r ≤ xk κ * wk κ - 1 := by linarith
  have hxw' : xk κ * wk κ = sk κ := by rw [mul_comm]; exact hxw
  rw [hxw'] at key
  exact le_two_mul_of_sin_le hr.le hrle key

/-- `j, k, h` all negative: `r ≤ β_h`. -/
theorem radB2 (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 10) (he2 : e 2 = false) (he3 : e 3 = false)
    (he4 : e 4 = false) :
    radius (ex κ).pole (ex κ).width e ≤ (ex κ).width 4 := by
  apply radius_le_of_forall (ex_width_nonneg hκ0 hκ 4)
  intro X r hr hfit
  have hv := ex_v_ne hκ0 hκ
  have h2 := wall_one (v := (ex κ).scaledPole) hv hfit hr.le 2 (ex_N2_ge hκ0 hκ)
  have h3 := wall_one (v := (ex κ).scaledPole) hv hfit hr.le 3 (ex_N3_ge hκ0 hκ)
  have h4 := wall_sin (v := (ex κ).scaledPole) hv hfit hr.le 4
  have hrle := fits_r_le (v := (ex κ).scaledPole) hv hfit hr.le
  have hN4 := ex_N4_ge_one hκ0 hκ
  have hwidth : (ex κ).width 4 = arcsin (1 / ‖(ex κ).scaledPole 4‖) := rfl
  rw [hwidth]
  generalize ‖(ex κ).scaledPole 4‖ = N4 at h4 hN4 ⊢
  rw [oriented_false' he2, ex_v2 hκ0 hκ, inner_neg_left, inner_lit] at h2
  rw [oriented_false' he3, ex_v3 hκ0 hκ, inner_neg_left, inner_lit] at h3
  rw [oriented_false' he4, ex_v4 hκ0 hκ, inner_neg_left, inner_lit] at h4
  have hX0 := unit_X0 hfit.1
  have hx2 : 2 * xk κ ^ 2 = 1 - κ := by rw [xk_sq hκ]; ring
  have Rw := ex_wk_x hκ0 hκ
  have Rv := ex_vk_κ hκ0 hκ
  have Ea : wk κ * X 2 - κ * wk κ * X 2 - 2 * κ * (xk κ * vk κ) * X 2 = 0 := by
    linear_combination (-(wk κ * X 2)) * hx2 + (2 * xk κ * X 2) * Rw - (2 * xk κ * X 2) * Rv
  have Eb : -(2 * xk κ * yk κ * wk κ * X 3) + 2 * κ * (yk κ * vk κ) * X 3 = 0 := by
    linear_combination (-(2 * yk κ * X 3)) * Rw + (2 * yk κ * X 3) * Rv
  have h4' := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 2 * κ)
  have hX0m := mul_le_mul_of_nonneg_left hX0 (by positivity : (0 : ℝ) ≤ 2 + 2 * κ)
  have key : κ * (N4 * sin r) ≤ κ * 1 := by linarith
  have key2 : N4 * sin r ≤ 1 := le_of_mul_le_mul_left key hκ0
  have hN4pos : 0 < N4 := by linarith
  have key3 : sin r ≤ 1 / N4 := by rw [le_div_iff₀ hN4pos]; linarith
  have h01 : 1 / N4 ≤ 1 := by rw [div_le_one hN4pos]; exact hN4
  have h00 : 0 ≤ 1 / N4 := by positivity
  exact (Real.le_arcsin_iff_sin_le ⟨by linarith [pi_pos], hrle⟩ ⟨by linarith, h01⟩).mpr key3

/-- `j, k` of opposite signs: `1 - cos r ≤ y/(sx) - 1`. -/
theorem radLens (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 10) (he : e 2 ≠ e 3) :
    radius (ex κ).pole (ex κ).width e ≤ 2 * √(2 * (yk κ * wk κ - 1)) := by
  apply radius_le_of_forall (by positivity)
  intro X r hr hfit
  have hv := ex_v_ne hκ0 hκ
  have hN2 := ex_N2_ge hκ0 hκ
  have h2 := wall_gain (v := (ex κ).scaledPole) hv hfit hr.le 2 hN2
  have h3 := wall_gain (v := (ex κ).scaledPole) hv hfit hr.le 3 (ex_N3_ge hκ0 hκ)
  have hrle := fits_r_le (v := (ex κ).scaledPole) hv hfit hr.le
  rw [ex_N3_eq hκ0 hκ] at h3
  generalize ‖(ex κ).scaledPole 2‖ = N2 at h2 h3 hN2
  have hy := yk_pos hκ0
  have hw := ex_wk_pos hκ0 hκ
  have hy2 : 1 + κ = 2 * yk κ ^ 2 := by rw [yk_sq hκ0]; ring
  have Ec : wk κ * X 2 + κ * wk κ * X 2 - 2 * yk κ ^ 2 * wk κ * X 2 = 0 := by
    linear_combination (wk κ * X 2) * hy2
  have hg : 0 ≤ 1 - cos r := by linarith [Real.cos_le_one r]
  have key : N2 * (1 - cos r) ≤ yk κ * wk κ - 1 := by
    rcases Bool.eq_false_or_eq_true (e 2) with h | h
    · have h' : e 3 = false := by
        rcases Bool.eq_false_or_eq_true (e 3) with h3' | h3'
        · exact absurd (h.trans h3'.symm) he
        · exact h3'
      rw [oriented_true' h, ex_v2 hκ0 hκ, inner_lit] at h2
      rw [oriented_false' h', ex_v3 hκ0 hκ, inner_neg_left, inner_lit] at h3
      have hcs : -yk κ * X 2 + -xk κ * X 3 ≤ 1 :=
        cs2 zero_le_one (by rw [neg_sq, neg_sq, add_comm, xy_sum hκ0 hκ, one_pow])
          (unit_X23 hfit.1)
      have hcsm := mul_le_mul_of_nonneg_left hcs (by positivity : (0 : ℝ) ≤ 2 * yk κ * wk κ)
      linarith
    · have h' : e 3 = true := by
        rcases Bool.eq_false_or_eq_true (e 3) with h3' | h3'
        · exact h3'
        · exact absurd (h.trans h3'.symm) he
      rw [oriented_false' h, ex_v2 hκ0 hκ, inner_neg_left, inner_lit] at h2
      rw [oriented_true' h', ex_v3 hκ0 hκ, inner_lit] at h3
      have hcs : yk κ * X 2 + xk κ * X 3 ≤ 1 :=
        cs2 zero_le_one (by rw [add_comm, xy_sum hκ0 hκ, one_pow]) (unit_X23 hfit.1)
      have hcsm := mul_le_mul_of_nonneg_left hcs (by positivity : (0 : ℝ) ≤ 2 * yk κ * wk κ)
      linarith
  have key2 : 1 - cos r ≤ yk κ * wk κ - 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hN2) hg]
  have hs : 0 ≤ sin r := Real.sin_nonneg_of_nonneg_of_le_pi hr.le (by linarith [pi_pos])
  have hsin : sin r ≤ √(2 * (yk κ * wk κ - 1)) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith [Real.sin_sq_add_cos_sq r, Real.cos_le_one r, Real.neg_one_le_cos r,
      sq_nonneg (1 - cos r)]
  exact le_two_mul_of_sin_le hr.le hrle hsin

/-- The two lenses of the walls `j, k`: radii sum to at most `π/2 - β_j - β_k`. -/
theorem radPair (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 10) (he2 : e 2 = false) (he3 : e 3 = false)
    (hf2 : f 2 = true) (hf3 : f 3 = false) :
    radius (ex κ).pole (ex κ).width e + radius (ex κ).pole (ex κ).width f ≤
      π / 2 - (ex κ).width 2 - (ex κ).width 3 := by
  have hN2 := ex_N2_ge hκ0 hκ
  have hN3 := ex_N3_eq hκ0 hκ
  have hN2pos : 0 < ‖(ex κ).scaledPole 2‖ := by linarith
  have hN3pos : 0 < ‖(ex κ).scaledPole 3‖ := by rw [hN3]; exact hN2pos
  have hw3 : (ex κ).width 3 = (ex κ).width 2 := by
    show arcsin (1 / ‖(ex κ).scaledPole 3‖) = arcsin (1 / ‖(ex κ).scaledPole 2‖)
    rw [hN3]
  -- the angle between the poles `2, 3`
  have hθ : angle ((ex κ).pole 2) ((ex κ).pole 3) = arccos ((1 - κ * wk κ ^ 2) *
      (1 / ‖(ex κ).scaledPole 2‖) * (1 / ‖(ex κ).scaledPole 2‖)) := by
    show angle (‖(ex κ).scaledPole 2‖⁻¹ • (ex κ).scaledPole 2)
      (‖(ex κ).scaledPole 3‖⁻¹ • (ex κ).scaledPole 3) = _
    rw [angle_smul_left_of_pos _ _ (inv_pos.mpr hN2pos),
      angle_smul_right_of_pos _ _ (inv_pos.mpr hN3pos)]
    unfold angle
    have hinner : ⟪(ex κ).scaledPole 2, (ex κ).scaledPole 3⟫ = 1 - κ * wk κ ^ 2 := by
      rw [ex_v2 hκ0 hκ, ex_v3 hκ0 hκ, inner_lit_lit]; ring
    rw [hinner, hN3]
    congr 1
    ring
  have hβ : (ex κ).width 2 = arcsin (1 / ‖(ex κ).scaledPole 2‖) := rfl
  have hN2sq := ex_N2_sq hκ0 hκ
  obtain ⟨θ, hθdef⟩ : ∃ θ, angle ((ex κ).pole 2) ((ex κ).pole 3) = θ := ⟨_, rfl⟩
  obtain ⟨β, hβdef⟩ : ∃ β, (ex κ).width 2 = β := ⟨_, rfl⟩
  rw [hθdef] at hθ
  rw [hβdef] at hβ hw3
  generalize ‖(ex κ).scaledPole 2‖ = N2 at hθ hβ hN2 hN2pos hN2sq
  obtain ⟨σ, hσ⟩ : ∃ σ, 1 / N2 = σ := ⟨_, rfl⟩
  rw [hσ] at hθ hβ
  have hσ0 : 0 ≤ σ := by rw [← hσ]; exact div_nonneg zero_le_one hN2pos.le
  have hσ1 : σ ≤ 1 := by rw [← hσ, div_le_one hN2pos]; exact hN2
  have hσrel : σ ^ 2 * (1 + wk κ ^ 2) = 1 := by
    rw [← hN2sq, ← hσ, div_pow, one_pow, one_div_mul_cancel (pow_pos hN2pos 2).ne']
  have hβ0 : 0 ≤ β := by rw [hβ]; exact Real.arcsin_nonneg.mpr hσ0
  have hβ1 : β ≤ π / 2 := by rw [hβ]; exact Real.arcsin_le_pi_div_two _
  have hsinβ : sin β = σ := by rw [hβ]; exact Real.sin_arcsin (by linarith) hσ1
  have hcos2 : cos (2 * β) = 1 - 2 * σ ^ 2 := by
    rw [Real.cos_two_mul, Real.cos_sq', hsinβ]; ring
  -- `y w ≥ 1`
  have hyw : 1 ≤ yk κ * wk κ := by
    have hx := xk_pos hκ
    have hxy : xk κ ≤ yk κ := by unfold xk yk; exact Real.sqrt_le_sqrt (by linarith)
    have hs := ex_s_pos hκ0 hκ
    have hsle := ex_s_le hκ0 hκ
    have hwk : wk κ * ((ex κ).s * xk κ) = 1 := by
      unfold wk; exact one_div_mul_cancel (by positivity)
    have hw := ex_wk_pos hκ0 hκ
    have hsx : (ex κ).s * xk κ ≤ yk κ := by nlinarith [mul_le_mul_of_nonneg_right hsle hx.le]
    nlinarith [mul_le_mul_of_nonneg_right hsx hw.le]
  have hge : 0 ≤ (1 + κ) * wk κ ^ 2 - 2 := by
    have hy2 : 1 + κ = 2 * yk κ ^ 2 := by rw [yk_sq hκ0]; ring
    rw [hy2]
    nlinarith [hyw]
  have hc1 : (1 - κ * wk κ ^ 2) * σ * σ ≤ cos (2 * β) := by
    rw [hcos2]
    nlinarith [mul_nonneg (sq_nonneg σ) hge]
  have hc2 : -cos (2 * β) ≤ (1 - κ * wk κ ^ 2) * σ * σ := by
    rw [hcos2]
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg σ) (sq_nonneg (wk κ)))
      (by linarith : (0 : ℝ) ≤ 1 - κ)]
  have h2β : arccos (cos (2 * β)) = 2 * β := Real.arccos_cos (by linarith) (by linarith)
  have hθ1 : 2 * β ≤ θ := by
    rw [hθ]
    calc 2 * β = arccos (cos (2 * β)) := h2β.symm
      _ ≤ arccos ((1 - κ * wk κ ^ 2) * σ * σ) := Real.arccos_le_arccos hc1
  have hθ2 : θ ≤ π - 2 * β := by
    rw [hθ]
    calc arccos ((1 - κ * wk κ ^ 2) * σ * σ) ≤ arccos (-cos (2 * β)) :=
          Real.arccos_le_arccos hc2
      _ = π - 2 * β := by rw [Real.arccos_neg, h2β]
  rw [hw3, hβdef]
  have r1 : radius (ex κ).pole (ex κ).width e ≤ (π - β - β - θ) / 2 := by
    apply radius_le_of_forall (by linarith)
    intro X r _ hfit
    have h := angle_bound hfit 2 3
    rw [oriented_false' he2, oriented_false' he3, angle_neg_neg, hθdef, hw3, hβdef] at h
    linarith
  have r2 : radius (ex κ).pole (ex κ).width f ≤ (θ - β - β) / 2 := by
    apply radius_le_of_forall (by linarith)
    intro X r _ hfit
    have h := angle_bound hfit 2 3
    rw [oriented_true' hf2, oriented_false' hf3, angle_neg_right, hθdef, hw3, hβdef] at h
    linarith
  linarith

/-! ### Size of the error terms -/

theorem ex_width0 (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 10) : (ex κ).width 0 ≤ 4 * κ := by
  have hN0 := ex_N0_ge hκ0 hκ
  have hik := ex_ik hκ0
  have hik0 : 0 < ik κ := by unfold ik; positivity
  have hge : 1 ≤ ‖(ex κ).scaledPole 0‖ := by nlinarith
  have h := arcsin_inv_le hge
  have hpos : 0 < ‖(ex κ).scaledPole 0‖ := by linarith
  have h2 : 2 * (1 / ‖(ex κ).scaledPole 0‖) ≤ 4 * κ := by
    rw [mul_one_div, div_le_iff₀ hpos]
    nlinarith [mul_le_mul_of_nonneg_left hN0 (by positivity : (0 : ℝ) ≤ 4 * κ)]
  exact h.trans h2

theorem ex_width1 (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 10) : (ex κ).width 1 ≤ 4 * κ := by
  have : (ex κ).width 1 = (ex κ).width 0 := by
    show arcsin (1 / ‖(ex κ).scaledPole 1‖) = arcsin (1 / ‖(ex κ).scaledPole 0‖)
    rw [ex_N1_eq hκ0 hκ]
  rw [this]; exact ex_width0 hκ0 hκ

theorem ex_width4 (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 10) : (ex κ).width 4 ≤ 2 * κ := by
  have hN4 := ex_N4_ge hκ0 hκ
  have hge := ex_N4_ge_one hκ0 hκ
  have h := arcsin_inv_le hge
  have hpos : 0 < ‖(ex κ).scaledPole 4‖ := by linarith
  have Rv := ex_vk_κ hκ0 hκ
  have hsk := ex_sk_ge hκ0 hκ
  have h2 : 2 * (1 / ‖(ex κ).scaledPole 4‖) ≤ 2 * κ := by
    rw [mul_one_div, div_le_iff₀ hpos]
    nlinarith [mul_le_mul_of_nonneg_left hN4 hκ0.le]
  exact h.trans h2

theorem ex_gA (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 10) {q : ℝ} (hq : 0 ≤ q) (hκq : κ = q ^ 2) :
    2 * κ * (ex κ).H ≤ 2 * q := by
  have hH := Params.H_pos (ex_admissible hκ0 hκ)
  have hHsq := Params.H_sq (ex_admissible hκ0 hκ)
  have hw := ex_tw hκ0
  have h1t : 0 < 1 - (ex κ).t := by linarith [Params.t_lt_one (ex_admissible hκ0 hκ)]
  have hHt : (ex κ).H ^ 2 * (1 - (ex κ).t) = 1 := by
    rw [hHsq]; exact one_div_mul_cancel h1t.ne'
  have hsq : (2 * κ * (ex κ).H) ^ 2 ≤ (2 * q) ^ 2 := by
    -- `(2κH)² = κ(1+2κ) ≤ 4κ = (2q)²`
    have h4 : (1 - (ex κ).t) * (1 + 2 * κ) = 4 * κ := by linear_combination -hw
    have hX : 4 * κ * ((2 * κ * (ex κ).H) ^ 2) = 4 * κ * (κ * (1 + 2 * κ)) := by
      have : 4 * κ * ((2 * κ * (ex κ).H) ^ 2)
          = 4 * κ ^ 2 * ((ex κ).H ^ 2 * ((1 - (ex κ).t) * (1 + 2 * κ))) := by
        rw [h4]; ring
      rw [this, ← mul_assoc ((ex κ).H ^ 2), hHt]; ring
    have hX' : (2 * κ * (ex κ).H) ^ 2 = κ * (1 + 2 * κ) :=
      mul_left_cancel₀ (by positivity : (4 * κ : ℝ) ≠ 0) hX
    rw [hX']
    nlinarith [hκq]
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

theorem ex_gL (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 10) {q : ℝ} (hq : 0 ≤ q) (hκq : κ = q ^ 2) :
    √(2 * (yk κ * wk κ - 1)) ≤ 5 * q := by
  have hx := xk_pos hκ
  have hy := yk_pos hκ0
  have hs := ex_s_pos hκ0 hκ
  have hsge := ex_s_ge hκ0 hκ
  have hsle := ex_s_le hκ0 hκ
  have h1s := ex_one_sub_s hκ0 hκ
  have hw := ex_wk_pos hκ0 hκ
  have hwk : wk κ * ((ex κ).s * xk κ) = 1 := by
    unfold wk; exact one_div_mul_cancel (by positivity)
  have hx2 := xk_sq hκ
  have hy2 := yk_sq hκ0
  have hxge : 2 / 3 ≤ xk κ := by nlinarith
  have hsx : 4 / 9 ≤ (ex κ).s * xk κ := by nlinarith
  have hwle : wk κ ≤ 9 / 4 := by nlinarith
  have hxy1 : 1 ≤ xk κ + yk κ := by nlinarith [mul_pos hx hy]
  have hxy : xk κ ≤ yk κ := by unfold xk yk; exact Real.sqrt_le_sqrt (by linarith)
  have hx1 := xk_lt_one hκ0 hκ
  have hyx : yk κ - xk κ ≤ κ := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hxy1)]
  have hysx : yk κ - (ex κ).s * xk κ ≤ 5 * κ := by
    nlinarith [mul_le_mul_of_nonneg_left h1s hx.le,
      mul_le_mul_of_nonneg_right hx1.le (by linarith : (0 : ℝ) ≤ 4 * κ)]
  have hη : yk κ * wk κ - 1 ≤ 12 * κ := by
    have : yk κ * wk κ - 1 = wk κ * (yk κ - (ex κ).s * xk κ) := by linear_combination hwk
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_left hysx hw.le,
      mul_le_mul_of_nonneg_right hwle (by linarith : (0 : ℝ) ≤ 5 * κ)]
  rw [Real.sqrt_le_left (by linarith)]
  nlinarith [hκq]

end Example

theorem no_uniform_surplus_proved (ε : ℝ) (hε : 0 < ε) :
    ∃ p : Params, p.Admissible ∧ ∑ i, p.width i +
      ∑ e ∈ livePairs p.pole p.width, inradius (cell p.pole p.width e) < π / 2 + ε := by
  set q := min (3 / 10) (ε / 100) with hqdef
  have hq0 : 0 < q := lt_min (by norm_num) (by linarith)
  have hq3 : q ≤ 3 / 10 := min_le_left _ _
  have hqε : q ≤ ε / 100 := min_le_right _ _
  set κ := q ^ 2 with hκdef
  have hκ0 : 0 < κ := by positivity
  have hκ : κ ≤ 1 / 10 := by nlinarith
  refine ⟨ex κ, ex_admissible hκ0 hκ, ?_⟩
  rw [width_add_live_eq_total (by norm_num) _ _ (ex_pole_unit hκ0 hκ)
    (ex_width_nonneg hκ0 hκ) ex_width_le, total_eq_pairReps, sum_pairReps_eq]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_five]
  have hA : ∀ b2 b3 b4 : Bool,
      radius (ex κ).pole (ex κ).width ![true, false, b2, b3, b4] ≤ 2 * (2 * κ * (ex κ).H) :=
    fun b2 b3 b4 => radA hκ0 hκ rfl rfl
  have hP := radPair (e := ![true, true, false, false, true]) (f := ![true, true, true, false, false])
    hκ0 hκ rfl rfl rfl rfl
  have hB2 := radB2 (e := ![true, true, false, false, false]) hκ0 hκ rfl rfl rfl
  have hL4 := radLens (e := ![true, true, true, false, true]) hκ0 hκ (by decide)
  have hL5 := radLens (e := ![true, true, false, true, false]) hκ0 hκ (by decide)
  have hL6 := radLens (e := ![true, true, false, true, true]) hκ0 hκ (by decide)
  have h7 := radB78 (e := ![true, true, true, true, false]) hκ0 hκ rfl rfl rfl rfl
  have h8 := radB78 (e := ![true, true, true, true, true]) hκ0 hκ rfl rfl rfl rfl
  have hw0 := ex_width0 hκ0 hκ
  have hw1 := ex_width1 hκ0 hκ
  have hw4 := ex_width4 hκ0 hκ
  have hgA := ex_gA hκ0 hκ hq0.le rfl
  have hgL := ex_gL hκ0 hκ hq0.le rfl
  have hsk := ex_sk_le hκ0 hκ
  have hA1 := hA true true true
  have hA2 := hA true true false
  have hA3 := hA true false true
  have hA4 := hA true false false
  have hA5 := hA false true true
  have hA6 := hA false true false
  have hA7 := hA false false true
  have hA8 := hA false false false
  have hκq : κ ≤ 3 / 10 * q := by rw [hκdef, sq]; exact mul_le_mul_of_nonneg_right hq3 hq0.le
  linarith

end Discussion
end FiveZones
