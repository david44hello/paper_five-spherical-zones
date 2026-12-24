/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Coverage.EqD.Setup
public import FiveZones.Coverage.EqD.Cert

/-! # Coverage EqD: the deficit on `1/2 ≤ t ≤ 13/25` (Section 4.4)

With `K₀ = s/(1 - t)`, `R = √((E + α(1+E))² + E)`, `D₁ = 1 + 2α(R - E) - 2α²(1 + E)` and
`D = U - β₁ = arctan T`, `T = (c₁c₂ - 1)/(c₁ + c₂)`:
* `α c₁ c₂ = R` and `(α(c₁ + c₂))² = D₁`, so `D₁ T² = (R - α)²` and
  `D₁ (T² - K₀²) = 2α [H₁ - (1 + K₀²) R]`; with `R ≥ K₀(1 + α)` this is at most `2α` times the
  shortfall in (S4).
* The shortfall `-gap(α, s)` is affine in `α`; at `α = 0` it is `≤ 0`, at `α = 1/10` it is
  `(1 - s)(-redR s)/(20 (1 - s²)³)` with `redR > 1.64 - 2.153` (`cert_R`), hence `≤ .071`.
* `arctan K₀ < 1.366 s` from `K₀ cos(1.366 s) < sin(1.366 s)` (`cert_Q`, Taylor bounds).
* `arctan (K₀ + d) ≤ arctan K₀ + d/(1 + K₀²)` gives `D < 1.370 s`. -/

@[expose] public section
noncomputable section
namespace FiveZones
namespace Coverage
namespace EqD

open Real Set SphericalZones Equal

/-- The difference "left side minus right side" of (S4) as a function of `(α, s)`, with
`K₀ = s/(1 - s²)` and `1 + E = 1/(1 - s²)` (verbatim from the coverage statement). -/
def gapf (α s : ℝ) : ℝ :=
  (1 + α) * (1 + (s / (1 - s ^ 2)) ^ 2) * (s / (1 - s ^ 2)) -
    ((s / (1 - s ^ 2)) ^ 2 * (1 / (1 - s ^ 2)) + α / 2 * ((1 / (1 - s ^ 2)) ^ 2 + 1 +
      2 * (s / (1 - s ^ 2)) ^ 2 * (1 / (1 - s ^ 2))))

/-- The reduced difference at `α = 1/10`. -/
def redR (s : ℝ) : ℝ := 22 * s * (1 - s ^ 2 - s ^ 3) - (1 + s) * (1 + (1 - s ^ 2) ^ 2)

theorem s_bounds {s : ℝ} (hs : s ∈ Icc (√(1 / 2)) (√(13 / 25))) :
    7071 / 10000 ≤ s ∧ s ≤ 4507 / 6250 ∧ 1 / 2 ≤ s ^ 2 ∧ s ^ 2 ≤ 13 / 25 := by
  obtain ⟨h1, h2⟩ := hs
  have a1 : (7071 / 10000 : ℝ) ≤ √(1 / 2) := Real.le_sqrt_of_sq_le (by norm_num)
  have a2 : √(13 / 25 : ℝ) ≤ 4507 / 6250 := by
    calc √(13 / 25 : ℝ) ≤ √((4507 / 6250) ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      _ = 4507 / 6250 := Real.sqrt_sq (by norm_num)
  have r0 : 0 ≤ √(1 / 2 : ℝ) := Real.sqrt_nonneg _
  have e1 : √(1 / 2 : ℝ) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have e2 : √(13 / 25 : ℝ) ^ 2 = 13 / 25 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ s := r0.trans h1
  refine ⟨a1.trans h1, h2.trans a2, ?_, ?_⟩
  · nlinarith
  · nlinarith

theorem gapf_mul {α s : ℝ} (h : 1 - s ^ 2 ≠ 0) :
    gapf α s * (1 - s ^ 2) ^ 3 = (1 + α) * s * (1 - s ^ 2 + s ^ 4) - s ^ 2 -
      α / 2 * ((1 - s ^ 2) + (1 - s ^ 2) ^ 3 + 2 * s ^ 2) := by
  unfold gapf
  field_simp
  ring

/-- The shortfall is affine in `α`: endpoint values `-s(1-s)(1-s²-s³)` and `-(1-s) redR s / 20`. -/
theorem gapf_decomp {α s : ℝ} (h : 1 - s ^ 2 ≠ 0) :
    -gapf α s * (1 - s ^ 2) ^ 3 = (1 - 10 * α) * (-(s * (1 - s) * (1 - s ^ 2 - s ^ 3))) +
      10 * α * (-((1 - s) * redR s / 20)) := by
  have e := gapf_mul (α := α) h
  unfold redR
  linear_combination -e

/-- **The shortfall in (S4) is at most `.071`.** -/
theorem gap_bound {α s : ℝ} (hs : s ∈ Icc (√(1 / 2)) (√(13 / 25)))
    (hα : α ∈ Icc (0 : ℝ) (1 / 10)) : -gapf α s ≤ 71 / 1000 := by
  obtain ⟨l1, l2, l3, l4⟩ := s_bounds hs
  obtain ⟨a0, a1⟩ := hα
  have hR := cert_R s (by linarith) (by linarith)
  have hC3 := cert_C3 s (by linarith) (by linarith)
  have hd : 0 < 1 - s ^ 2 := by linarith
  have hd3 : (48 / 100 : ℝ) ^ 3 ≤ (1 - s ^ 2) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
  have dec := gapf_decomp (α := α) hd.ne'
  have hA : 0 ≤ s * (1 - s) * (1 - s ^ 2 - s ^ 3) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have hB : (1 - s) * -redR s ≤ (1 - s) * (513 / 1000) := by
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    unfold redR; linarith
  have hB1 : (1 - s) * (513 / 1000) ≤ 2929 / 10000 * (513 / 1000) := by nlinarith
  have hB2 : -((1 - s) * redR s / 20) ≤ 71 / 1000 * (1 - s ^ 2) ^ 3 := by nlinarith
  have hD3 : 0 ≤ 71 / 1000 * (1 - s ^ 2) ^ 3 := by positivity
  have key : -gapf α s * (1 - s ^ 2) ^ 3 ≤ 71 / 1000 * (1 - s ^ 2) ^ 3 := by
    rw [dec]
    nlinarith [mul_nonneg (show 0 ≤ 1 - 10 * α by linarith) hA,
      mul_le_mul_of_nonneg_left hB2 (show 0 ≤ 10 * α by linarith),
      mul_nonneg (show 0 ≤ 1 - 10 * α by linarith) hD3]
  exact le_of_mul_le_mul_right key (pow_pos hd 3)

/-- `arctan (x + d) ≤ arctan x + d/(1 + x²)` for `x, d ≥ 0`. -/
theorem arctan_add_le {x d : ℝ} (hx : 0 ≤ x) (hd : 0 ≤ d) :
    arctan (x + d) ≤ arctan x + d / (1 + x ^ 2) := by
  have hden : 0 < 1 + x * (x + d) := by positivity
  have hden' : 1 + x * (x + d) ≠ 0 := hden.ne'
  set y := d / (1 + x * (x + d)) with hy
  have hy0 : 0 ≤ y := div_nonneg hd hden.le
  have hxy : x * y < 1 := by
    rw [hy, mul_div_assoc', div_lt_one hden]; nlinarith
  have hne : 1 - x * y ≠ 0 := by linarith
  have e := arctan_add hxy
  have e2 : (x + y) / (1 - x * y) = x + d := by
    rw [div_eq_iff hne, hy]
    field_simp
    ring
  rw [e2] at e
  rw [← e]
  have h1 : arctan y ≤ y := arctan_le_self hy0
  have h2 : y ≤ d / (1 + x ^ 2) := by
    rw [hy]; apply div_le_div_of_nonneg_left hd (by positivity); nlinarith
  linarith

/-- `K₀ = s/(1 - t)`. -/
def K0q (p : Params) : ℝ := p.s / (1 - p.t)
/-- `tan (U - β₁) = (c₁c₂ - 1)/(c₁ + c₂)`. -/
def Tq (p : Params) : ℝ := (fc1 p * fc2 p - 1) / (fc1 p + fc2 p)
/-- `D₁` with `R = α c₁ c₂`. -/
def d1q (p : Params) : ℝ :=
  1 + 2 * p.α * (p.α * (fc1 p * fc2 p) - fE p) - 2 * p.α ^ 2 * (1 + fE p)

namespace S44

variable {p : Params} (W : S44 p)
include W

/-- `(α c₁ c₂)² = (α(1+E) + E)² + E`. -/
theorem aX_sq : (p.α * (fc1 p * fc2 p)) ^ 2 = (p.α * (1 + fE p) + fE p) ^ 2 + fE p := by
  have hsum := W.inter.hsum
  have hprod := W.inter.hprod
  rw [mul_pow, mul_pow, W.c1_sq, W.c2_sq]
  linear_combination (p.α * (ca p) * (cb p) + (p.α * (1 + 2 * (fE p)) + (fE p)) -
      2 * (fE p) * p.α) * hprod + (fE p) * (p.α * ((ca p) + (cb p)) + 1) * hsum

theorem aX_nonneg : 0 ≤ p.α * (fc1 p * fc2 p) := by
  have := W.α0; have := W.c1_pos; have := W.c2_pos; positivity

theorem R_eq : √((fE p + p.α * (1 + fE p)) ^ 2 + fE p) = p.α * (fc1 p * fc2 p) := by
  rw [show (fE p + p.α * (1 + fE p)) ^ 2 + fE p = (p.α * (fc1 p * fc2 p)) ^ 2 by
    rw [W.aX_sq]; ring]
  exact Real.sqrt_sq W.aX_nonneg

theorem R_ge : p.α * (1 + fE p) + fE p ≤ p.α * (fc1 p * fc2 p) := by
  have h := W.aX_sq; have h0 := W.aX_nonneg; have hE := W.E_lo; have ha := W.α0
  have hM : 0 < p.α * (1 + fE p) + fE p := by positivity
  nlinarith

theorem sum_sq : (p.α * (fc1 p + fc2 p)) ^ 2 = d1q p := by
  have hsum := W.inter.hsum
  have hprod := W.inter.hprod
  have e : (p.α * (fc1 p + fc2 p)) ^ 2 =
      p.α ^ 2 * (fc1 p ^ 2 + fc2 p ^ 2) + 2 * p.α * (p.α * (fc1 p * fc2 p)) := by ring
  rw [e, W.c1_sq, W.c2_sq]
  unfold d1q
  linear_combination (p.α * (ca p + cb p) + 1) * hsum - 2 * p.α * hprod

theorem d1_ge : 958 / 1000 ≤ 1 - 2 * p.α ^ 2 * (1 + fE p) := by
  have ha := W.α0; have hα := W.hα; have hE := W.E_hi; have hE1 := W.E_lo
  have ha2 : p.α ^ 2 ≤ 1 / 100 := by nlinarith
  have h := mul_le_mul ha2 (show 1 + fE p ≤ 25 / 12 by linarith) (by linarith) (by norm_num)
  linarith

theorem d1_le : 1 - 2 * p.α ^ 2 * (1 + fE p) ≤ d1q p := by
  unfold d1q
  have ha := W.α0; have hE := W.E_lo
  nlinarith [mul_nonneg (mul_nonneg ha.le ha.le) (by linarith : (0 : ℝ) ≤ 1 + fE p),
    mul_le_mul_of_nonneg_left W.R_ge ha.le]

theorem d1_pos : 0 < d1q p := by linarith [W.d1_ge, W.d1_le]

theorem D1_T_sq : d1q p * Tq p ^ 2 = (p.α * (fc1 p * fc2 p) - p.α) ^ 2 := by
  rw [← W.sum_sq]
  unfold Tq
  have hc : fc1 p + fc2 p ≠ 0 := by have := W.c1_pos; have := W.c2_pos; positivity
  field_simp

theorem K0_sq : K0q p ^ 2 = fE p * (1 + fE p) := by
  unfold K0q
  rw [div_pow, W.s_sq, W.one_add_E]
  unfold fE
  have := W.t1'
  field_simp
  try ring

theorem K0_nonneg : 0 ≤ K0q p := by unfold K0q; exact div_nonneg W.s_pos.le W.t1'.le

theorem neg_gapf_eq : -gapf p.α p.s = K0q p ^ 2 * (1 + fE p) +
    p.α / 2 * ((1 + fE p) ^ 2 + 1 + 2 * K0q p ^ 2 * (1 + fE p)) -
    (1 + p.α) * (1 + K0q p ^ 2) * K0q p := by
  unfold gapf K0q
  rw [W.s_sq, W.one_add_E]
  ring

theorem R_ge_K0 : K0q p * (1 + p.α) ≤ p.α * (fc1 p * fc2 p) := by
  have h := W.aX_sq; have h0 := W.aX_nonneg; have hK := W.K0_sq; have hK0 := W.K0_nonneg
  have ha := W.α0; have hE := W.E_lo
  have hsq : (K0q p * (1 + p.α)) ^ 2 ≤ (p.α * (fc1 p * fc2 p)) ^ 2 := by
    rw [mul_pow, hK, h]
    nlinarith [mul_nonneg (sq_nonneg p.α) (show (0 : ℝ) ≤ 1 + fE p by linarith)]
  nlinarith

/-- `D₁ (T² - K₀²) = 2α [H₁ - (1 + K₀²) R]`. -/
theorem D1_ident : d1q p * (Tq p ^ 2 - K0q p ^ 2) =
    2 * p.α * (K0q p ^ 2 * (1 + fE p) +
      p.α / 2 * ((1 + fE p) ^ 2 + 1 + 2 * K0q p ^ 2 * (1 + fE p)) -
      (1 + K0q p ^ 2) * (p.α * (fc1 p * fc2 p))) := by
  have h1 := W.D1_T_sq
  have h2 := W.aX_sq
  have h3 := W.K0_sq
  unfold d1q at h1 ⊢
  linear_combination h1 + h2 - (1 + 2 * p.α) * h3

theorem T_sq : Tq p ^ 2 - K0q p ^ 2 ≤ 2 * p.α * (71 / 1000) / d1q p := by
  rw [le_div_iff₀ W.d1_pos]
  have hid := W.D1_ident
  have hg := gap_bound (α := p.α) (s := p.s)
    ⟨Real.sqrt_le_sqrt W.h1, Real.sqrt_le_sqrt W.h2⟩ ⟨W.α0.le, W.hα⟩
  rw [W.neg_gapf_eq] at hg
  have hR := W.R_ge_K0
  have hK := W.K0_nonneg
  have ha := W.α0
  have h1 : (1 + K0q p ^ 2) * (K0q p * (1 + p.α)) ≤ (1 + K0q p ^ 2) * (p.α * (fc1 p * fc2 p)) :=
    mul_le_mul_of_nonneg_left hR (by positivity)
  have h2 : K0q p ^ 2 * (1 + fE p) + p.α / 2 * ((1 + fE p) ^ 2 + 1 + 2 * K0q p ^ 2 * (1 + fE p)) -
      (1 + K0q p ^ 2) * (p.α * (fc1 p * fc2 p)) ≤ 71 / 1000 := by linarith
  have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 2 * p.α by positivity)
  linarith

theorem eps_lt : 2 * p.α * (71 / 1000) / d1q p < 15 / 1000 := by
  rw [div_lt_iff₀ W.d1_pos]
  have := W.d1_ge; have := W.d1_le; have := W.hα
  nlinarith

theorem K0_ge : √2 ≤ K0q p := by
  have h := W.K0_sq; have hE := W.E_lo
  calc √2 ≤ √(K0q p ^ 2) := Real.sqrt_le_sqrt (by rw [h]; nlinarith)
    _ = K0q p := Real.sqrt_sq W.K0_nonneg

theorem T_le : Tq p - K0q p ≤ 15 / 1000 / (2 * √2) := by
  have h6 := W.T_sq
  have h7 := W.eps_lt
  have hK := W.K0_ge
  have r0 : 0 < √2 := by positivity
  by_cases hT : Tq p ≤ K0q p
  · have : 0 ≤ 15 / 1000 / (2 * √2) := by positivity
    linarith
  · have hT' := not_le.mp hT
    rw [le_div_iff₀ (by positivity)]
    have h8 := mul_le_mul_of_nonneg_left (show 2 * √2 ≤ Tq p + K0q p by linarith)
      (show 0 ≤ Tq p - K0q p by linarith)
    nlinarith

theorem inv_le : ∀ x, K0q p ≤ x → 1 / (1 + x ^ 2) ≤ 1 / 3 := by
  intro x hx
  have h := W.K0_sq; have hE := W.E_lo; have hK := W.K0_nonneg
  have hx2 : 2 ≤ x ^ 2 := by nlinarith
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

/-- `arctan K₀ < 1.366 s`. -/
theorem atanK0_lt : arctan (K0q p) < 683 / 500 * p.s := by
  have hs2 := W.s_sq
  have l1 := W.s_lo; have l2 := W.s_hi; have hs := W.s_pos
  have hq := cert_Q p.s (by linarith) (by linarith)
  have hθ0 : 0 ≤ 683 / 500 * p.s := by positivity
  have hθ1 : 683 / 500 * p.s < π / 2 := by have := pi_gt_d2; linarith
  have hc := cos_le8 hθ0
  have hsn := sin_ge7 hθ0
  have hcos : 0 < cos (683 / 500 * p.s) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hθ1⟩
  have hd : 0 < 1 - p.t := W.t1'
  have hK : K0q p * cos (683 / 500 * p.s) < sin (683 / 500 * p.s) := by
    unfold K0q
    rw [div_mul_eq_mul_div, div_lt_iff₀ hd, ← hs2]
    have hd' : 0 ≤ 1 - p.s ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hc hs.le, mul_le_mul_of_nonneg_left hsn hd']
  have htan : K0q p < tan (683 / 500 * p.s) := by
    rw [tan_eq_sin_div_cos, lt_div_iff₀ hcos]; exact hK
  calc arctan (K0q p) < arctan (tan (683 / 500 * p.s)) := arctan_strictMono htan
    _ = 683 / 500 * p.s := arctan_tan (by linarith [pi_pos]) hθ1

/-- **`D = U - β₁ < 1.370 s`.** -/
theorem atanT_lt : arctan (Tq p) < 137 / 100 * p.s := by
  have hT := W.T_le
  have hK := W.K0_ge
  have hK0 := W.K0_nonneg
  have hKsq := W.K0_sq; have hE := W.E_lo
  have hat := W.atanK0_lt
  have l1 := W.s_lo
  have r1 : (14142 / 10000 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hδ0 : 0 ≤ 15 / 1000 / (2 * √2) := by positivity
  have hδ : 15 / 1000 / (2 * √2) ≤ 15 / 1000 / (2 * (14142 / 10000)) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have h1 : arctan (Tq p) ≤ arctan (K0q p + 15 / 1000 / (2 * √2)) :=
    arctan_le_arctan_iff.mpr (by linarith)
  have h2 := arctan_add_le hK0 hδ0
  have h3 : 15 / 1000 / (2 * √2) / (1 + K0q p ^ 2) ≤ 15 / 1000 / (2 * √2) / 3 :=
    div_le_div_of_nonneg_left hδ0 (by norm_num) (by nlinarith)
  have h4 : (15 / 1000 / (2 * (14142 / 10000)) : ℝ) / 3 < 4 / 1000 * (7071 / 10000) := by norm_num
  nlinarith

theorem D_lt : π / 2 - p.width 1 - p.width 0 < 137 / 100 * p.s := by
  rw [W.D_eq]; exact W.atanT_lt

end S44

/-- **Section 4.4, the deficit.** -/
theorem cov_eq44_deficit_proved (p : Params) (hp : p.Admissible) (hα : p.α ≤ 1 / 10)
    (h1 : 1 / 2 ≤ p.t) (h2 : p.t ≤ 13 / 25) :
    let E := p.t / (1 - p.t)
    let K₀ := p.s / (1 - p.t)
    let R := √((E + p.α * (1 + E)) ^ 2 + E)
    let D₁ := 1 + 2 * p.α * (R - E) - 2 * p.α ^ 2 * (1 + E)
    let D := π / 2 - p.width 1 - p.width 0
    let gap : ℝ → ℝ → ℝ := fun α s =>
      (1 + α) * (1 + (s / (1 - s ^ 2)) ^ 2) * (s / (1 - s ^ 2)) -
        ((s / (1 - s ^ 2)) ^ 2 * (1 / (1 - s ^ 2)) + α / 2 * ((1 / (1 - s ^ 2)) ^ 2 + 1 +
          2 * (s / (1 - s ^ 2)) ^ 2 * (1 / (1 - s ^ 2))))
    (∀ s ∈ Icc (√(1 / 2)) (√(13 / 25)), ∀ α ∈ Icc (0 : ℝ) (1 / 10), -gap α s ≤ 71 / 1000) ∧
    (∀ s ∈ Icc (√(1 / 2)) (√(13 / 25)),
      164 / 100 - 2153 / 1000 < 22 * s * (1 - s ^ 2 - s ^ 3) - (1 + s) * (1 + (1 - s ^ 2) ^ 2)) ∧
    (513 / 1000 : ℝ) * (293 / 1000) / (20 * (48 / 100) ^ 3) < 71 / 1000 ∧
    958 / 1000 ≤ 1 - 2 * p.α ^ 2 * (1 + E) ∧ 1 - 2 * p.α ^ 2 * (1 + E) ≤ D₁ ∧
    tan D ^ 2 - K₀ ^ 2 ≤ 2 * p.α * (71 / 1000) / D₁ ∧ 2 * p.α * (71 / 1000) / D₁ < 15 / 1000 ∧
    √2 ≤ K₀ ∧ tan D - K₀ ≤ 15 / 1000 / (2 * √2) ∧ (∀ x, K₀ ≤ x → 1 / (1 + x ^ 2) ≤ 1 / 3) ∧
    arctan K₀ / p.s < 1366 / 1000 ∧ D < 1370 / 1000 * p.s := by
  intro E K₀ R D₁ D gap
  have W : S44 p := ⟨hp, hα, h1, h2⟩
  have hE : E = fE p := rfl
  have hK : K₀ = K0q p := rfl
  have hR : R = p.α * (fc1 p * fc2 p) := W.R_eq
  have hD₁ : D₁ = 1 + 2 * p.α * (R - E) - 2 * p.α ^ 2 * (1 + E) := rfl
  have hD : D = arctan (Tq p) := W.D_eq
  have hgap : gap = gapf := rfl
  clear_value E K₀ R D₁ D gap
  subst hE hK hR hgap hD
  have hD1' : D₁ = d1q p := hD₁
  subst hD1'
  rw [tan_arctan]
  refine ⟨fun s hs α hα => gap_bound hs hα, fun s hs => ?_, by norm_num, W.d1_ge, W.d1_le,
    W.T_sq, W.eps_lt, W.K0_ge, W.T_le, W.inv_le, ?_, ?_⟩
  · obtain ⟨l1, l2, -, -⟩ := s_bounds hs
    have := cert_R s (by linarith) (by linarith)
    linarith
  · rw [div_lt_iff₀ W.s_pos]; have := W.atanK0_lt; linarith
  · have := W.atanT_lt; linarith

end EqD
end Coverage
end FiveZones
