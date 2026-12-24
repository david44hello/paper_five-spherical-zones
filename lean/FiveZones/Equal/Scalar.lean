/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Equal.Angles

/-! # Section 4.1: the scalar form of Proposition 4.1

With `ρ = s y` (`y` is the paper's `tan r / s`), the center `center p h j k λ P Q` with
`λ = (1 + ρ c₂)/N₂`, `P = (1 - W) z_h + y √(1 + K z_h²)` and `Q = T` fits a ball of radius
`arctan ρ` in the cell `onlyPos j` as soon as the first-wall test (C1), `0 ≤ W ≤ 1`, `P ≤ z_h` and
`P² + T² ≤ D²` hold, where `D = V - c y` (the paper's (S1) in the bounded form (S2)). The deficit
`L = π/2 - ∑ β` is below `2 arctan ρ` as soon as `U - β₁` is below the arctangent sum (L). -/

@[expose] public section
noncomputable section
namespace FiveZones
namespace Equal

open Real SphericalZones
open scoped RealInnerProductSpace BigOperators

section Scalars

variable (p : Params)

/-- `E = t / (1 - t)`. -/
def fE : ℝ := p.t / (1 - p.t)
/-- `K = m² - t` with `m = s α H₀`. -/
def fK : ℝ := p.t * (p.α * p.H0) ^ 2 - p.t
/-- `N₂ = |v₂|²`. -/
def fN2 : ℝ := cb p ^ 2 + p.H ^ 2
/-- `c₁ = cot β₁`, `c₂ = cot β₂ = tan U`. -/
def fc1 : ℝ := √(ca p ^ 2 + fE p)
def fc2 : ℝ := √(cb p ^ 2 + fE p)
/-- `I = α H₀ b / N₂`, `g = s tan U`, `V = sin U / s`, `c = cos U`. -/
def fI : ℝ := p.α * p.H0 * cb p / fN2 p
def fg : ℝ := p.s * fc2 p
def fV : ℝ := fc2 p / (p.s * √(fN2 p))
def fcc : ℝ := 1 / √(fN2 p)
/-- `W = I (1 + g y)`. -/
def fW (y : ℝ) : ℝ := fI p * (1 + fg p * y)
/-- `φ(z) = z / √(1 + K z²)`, so that a horizontal half-width is `arctan (s φ(z))`. -/
def fφ (z : ℝ) : ℝ := z / √(1 + fK p * z ^ 2)
/-- `P = (1 - W) z + y √(1 + K z²)`. -/
def fP (y z : ℝ) : ℝ := (1 - fW p y) * z + y * √(1 + fK p * z ^ 2)
/-- `T = max ((1 + W) Λ, σ) + y M` with `Λ = min (σ, 1/(2σ))`, `M = √(1 + K min(z,σ)²)/max(z,σ)`. -/
def fT (y z σ : ℝ) : ℝ :=
  max ((1 + fW p y) * min σ (1 / (2 * σ))) σ + y * (√(1 + fK p * (min z σ) ^ 2) / max z σ)

end Scalars

section Basic

variable (p : Params)

theorem s_sq (ht0 : 0 ≤ p.t) : p.s ^ 2 = p.t := Real.sq_sqrt ht0

theorem s_pos (ht0 : 0 < p.t) : 0 < p.s := Real.sqrt_pos.mpr ht0

theorem H_sq (ht1 : p.t < 1) : p.H ^ 2 = 1 + fE p := by
  have h1 : (1 : ℝ) - p.t ≠ 0 := by linarith
  unfold Params.H fE
  rw [div_pow, Real.sq_sqrt (by linarith), one_add_div h1]
  ring

theorem fE_pos (ht0 : 0 < p.t) (ht1 : p.t < 1) : 0 < fE p := by
  unfold fE; exact div_pos ht0 (by linarith)

theorem s_le_sqrt_E (ht0 : 0 < p.t) (ht1 : p.t < 1) : p.s ≤ √(fE p) := by
  apply Real.le_sqrt_of_sq_le
  rw [s_sq p ht0.le]
  unfold fE
  rw [le_div_iff₀ (by linarith)]
  nlinarith

theorem normsq0 (ht1 : p.t < 1) : ‖p.scaledPole 0‖ ^ 2 - 1 = ca p ^ 2 + fE p := by
  rw [norm_sq_scaledPole_zero, H_sq p ht1]; ring

theorem normsq1 (ht1 : p.t < 1) : ‖p.scaledPole 1‖ ^ 2 - 1 = cb p ^ 2 + fE p := by
  rw [norm_sq_scaledPole_one, H_sq p ht1]; ring

theorem normsqh (ht0 : 0 < p.t) (i : Fin 3) (hz : 0 < p.z i) :
    ‖p.scaledPole (hw i)‖ ^ 2 - 1 = (1 + fK p * p.z i ^ 2) / (p.s * p.z i) ^ 2 := by
  rw [scaledPole_hw, norm_sq_horizPole p i (pdot_self p i)]
  have hs := s_pos p ht0
  have hsz : p.s * p.z i ≠ 0 := by positivity
  unfold fK
  rw [← s_sq p ht0.le]
  field_simp
  ring

theorem one_add_K_pos (ht0 : 0 < p.t) (ht1 : p.t < 1) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    0 < 1 + fK p * z ^ 2 := by
  unfold fK
  have h1 : 0 ≤ p.t * (p.α * p.H0) ^ 2 * z ^ 2 := by positivity
  have h2 : z ^ 2 ≤ 1 := by nlinarith
  nlinarith

theorem sqrt_normsqh (ht0 : 0 < p.t) (ht1 : p.t < 1) (i : Fin 3) (hz : 0 < p.z i)
    (hz1 : p.z i ≤ 1) :
    √(‖p.scaledPole (hw i)‖ ^ 2 - 1) = √(1 + fK p * p.z i ^ 2) / (p.s * p.z i) := by
  have hs := s_pos p ht0
  rw [normsqh p ht0 i hz, Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by positivity)]

theorem z_le_one (i : Fin 3) : p.z i ≤ 1 := cos_le_one _

theorem one_lt_of_sq {x : ℝ} (hx : 0 ≤ x) (h : 0 < x ^ 2 - 1) : 1 < x := by nlinarith

theorem one_lt_norm (ht0 : 0 < p.t) (ht1 : p.t < 1) (hz : ∀ i, 0 < p.z i) :
    ∀ i, 1 < ‖p.scaledPole i‖ := by
  have hE := fE_pos p ht0 ht1
  have hs := s_pos p ht0
  have hhor : ∀ i : Fin 3, 0 < ‖p.scaledPole (hw i)‖ ^ 2 - 1 := by
    intro i
    rw [normsqh p ht0 i (hz i)]
    exact div_pos (one_add_K_pos p ht0 ht1 (hz i).le (z_le_one p i))
      (pow_pos (mul_pos hs (hz i)) 2)
  intro i
  apply one_lt_of_sq (norm_nonneg _)
  have cov : i = 0 ∨ i = 1 ∨ i = hw 0 ∨ i = hw 1 ∨ i = hw 2 := by
    revert i; decide
  rcases cov with rfl | rfl | rfl | rfl | rfl
  · rw [normsq0 p ht1]; positivity
  · rw [normsq1 p ht1]; positivity
  · exact hhor 0
  · exact hhor 1
  · exact hhor 2

theorem N2_eq (ht0 : 0 < p.t) (ht1 : p.t < 1) : fN2 p = 1 + fc2 p ^ 2 := by
  have hE := fE_pos p ht0 ht1
  unfold fN2 fc2
  rw [Real.sq_sqrt (by positivity), H_sq p ht1]
  ring

theorem N2_pos (ht0 : 0 < p.t) (ht1 : p.t < 1) : 0 < fN2 p := by
  rw [N2_eq p ht0 ht1]; positivity

end Basic

section Lemmas

theorem arctan_add_ge {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    arctan (x + y) ≤ arctan x + arctan y := by
  rcases lt_or_ge (x * y) 1 with hxy | hxy
  · rw [arctan_add hxy]
    apply arctan_le_arctan_iff.mpr
    have h1 : 0 < 1 - x * y := by linarith
    have h2 : 1 - x * y ≤ 1 := by nlinarith
    rw [le_div_iff₀ h1]
    nlinarith
  · have hx0 : 0 < x := by
      rcases hx.lt_or_eq with h | h
      · exact h
      · rw [← h] at hxy; simp at hxy; linarith
    have hyx : x⁻¹ ≤ y := by
      rw [inv_le_iff_one_le_mul₀ hx0]; linarith
    have := arctan_le_arctan_iff.mpr hyx
    rw [arctan_inv_of_pos hx0] at this
    linarith [arctan_lt_pi_div_two (x + y)]

theorem phi_mono {K a b : ℝ} (hK : 0 ≤ K) (ha : 0 ≤ a) (hab : a ≤ b) :
    a / √(1 + K * a ^ 2) ≤ b / √(1 + K * b ^ 2) := by
  have hpa : 0 < √(1 + K * a ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hpb : 0 < √(1 + K * b ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [div_le_div_iff₀ hpa hpb]
  have hb : 0 ≤ b := ha.trans hab
  have e1 : a * √(1 + K * b ^ 2) = √(a ^ 2 * (1 + K * b ^ 2)) := by
    rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]
  have e2 : b * √(1 + K * a ^ 2) = √(b ^ 2 * (1 + K * a ^ 2)) := by
    rw [Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq hb]
  rw [e1, e2]
  apply Real.sqrt_le_sqrt
  nlinarith [mul_le_mul hab hab ha hb]

theorem phi_subadd {K a b : ℝ} (hK : 0 ≤ K) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) / √(1 + K * (a + b) ^ 2) ≤ a / √(1 + K * a ^ 2) + b / √(1 + K * b ^ 2) := by
  have hpa : 0 < √(1 + K * a ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hpb : 0 < √(1 + K * b ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hpab : 0 < √(1 + K * (a + b) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hab2 : a ^ 2 ≤ (a + b) ^ 2 := by nlinarith
  have hbb2 : b ^ 2 ≤ (a + b) ^ 2 := by nlinarith
  have la : √(1 + K * a ^ 2) ≤ √(1 + K * (a + b) ^ 2) :=
    Real.sqrt_le_sqrt (by linarith [mul_le_mul_of_nonneg_left hab2 hK])
  have lb : √(1 + K * b ^ 2) ≤ √(1 + K * (a + b) ^ 2) :=
    Real.sqrt_le_sqrt (by linarith [mul_le_mul_of_nonneg_left hbb2 hK])
  rw [add_div]
  exact add_le_add (div_le_div_of_nonneg_left ha hpa la) (div_le_div_of_nonneg_left hb hpb lb)

theorem sum5 (f : Fin 5 → ℝ) :
    ∀ h j k : Fin 3, h ≠ j → h ≠ k → j ≠ k →
      ∑ i, f i = f 0 + f 1 + f (hw h) + f (hw j) + f (hw k) := by
  intro h j k hhj hhk hjk
  have e3 := sum3 (fun i => f (hw i)) h j k hhj hhk hjk
  have e5 : ∑ i, f i = f 0 + f 1 + ∑ i : Fin 3, f (hw i) := by
    rw [Fin.sum_univ_five, Fin.sum_univ_three, show hw 0 = 2 from rfl, show hw 1 = 3 from rfl,
      show hw 2 = 4 from rfl]
    ring
  rw [e5, e3]
  ring

end Lemmas

set_option maxHeartbeats 1000000 in
/-- **The ball.** The scalar conditions give a ball of radius `arctan (s y)` in `onlyPos j`. -/
theorem fits_of_scalar (p : Params) (hp : p.Admissible) (ht1 : p.t < 1)
    {h j k : Fin 3} (R : Tri p h j k) (hK : 0 ≤ fK p) (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hC1 : 1 + p.s * y * fc1 p ≤ (1 + p.s * y * fc2 p) / fN2 p * (ca p * cb p - p.H ^ 2))
    (hW0 : 0 ≤ fW p y) (hW1 : fW p y ≤ 1)
    (hPz : y * √(1 + fK p * p.z h ^ 2) ≤ fW p y * p.z h)
    (hD : 0 ≤ fV p - fcc p * y)
    (hC2 : fP p y (p.z h) ^ 2 + fT p y (p.z h) (sin (p.A h)) ^ 2 ≤ (fV p - fcc p * y) ^ 2) :
    ∃ x, Fits p.pole p.width (onlyPos j) x (arctan (p.s * y)) := by
  have ht0 := hp.t_pos
  have hs := s_pos p ht0
  have hs0 : p.s ≠ 0 := hs.ne'
  have hzpos : ∀ i, 0 < p.z i := fun i =>
    cos_pos_of_mem_Ioo ⟨by linarith [hp.A_pos i, pi_pos], hp.A_lt i⟩
  have hz : ∀ i, p.z i ≠ 0 := fun i => (hzpos i).ne'
  have hzh := R.zh_pos
  have hzj := R.zj_pos
  have hzk := R.zk_pos
  have hzh0 := hzh.ne'
  have hzj0 := hzj.ne'
  have hzk0 := hzk.ne'
  have hσh := R.σh_pos
  have hσj := R.σj_pos
  have hσk := R.σk_pos
  have hN := N2_pos p ht0 ht1
  have hN0 : fN2 p ≠ 0 := hN.ne'
  have hNe := N2_eq p ht0 ht1
  have hWeq : p.α * p.H0 * ((1 + p.s * y * fc2 p) / fN2 p * cb p) = fW p y := by
    unfold fW fI fg; ring
  obtain ⟨W, hW⟩ : ∃ W, fW p y = W := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, min (p.z h) (sin (p.A h)) = m := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, max (p.z h) (sin (p.A h)) = M := ⟨_, rfl⟩
  obtain ⟨Λ, hΛdef⟩ : ∃ Λ, min (sin (p.A h)) (1 / (2 * sin (p.A h))) = Λ := ⟨_, rfl⟩
  have hPeq : fP p y (p.z h) = (1 - W) * p.z h + y * √(1 + fK p * p.z h ^ 2) := by
    unfold fP; rw [hW]
  have hTeq : fT p y (p.z h) (sin (p.A h)) =
      max ((1 + W) * Λ) (sin (p.A h)) + y * (√(1 + fK p * m ^ 2) / M) := by
    unfold fT; rw [hW, hm, hM, hΛdef]
  rw [hW] at hW0 hW1 hPz hWeq
  obtain ⟨P, hPdef⟩ : ∃ P, fP p y (p.z h) = P := ⟨_, rfl⟩
  obtain ⟨Q, hQdef⟩ : ∃ Q, fT p y (p.z h) (sin (p.A h)) = Q := ⟨_, rfl⟩
  rw [hPdef] at hPeq hC2
  rw [hQdef] at hTeq hC2
  -- `0 ≤ P ≤ z_h`
  have hP0 : 0 ≤ P := by
    rw [hPeq]
    exact add_nonneg (mul_nonneg (by linarith) hzh.le) (mul_nonneg hy0 (Real.sqrt_nonneg _))
  have hPle : P ≤ p.z h := by rw [hPeq]; linarith
  -- the bound `M`
  have hMpos : 0 < M := by rw [← hM]; exact lt_max_of_lt_left hzh
  have hσkM : M ≤ sin (p.A k) := by rw [← hM]; exact max_le R.zh_le_σk R.σh_le_σk
  have hσjM : M ≤ sin (p.A j) := by rw [← hM]; exact max_le R.zh_le_σj R.σh_le_σj
  have hzjσ : p.z j ≤ sin (p.A h) := by
    have e := R.zj_id
    have h1 := mul_le_mul_of_nonneg_left (sin_le_one (p.A k)) hσh.le
    have h2 := mul_pos hzh hzk
    linarith
  have hzkσ : p.z k ≤ sin (p.A h) := by
    have e := R.zk_id
    have h1 := mul_le_mul_of_nonneg_left (sin_le_one (p.A j)) hσh.le
    have h2 := mul_pos hzh hzj
    linarith
  have hsm : ∀ z, 0 ≤ z → z ≤ p.z h → z ≤ sin (p.A h) →
      √(1 + fK p * z ^ 2) ≤ √(1 + fK p * m ^ 2) := by
    intro z hz0 hz1 hz2
    apply Real.sqrt_le_sqrt
    have hzm : z ≤ m := hm ▸ le_min hz1 hz2
    have : z ^ 2 ≤ m ^ 2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left this hK]
  have hMσ : ∀ σ, M ≤ σ → √(1 + fK p * m ^ 2) ≤ σ * (√(1 + fK p * m ^ 2) / M) := by
    intro σ hσ
    rw [mul_div_assoc', le_div_iff₀ hMpos, mul_comm σ]
    exact mul_le_mul_of_nonneg_left hσ (Real.sqrt_nonneg _)
  -- `Λ σ_k ≥ z_j` and `T ≥ σ_h + y M`
  have hΛ : p.z j ≤ Λ * sin (p.A k) := by
    rw [← hΛdef, min_mul_of_nonneg _ _ hσk.le]
    refine le_min ?_ ?_
    · have e := R.zj_id
      have h2 := mul_pos hzh hzk
      linarith
    · rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by linarith)]
      linarith [R.two_j]
  have hQ1 : (1 + W) * Λ + y * (√(1 + fK p * m ^ 2) / M) ≤ Q := by
    rw [hTeq]; exact add_le_add (le_max_left _ _) le_rfl
  have hQ2 : sin (p.A h) + y * (√(1 + fK p * m ^ 2) / M) ≤ Q := by
    rw [hTeq]; exact add_le_add (le_max_right _ _) le_rfl
  -- the key transverse inequalities
  have keyj : p.z j * (1 + W) + y * √(1 + fK p * p.z j ^ 2) ≤ Q * sin (p.A k) := by
    have a1 := mul_le_mul_of_nonneg_left hΛ (show 0 ≤ 1 + W by linarith)
    have a2 := mul_le_mul_of_nonneg_left ((hsm _ hzj.le R.zj_le hzjσ).trans (hMσ _ hσkM)) hy0
    have a3 := mul_le_mul_of_nonneg_right hQ1 hσk.le
    linarith [a1, a2, a3]
  have keyk : p.z k * (1 - W) + P * p.z j + y * √(1 + fK p * p.z k ^ 2) ≤ Q * sin (p.A j) := by
    have a1 := mul_nonneg hzk.le hW0
    have a2 := mul_le_mul_of_nonneg_right hPle hzj.le
    have a3 := mul_le_mul_of_nonneg_left ((hsm _ hzk.le R.zk_le hzkσ).trans (hMσ _ hσjM)) hy0
    have a4 := R.zk_id
    have a5 := mul_le_mul_of_nonneg_right hQ2 hσj.le
    linarith [a1, a2, a3, a4, a5]
  -- the norm condition
  have hsN : 0 < √(fN2 p) := Real.sqrt_pos.mpr hN
  have hsN0 := hsN.ne'
  have hVc : fV p - fcc p * y = (fc2 p - p.s * y) / (p.s * √(fN2 p)) := by
    unfold fV fcc; field_simp
  have hsqN : √(fN2 p) ^ 2 = fN2 p := Real.sq_sqrt hN.le
  have hn : ((1 + p.s * y * fc2 p) / fN2 p) ^ 2 * (cb p ^ 2 + p.H ^ 2) +
      p.s ^ 2 * (P ^ 2 + Q ^ 2) ≤ 1 + (p.s * y) ^ 2 := by
    have e1 : p.s ^ 2 * (fV p - fcc p * y) ^ 2 = (fc2 p - p.s * y) ^ 2 / fN2 p := by
      rw [hVc, div_pow, mul_pow, hsqN]; field_simp
    have e2 : ((1 + p.s * y * fc2 p) / fN2 p) ^ 2 * (cb p ^ 2 + p.H ^ 2) =
        (1 + p.s * y * fc2 p) ^ 2 / fN2 p := by
      rw [show cb p ^ 2 + p.H ^ 2 = fN2 p from rfl]; field_simp
    have e3 : (1 + p.s * y * fc2 p) ^ 2 / fN2 p + (fc2 p - p.s * y) ^ 2 / fN2 p =
        1 + (p.s * y) ^ 2 := by
      rw [← add_div, div_eq_iff hN0, hNe]; ring
    have h4 : p.s ^ 2 * (P ^ 2 + Q ^ 2) ≤ p.s ^ 2 * (fV p - fcc p * y) ^ 2 :=
      mul_le_mul_of_nonneg_left hC2 (sq_nonneg _)
    rw [e2]; rw [e1] at h4; linarith
  -- `ρ ≤ cot β_i`
  have hhor : ∀ i : Fin 3, p.s * y ≤ √(‖p.scaledPole (hw i)‖ ^ 2 - 1) := by
    intro i
    rw [sqrt_normsqh p ht0 ht1 i (hzpos i) (z_le_one p i), le_div_iff₀ (mul_pos hs (hzpos i))]
    have h1 : 1 ≤ √(1 + fK p * p.z i ^ 2) :=
      (Real.le_sqrt' one_pos).mpr (by nlinarith [mul_nonneg hK (sq_nonneg (p.z i))])
    have h2 : p.s * y * (p.s * p.z i) = p.t * (y * p.z i) := by rw [← s_sq p ht0.le]; ring
    have h3 : y * p.z i ≤ 1 := by nlinarith [z_le_one p i, hzpos i]
    have h4 := mul_le_mul ht1.le h3 (mul_nonneg hy0 (hzpos i).le) zero_le_one
    linarith
  have hρc : ∀ i, p.s * y ≤ √(‖p.scaledPole i‖ ^ 2 - 1) := by
    intro i
    rcases fin5_cover h j k R.tr.hj R.tr.hk R.tr.jk i with rfl | rfl | rfl | rfl | rfl
    · rw [normsq0 p ht1]
      calc p.s * y ≤ p.s := mul_le_of_le_one_right hs.le hy1
        _ ≤ √(fE p) := s_le_sqrt_E p ht0 ht1
        _ ≤ √(ca p ^ 2 + fE p) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (ca p)])
    · rw [normsq1 p ht1]
      have hden : 0 < p.s * √(fN2 p) := mul_pos hs hsN
      have h1 : 0 ≤ (fc2 p - p.s * y) / (p.s * √(fN2 p)) := by rw [← hVc]; exact hD
      have h2 := mul_nonneg h1 hden.le
      rw [div_mul_cancel₀ _ hden.ne'] at h2
      unfold fc2 at h2
      linarith
    · exact hhor h
    · exact hhor j
    · exact hhor k
  refine fits_center p R.tr hs0 hz hσk.ne' (one_lt_norm p ht0 ht1 hzpos) (p.s * y)
    ((1 + p.s * y * fc2 p) / fN2 p) P Q (mul_nonneg hs.le hy0) hρc ?_ ?_ ?_ ?_ ?_ hn
  · rw [normsq0 p ht1]; exact hC1
  · rw [normsq1 p ht1, show cb p ^ 2 + p.H ^ 2 = fN2 p from rfl, div_mul_cancel₀ _ hN0]
    exact le_rfl
  · rw [sqrt_normsqh p ht0 ht1 h (hzpos h) (z_le_one p h), hWeq, hPeq]
    apply le_of_eq
    field_simp
    ring
  · rw [sqrt_normsqh p ht0 ht1 j (hzpos j) (z_le_one p j), hWeq]
    have e : (-W + (P * p.z k + Q * sin (p.A k)) / p.z j) -
        (1 + p.s * y * (√(1 + fK p * p.z j ^ 2) / (p.s * p.z j))) =
        (P * p.z k + Q * sin (p.A k) - (p.z j * (1 + W) + y * √(1 + fK p * p.z j ^ 2))) /
          p.z j := by
      field_simp; ring
    have hnn : 0 ≤ (P * p.z k + Q * sin (p.A k) -
        (p.z j * (1 + W) + y * √(1 + fK p * p.z j ^ 2))) / p.z j :=
      div_nonneg (by linarith [mul_nonneg hP0 hzk.le, keyj]) hzj.le
    linarith
  · rw [sqrt_normsqh p ht0 ht1 k (hzpos k) (z_le_one p k), hWeq]
    have e : (W - (P * p.z j - Q * sin (p.A j)) / p.z k) -
        (1 + p.s * y * (√(1 + fK p * p.z k ^ 2) / (p.s * p.z k))) =
        (Q * sin (p.A j) - (p.z k * (1 - W) + P * p.z j + y * √(1 + fK p * p.z k ^ 2))) /
          p.z k := by
      field_simp; ring
    have hnn : 0 ≤ (Q * sin (p.A j) -
        (p.z k * (1 - W) + P * p.z j + y * √(1 + fK p * p.z k ^ 2))) / p.z k :=
      div_nonneg (by linarith) hzk.le
    linarith

/-- **The deficit.** Inequality (L) bounds the deficit by `2 arctan (s y)`. -/
theorem deficit_lt (p : Params) (hp : p.Admissible) (ht1 : p.t < 1) {h j k : Fin 3}
    (R : Tri p h j k) (hK : 0 ≤ fK p) (y : ℝ)
    (hL : arctan (fc2 p) - arctan (1 / fc1 p) <
      arctan (p.s * fφ p (p.z h)) + arctan (p.s * fφ p (sin (p.A h))) + 2 * arctan (p.s * y)) :
    π / 2 - ∑ i, p.width i < 2 * arctan (p.s * y) := by
  have ht0 := hp.t_pos
  have hs := s_pos p ht0
  have hzpos : ∀ i, 0 < p.z i := fun i =>
    cos_pos_of_mem_Ioo ⟨by linarith [hp.A_pos i, pi_pos], hp.A_lt i⟩
  have hv := one_lt_norm p ht0 ht1 hzpos
  have hE := fE_pos p ht0 ht1
  have hwid : ∀ i, p.width i = π / 2 - arctan √(‖p.scaledPole i‖ ^ 2 - 1) := fun i =>
    arcsin_inv_eq (hv i)
  have hwh : ∀ i : Fin 3, p.width (hw i) = arctan (p.s * fφ p (p.z i)) := by
    intro i
    rw [hwid, sqrt_normsqh p ht0 ht1 i (hzpos i) (z_le_one p i)]
    have h1 := one_add_K_pos p ht0 ht1 (hzpos i).le (z_le_one p i)
    have h2 := hzpos i
    have hpos : 0 < √(1 + fK p * p.z i ^ 2) / (p.s * p.z i) := by positivity
    rw [← arctan_inv_of_pos hpos, inv_div]
    unfold fφ
    congr 1
    ring
  have hc1 : 0 < fc1 p := Real.sqrt_pos.mpr (by positivity)
  have hw0 : p.width 0 = arctan (1 / fc1 p) := by
    rw [hwid, normsq0 p ht1, one_div, arctan_inv_of_pos hc1]
    rfl
  have hw1 : p.width 1 = π / 2 - arctan (fc2 p) := by
    rw [hwid, normsq1 p ht1]
    rfl
  rw [sum5 p.width h j k R.tr.hj R.tr.hk R.tr.jk, hw0, hw1, hwh, hwh, hwh]
  have hφj : 0 ≤ fφ p (p.z j) := by
    unfold fφ; have := hzpos j; positivity
  have hφk : 0 ≤ fφ p (p.z k) := by
    unfold fφ; have := hzpos k; positivity
  have hsub : fφ p (sin (p.A h)) ≤ fφ p (p.z j) + fφ p (p.z k) := by
    unfold fφ
    exact (phi_mono hK (sin_nonneg_of_nonneg_of_le_pi (hp.A_pos h).le
      (by linarith [hp.A_lt h, pi_pos])) R.sum_ge).trans
      (phi_subadd hK (hzpos j).le (hzpos k).le)
  have hjk : arctan (p.s * fφ p (sin (p.A h))) ≤
      arctan (p.s * fφ p (p.z j)) + arctan (p.s * fφ p (p.z k)) := by
    refine (arctan_le_arctan_iff.mpr ?_).trans
      (arctan_add_ge (mul_nonneg hs.le hφj) (mul_nonneg hs.le hφk))
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left hsub hs.le
  linarith

/-- **Proposition 4.1 from the scalar conditions.** -/
theorem prop41_of_scalar (p : Params) (hp : p.Admissible) (ht1 : p.t < 1)
    {h j k : Fin 3} (R : Tri p h j k) (hK : 0 ≤ fK p) (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hC1 : 1 + p.s * y * fc1 p ≤ (1 + p.s * y * fc2 p) / fN2 p * (ca p * cb p - p.H ^ 2))
    (hW0 : 0 ≤ fW p y) (hW1 : fW p y ≤ 1)
    (hPz : y * √(1 + fK p * p.z h ^ 2) ≤ fW p y * p.z h)
    (hD : 0 ≤ fV p - fcc p * y)
    (hC2 : fP p y (p.z h) ^ 2 + fT p y (p.z h) (sin (p.A h)) ^ 2 ≤ (fV p - fcc p * y) ^ 2)
    (hL : arctan (fc2 p) - arctan (1 / fc1 p) <
      arctan (p.s * fφ p (p.z h)) + arctan (p.s * fφ p (sin (p.A h))) + 2 * arctan (p.s * y)) :
    ∃ x : Vec 4, ∃ r : ℝ, (π / 2 - ∑ i, p.width i) / 2 < r ∧
      Fits p.pole p.width (onlyPos j) x r := by
  obtain ⟨x, hx⟩ := fits_of_scalar p hp ht1 R hK y hy0 hy1 hC1 hW0 hW1 hPz hD hC2
  have := deficit_lt p hp ht1 R hK y hL
  exact ⟨x, arctan (p.s * y), by linarith, hx⟩

end Equal
end FiveZones
