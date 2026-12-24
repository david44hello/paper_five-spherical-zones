/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Coverage.EqA.Clip
public import Mathlib.Analysis.Convex.Deriv

/-! # Coverage EqA: Section 4.2, angular interpolation

`F(x) = arctan (s sin x/√(1 + K sin² x))/s` has derivative
`cos x/(√(1 + K sin² x)(1 + (K + s²) sin² x))`, which decreases on `[0, π/2]` when `K ≥ 0`, so `F` is
concave there with `F(0) = 0`. Moving the two smaller angles apart at fixed sum `θ` gives the lower
bound `J(θ)` for the horizontal half-width sum divided by `s` (`cov_eq42_J`); a concave `J` makes
`tan ((s/2) max {0, D₀ - J})/s` convex, and `tan (s X/2)/s` increases with `s` since `tan` is convex
with `tan 0 = 0` (`cov_eq42_ybound`). -/

@[expose] public section
noncomputable section
namespace FiveZones
namespace Coverage
namespace EqA

open Real Set SphericalZones Equal

/-! ### `F` is concave on `[0, π/2]` -/

theorem hasDerivAt_F {s K : ℝ} (hs : s ≠ 0) (hK : 0 ≤ K) (x : ℝ) :
    HasDerivAt (fun x => arctan (s * sin x / √(1 + K * sin x ^ 2)) / s)
      (cos x / (√(1 + K * sin x ^ 2) * (1 + (K + s ^ 2) * sin x ^ 2))) x := by
  have hq : 0 < 1 + K * sin x ^ 2 := by positivity
  have hR : 0 < √(1 + K * sin x ^ 2) := Real.sqrt_pos.mpr hq
  have hq' : HasDerivAt (fun x => 1 + K * sin x ^ 2) (K * (2 * sin x * cos x)) x := by
    have h1 : HasDerivAt (fun x => sin x * sin x) (cos x * sin x + sin x * cos x) x :=
      (hasDerivAt_sin x).mul (hasDerivAt_sin x)
    have h2 : HasDerivAt (fun x => 1 + K * (sin x * sin x))
        (K * (cos x * sin x + sin x * cos x)) x := (h1.const_mul K).const_add 1
    convert h2 using 1
    · funext y
      ring
    · ring
  have hr : HasDerivAt (fun x => √(1 + K * sin x ^ 2))
      (K * (2 * sin x * cos x) / (2 * √(1 + K * sin x ^ 2))) x := hq'.sqrt hq.ne'
  have hg : HasDerivAt (fun x => s * sin x / √(1 + K * sin x ^ 2))
      ((s * cos x * √(1 + K * sin x ^ 2) -
        s * sin x * (K * (2 * sin x * cos x) / (2 * √(1 + K * sin x ^ 2)))) /
          √(1 + K * sin x ^ 2) ^ 2) x :=
    ((hasDerivAt_sin x).const_mul s).div hr hR.ne'
  refine (hg.arctan.div_const s).congr_deriv ?_
  set S := sin x
  set Cc := cos x
  set R := √(1 + K * S ^ 2) with hRdef
  have hR2 : R ^ 2 = 1 + K * S ^ 2 := Real.sq_sqrt hq.le
  have e1 : s * Cc * R - s * S * (K * (2 * S * Cc) / (2 * R)) = s * Cc * (R ^ 2 - K * S ^ 2) / R := by
    field_simp
  have e2 : 1 + (s * S / R) ^ 2 = (1 + (K + s ^ 2) * S ^ 2) / R ^ 2 := by
    rw [eq_div_iff (by positivity), add_mul, div_pow, div_mul_cancel₀ _ (by positivity), hR2]
    ring
  rw [e1, show R ^ 2 - K * S ^ 2 = 1 by rw [hR2]; ring, e2]
  have hD : 0 < 1 + (K + s ^ 2) * S ^ 2 := by positivity
  field_simp

theorem F_deriv_eq {s K : ℝ} (hs : 0 < s) (hK : 0 ≤ K) (x : ℝ) :
    deriv (fun x => arctan (s * sin x / √(1 + K * sin x ^ 2)) / s) x =
      cos x / (√(1 + K * sin x ^ 2) * (1 + (K + s ^ 2) * sin x ^ 2)) := by
  rw [(hasDerivAt_F hs.ne' hK x).deriv]

theorem F_concave {s K : ℝ} (hs : 0 < s) (hK : 0 ≤ K) :
    ConcaveOn ℝ (Icc 0 (π / 2)) (fun x => arctan (s * sin x / √(1 + K * sin x ^ 2)) / s) := by
  have hd := fun x => hasDerivAt_F hs.ne' hK x
  apply AntitoneOn.concaveOn_of_deriv (convex_Icc _ _)
  · exact fun x _ => (hd x).continuousAt.continuousWithinAt
  · exact fun x _ => (hd x).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro x hx y hy hxy
    rw [F_deriv_eq hs hK x, F_deriv_eq hs hK y]
    have hpi := pi_pos
    have hx0 : 0 ≤ x := hx.1.le
    have hy2 : y ≤ π / 2 := hy.2.le
    have hcos : cos y ≤ cos x := cos_le_cos_of_nonneg_of_le_pi hx0 (by linarith) hxy
    have hcx : 0 ≤ cos x := cos_nonneg_of_mem_Icc ⟨by linarith, by linarith [hx.2]⟩
    have hsx : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi hx0 (by linarith [hx.2])
    have hsin : sin x ≤ sin y := sin_le_sin_of_le_of_le_pi_div_two (by linarith) hy2 hxy
    have hsq : sin x ^ 2 ≤ sin y ^ 2 := pow_le_pow_left₀ hsx hsin 2
    have hq : 0 < 1 + K * sin x ^ 2 := by positivity
    have hR : √(1 + K * sin x ^ 2) ≤ √(1 + K * sin y ^ 2) :=
      Real.sqrt_le_sqrt (by linarith [mul_le_mul_of_nonneg_left hsq hK])
    have hKs : 0 ≤ K + s ^ 2 := by positivity
    have hD : 1 + (K + s ^ 2) * sin x ^ 2 ≤ 1 + (K + s ^ 2) * sin y ^ 2 := by
      linarith [mul_le_mul_of_nonneg_left hsq hKs]
    have hRx : 0 < √(1 + K * sin x ^ 2) := Real.sqrt_pos.mpr hq
    have hDx : 0 < 1 + (K + s ^ 2) * sin x ^ 2 := by positivity
    exact div_le_div₀ hcx hcos (mul_pos hRx hDx) (mul_le_mul hR hD hDx.le (Real.sqrt_nonneg _))

theorem F_nonneg {s K x : ℝ} (hs : 0 < s) (hK : 0 ≤ K) (hx : x ∈ Icc 0 (π / 2)) :
    0 ≤ arctan (s * sin x / √(1 + K * sin x ^ 2)) / s := by
  have hsx : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [hx.2, pi_pos])
  apply div_nonneg _ hs.le
  apply arctan_nonneg.mpr
  positivity

theorem F_zero (s K : ℝ) : arctan (s * sin 0 / √(1 + K * sin 0 ^ 2)) / s = 0 := by simp

/-! ### Concave functions on an interval -/

/-- For a concave `F` and `lo ≤ a, b ≤ hi` with `a + b = lo + hi`: `F lo + F hi ≤ F a + F b`. -/
theorem concave_pair {F : ℝ → ℝ} {D : Set ℝ} (hF : ConcaveOn ℝ D F) {lo hi a b : ℝ}
    (hlo : lo ∈ D) (hhi : hi ∈ D) (h1 : lo ≤ a) (h2 : a ≤ hi) (h3 : lo ≤ b) (h4 : b ≤ hi)
    (hsum : a + b = lo + hi) : F lo + F hi ≤ F a + F b := by
  rcases eq_or_lt_of_le (h1.trans h2) with heq | hlt
  · have ha : a = lo := le_antisymm (heq ▸ h2) h1
    have hb : b = lo := le_antisymm (heq ▸ h4) h3
    rw [ha, hb, ← heq]
  · have hne : hi - lo ≠ 0 := by linarith
    have hpos : 0 < hi - lo := by linarith
    have hl0 : 0 ≤ (hi - a) / (hi - lo) := div_nonneg (by linarith) hpos.le
    have hl1 : (hi - a) / (hi - lo) ≤ 1 := (div_le_one hpos).2 (by linarith)
    have hlam : (hi - a) / (hi - lo) * (hi - lo) = hi - a := div_mul_cancel₀ _ hne
    generalize (hi - a) / (hi - lo) = L at hl0 hl1 hlam
    have ka := hF.2 hlo hhi hl0 (by linarith : 0 ≤ 1 - L) (by ring)
    have kb := hF.2 hlo hhi (by linarith : 0 ≤ 1 - L) hl0 (by ring)
    have ea : L • lo + (1 - L) • hi = a := by
      simp only [smul_eq_mul]
      linear_combination (-1 : ℝ) * hlam
    have eb : (1 - L) • lo + L • hi = b := by
      simp only [smul_eq_mul]
      linear_combination hlam - hsum
    rw [ea] at ka
    rw [eb] at kb
    simp only [smul_eq_mul] at ka kb
    linarith

/-- A concave function composed with an affine map `φ` (sending `D` into `[0, π/2]`). -/
theorem concave_comp_affine {F φ : ℝ → ℝ} {D : Set ℝ} (hF : ConcaveOn ℝ (Icc 0 (π / 2)) F)
    (hD : Convex ℝ D) (hmap : ∀ x ∈ D, φ x ∈ Icc 0 (π / 2))
    (hφ : ∀ x y a b : ℝ, a + b = 1 → φ (a * x + b * y) = a * φ x + b * φ y) :
    ConcaveOn ℝ D (fun θ => F (φ θ)) := by
  refine ⟨hD, fun x hx y hy a b ha hb hab => ?_⟩
  have := hF.2 (hmap x hx) (hmap y hy) ha hb hab
  simp only [smul_eq_mul] at this ⊢
  rw [hφ x y a b hab]
  exact this

/-! ### The interpolation bound `J` -/

/-- `J(θ)`: `F(π/2 - θ) + F(θ)` up to `π/4` and `2F(π/2 - θ) + F(2θ - π/2)` above. -/
def Jf (F : ℝ → ℝ) (θ : ℝ) : ℝ :=
  if θ ≤ π / 4 then F (π / 2 - θ) + F θ else 2 * F (π / 2 - θ) + F (2 * θ - π / 2)

section J

variable {F : ℝ → ℝ} (hFc : ConcaveOn ℝ (Icc 0 (π / 2)) F) (hF0 : F 0 = 0)
  (hFnn : ∀ x ∈ Icc 0 (π / 2), 0 ≤ F x)

include hFc hF0 in
/-- Moving the two smaller angles apart at fixed sum `θ`. -/
theorem J_le {θ a b : ℝ} (hθ0 : 0 ≤ θ) (hθ3 : θ ≤ π / 3) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (hab : a + b = θ) (ha1 : a ≤ π / 2 - θ) (hb1 : b ≤ π / 2 - θ) :
    Jf F θ ≤ F (π / 2 - θ) + F a + F b := by
  have hpi := pi_pos
  unfold Jf
  by_cases hc : θ ≤ π / 4
  · simp only [hc, ↓reduceIte]
    have := concave_pair hFc (lo := 0) (hi := θ) ⟨le_rfl, by linarith⟩ ⟨hθ0, by linarith⟩
      ha0 (by linarith) hb0 (by linarith) (by linarith)
    rw [hF0] at this
    linarith
  · simp only [hc, ↓reduceIte]
    rw [not_le] at hc
    have := concave_pair hFc (lo := 2 * θ - π / 2) (hi := π / 2 - θ)
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) ha1 (by linarith) hb1
      (by linarith)
    linarith

include hFc in
theorem J1_concave : ConcaveOn ℝ (Icc 0 (π / 4)) (fun θ => F (π / 2 - θ) + F θ) := by
  have hpi := pi_pos
  have c1 : ConcaveOn ℝ (Icc 0 (π / 4)) (fun θ => F ((fun θ => π / 2 - θ) θ)) :=
    concave_comp_affine hFc (convex_Icc _ _)
      (fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩)
      (fun x y a b h => by
        show π / 2 - (a * x + b * y) = a * (π / 2 - x) + b * (π / 2 - y)
        linear_combination (-(π / 2)) * h)
  have c2 : ConcaveOn ℝ (Icc 0 (π / 4)) (fun θ => F ((fun θ => θ) θ)) :=
    concave_comp_affine hFc (convex_Icc _ _)
      (fun x hx => ⟨hx.1, by linarith [hx.2]⟩)
      (fun x y a b _ => rfl)
  exact c1.add c2

include hFc in
theorem J2_concave :
    ConcaveOn ℝ (Icc (π / 4) (π / 3)) (fun θ => 2 * F (π / 2 - θ) + F (2 * θ - π / 2)) := by
  have hpi := pi_pos
  have c1 : ConcaveOn ℝ (Icc (π / 4) (π / 3)) (fun θ => F ((fun θ => π / 2 - θ) θ)) :=
    concave_comp_affine hFc (convex_Icc _ _)
      (fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩)
      (fun x y a b h => by
        show π / 2 - (a * x + b * y) = a * (π / 2 - x) + b * (π / 2 - y)
        linear_combination (-(π / 2)) * h)
  have c2 : ConcaveOn ℝ (Icc (π / 4) (π / 3)) (fun θ => F ((fun θ => 2 * θ - π / 2) θ)) :=
    concave_comp_affine hFc (convex_Icc _ _)
      (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      (fun x y a b h => by
        show 2 * (a * x + b * y) - π / 2 = a * (2 * x - π / 2) + b * (2 * y - π / 2)
        linear_combination (π / 2) * h)
  exact (c1.smul (by norm_num : (0 : ℝ) ≤ 2)).add c2

theorem Jf_eq1 {θ : ℝ} (hθ : θ ∈ Icc 0 (π / 4)) : Jf F θ = F (π / 2 - θ) + F θ := by
  unfold Jf
  simp only [hθ.2, ↓reduceIte]

include hF0 in
theorem Jf_eq2 {θ : ℝ} (hθ : θ ∈ Icc (π / 4) (π / 3)) :
    Jf F θ = 2 * F (π / 2 - θ) + F (2 * θ - π / 2) := by
  unfold Jf
  by_cases hc : θ ≤ π / 4
  · simp only [hc, ↓reduceIte]
    have h : θ = π / 4 := le_antisymm hc hθ.1
    rw [h, show π / 2 - π / 4 = π / 4 by ring, show 2 * (π / 4) - π / 2 = 0 by ring, hF0]
    ring
  · simp only [hc, ↓reduceIte]

include hFnn in
theorem Jf_nonneg {θ : ℝ} (hθ : θ ∈ Icc 0 (π / 3)) : 0 ≤ Jf F θ := by
  have hpi := pi_pos
  unfold Jf
  split_ifs with hc
  · exact add_nonneg (hFnn _ ⟨by linarith [hθ.2], by linarith [hθ.1]⟩)
      (hFnn _ ⟨hθ.1, by linarith⟩)
  · rw [not_le] at hc
    exact add_nonneg (mul_nonneg (by norm_num) (hFnn _ ⟨by linarith [hθ.2], by linarith⟩))
      (hFnn _ ⟨by linarith, by linarith [hθ.2]⟩)

end J

/-! ### `tan` on `[0, 1]` -/

theorem cos_pos_01 {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : 0 < cos x :=
  cos_pos_of_mem_Ioo ⟨by linarith [pi_pos, hx.1], by linarith [hx.2, pi_gt_three]⟩

theorem tan_convex : ConvexOn ℝ (Icc 0 1) tan := by
  have hc : ∀ x ∈ Icc (0 : ℝ) 1, cos x ≠ 0 := fun x hx => (cos_pos_01 hx).ne'
  apply MonotoneOn.convexOn_of_deriv (convex_Icc 0 1)
  · exact fun x hx => (hasDerivAt_tan (hc x hx)).continuousAt.continuousWithinAt
  · rw [interior_Icc]
    exact fun x hx =>
      (hasDerivAt_tan (hc x (Ioo_subset_Icc_self hx))).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro x hx y hy hxy
    rw [(hasDerivAt_tan (hc x (Ioo_subset_Icc_self hx))).deriv,
      (hasDerivAt_tan (hc y (Ioo_subset_Icc_self hy))).deriv]
    have hcy : 0 < cos y := cos_pos_01 (Ioo_subset_Icc_self hy)
    have hcos : cos y ≤ cos x :=
      cos_le_cos_of_nonneg_of_le_pi hx.1.le (by linarith [hy.2, pi_gt_three]) hxy
    apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_left₀ hcy.le hcos 2

theorem tan_mono_01 {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) (h : u ≤ v) :
    tan u ≤ tan v :=
  strictMonoOn_tan.monotoneOn ⟨by linarith [pi_pos, hu.1], by linarith [hu.2, pi_gt_three]⟩
    ⟨by linarith [pi_pos, hv.1], by linarith [hv.2, pi_gt_three]⟩ h

/-- `tan ((s/2) max {0, D₀ - J})/s` is convex where `J` is concave and nonnegative. -/
theorem Y_convex {J : ℝ → ℝ} {D : Set ℝ} (hJ : ConcaveOn ℝ D J) (hJ0 : ∀ θ ∈ D, 0 ≤ J θ)
    {s D₀ : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hD₀ : 0 ≤ D₀) (hD₀' : D₀ ≤ 14 / 10) :
    ConvexOn ℝ D (fun θ => tan (s / 2 * max 0 (D₀ - J θ)) / s) := by
  have hrange : ∀ θ ∈ D, s / 2 * max 0 (D₀ - J θ) ∈ Icc (0 : ℝ) 1 := by
    intro θ hθ
    have h1 : max 0 (D₀ - J θ) ≤ D₀ := max_le hD₀ (by linarith [hJ0 θ hθ])
    have h2 : 0 ≤ max 0 (D₀ - J θ) := le_max_left _ _
    refine ⟨by positivity, ?_⟩
    have h3 : s / 2 * max 0 (D₀ - J θ) ≤ 1 / 2 * (14 / 10) :=
      mul_le_mul (by linarith) (h1.trans hD₀') h2 (by norm_num)
    linarith
  refine ⟨hJ.1, fun x hx y hy a b ha hb hab => ?_⟩
  have hxy := hJ.1 hx hy ha hb hab
  have hc := hJ.2 hx hy ha hb hab
  simp only [smul_eq_mul] at hc hxy ⊢
  have hM : max 0 (D₀ - J (a * x + b * y)) ≤ a * max 0 (D₀ - J x) + b * max 0 (D₀ - J y) := by
    have h0x : 0 ≤ max 0 (D₀ - J x) := le_max_left _ _
    have h0y : 0 ≤ max 0 (D₀ - J y) := le_max_left _ _
    apply max_le (by positivity)
    have e : a * D₀ + b * D₀ = D₀ := by rw [← add_mul, hab, one_mul]
    have h1 := mul_le_mul_of_nonneg_left (le_max_right 0 (D₀ - J x)) ha
    have h2 := mul_le_mul_of_nonneg_left (le_max_right 0 (D₀ - J y)) hb
    nlinarith
  have hu := hrange x hx
  have hv := hrange y hy
  have hw := hrange _ hxy
  have hcomb : a * (s / 2 * max 0 (D₀ - J x)) + b * (s / 2 * max 0 (D₀ - J y)) ∈
      Icc (0 : ℝ) 1 := (convex_Icc (0 : ℝ) 1) hu hv ha hb hab
  have hle : s / 2 * max 0 (D₀ - J (a * x + b * y)) ≤
      a * (s / 2 * max 0 (D₀ - J x)) + b * (s / 2 * max 0 (D₀ - J y)) := by
    have := mul_le_mul_of_nonneg_left hM (by positivity : (0 : ℝ) ≤ s / 2)
    linarith
  have t1 := tan_mono_01 hw hcomb hle
  have t2 := tan_convex.2 hu hv ha hb hab
  simp only [smul_eq_mul] at t2
  calc tan (s / 2 * max 0 (D₀ - J (a * x + b * y))) / s
      ≤ (a * tan (s / 2 * max 0 (D₀ - J x)) + b * tan (s / 2 * max 0 (D₀ - J y))) / s :=
        div_le_div_of_nonneg_right (t1.trans t2) hs.le
    _ = a * (tan (s / 2 * max 0 (D₀ - J x)) / s) + b * (tan (s / 2 * max 0 (D₀ - J y)) / s) := by
        ring

/-- `tan (s X/2)/s` increases with `s ∈ (0, 1]` for `0 ≤ X ≤ 1.4`. -/
theorem tan_scale_mono {X : ℝ} (hX : X ∈ Icc (0 : ℝ) (14 / 10)) :
    MonotoneOn (fun s => tan (s * X / 2) / s) (Ioc 0 1) := by
  intro s₁ h₁ s₂ h₂ hle
  simp only
  rcases hX.1.eq_or_lt with h0 | hpos
  · rw [← h0]
    simp
  · have hs2 : s₂ ≠ 0 := h₂.1.ne'
    have hu₂ : s₂ * X / 2 ∈ Icc (0 : ℝ) 1 := by
      refine ⟨by have := h₂.1; positivity, ?_⟩
      have : s₂ * X ≤ 1 * (14 / 10) := mul_le_mul h₂.2 hX.2 hX.1 (by norm_num)
      linarith
    have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
    have hc0 : 0 ≤ s₁ / s₂ := div_nonneg h₁.1.le h₂.1.le
    have hc1 : s₁ / s₂ ≤ 1 := (div_le_one h₂.1).2 hle
    have key := tan_convex.2 hu₂ h0mem hc0 (by linarith : 0 ≤ 1 - s₁ / s₂) (by ring)
    simp only [smul_eq_mul, mul_zero, add_zero, tan_zero] at key
    have e1 : s₁ / s₂ * (s₂ * X / 2) = s₁ * X / 2 := by field_simp
    rw [e1] at key
    calc tan (s₁ * X / 2) / s₁ ≤ s₁ / s₂ * tan (s₂ * X / 2) / s₁ :=
          div_le_div_of_nonneg_right key h₁.1.le
      _ = tan (s₂ * X / 2) / s₂ := by
          have hs1 : s₁ ≠ 0 := h₁.1.ne'
          field_simp

/-! ### The family -/

theorem t_lt_one_adm (p : Params) (hp : p.Admissible) : p.t < 1 := by
  have h := hp.t_le
  have ha := hp.α_pos
  have : p.tm < 1 := by
    unfold Params.tm
    rw [div_lt_one (by linarith)]
    linarith
  linarith

theorem s_le_one_adm (p : Params) (hp : p.Admissible) : p.s ≤ 1 := by
  unfold Params.s
  rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]
  exact Real.sqrt_le_sqrt (t_lt_one_adm p hp).le

/-- `K ≥ 0` on both branches (it vanishes on the interior branch). -/
theorem K_nonneg_adm (p : Params) (hp : p.Admissible) : 0 ≤ p.t * (p.α * p.H0) ^ 2 - p.t := by
  by_cases hcl : p.t ≤ p.tj
  · exact (CW.mk hp.α_pos hp.α_lt hp.t_pos hcl).K_nonneg
  · have hinv : p.invH0sq = p.α ^ 2 := by
      unfold Params.invH0sq
      simp only [hcl, ↓reduceIte]
    have hH : p.α * p.H0 = 1 := by
      unfold Params.H0
      rw [hinv, Real.sqrt_sq hp.α_pos.le, mul_one_div_cancel hp.α_pos.ne']
    rw [hH]
    simp

theorem A_le_of_z (p : Params) (hp : p.Admissible) {h j : Fin 3} (hz : p.z j ≤ p.z h) :
    p.A h ≤ p.A j := by
  by_contra hlt
  rw [not_le] at hlt
  have := cos_lt_cos_of_nonneg_of_le_pi (hp.A_pos j).le (by linarith [hp.A_lt h, pi_pos]) hlt
  unfold Params.z at hz
  linarith

theorem two_others : ∀ h : Fin 3, ∃ j k : Fin 3, h ≠ j ∧ h ≠ k ∧ j ≠ k := by decide

/-- A horizontal half-width divided by `s` is `F(π/2 - A)`. -/
theorem width_div (p : Params) (hp : p.Admissible) (m : Fin 3) :
    p.width (hw m) / p.s = arctan (p.s * sin (π / 2 - p.A m) /
      √(1 + (p.t * (p.α * p.H0) ^ 2 - p.t) * sin (π / 2 - p.A m) ^ 2)) / p.s := by
  rw [Equal.width_hw p hp (t_lt_one_adm p hp) m, sin_pi_div_two_sub]
  unfold fφ fK Params.z
  rw [mul_div_assoc]

theorem cov_eq42_J_proved (p : Params) (hp : p.Admissible) (h : Fin 3)
    (hmax : ∀ j, p.z j ≤ p.z h) :
    let K := p.t * (p.α * p.H0) ^ 2 - p.t
    let F : ℝ → ℝ := fun x => arctan (p.s * sin x / √(1 + K * sin x ^ 2)) / p.s
    let J : ℝ → ℝ := fun θ =>
      if θ ≤ π / 4 then F (π / 2 - θ) + F θ else 2 * F (π / 2 - θ) + F (2 * θ - π / 2)
    p.A h ≤ π / 3 ∧ (∀ m, p.width (hw m) = p.s * F (π / 2 - p.A m)) ∧
    J (p.A h) ≤ (∑ m, p.width (hw m)) / p.s ∧
    ConcaveOn ℝ (Icc 0 (π / 4)) (fun θ => F (π / 2 - θ) + F θ) ∧
    ConcaveOn ℝ (Icc (π / 4) (π / 3)) (fun θ => 2 * F (π / 2 - θ) + F (2 * θ - π / 2)) ∧
    J 0 = F (π / 2) ∧ J (π / 4) = 2 * F (π / 4) ∧ J (π / 3) = 3 * F (π / 6) := by
  intro K F J
  have hpi := pi_pos
  have hs := s_pos p hp.t_pos
  have hK : 0 ≤ K := K_nonneg_adm p hp
  have hFc : ConcaveOn ℝ (Icc 0 (π / 2)) F := F_concave hs hK
  have hF0 : F 0 = 0 := F_zero p.s K
  have hJ : ∀ θ, J θ = Jf F θ := fun θ => rfl
  have hwF : ∀ m, p.width (hw m) / p.s = F (π / 2 - p.A m) := fun m => width_div p hp m
  have hAle : ∀ j, p.A h ≤ p.A j := fun j => A_le_of_z p hp (hmax j)
  have hA3 : p.A h ≤ π / 3 := by
    have := hp.A_sum
    linarith [hAle 0, hAle 1, hAle 2]
  obtain ⟨j, k, hhj, hhk, hjk⟩ := two_others h
  have hsum := A_sum_perm p hp.A_sum h j k hhj hhk hjk
  have e : (∑ m, p.width (hw m)) / p.s =
      F (π / 2 - p.A h) + F (π / 2 - p.A j) + F (π / 2 - p.A k) := by
    rw [Finset.sum_div]
    simp only [hwF]
    exact sum3 (fun m => F (π / 2 - p.A m)) h j k hhj hhk hjk
  refine ⟨hA3, fun m => ?_, ?_, J1_concave hFc, J2_concave hFc, ?_, ?_, ?_⟩
  · rw [mul_comm]
    exact (div_eq_iff hs.ne').mp (hwF m)
  · rw [e, hJ]
    have h1 := hp.A_lt j
    have h2 := hp.A_lt k
    exact J_le hFc hF0 (hp.A_pos h).le hA3 (by linarith) (by linarith) (by linarith)
      (by linarith [hAle j]) (by linarith [hAle k])
  · rw [hJ, Jf_eq1 ⟨le_rfl, by linarith⟩, hF0]
    ring_nf
  · rw [hJ, Jf_eq1 ⟨by linarith, le_rfl⟩, show π / 2 - π / 4 = π / 4 by ring]
    ring
  · rw [hJ, Jf_eq2 hF0 ⟨by linarith, le_rfl⟩, show π / 2 - π / 3 = π / 6 by ring,
      show 2 * (π / 3) - π / 2 = π / 6 by ring]
    ring

theorem cov_eq42_ybound_proved (p : Params) (hp : p.Admissible) (D₀ : ℝ) (hD₀ : 0 ≤ D₀)
    (hD₀' : D₀ ≤ 14 / 10) (hD : π / 2 - p.width 1 - p.width 0 ≤ D₀ * p.s) (h : Fin 3)
    (hmax : ∀ j, p.z j ≤ p.z h) :
    let K := p.t * (p.α * p.H0) ^ 2 - p.t
    let F : ℝ → ℝ := fun x => arctan (p.s * sin x / √(1 + K * sin x ^ 2)) / p.s
    let J : ℝ → ℝ := fun θ =>
      if θ ≤ π / 4 then F (π / 2 - θ) + F θ else 2 * F (π / 2 - θ) + F (2 * θ - π / 2)
    let Y : ℝ → ℝ := fun θ => tan (p.s / 2 * max 0 (D₀ - J θ)) / p.s
    (0 < π / 2 - ∑ i, p.width i → tan ((π / 2 - ∑ i, p.width i) / 2) / p.s ≤ Y (p.A h)) ∧
    ConvexOn ℝ (Icc 0 (π / 4)) Y ∧ ConvexOn ℝ (Icc (π / 4) (π / 3)) Y ∧
    ∀ X ∈ Icc (0 : ℝ) (14 / 10), MonotoneOn (fun s => tan (s * X / 2) / s) (Ioc 0 1) := by
  intro K F J Y
  have hpi := pi_pos
  have hs := s_pos p hp.t_pos
  have hs1 := s_le_one_adm p hp
  have hK : 0 ≤ K := K_nonneg_adm p hp
  have hFc : ConcaveOn ℝ (Icc 0 (π / 2)) F := F_concave hs hK
  have hF0 : F 0 = 0 := F_zero p.s K
  have hFnn : ∀ x ∈ Icc 0 (π / 2), 0 ≤ F x := fun x hx => F_nonneg hs hK hx
  have hJ : ∀ θ, J θ = Jf F θ := fun θ => rfl
  have hJnn : ∀ θ ∈ Icc 0 (π / 3), 0 ≤ J θ := fun θ hθ => Jf_nonneg hFnn hθ
  refine ⟨fun hL => ?_, ?_, ?_, fun X hX => tan_scale_mono hX⟩
  · have hwF : ∀ m, p.width (hw m) / p.s = F (π / 2 - p.A m) := fun m => width_div p hp m
    have ew : ∀ m, p.width (hw m) = p.s * F (π / 2 - p.A m) := fun m => by
      rw [mul_comm]
      exact (div_eq_iff hs.ne').mp (hwF m)
    have hAle : ∀ j, p.A h ≤ p.A j := fun j => A_le_of_z p hp (hmax j)
    have hA3 : p.A h ≤ π / 3 := by
      have := hp.A_sum
      linarith [hAle 0, hAle 1, hAle 2]
    obtain ⟨j, k, hhj, hhk, hjk⟩ := two_others h
    have hsum := A_sum_perm p hp.A_sum h j k hhj hhk hjk
    have h1 := hp.A_lt j
    have h2 := hp.A_lt k
    have hJA : J (p.A h) ≤ F (π / 2 - p.A h) + F (π / 2 - p.A j) + F (π / 2 - p.A k) := by
      rw [hJ]
      exact J_le hFc hF0 (hp.A_pos h).le hA3 (by linarith) (by linarith) (by linarith)
        (by linarith [hAle j]) (by linarith [hAle k])
    have hJ0 := hJnn (p.A h) ⟨(hp.A_pos h).le, hA3⟩
    have hM : D₀ - J (p.A h) ≤ max 0 (D₀ - J (p.A h)) := le_max_right _ _
    have hM0 : 0 ≤ max 0 (D₀ - J (p.A h)) := le_max_left _ _
    have hMD : max 0 (D₀ - J (p.A h)) ≤ D₀ := max_le hD₀ (by linarith)
    have e5 := sum5 p.width h j k hhj hhk hjk
    have hL2 : (π / 2 - ∑ i, p.width i) / 2 ≤ p.s / 2 * max 0 (D₀ - J (p.A h)) := by
      rw [e5, ew h, ew j, ew k]
      have k1 := mul_le_mul_of_nonneg_left hJA hs.le
      have k2 := mul_le_mul_of_nonneg_left hM hs.le
      linarith
    have hr : p.s / 2 * max 0 (D₀ - J (p.A h)) ∈ Icc (0 : ℝ) 1 := by
      refine ⟨by positivity, ?_⟩
      have h3 : p.s / 2 * max 0 (D₀ - J (p.A h)) ≤ 1 / 2 * (14 / 10) :=
        mul_le_mul (by linarith) (hMD.trans hD₀') hM0 (by norm_num)
      linarith
    have hl : (π / 2 - ∑ i, p.width i) / 2 ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith, by linarith [hr.2]⟩
    exact div_le_div_of_nonneg_right (tan_mono_01 hl hr hL2) hs.le
  · have hJ1 : ConcaveOn ℝ (Icc 0 (π / 4)) J :=
      (J1_concave hFc).congr (fun θ hθ => by rw [hJ, Jf_eq1 hθ])
    exact Y_convex hJ1 (fun θ hθ => hJnn θ ⟨hθ.1, by linarith [hθ.2]⟩) hs hs1 hD₀ hD₀'
  · have hJ2 : ConcaveOn ℝ (Icc (π / 4) (π / 3)) J :=
      (J2_concave hFc).congr (fun θ hθ => by rw [hJ, Jf_eq2 hF0 hθ])
    exact Y_convex hJ2 (fun θ hθ => hJnn θ ⟨by linarith [hθ.1], hθ.2⟩) hs hs1 hD₀ hD₀'

end EqA
end Coverage
end FiveZones
