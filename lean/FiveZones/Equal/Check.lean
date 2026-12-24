/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Equal.Scalar
public import FiveZones.Equal.Trig

/-! # Section 4: the one-variable checks

A *row* is a range of `(α, t)` on which the scalar data of `Scalar.lean` obey uniform bounds
(`RowB`). On a row, the conditions of `prop41_of_scalar` at the point `z = z_h = cos θ`,
`σ = sin θ` reduce to finitely many rational comparisons on a subinterval `[za, zb]` of `z`
(`good_hi` for `θ ≤ π/4`, `good_lo` for `θ ≥ π/4`), with a constant parameter `Y` on the
subinterval. -/

@[expose] public section
noncomputable section
namespace FiveZones
namespace Equal

open Real SphericalZones
open scoped RealInnerProductSpace BigOperators

/-- The numerical constants of a row. -/
structure RowC where
  K : ℝ
  cr : ℝ
  Ilo : ℝ
  κ : ℝ
  Vs : ℝ
  D0 : ℝ
  sh : ℝ
  Ym : ℝ

/-- The uniform bounds on a row. -/
structure RowB (p : Params) (c : RowC) : Prop where
  t1 : p.t < 1
  s0 : 0 < p.s
  sh : p.s ≤ c.sh
  K0 : 0 ≤ fK p
  K : fK p ≤ c.K
  cc : fcc p ≤ c.cr
  Ilo0 : 0 ≤ c.Ilo
  I : c.Ilo ≤ fI p
  g0 : 0 ≤ fg p
  κ0 : 0 ≤ c.κ
  V : c.Vs ≤ fV p
  W : ∀ y, 0 ≤ y → y ≤ c.Ym → fW p y ≤ (1 + c.κ * y) / 3 + (fV p - c.Vs)
  W1 : ∀ y, 0 ≤ y → y ≤ c.Ym → fW p y ≤ 1
  G : arctan (fc2 p) - arctan (1 / fc1 p) ≤ p.s * c.D0
  C1 : ∀ y, 0 ≤ y → y ≤ c.Ym →
    1 + p.s * y * fc1 p ≤ (1 + p.s * y * fc2 p) / fN2 p * (ca p * cb p - p.H ^ 2)

/-- All hypotheses of `prop41_of_scalar` at `(z, σ)` with the parameter `y`. -/
def Good (p : Params) (z σ y : ℝ) : Prop :=
  0 ≤ y ∧ y ≤ 1 ∧
  (1 + p.s * y * fc1 p ≤ (1 + p.s * y * fc2 p) / fN2 p * (ca p * cb p - p.H ^ 2)) ∧
  0 ≤ fW p y ∧ fW p y ≤ 1 ∧
  y * √(1 + fK p * z ^ 2) ≤ fW p y * z ∧
  0 ≤ fV p - fcc p * y ∧
  fP p y z ^ 2 + fT p y z σ ^ 2 ≤ (fV p - fcc p * y) ^ 2 ∧
  arctan (fc2 p) - arctan (1 / fc1 p) <
    arctan (p.s * fφ p z) + arctan (p.s * fφ p σ) + 2 * arctan (p.s * y)

theorem prop41_of_good (p : Params) (hp : p.Admissible) (ht1 : p.t < 1) {h j k : Fin 3}
    (R : Tri p h j k) (hK : 0 ≤ fK p) (y : ℝ) (G : Good p (p.z h) (sin (p.A h)) y) :
    ∃ x : Vec 4, ∃ r : ℝ, (π / 2 - ∑ i, p.width i) / 2 < r ∧
      Fits p.pole p.width (onlyPos j) x r := by
  obtain ⟨h0, h1, hC1, hW0, hW1, hPz, hD, hC2, hL⟩ := G
  exact prop41_of_scalar p hp ht1 R hK y h0 h1 hC1 hW0 hW1 hPz hD hC2 hL

/-- A sum of two squares of affine functions is convex. -/
theorem quad_conv {za zb z a1 b1 a2 b2 X : ℝ} (h1 : za ≤ z) (h2 : z ≤ zb)
    (hA : (a1 * za + b1) ^ 2 + (a2 * za + b2) ^ 2 ≤ X)
    (hB : (a1 * zb + b1) ^ 2 + (a2 * zb + b2) ^ 2 ≤ X) :
    (a1 * z + b1) ^ 2 + (a2 * z + b2) ^ 2 ≤ X := by
  have key : (zb - za) * ((a1 * z + b1) ^ 2 + (a2 * z + b2) ^ 2) +
      (a1 ^ 2 + a2 ^ 2) * ((z - za) * (zb - z)) * (zb - za) =
      (zb - z) * ((a1 * za + b1) ^ 2 + (a2 * za + b2) ^ 2) +
        (z - za) * ((a1 * zb + b1) ^ 2 + (a2 * zb + b2) ^ 2) := by ring
  rcases (h1.trans h2).eq_or_lt with heq | hlt
  · have : z = za := le_antisymm (heq ▸ h2) h1
    rw [this]; exact hA
  have hpos : 0 < zb - za := sub_pos.mpr hlt
  have hnn : 0 ≤ (a1 ^ 2 + a2 ^ 2) * ((z - za) * (zb - z)) * (zb - za) := by
    have := mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)
    positivity
  have hA' := mul_le_mul_of_nonneg_left hA (sub_nonneg.mpr h2)
  have hB' := mul_le_mul_of_nonneg_left hB (sub_nonneg.mpr h1)
  have : (zb - za) * ((a1 * z + b1) ^ 2 + (a2 * z + b2) ^ 2) ≤ (zb - za) * X := by
    nlinarith
  exact le_of_mul_le_mul_left this hpos

/-- Combining the two coordinate bounds into the norm bound. -/
theorem sq_combine {P P0 T T0 X Δ : ℝ} (hP0 : 0 ≤ P) (hP : P ≤ P0) (hT0 : 0 ≤ T)
    (hT : T ≤ T0 + Δ) (hT0' : 0 ≤ T0) (hX : 0 ≤ X) (hΔ : 0 ≤ Δ) (h : P0 ^ 2 + T0 ^ 2 ≤ X ^ 2) :
    P ^ 2 + T ^ 2 ≤ (X + Δ) ^ 2 := by
  have h1 : T0 ≤ X := by nlinarith
  have h2 : P ^ 2 ≤ P0 ^ 2 := by nlinarith
  have h3 : T ^ 2 ≤ (T0 + Δ) ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h1 hΔ]

/-- `√(1 + K w²) ≤ q` from `1 + K' w'² ≤ q²` with `K ≤ K'`, `w² ≤ w'²`. -/
theorem sqrt_le_q {K K' w w' q : ℝ} (hK : 0 ≤ K) (hKK : K ≤ K') (hw : w ^ 2 ≤ w' ^ 2)
    (hq : 1 + K' * w' ^ 2 ≤ q ^ 2) (hq0 : 0 ≤ q) : √(1 + K * w ^ 2) ≤ q := by
  have h1 : K * w ^ 2 ≤ K' * w' ^ 2 :=
    (mul_le_mul_of_nonneg_left hw hK).trans
      (mul_le_mul_of_nonneg_right hKK (sq_nonneg w'))
  calc √(1 + K * w ^ 2) ≤ √(q ^ 2) := Real.sqrt_le_sqrt (by linarith)
    _ = q := Real.sqrt_sq hq0

/-- Small facts about a point `(z, σ)` of the unit circle. -/
theorem le_of_sq_le_sq' {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a + b)]

theorem circle_hi {z σ : ℝ} (hσ0 : 0 ≤ σ) (hσz : σ ≤ z) (hzσ : z ^ 2 + σ ^ 2 = 1) :
    2 * σ ^ 2 ≤ 1 ∧ σ ≤ 1 := by
  have h1 : σ ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ hσ0 hσz 2
  have h2 : 2 * σ ^ 2 ≤ 1 := by linarith
  exact ⟨h2, le_of_sq_le_sq' zero_le_one (by linarith)⟩

theorem circle_lo {z σ : ℝ} (hz0 : 0 ≤ z) (hzσ' : z ≤ σ) (hzσ : z ^ 2 + σ ^ 2 = 1) :
    1 ≤ 2 * σ ^ 2 ∧ 1 ≤ 2 * σ := by
  have h1 : z ^ 2 ≤ σ ^ 2 := pow_le_pow_left₀ hz0 hzσ' 2
  have h2 : 1 ≤ 2 * σ ^ 2 := by linarith
  have hσ0 : 0 ≤ σ := hz0.trans hzσ'
  refine ⟨h2, ?_⟩
  nlinarith

/-- The deficit condition from the row bound on `U - β₁` and three arctangent values. -/
theorem good_L (p : Params) (c : RowC) (B : RowB p c) {Y za qa sbl qb v1 v2 v3 z σ : ℝ}
    (hY0 : 0 ≤ Y) (hza : 0 ≤ za) (hqa : 1 + c.K * za ^ 2 ≤ qa ^ 2) (hqa0 : 0 < qa)
    (hsbl0 : 0 ≤ sbl) (hqb : 1 + c.K * sbl ^ 2 ≤ qb ^ 2) (hqb0 : 0 < qb)
    (hv1 : 0 ≤ v1) (hv1' : v1 * qa ≤ c.sh * za) (hv2 : 0 ≤ v2) (hv2' : v2 * qb ≤ c.sh * sbl)
    (hv3 : 0 ≤ v3) (hv3' : v3 ≤ c.sh * Y)
    (hdef : c.sh * c.D0 < AL v1 + AL v2 + 2 * AL v3)
    (hz : za ≤ z) (hσ : sbl ≤ σ) :
    arctan (fc2 p) - arctan (1 / fc1 p) <
      arctan (p.s * fφ p z) + arctan (p.s * fφ p σ) + 2 * arctan (p.s * Y) := by
  have hs := B.s0
  have hsh : 0 < c.sh := hs.trans_le B.sh
  have hK := B.K0
  have hφ : ∀ {a q w : ℝ}, 0 ≤ a → a ≤ w → 1 + c.K * a ^ 2 ≤ q ^ 2 → 0 < q →
      a / q ≤ fφ p w := by
    intro a q w ha haw hq hq0
    have h1 : a / √(1 + fK p * a ^ 2) ≤ w / √(1 + fK p * w ^ 2) := phi_mono hK ha haw
    have h2 : √(1 + fK p * a ^ 2) ≤ q := sqrt_le_q hK B.K le_rfl hq hq0.le
    have hpos : 0 < √(1 + fK p * a ^ 2) := Real.sqrt_pos.mpr (by positivity)
    calc a / q ≤ a / √(1 + fK p * a ^ 2) := div_le_div_of_nonneg_left ha hpos h2
      _ ≤ w / √(1 + fK p * w ^ 2) := h1
      _ = fφ p w := rfl
  have x1 := hφ hza hz hqa hqa0
  have x2 := hφ hsbl0 hσ hqb hqb0
  -- one term: `s · AL v ≤ sh · arctan (s x)` when `v ≤ sh x`
  have term : ∀ {v x : ℝ}, 0 ≤ v → v ≤ c.sh * x → 0 ≤ x →
      p.s * AL v ≤ c.sh * arctan (p.s * x) := by
    intro v x hv hvx hx
    calc p.s * AL v ≤ p.s * arctan v := mul_le_mul_of_nonneg_left (AL_le_arctan hv) hs.le
      _ ≤ p.s * arctan (c.sh * x) :=
          mul_le_mul_of_nonneg_left (arctan_le_arctan_iff.mpr hvx) hs.le
      _ ≤ c.sh * arctan (p.s * x) := arctan_scale hs B.sh hx
  have hx1 : 0 ≤ fφ p z := (div_nonneg hza hqa0.le).trans x1
  have hx2 : 0 ≤ fφ p σ := (div_nonneg hsbl0 hqb0.le).trans x2
  have a1 : p.s * AL v1 ≤ c.sh * arctan (p.s * fφ p z) := by
    refine term hv1 ?_ hx1
    have : v1 ≤ c.sh * (za / qa) := by
      rw [mul_div_assoc', le_div_iff₀ hqa0]; exact hv1'
    exact this.trans (mul_le_mul_of_nonneg_left x1 hsh.le)
  have a2 : p.s * AL v2 ≤ c.sh * arctan (p.s * fφ p σ) := by
    refine term hv2 ?_ hx2
    have : v2 ≤ c.sh * (sbl / qb) := by
      rw [mul_div_assoc', le_div_iff₀ hqb0]; exact hv2'
    exact this.trans (mul_le_mul_of_nonneg_left x2 hsh.le)
  have a3 : p.s * AL v3 ≤ c.sh * arctan (p.s * Y) := term hv3 hv3' hY0
  have hG := mul_le_mul_of_nonneg_left B.G hsh.le
  have key := mul_lt_mul_of_pos_left hdef hs
  have : c.sh * (arctan (fc2 p) - arctan (1 / fc1 p)) <
      c.sh * (arctan (p.s * fφ p z) + arctan (p.s * fφ p σ) + 2 * arctan (p.s * Y)) := by
    have e : c.sh * (p.s * c.D0) = p.s * (c.sh * c.D0) := by ring
    linarith
  exact lt_of_mul_lt_mul_left this hsh.le

/-- The parts of `Good` that do not involve the transverse coordinate `T`. -/
theorem good_of (p : Params) (c : RowC) (B : RowB p c) {Y z σ za zb qP : ℝ}
    (hY0 : 0 ≤ Y) (hYm : Y ≤ c.Ym) (hY1 : Y ≤ 1) (hza : 0 ≤ za)
    (hz1 : za ≤ z) (hz2 : z ≤ zb)
    (hqP : 1 + c.K * zb ^ 2 ≤ qP ^ 2) (hqP0 : 0 ≤ qP) (hPz : Y * qP ≤ c.Ilo * za)
    (hX : 0 ≤ c.Vs - c.cr * Y)
    (hC2 : fP p Y z ^ 2 + fT p Y z σ ^ 2 ≤ (fV p - fcc p * Y) ^ 2)
    (hL : arctan (fc2 p) - arctan (1 / fc1 p) <
      arctan (p.s * fφ p z) + arctan (p.s * fφ p σ) + 2 * arctan (p.s * Y)) :
    Good p z σ Y := by
  have hW0 : 0 ≤ fW p Y := by
    unfold fW
    exact mul_nonneg (B.Ilo0.trans B.I) (by linarith [mul_nonneg B.g0 hY0])
  have hWI : fI p ≤ fW p Y := by
    unfold fW
    exact le_mul_of_one_le_right (B.Ilo0.trans B.I) (by linarith [mul_nonneg B.g0 hY0])
  have hsq : √(1 + fK p * z ^ 2) ≤ qP :=
    sqrt_le_q B.K0 B.K (pow_le_pow_left₀ (hza.trans hz1) hz2 2) hqP hqP0
  refine ⟨hY0, hY1, B.C1 Y hY0 hYm, hW0, B.W1 Y hY0 hYm, ?_, ?_, hC2, hL⟩
  · calc Y * √(1 + fK p * z ^ 2) ≤ Y * qP := mul_le_mul_of_nonneg_left hsq hY0
      _ ≤ c.Ilo * za := hPz
      _ ≤ fW p Y * z := mul_le_mul (B.I.trans hWI) hz1 hza (hW0)
  · have := mul_le_mul_of_nonneg_right B.cc hY0
    linarith [B.V]

/-- **The subinterval check for `θ ≤ π/4`** (`σ ≤ z`). -/
theorem good_hi (p : Params) (c : RowC) (B : RowB p c)
    {za zb Y qP qT sau z0 s0 qa sbl qb v1 v2 v3 : ℝ}
    (hY0 : 0 ≤ Y) (hYm : Y ≤ c.Ym) (hY1 : Y ≤ 1) (hza : 0 < za)
    (hqP : 1 + c.K * zb ^ 2 ≤ qP ^ 2) (hqP0 : 0 ≤ qP)
    (hsau : 1 - za ^ 2 ≤ sau ^ 2) (hsau0 : 0 ≤ sau)
    (hqT : 1 + c.K * sau ^ 2 ≤ qT ^ 2) (hqT0 : 0 ≤ qT)
    (h0 : z0 ^ 2 + s0 ^ 2 ≤ 1) (hs0 : 0 < s0)
    (hX : 0 ≤ c.Vs - c.cr * Y)
    (hA : ((1 - c.Ilo) * za + Y * qP) ^ 2 +
      ((4 / 3 + c.κ * Y / 3) * (1 - za * z0) / s0 + Y * qT / za) ^ 2 ≤ (c.Vs - c.cr * Y) ^ 2)
    (hB : ((1 - c.Ilo) * zb + Y * qP) ^ 2 +
      ((4 / 3 + c.κ * Y / 3) * (1 - zb * z0) / s0 + Y * qT / za) ^ 2 ≤ (c.Vs - c.cr * Y) ^ 2)
    (hPz : Y * qP ≤ c.Ilo * za)
    (hqa : 1 + c.K * za ^ 2 ≤ qa ^ 2) (hqa0 : 0 < qa)
    (hsbl : sbl ^ 2 ≤ 1 - zb ^ 2) (hsbl0 : 0 ≤ sbl)
    (hqb : 1 + c.K * sbl ^ 2 ≤ qb ^ 2) (hqb0 : 0 < qb)
    (hv1 : 0 ≤ v1) (hv1' : v1 * qa ≤ c.sh * za) (hv2 : 0 ≤ v2) (hv2' : v2 * qb ≤ c.sh * sbl)
    (hv3 : 0 ≤ v3) (hv3' : v3 ≤ c.sh * Y)
    (hdef : c.sh * c.D0 < AL v1 + AL v2 + 2 * AL v3)
    {z σ : ℝ} (hz1 : za ≤ z) (hz2 : z ≤ zb) (hσ0 : 0 ≤ σ) (hσz : σ ≤ z)
    (hzσ : z ^ 2 + σ ^ 2 = 1) :
    Good p z σ Y := by
  have hz0 : 0 < z := hza.trans_le hz1
  obtain ⟨hσ2, hσ1⟩ := circle_hi hσ0 hσz hzσ
  have hzz : za ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ hza.le hz1 2
  have hzz' : z ^ 2 ≤ zb ^ 2 := pow_le_pow_left₀ hz0.le hz2 2
  have hsbl_le : sbl ≤ σ := le_of_sq_le_sq' hσ0 (by linarith)
  -- Cauchy-Schwarz: `z z0 + σ s0 ≤ 1`
  have hcs : z * z0 + σ * s0 ≤ 1 := by
    have e : (z * z0 + σ * s0) ^ 2 + (z * s0 - σ * z0) ^ 2 =
        (z ^ 2 + σ ^ 2) * (z0 ^ 2 + s0 ^ 2) := by ring
    rw [hzσ, one_mul] at e
    have := sq_nonneg (z * s0 - σ * z0)
    exact le_of_sq_le_sq' zero_le_one (by linarith)
  have hσtan : σ ≤ (1 - z * z0) / s0 := by
    rw [le_div_iff₀ hs0]; linarith
  have h1zz : 0 ≤ 1 - z * z0 := by linarith [mul_nonneg hσ0 hs0.le]
  -- the parameter `W`
  set W := fW p Y with hWdef
  set Δ := fV p - c.Vs with hΔdef
  have hΔ : 0 ≤ Δ := by linarith [B.V]
  have hW0 : 0 ≤ W := by
    simp only [hWdef, fW]
    exact mul_nonneg (B.Ilo0.trans B.I) (by linarith [mul_nonneg B.g0 hY0])
  have hWI : c.Ilo ≤ W := by
    simp only [hWdef, fW]
    exact B.I.trans (le_mul_of_one_le_right (B.Ilo0.trans B.I)
      (by linarith [mul_nonneg B.g0 hY0]))
  have hWu : W ≤ (1 + c.κ * Y) / 3 + Δ := B.W Y hY0 hYm
  have hW1 : W ≤ 1 := B.W1 Y hY0 hYm
  -- the coordinate `P`
  have hsqP : √(1 + fK p * z ^ 2) ≤ qP := sqrt_le_q B.K0 B.K hzz' hqP hqP0
  have hP0 : 0 ≤ fP p Y z := by
    unfold fP
    rw [← hWdef]
    exact add_nonneg (mul_nonneg (by linarith) hz0.le) (mul_nonneg hY0 (Real.sqrt_nonneg _))
  have hP : fP p Y z ≤ (1 - c.Ilo) * z + Y * qP := by
    unfold fP
    rw [← hWdef]
    have h1 := mul_le_mul_of_nonneg_left hsqP hY0
    have h2 : (1 - W) * z ≤ (1 - c.Ilo) * z := mul_le_mul_of_nonneg_right (by linarith) hz0.le
    linarith
  -- the coordinate `T`
  have hmin1 : min z σ = σ := min_eq_right hσz
  have hmax1 : max z σ = z := max_eq_left hσz
  have hmin2 : min σ (1 / (2 * σ)) = σ := by
    apply min_eq_left
    rcases hσ0.eq_or_lt with h | h
    · rw [← h]; simp
    · rw [le_div_iff₀ (by positivity)]
      have : σ * (2 * σ) = 2 * σ ^ 2 := by ring
      linarith
  have hmax2 : max ((1 + W) * σ) σ = (1 + W) * σ :=
    max_eq_left (by linarith [mul_nonneg hW0 hσ0])
  have hsqT : √(1 + fK p * σ ^ 2) ≤ qT :=
    sqrt_le_q B.K0 B.K (by linarith) hqT hqT0
  have hTeq : fT p Y z σ = (1 + W) * σ + Y * (√(1 + fK p * σ ^ 2) / z) := by
    unfold fT
    rw [← hWdef, hmin1, hmax1, hmin2, hmax2]
  set k := 4 / 3 + c.κ * Y / 3 with hk
  have hk0 : 0 ≤ k := by have := B.κ0; positivity
  have hT0 : 0 ≤ fT p Y z σ := by
    rw [hTeq]
    exact add_nonneg (mul_nonneg (by linarith) hσ0)
      (mul_nonneg hY0 (div_nonneg (Real.sqrt_nonneg _) hz0.le))
  have hT : fT p Y z σ ≤ (k * (1 - z * z0) / s0 + Y * qT / za) + Δ := by
    rw [hTeq]
    have e1 : (1 + W) * σ ≤ k * σ + Δ := by
      have h0 : (1 + W) ≤ k + Δ := by rw [hk]; linarith
      have h1 := mul_le_mul_of_nonneg_right h0 hσ0
      have h2 := mul_le_mul_of_nonneg_left hσ1 hΔ
      linarith
    have e2 : k * σ ≤ k * ((1 - z * z0) / s0) := mul_le_mul_of_nonneg_left hσtan hk0
    have e3 : √(1 + fK p * σ ^ 2) / z ≤ qT / za :=
      div_le_div₀ hqT0 hsqT hza hz1
    have e4 := mul_le_mul_of_nonneg_left e3 hY0
    have e5 : k * ((1 - z * z0) / s0) = k * (1 - z * z0) / s0 := by ring
    have e6 : Y * (qT / za) = Y * qT / za := by ring
    linarith
  have hT0' : 0 ≤ k * (1 - z * z0) / s0 + Y * qT / za := by positivity
  -- convexity in `z`
  have hconv : ((1 - c.Ilo) * z + Y * qP) ^ 2 + (k * (1 - z * z0) / s0 + Y * qT / za) ^ 2 ≤
      (c.Vs - c.cr * Y) ^ 2 := by
    have e : ∀ w : ℝ, k * (1 - w * z0) / s0 + Y * qT / za =
        (-(k * z0 / s0)) * w + (k / s0 + Y * qT / za) := fun w => by ring
    rw [e z]
    rw [e za] at hA
    rw [e zb] at hB
    exact quad_conv hz1 hz2 hA hB
  have hfin := sq_combine hP0 hP hT0 hT hT0' hX hΔ hconv
  have hVc : c.Vs - c.cr * Y + Δ ≤ fV p - fcc p * Y := by
    have := mul_le_mul_of_nonneg_right B.cc hY0
    rw [hΔdef]; linarith
  have hnn : 0 ≤ c.Vs - c.cr * Y + Δ := by linarith
  refine good_of p c B hY0 hYm hY1 hza.le hz1 hz2 hqP hqP0 hPz hX ?_ ?_
  · calc fP p Y z ^ 2 + fT p Y z σ ^ 2 ≤ (c.Vs - c.cr * Y + Δ) ^ 2 := hfin
      _ ≤ (fV p - fcc p * Y) ^ 2 := pow_le_pow_left₀ hnn hVc 2
  · exact good_L p c B hY0 hza.le hqa hqa0 hsbl0 hqb hqb0 hv1 hv1' hv2 hv2' hv3 hv3' hdef hz1
      hsbl_le

/-- **The subinterval check for `θ ≥ π/4`** (`z ≤ σ`). -/
theorem good_lo (p : Params) (c : RowC) (B : RowB p c)
    {za zb Y qP sau T1 qa sbl qb v1 v2 v3 : ℝ}
    (hY0 : 0 ≤ Y) (hYm : Y ≤ c.Ym) (hY1 : Y ≤ 1) (hza : 0 < za)
    (hqP : 1 + c.K * zb ^ 2 ≤ qP ^ 2) (hqP0 : 0 ≤ qP)
    (hsau : 1 - za ^ 2 ≤ sau ^ 2) (hsau0 : 0 ≤ sau)
    (hX : 0 ≤ c.Vs - c.cr * Y)
    (hT1a : (4 / 3 + c.κ * Y / 3) / (2 * sbl) + Y * qP / sbl ≤ T1)
    (hT1b : sau + Y * qP / sbl ≤ T1)
    (hC : ((1 - c.Ilo) * zb + Y * qP) ^ 2 + T1 ^ 2 ≤ (c.Vs - c.cr * Y) ^ 2)
    (hPz : Y * qP ≤ c.Ilo * za)
    (hqa : 1 + c.K * za ^ 2 ≤ qa ^ 2) (hqa0 : 0 < qa)
    (hsbl : sbl ^ 2 ≤ 1 - zb ^ 2) (hsbl0 : 0 < sbl)
    (hqb : 1 + c.K * sbl ^ 2 ≤ qb ^ 2) (hqb0 : 0 < qb)
    (hv1 : 0 ≤ v1) (hv1' : v1 * qa ≤ c.sh * za) (hv2 : 0 ≤ v2) (hv2' : v2 * qb ≤ c.sh * sbl)
    (hv3 : 0 ≤ v3) (hv3' : v3 ≤ c.sh * Y)
    (hdef : c.sh * c.D0 < AL v1 + AL v2 + 2 * AL v3)
    {z σ : ℝ} (hz1 : za ≤ z) (hz2 : z ≤ zb) (hσ0 : 0 ≤ σ) (hzσ' : z ≤ σ)
    (hzσ : z ^ 2 + σ ^ 2 = 1) :
    Good p z σ Y := by
  have hz0 : 0 < z := hza.trans_le hz1
  obtain ⟨hσ2, hσhalf⟩ := circle_lo hz0.le hzσ' hzσ
  have hzz : za ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ hza.le hz1 2
  have hzz' : z ^ 2 ≤ zb ^ 2 := pow_le_pow_left₀ hz0.le hz2 2
  have hσ0' : 0 ≤ σ := hz0.le.trans hzσ'
  have hsbl_le : sbl ≤ σ := le_of_sq_le_sq' hσ0' (by linarith)
  have hσpos : 0 < σ := hsbl0.trans_le hsbl_le
  have hσsau : σ ≤ sau := le_of_sq_le_sq' hsau0 (by linarith)
  set W := fW p Y with hWdef
  set Δ := fV p - c.Vs with hΔdef
  have hΔ : 0 ≤ Δ := by linarith [B.V]
  have hW0 : 0 ≤ W := by
    simp only [hWdef, fW]
    exact mul_nonneg (B.Ilo0.trans B.I) (by linarith [mul_nonneg B.g0 hY0])
  have hWu : W ≤ (1 + c.κ * Y) / 3 + Δ := B.W Y hY0 hYm
  have hW1 : W ≤ 1 := B.W1 Y hY0 hYm
  have hsqP : √(1 + fK p * z ^ 2) ≤ qP := sqrt_le_q B.K0 B.K hzz' hqP hqP0
  have hP0 : 0 ≤ fP p Y z := by
    unfold fP
    rw [← hWdef]
    exact add_nonneg (mul_nonneg (by linarith) hz0.le) (mul_nonneg hY0 (Real.sqrt_nonneg _))
  have hWI : c.Ilo ≤ W := by
    simp only [hWdef, fW]
    exact B.I.trans (le_mul_of_one_le_right (B.Ilo0.trans B.I)
      (by linarith [mul_nonneg B.g0 hY0]))
  have hP : fP p Y z ≤ (1 - c.Ilo) * zb + Y * qP := by
    unfold fP
    rw [← hWdef]
    have := mul_le_mul_of_nonneg_left hsqP hY0
    have : (1 - W) * z ≤ (1 - c.Ilo) * zb :=
      mul_le_mul (by linarith) hz2 hz0.le (by linarith)
    linarith
  have hmin1 : min z σ = z := min_eq_left hzσ'
  have hmax1 : max z σ = σ := max_eq_right hzσ'
  have hmin2 : min σ (1 / (2 * σ)) = 1 / (2 * σ) := by
    apply min_eq_right
    rw [div_le_iff₀ (by positivity)]
    have : σ * (2 * σ) = 2 * σ ^ 2 := by ring
    linarith
  have hTeq : fT p Y z σ = max ((1 + W) * (1 / (2 * σ))) σ + Y * (√(1 + fK p * z ^ 2) / σ) := by
    unfold fT
    rw [← hWdef, hmin1, hmax1, hmin2]
  set k := 4 / 3 + c.κ * Y / 3 with hk
  have hk0 : 0 ≤ k := by have := B.κ0; positivity
  have hT0 : 0 ≤ fT p Y z σ := by
    rw [hTeq]
    exact add_nonneg (le_max_of_le_right hσ0)
      (mul_nonneg hY0 (div_nonneg (Real.sqrt_nonneg _) hσ0))
  have hT : fT p Y z σ ≤ T1 + Δ := by
    rw [hTeq]
    have e1 : (1 + W) * (1 / (2 * σ)) ≤ k / (2 * sbl) + Δ := by
      have h1 : 1 + W ≤ k + Δ := by rw [hk]; linarith
      have h2 : (1 + W) * (1 / (2 * σ)) ≤ (k + Δ) * (1 / (2 * σ)) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      have h3 : k * (1 / (2 * σ)) ≤ k / (2 * sbl) := by
        rw [mul_one_div]
        exact div_le_div_of_nonneg_left hk0 (by positivity) (by linarith)
      have h4 : Δ * (1 / (2 * σ)) ≤ Δ := by
        rw [mul_one_div, div_le_iff₀ (by positivity)]
        have := mul_le_mul_of_nonneg_left hσhalf hΔ
        linarith
      have h5 : (k + Δ) * (1 / (2 * σ)) = k * (1 / (2 * σ)) + Δ * (1 / (2 * σ)) := by ring
      linarith
    have e2 : max ((1 + W) * (1 / (2 * σ))) σ ≤ max (k / (2 * sbl)) sau + Δ := by
      apply max_le
      · exact e1.trans (by linarith [le_max_left (k / (2 * sbl)) sau])
      · linarith [le_max_right (k / (2 * sbl)) sau]
    have e3 : √(1 + fK p * z ^ 2) / σ ≤ qP / sbl := div_le_div₀ hqP0 hsqP hsbl0 hsbl_le
    have e4 := mul_le_mul_of_nonneg_left e3 hY0
    have e5 : max (k / (2 * sbl)) sau + Y * (qP / sbl) ≤ T1 := by
      rw [show Y * (qP / sbl) = Y * qP / sbl by ring]
      rcases le_total (k / (2 * sbl)) sau with hh | hh
      · rw [max_eq_right hh]; linarith
      · rw [max_eq_left hh]; linarith
    linarith
  have hT10 : 0 ≤ T1 := by
    have : 0 ≤ Y * qP / sbl := by positivity
    linarith
  have hfin := sq_combine hP0 hP hT0 hT hT10 hX hΔ hC
  have hVc : c.Vs - c.cr * Y + Δ ≤ fV p - fcc p * Y := by
    have := mul_le_mul_of_nonneg_right B.cc hY0
    rw [hΔdef]; linarith
  have hnn : 0 ≤ c.Vs - c.cr * Y + Δ := by linarith
  refine good_of p c B hY0 hYm hY1 hza.le hz1 hz2 hqP hqP0 hPz hX ?_ ?_
  · calc fP p Y z ^ 2 + fT p Y z σ ^ 2 ≤ (c.Vs - c.cr * Y + Δ) ^ 2 := hfin
      _ ≤ (fV p - fcc p * Y) ^ 2 := pow_le_pow_left₀ hnn hVc 2
  · exact good_L p c B hY0 hza.le hqa hqa0 hsbl0.le hqb hqb0 hv1 hv1' hv2 hv2' hv3 hv3' hdef
      hz1 hsbl_le

end Equal
end FiveZones
