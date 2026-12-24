/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Direction.Calculus

/-! # Section 3.3: the horizontal excess satisfies `E(z) ≤ z² E(1)`

`b(z) = arcsin (s z / √(1 + M z²))` is the half-width of a horizontal wall of cosine `z`
(`κ = M - s² ≥ 0`), and `q(w, z) = √((1 + w M z²) / (1 + M z²))` its projection length when the
squared direction cosine is `w`. For a trial radius `r` admissible at the limiting cosine `z = 1`,
the excess `E(z) = arcsin (sin (b(z) + r) / q(v, z)) - b(z) - r` is at most `z² E(1)`. -/

@[expose] public section
noncomputable section
namespace FiveZones.Direction

open Real Set

/-- The horizontal half-width `b(z) = arcsin (s z / √(1 + M z²))` (Section 3, opening). -/
def bz (s M z : ℝ) : ℝ := arcsin (s * z / √(1 + M * z ^ 2))

/-- The projection length `q(w, z) = √((1 + w M z²) / (1 + M z²))` (Section 3.3). -/
def qz (M w z : ℝ) : ℝ := √((1 + w * (M * z ^ 2)) / (1 + M * z ^ 2))

theorem le_of_sq_le_sq_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) :
    a ≤ b := by
  have := sqrt_le_sqrt h
  rwa [sqrt_sq ha, sqrt_sq hb] at this

section bz

variable {s M z : ℝ}

theorem M_nonneg (hsM : s ^ 2 ≤ M) : 0 ≤ M := le_trans (sq_nonneg s) hsM

theorem one_add_Mz_pos (hsM : s ^ 2 ≤ M) (z : ℝ) : 0 < 1 + M * z ^ 2 := by
  have := mul_nonneg (M_nonneg hsM) (sq_nonneg z)
  linarith

theorem bz_arg_lt_one (hs : 0 < s) (hsM : s ^ 2 ≤ M) (hz : 0 ≤ z) :
    s * z / √(1 + M * z ^ 2) < 1 := by
  rw [div_lt_one (sqrt_pos.mpr (one_add_Mz_pos hsM z))]
  apply (lt_sqrt (by positivity)).mpr
  have := mul_le_mul_of_nonneg_right hsM (sq_nonneg z)
  nlinarith

theorem bz_arg_nonneg (hs : 0 < s) (hz : 0 ≤ z) : 0 ≤ s * z / √(1 + M * z ^ 2) :=
  div_nonneg (mul_nonneg hs.le hz) (sqrt_nonneg _)

theorem sin_bz (hs : 0 < s) (hsM : s ^ 2 ≤ M) (hz : 0 ≤ z) :
    sin (bz s M z) = s * z / √(1 + M * z ^ 2) :=
  sin_arcsin (by linarith [bz_arg_nonneg (M := M) hs hz]) (bz_arg_lt_one hs hsM hz).le

theorem cos_bz (hs : 0 < s) (hsM : s ^ 2 ≤ M) (hz : 0 ≤ z) :
    cos (bz s M z) = √(1 + (M - s ^ 2) * z ^ 2) / √(1 + M * z ^ 2) := by
  have hμ := one_add_Mz_pos hsM z
  have hκ : 0 ≤ 1 + (M - s ^ 2) * z ^ 2 := by
    have := mul_nonneg (sub_nonneg.mpr hsM) (sq_nonneg z)
    linarith
  have hμ' := hμ.ne'
  unfold bz
  rw [cos_arcsin, div_pow, mul_pow, sq_sqrt hμ.le, ← sqrt_div hκ]
  congr 1
  rw [eq_div_iff hμ', sub_mul, div_mul_cancel₀ _ hμ']
  ring

theorem bz_nonneg (hs : 0 < s) (hz : 0 ≤ z) : 0 ≤ bz s M z :=
  arcsin_nonneg.mpr (bz_arg_nonneg hs hz)

theorem bz_pos (hs : 0 < s) (hsM : s ^ 2 ≤ M) (hz : 0 < z) : 0 < bz s M z :=
  arcsin_pos.mpr (div_pos (mul_pos hs hz) (sqrt_pos.mpr (one_add_Mz_pos hsM z)))

theorem bz_lt (hs : 0 < s) (hsM : s ^ 2 ≤ M) (hz : 0 ≤ z) : bz s M z < π / 2 :=
  arcsin_lt_pi_div_two.mpr (bz_arg_lt_one hs hsM hz)

theorem bz_mono {z' : ℝ} (hs : 0 < s) (hsM : s ^ 2 ≤ M) (hz : 0 ≤ z) (hzz : z ≤ z') :
    bz s M z ≤ bz s M z' := by
  have hz' : 0 ≤ z' := hz.trans hzz
  apply arcsin_le_arcsin
  have h1 := sqrt_pos.mpr (one_add_Mz_pos hsM z)
  have h2 := sqrt_pos.mpr (one_add_Mz_pos hsM z')
  rw [div_le_div_iff₀ h1 h2]
  apply le_of_sq_le_sq_of_nonneg (by positivity) (by positivity)
  simp only [mul_pow]
  rw [sq_sqrt (one_add_Mz_pos hsM z).le, sq_sqrt (one_add_Mz_pos hsM z').le]
  have hzz2 : z ^ 2 ≤ z' ^ 2 := pow_le_pow_left₀ hz hzz 2
  have := mul_le_mul_of_nonneg_left hzz2 (sq_nonneg s)
  nlinarith

/-- `s² cos² b(z) - κ sin² b(z) = s² / (1 + M z²)`. -/
theorem P_bz (hs : 0 < s) (hsM : s ^ 2 ≤ M) (hz : 0 ≤ z) :
    s ^ 2 * cos (bz s M z) ^ 2 - (M - s ^ 2) * sin (bz s M z) ^ 2 = s ^ 2 / (1 + M * z ^ 2) := by
  have hμ := one_add_Mz_pos hsM z
  have hκ : 0 ≤ 1 + (M - s ^ 2) * z ^ 2 := by
    have := mul_nonneg (sub_nonneg.mpr hsM) (sq_nonneg z)
    linarith
  rw [sin_bz hs hsM hz, cos_bz hs hsM hz]
  simp only [div_pow, mul_pow]
  rw [sq_sqrt hμ.le, sq_sqrt hκ]
  have hμ' := hμ.ne'
  field_simp
  try ring

end bz

/-- The directional bound of Section 3.3 follows from `sin (2 (x + r)) ≤ σ` on `[0, F]` and
`M σ √(1 + κ) ≤ s`. -/
theorem K_of_sigma {s M r σ : ℝ} (hs : 0 < s) (hsM : s ^ 2 ≤ M)
    (hσ : ∀ y ∈ Icc 0 (bz s M 1), sin (2 * (y + r)) ≤ σ)
    (hMσ : M * σ * √(1 + (M - s ^ 2)) ≤ s) :
    ∀ y ∈ Icc 0 (bz s M 1), M * sin y * cos y * sin (2 * (y + r)) ≤
      s ^ 2 * cos y ^ 2 - (M - s ^ 2) * sin y ^ 2 := by
  intro y hy
  have hM : 0 ≤ M := M_nonneg hsM
  have hκ : 0 ≤ M - s ^ 2 := sub_nonneg.mpr hsM
  have hF := bz_lt (M := M) hs hsM zero_le_one
  have hX : 0 ≤ sin y := sin_nonneg_of_nonneg_of_le_pi hy.1 (by linarith [pi_pos, hy.2])
  have hY : 0 < cos y := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos, hy.1], by linarith [hy.2]⟩
  have hk0 : 0 < √(1 + (M - s ^ 2)) := sqrt_pos.mpr (by linarith)
  have hk2 : √(1 + (M - s ^ 2)) ^ 2 = 1 + (M - s ^ 2) := sq_sqrt (by linarith)
  have hXk : sin y * √(1 + (M - s ^ 2)) ≤ s * cos y := by
    have h1 : 0 ≤ sin (bz s M 1 - y) :=
      sin_nonneg_of_nonneg_of_le_pi (by linarith [hy.2]) (by linarith [pi_pos, hy.1])
    rw [sin_sub, sin_bz hs hsM zero_le_one, cos_bz hs hsM zero_le_one] at h1
    have hμ : 0 < √(1 + M * 1 ^ 2) := sqrt_pos.mpr (one_add_Mz_pos hsM 1)
    have e : s * 1 / √(1 + M * 1 ^ 2) * cos y -
        √(1 + (M - s ^ 2) * 1 ^ 2) / √(1 + M * 1 ^ 2) * sin y =
        (s * cos y - √(1 + (M - s ^ 2)) * sin y) / √(1 + M * 1 ^ 2) := by
      simp only [one_pow, mul_one]
      ring
    rw [e, le_div_iff₀ hμ, zero_mul] at h1
    linarith
  have hXk0 : 0 ≤ sin y * √(1 + (M - s ^ 2)) := mul_nonneg hX hk0.le
  have i1 : M * σ * √(1 + (M - s ^ 2)) * (sin y * √(1 + (M - s ^ 2))) * cos y ≤
      s * (sin y * √(1 + (M - s ^ 2))) * cos y :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMσ hXk0) hY.le
  have i2 : s * (sin y * √(1 + (M - s ^ 2))) * cos y ≤ s * (s * cos y) * cos y :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hXk hs.le) hY.le
  have i3 : (M - s ^ 2) * (sin y * √(1 + (M - s ^ 2))) ^ 2 ≤ (M - s ^ 2) * (s * cos y) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hXk0 hXk 2) hκ
  have key : (M * σ * sin y * cos y + (M - s ^ 2) * sin y ^ 2) * √(1 + (M - s ^ 2)) ^ 2 ≤
      (s ^ 2 * cos y ^ 2) * √(1 + (M - s ^ 2)) ^ 2 := by
    have e1 : (M * σ * sin y * cos y + (M - s ^ 2) * sin y ^ 2) * √(1 + (M - s ^ 2)) ^ 2 =
        M * σ * √(1 + (M - s ^ 2)) * (sin y * √(1 + (M - s ^ 2))) * cos y +
          (M - s ^ 2) * (sin y * √(1 + (M - s ^ 2))) ^ 2 := by ring
    have e2 : (s ^ 2 * cos y ^ 2) * √(1 + (M - s ^ 2)) ^ 2 =
        s * (s * cos y) * cos y + (M - s ^ 2) * (s * cos y) ^ 2 := by
      rw [hk2]
      ring
    rw [e1, e2]
    linarith
  have key' : M * σ * sin y * cos y + (M - s ^ 2) * sin y ^ 2 ≤ s ^ 2 * cos y ^ 2 :=
    le_of_mul_le_mul_right key (by positivity)
  have i4 : M * sin y * cos y * sin (2 * (y + r)) ≤ M * sin y * cos y * σ :=
    mul_le_mul_of_nonneg_left (hσ y hy) (mul_nonneg (mul_nonneg hM hX) hY.le)
  nlinarith

/-- Factorization of `K / ((1 + w A) √D)` as `tan ψ / (1 + A) · (1 + A) / (1 + w A) · √(...)`. -/
theorem psi_factor {A w ψ : ℝ} (hA : 0 ≤ A) (hw : 0 ≤ w) (hc : 0 < cos ψ)
    (hD : 0 < 1 + w * A - (√(1 + A) * sin ψ) ^ 2) :
    √(1 + A) * sin ψ / ((1 + w * A) * √(1 + w * A - (√(1 + A) * sin ψ) ^ 2)) =
      tan ψ / (1 + A) * ((1 + A) / (1 + w * A)) *
        √((1 + A) * cos ψ ^ 2 / (1 + w * A - (√(1 + A) * sin ψ) ^ 2)) := by
  have h1 : 0 < 1 + A := by linarith
  have h2 : 0 < 1 + w * A := by have := mul_nonneg hw hA; linarith
  have hd := (sqrt_pos.mpr hD).ne'
  have hs := (sqrt_pos.mpr h1).ne'
  have hc' := hc.ne'
  have h2' := h2.ne'
  rw [sqrt_div (mul_nonneg h1.le (sq_nonneg _)), sqrt_mul h1.le, sqrt_sq hc.le, tan_eq_sin_div_cos]
  first
  | (field_simp; ring)
  | field_simp

/-- `D = 1 + w A - K² = (1 + A) cos² ψ - (1 - w) A`. -/
theorem D_eq {A w ψ : ℝ} (hA : 0 ≤ A) :
    1 + w * A - (√(1 + A) * sin ψ) ^ 2 = (1 + A) * cos ψ ^ 2 - (1 - w) * A := by
  rw [mul_pow, sq_sqrt (by linarith), sin_sq]
  ring

/-- Section 3.3: for each `w`, `tan θ(w, z) / (1 + w M z²)` at `z ≤ 1` is at most its value
at `z = 1`. -/
theorem psi_le {s M r w z : ℝ} (hs : 0 < s) (hsM : s ^ 2 ≤ M) (hr : 0 ≤ r)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (hFr : bz s M 1 + r < π / 2)
    (hK : ∀ y ∈ Icc 0 (bz s M 1),
      M * sin y * cos y * sin (2 * (y + r)) ≤ s ^ 2 * cos y ^ 2 - (M - s ^ 2) * sin y ^ 2)
    (hDz : 0 < 1 + w * (M * z ^ 2) - (√(1 + M * z ^ 2) * sin (bz s M z + r)) ^ 2)
    (hD1 : 0 < 1 + w * (M * 1 ^ 2) - (√(1 + M * 1 ^ 2) * sin (bz s M 1 + r)) ^ 2) :
    √(1 + M * z ^ 2) * sin (bz s M z + r) /
        ((1 + w * (M * z ^ 2)) *
          √(1 + w * (M * z ^ 2) - (√(1 + M * z ^ 2) * sin (bz s M z + r)) ^ 2)) ≤
      √(1 + M * 1 ^ 2) * sin (bz s M 1 + r) /
        ((1 + w * (M * 1 ^ 2)) *
          √(1 + w * (M * 1 ^ 2) - (√(1 + M * 1 ^ 2) * sin (bz s M 1 + r)) ^ 2)) := by
  have hM : 0 ≤ M := M_nonneg hsM
  have hAz : 0 ≤ M * z ^ 2 := mul_nonneg hM (sq_nonneg z)
  have hA1 : 0 ≤ M * 1 ^ 2 := mul_nonneg hM (sq_nonneg 1)
  have hz2 : z ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ hz0 hz1 2
  have hAA : M * z ^ 2 ≤ M * 1 ^ 2 := mul_le_mul_of_nonneg_left hz2 hM
  have hbz0 : 0 ≤ bz s M z := bz_nonneg hs hz0
  have hbz1 : bz s M z ≤ bz s M 1 := bz_mono hs hsM hz0 hz1
  have hb10 : 0 ≤ bz s M 1 := bz_nonneg hs zero_le_one
  have hcz : 0 < cos (bz s M z + r) :=
    cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  have hc1 : 0 < cos (bz s M 1 + r) :=
    cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  have hsz : 0 ≤ sin (bz s M z + r) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos])
  have hs1 : 0 ≤ sin (bz s M 1 + r) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos])
  rw [psi_factor hAz hw0 hcz hDz, psi_factor hA1 hw0 hc1 hD1]
  -- the three factors
  have f2 : tan (bz s M z + r) / (1 + M * z ^ 2) ≤ tan (bz s M 1 + r) / (1 + M * 1 ^ 2) := by
    have h := phi_mono (s := s) (M := M) hr hFr hK ⟨hbz0, hbz1⟩
    rw [P_bz hs hsM hz0, P_bz hs hsM zero_le_one] at h
    have e : ∀ y : ℝ, tan (bz s M y + r) * (s ^ 2 / (1 + M * y ^ 2)) =
        s ^ 2 * (tan (bz s M y + r) / (1 + M * y ^ 2)) := fun y => by ring
    rw [e, e] at h
    exact le_of_mul_le_mul_left h (by positivity)
  have f3 : (1 + M * z ^ 2) / (1 + w * (M * z ^ 2)) ≤ (1 + M * 1 ^ 2) / (1 + w * (M * 1 ^ 2)) := by
    have h1 : 0 < 1 + w * (M * z ^ 2) := by positivity
    have h2 : 0 < 1 + w * (M * 1 ^ 2) := by positivity
    rw [div_le_div_iff₀ h1 h2]
    have := mul_nonneg (mul_nonneg hM (sub_nonneg.mpr hw1)) (sub_nonneg.mpr hz2)
    nlinarith
  have f1 : √((1 + M * z ^ 2) * cos (bz s M z + r) ^ 2 /
        (1 + w * (M * z ^ 2) - (√(1 + M * z ^ 2) * sin (bz s M z + r)) ^ 2)) ≤
      √((1 + M * 1 ^ 2) * cos (bz s M 1 + r) ^ 2 /
        (1 + w * (M * 1 ^ 2) - (√(1 + M * 1 ^ 2) * sin (bz s M 1 + r)) ^ 2)) := by
    apply sqrt_le_sqrt
    rw [div_le_div_iff₀ hDz hD1, D_eq hAz, D_eq hA1]
    have hcc : cos (bz s M 1 + r) ^ 2 ≤ cos (bz s M z + r) ^ 2 := by
      apply pow_le_pow_left₀ hc1.le
      exact cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos]) (by linarith)
    have i1 : M * z ^ 2 * (1 + M * 1 ^ 2) * cos (bz s M 1 + r) ^ 2 ≤
        M * 1 ^ 2 * (1 + M * z ^ 2) * cos (bz s M z + r) ^ 2 := by
      have a1 : M * z ^ 2 * (1 + M * 1 ^ 2) ≤ M * 1 ^ 2 * (1 + M * z ^ 2) := by nlinarith
      have a2 : 0 ≤ M * 1 ^ 2 * (1 + M * z ^ 2) := by positivity
      calc M * z ^ 2 * (1 + M * 1 ^ 2) * cos (bz s M 1 + r) ^ 2
          ≤ M * 1 ^ 2 * (1 + M * z ^ 2) * cos (bz s M 1 + r) ^ 2 :=
            mul_le_mul_of_nonneg_right a1 (sq_nonneg _)
        _ ≤ M * 1 ^ 2 * (1 + M * z ^ 2) * cos (bz s M z + r) ^ 2 :=
            mul_le_mul_of_nonneg_left hcc a2
    have i2 := mul_le_mul_of_nonneg_left i1 (sub_nonneg.mpr hw1)
    nlinarith
  have hf2z : 0 ≤ tan (bz s M z + r) / (1 + M * z ^ 2) := by
    rw [tan_eq_sin_div_cos]
    have := one_add_Mz_pos hsM z
    positivity
  have hf21 : 0 ≤ tan (bz s M 1 + r) / (1 + M * 1 ^ 2) := by
    rw [tan_eq_sin_div_cos]
    have := one_add_Mz_pos hsM 1
    positivity
  have hf3z : 0 ≤ (1 + M * z ^ 2) / (1 + w * (M * z ^ 2)) := by positivity
  have hf31 : 0 ≤ (1 + M * 1 ^ 2) / (1 + w * (M * 1 ^ 2)) := by positivity
  exact mul_le_mul (mul_le_mul f2 f3 hf3z hf21) f1 (sqrt_nonneg _) (mul_nonneg hf21 hf31)

/-- `sin ψ / q(w, z) = √(1 + M z²) sin ψ / √(1 + w M z²)`. -/
theorem div_qz {M w z x : ℝ} (hM : 0 ≤ M) (hw : 0 ≤ w) :
    x / qz M w z = √(1 + M * z ^ 2) * x / √(1 + w * (M * z ^ 2)) := by
  have h1 : 0 < 1 + M * z ^ 2 := by have := mul_nonneg hM (sq_nonneg z); linarith
  have h2 : 0 < 1 + w * (M * z ^ 2) := by have := mul_nonneg hw (mul_nonneg hM (sq_nonneg z)); linarith
  unfold qz
  rw [sqrt_div h2.le]
  have := (sqrt_pos.mpr h1).ne'
  have := (sqrt_pos.mpr h2).ne'
  field_simp
  try ring

theorem qz_pos {M w z : ℝ} (hM : 0 ≤ M) (hw : 0 ≤ w) : 0 < qz M w z := by
  have h1 : 0 < 1 + M * z ^ 2 := by have := mul_nonneg hM (sq_nonneg z); linarith
  have h2 : 0 < 1 + w * (M * z ^ 2) := by have := mul_nonneg hw (mul_nonneg hM (sq_nonneg z)); linarith
  exact sqrt_pos.mpr (div_pos h2 h1)

theorem qz_le_one {M w z : ℝ} (hM : 0 ≤ M) (hw : 0 ≤ w) (hw1 : w ≤ 1) : qz M w z ≤ 1 := by
  have h1 : 0 < 1 + M * z ^ 2 := by have := mul_nonneg hM (sq_nonneg z); linarith
  unfold qz
  rw [sqrt_le_one, div_le_one h1]
  have := mul_le_mul_of_nonneg_right hw1 (mul_nonneg hM (sq_nonneg z))
  linarith

/-- Admissibility at the limiting cosine passes to smaller cosines: `q(w, 1) ≤ q(w, z)`. -/
theorem qz_one_le {M w z : ℝ} (hM : 0 ≤ M) (hw : 0 ≤ w) (hw1 : w ≤ 1) (hz0 : 0 ≤ z)
    (hz1 : z ≤ 1) : qz M w 1 ≤ qz M w z := by
  have h1 : 0 < 1 + M * z ^ 2 := by have := mul_nonneg hM (sq_nonneg z); linarith
  have h1' : 0 < 1 + M * 1 ^ 2 := by have := mul_nonneg hM (sq_nonneg (1 : ℝ)); linarith
  unfold qz
  apply sqrt_le_sqrt
  rw [div_le_div_iff₀ h1' h1]
  have hz2 : z ^ 2 ≤ 1 := by nlinarith
  have := mul_nonneg (mul_nonneg hM (sub_nonneg.mpr hw1)) (sub_nonneg.mpr hz2)
  nlinarith

theorem sq_le_of_sin_le_qz {M w z ψ : ℝ} (hM : 0 ≤ M) (hw : 0 ≤ w) (hψ : 0 ≤ sin ψ)
    (h : sin ψ ≤ qz M w z) :
    (√(1 + M * z ^ 2) * sin ψ) ^ 2 ≤ 1 + w * (M * z ^ 2) := by
  have h1 : 0 < 1 + M * z ^ 2 := by have := mul_nonneg hM (sq_nonneg z); linarith
  have h2 : 0 < 1 + w * (M * z ^ 2) := by have := mul_nonneg hw (mul_nonneg hM (sq_nonneg z)); linarith
  have hq : qz M w z ^ 2 = (1 + w * (M * z ^ 2)) / (1 + M * z ^ 2) :=
    sq_sqrt (div_pos h2 h1).le
  have hsq : sin ψ ^ 2 ≤ qz M w z ^ 2 := pow_le_pow_left₀ hψ h 2
  rw [mul_pow, sq_sqrt h1.le]
  rw [hq, le_div_iff₀ h1] at hsq
  linarith

theorem continuousOn_arcsin_div_sqrt (K A : ℝ) (hA : 0 ≤ A) (a b : ℝ) (ha : 0 ≤ a) :
    ContinuousOn (fun w => arcsin (K / √(1 + w * A))) (Icc a b) := by
  have h1 : ContinuousOn (fun w : ℝ => √(1 + w * A)) (Icc a b) :=
    (by fun_prop : Continuous fun w : ℝ => √(1 + w * A)).continuousOn
  have h2 : ContinuousOn (fun w : ℝ => K / √(1 + w * A)) (Icc a b) :=
    continuousOn_const.div h1 (fun w hw => (sqrt_pos.mpr (by
      have : 0 ≤ w * A := mul_nonneg (ha.trans hw.1) hA
      linarith)).ne')
  exact continuous_arcsin.comp_continuousOn h2

/-- **Section 3.3.** For a trial radius `r` admissible at `z = 1` and direction cosine
squared `v`, the horizontal excess satisfies `E(z) ≤ z² E(1)` for `0 < z ≤ 1`. -/
theorem excess_le {s M r v z : ℝ} (hs : 0 < s) (hsM : s ^ 2 ≤ M) (hr : 0 ≤ r) (hv0 : 0 ≤ v)
    (hv1 : v ≤ 1) (hFr : bz s M 1 + r < π / 2)
    (hadm : sin (bz s M 1 + r) ≤ qz M v 1)
    (hK : ∀ y ∈ Icc 0 (bz s M 1),
      M * sin y * cos y * sin (2 * (y + r)) ≤ s ^ 2 * cos y ^ 2 - (M - s ^ 2) * sin y ^ 2)
    (hz0 : 0 < z) (hz1 : z ≤ 1) :
    arcsin (sin (bz s M z + r) / qz M v z) - bz s M z - r ≤
      z ^ 2 * (arcsin (sin (bz s M 1 + r) / qz M v 1) - bz s M 1 - r) := by
  have hM : 0 < M := lt_of_lt_of_le (by positivity) hsM
  have hAz : 0 < M * z ^ 2 := by positivity
  have hA1 : 0 < M * 1 ^ 2 := by positivity
  have hbz0 : 0 < bz s M z := bz_pos hs hsM hz0
  have hbz1 : bz s M z ≤ bz s M 1 := bz_mono hs hsM hz0.le hz1
  have hψz : 0 < bz s M z + r := by linarith
  have hψ1 : 0 < bz s M 1 + r := by linarith
  have hsz : 0 < sin (bz s M z + r) := sin_pos_of_pos_of_lt_pi hψz (by linarith [pi_pos])
  have hs1 : 0 < sin (bz s M 1 + r) := sin_pos_of_pos_of_lt_pi hψ1 (by linarith [pi_pos])
  -- admissibility at `(v, z)`
  have hadmz : sin (bz s M z + r) ≤ qz M v z := by
    calc sin (bz s M z + r) ≤ sin (bz s M 1 + r) :=
          sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hFr.le (by linarith)
      _ ≤ qz M v 1 := hadm
      _ ≤ qz M v z := qz_one_le hM.le hv0 hv1 hz0.le hz1
  have hKz := sq_le_of_sin_le_qz hM.le hv0 hsz.le hadmz
  have hK1 := sq_le_of_sin_le_qz hM.le hv0 hs1.le hadm
  have hKz0 : 0 < √(1 + M * z ^ 2) * sin (bz s M z + r) :=
    mul_pos (sqrt_pos.mpr (one_add_Mz_pos hsM z)) hsz
  have hK10 : 0 < √(1 + M * 1 ^ 2) * sin (bz s M 1 + r) :=
    mul_pos (sqrt_pos.mpr (one_add_Mz_pos hsM 1)) hs1
  -- the comparison function in `w`
  set Kz := √(1 + M * z ^ 2) * sin (bz s M z + r) with hKzdef
  set K1 := √(1 + M * 1 ^ 2) * sin (bz s M 1 + r) with hK1def
  have hg : arcsin (Kz / √(1 + v * (M * z ^ 2))) - z ^ 2 * arcsin (K1 / √(1 + v * (M * 1 ^ 2))) ≤
      arcsin (Kz / √(1 + 1 * (M * z ^ 2))) - z ^ 2 * arcsin (K1 / √(1 + 1 * (M * 1 ^ 2))) := by
    apply le_of_hasDerivAt_nonneg'
      (f := fun w => arcsin (Kz / √(1 + w * (M * z ^ 2))) -
        z ^ 2 * arcsin (K1 / √(1 + w * (M * 1 ^ 2))))
      (f' := fun w => -(M * z ^ 2 / 2) *
          (Kz / ((1 + w * (M * z ^ 2)) * √(1 + w * (M * z ^ 2) - Kz ^ 2))) -
        z ^ 2 * (-(M * 1 ^ 2 / 2) *
          (K1 / ((1 + w * (M * 1 ^ 2)) * √(1 + w * (M * 1 ^ 2) - K1 ^ 2))))) hv1
    · exact (continuousOn_arcsin_div_sqrt Kz _ hAz.le v 1 hv0).sub
        (continuousOn_const.mul (continuousOn_arcsin_div_sqrt K1 _ hA1.le v 1 hv0))
    · intro w hw
      have hwA : ∀ A : ℝ, 0 < A → 0 < 1 + w * A := fun A hA => by
        have := mul_pos (hv0.trans_lt hw.1) hA
        linarith
      have hz' : Kz ^ 2 < 1 + w * (M * z ^ 2) := by
        have := mul_lt_mul_of_pos_right hw.1 hAz
        linarith
      have h1' : K1 ^ 2 < 1 + w * (M * 1 ^ 2) := by
        have := mul_lt_mul_of_pos_right hw.1 hA1
        linarith
      exact (hasDerivAt_arcsin_div_sqrt hKz0 (hwA _ hAz) hz').sub
        ((hasDerivAt_arcsin_div_sqrt hK10 (hwA _ hA1) h1').const_mul (z ^ 2))
    · intro w hw
      have hz' : 0 < 1 + w * (M * z ^ 2) - Kz ^ 2 := by
        have := mul_lt_mul_of_pos_right hw.1 hAz
        linarith
      have h1' : 0 < 1 + w * (M * 1 ^ 2) - K1 ^ 2 := by
        have := mul_lt_mul_of_pos_right hw.1 hA1
        linarith
      have hp := psi_le hs hsM hr (hv0.trans hw.1.le) hw.2.le hz0.le hz1 hFr hK hz' h1'
      have e : -(M * z ^ 2 / 2) *
            (Kz / ((1 + w * (M * z ^ 2)) * √(1 + w * (M * z ^ 2) - Kz ^ 2))) -
          z ^ 2 * (-(M * 1 ^ 2 / 2) *
            (K1 / ((1 + w * (M * 1 ^ 2)) * √(1 + w * (M * 1 ^ 2) - K1 ^ 2)))) =
          (M * z ^ 2 / 2) *
            (K1 / ((1 + w * (M * 1 ^ 2)) * √(1 + w * (M * 1 ^ 2) - K1 ^ 2)) -
              Kz / ((1 + w * (M * z ^ 2)) * √(1 + w * (M * z ^ 2) - Kz ^ 2))) := by
        ring
      rw [e]
      exact mul_nonneg (by positivity) (sub_nonneg.mpr hp)
  -- evaluate both ends
  have hθ : ∀ y : ℝ, arcsin (sin (bz s M y + r) / qz M v y) =
      arcsin (√(1 + M * y ^ 2) * sin (bz s M y + r) / √(1 + v * (M * y ^ 2))) := fun y => by
    rw [div_qz hM.le hv0]
  have hend : ∀ y : ℝ, 0 ≤ y → y ≤ 1 →
      arcsin (√(1 + M * y ^ 2) * sin (bz s M y + r) / √(1 + 1 * (M * y ^ 2))) =
        bz s M y + r := fun y hy0 hy1 => by
    have hμ := sqrt_pos.mpr (one_add_Mz_pos hsM y)
    rw [one_mul, mul_div_cancel_left₀ _ hμ.ne']
    have hb0 := bz_nonneg (M := M) hs hy0
    have hb1 := bz_mono hs hsM hy0 hy1
    exact arcsin_sin (by linarith [pi_pos]) (by linarith)
  rw [hθ z, hθ 1]
  rw [hKzdef, hK1def] at hg
  rw [hend z hz0.le hz1, hend 1 zero_le_one le_rfl] at hg
  linarith

end FiveZones.Direction
