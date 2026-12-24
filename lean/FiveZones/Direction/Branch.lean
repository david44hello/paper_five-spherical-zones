/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Family
public import FiveZones.Checks
public import FiveZones.Direction.Excess
public import FiveZones.Direction.Alg

/-! # The family in the notation of Section 3, and the data of the program of Appendix A.2

The distinguished scaled poles are `(X₁, H, 0, 0)` and `(X₂, -H, 0, 0)` with `X₁,₂ = (1/2 ± δ) H₀`
and lengths `N₁, N₂`; a horizontal wall of cosine `z` has half-width `b(z)` and projection length
`q(c², z)` towards `(c, σ, 0, 0)`, with `M = t (α H₀)²` (`Mf`). On both branches the seven inputs of
the slack test (`Checks.clippedData`, `Checks.interiorData`) are these family quantities. -/

@[expose] public section
noncomputable section
namespace FiveZones.Direction

open Real SphericalZones FiveZones
open scoped RealInnerProductSpace BigOperators

/-! ## Vectors of `Vec 4` -/

theorem norm_vec4 (a b c d : ℝ) :
    ‖(!₂[a, b, c, d] : Vec 4)‖ = √(a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_four]

theorem inner_vec4 (a b c d a' b' c' d' : ℝ) :
    ⟪(!₂[a, b, c, d] : Vec 4), !₂[a', b', c', d']⟫ = a * a' + b * b' + c * c' + d * d' := by
  simp [PiLp.inner_apply, Fin.sum_univ_four]
  ring

theorem vec4_apply2 (a b c d : ℝ) : (!₂[a, b, c, d] : Vec 4) 2 = c := by simp

theorem vec4_apply3 (a b c d : ℝ) : (!₂[a, b, c, d] : Vec 4) 3 = d := by simp

theorem eq_of_sq_eq_sq_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 = b ^ 2) :
    a = b :=
  le_antisymm (le_of_sq_le_sq_of_nonneg ha hb h.le) (le_of_sq_le_sq_of_nonneg hb ha h.ge)

/-- `arctan y = arcsin w` when `y² (1 - w²) = w²`, `y, w ≥ 0`, `w < 1`. -/
theorem arctan_eq_arcsin_of {y w : ℝ} (hy : 0 ≤ y) (hw : 0 ≤ w) (hw1 : w < 1)
    (h : y ^ 2 * (1 - w ^ 2) = w ^ 2) : arctan y = arcsin w := by
  rw [arcsin_eq_arctan ⟨by linarith, hw1⟩]
  congr 1
  have h1 : 0 < 1 - w ^ 2 := by nlinarith
  have hs := sqrt_pos.mpr h1
  apply eq_of_sq_eq_sq_of_nonneg hy (div_nonneg hw hs.le)
  rw [div_pow, sq_sqrt h1.le, eq_div_iff h1.ne']
  exact h

/-! ## The family -/

variable (p : Params)

/-- The `e₀` coefficients `(1/2 ± δ) H₀` of the distinguished scaled poles. -/
def X1 : ℝ := (1 / 2 + p.δ) * p.H0
def X2 : ℝ := (1 / 2 - p.δ) * p.H0
/-- The lengths `|v₁|, |v₂|`. -/
def N1 : ℝ := √(X1 p ^ 2 + p.H ^ 2)
def N2 : ℝ := √(X2 p ^ 2 + p.H ^ 2)
/-- `M = t (α H₀)²` of Section 3. -/
def Mf : ℝ := p.t * (p.α * p.H0) ^ 2
/-- `F = b(1)`. -/
def Ff : ℝ := bz p.s (Mf p) 1

variable {p}

theorem t_lt_one (hp : p.Admissible) : p.t < 1 := by
  have h1 := hp.t_le
  have h2 : p.tm < 1 := by
    unfold Params.tm
    rw [div_lt_one (by linarith [hp.α_pos])]
    linarith [hp.α_pos]
  linarith

theorem s_pos (hp : p.Admissible) : 0 < p.s := sqrt_pos.mpr hp.t_pos

theorem s_sq (hp : p.Admissible) : p.s ^ 2 = p.t := sq_sqrt hp.t_pos.le

theorem H_pos (hp : p.Admissible) : 0 < p.H :=
  one_div_pos.mpr (sqrt_pos.mpr (by linarith [t_lt_one hp]))

theorem H_sq (hp : p.Admissible) : p.H ^ 2 = 1 / (1 - p.t) := by
  unfold Params.H
  rw [div_pow, one_pow, sq_sqrt (by linarith [t_lt_one hp])]

theorem Mf_nonneg (hp : p.Admissible) : 0 ≤ Mf p := mul_nonneg hp.t_pos.le (sq_nonneg _)

theorem norm_scaledPole0 : ‖p.scaledPole 0‖ = N1 p := by
  show ‖(!₂[(1 / 2 + p.δ) * p.H0, p.H, 0, 0] : Vec 4)‖ = _
  rw [norm_vec4, N1, X1]
  congr 1
  ring

theorem norm_scaledPole1 : ‖p.scaledPole 1‖ = N2 p := by
  show ‖(!₂[(1 / 2 - p.δ) * p.H0, -p.H, 0, 0] : Vec 4)‖ = _
  rw [norm_vec4, N2, X2]
  congr 1
  ring

theorem width0 : p.width 0 = arcsin (1 / N1 p) := by
  show arcsin (1 / ‖p.scaledPole 0‖) = _
  rw [norm_scaledPole0]

theorem width1 : p.width 1 = arcsin (1 / N2 p) := by
  show arcsin (1 / ‖p.scaledPole 1‖) = _
  rw [norm_scaledPole1]

theorem inner_pole0 (c σ : ℝ) :
    ⟪p.pole 0, (!₂[c, σ, 0, 0] : Vec 4)⟫ = X1 p / N1 p * c + p.H / N1 p * σ := by
  show ⟪‖p.scaledPole 0‖⁻¹ • p.scaledPole 0, _⟫ = _
  rw [real_inner_smul_left, norm_scaledPole0]
  show (N1 p)⁻¹ * ⟪(!₂[(1 / 2 + p.δ) * p.H0, p.H, 0, 0] : Vec 4), !₂[c, σ, 0, 0]⟫ = _
  rw [inner_vec4, X1]
  ring

theorem inner_pole1 (c σ : ℝ) :
    ⟪p.pole 1, (!₂[c, σ, 0, 0] : Vec 4)⟫ = X2 p / N2 p * c + -(p.H / N2 p) * σ := by
  show ⟪‖p.scaledPole 1‖⁻¹ • p.scaledPole 1, _⟫ = _
  rw [real_inner_smul_left, norm_scaledPole1]
  show (N2 p)⁻¹ * ⟪(!₂[(1 / 2 - p.δ) * p.H0, -p.H, 0, 0] : Vec 4), !₂[c, σ, 0, 0]⟫ = _
  rw [inner_vec4, X2]
  ring

theorem N1_pos (hp : p.Admissible) : 0 < N1 p := by
  unfold N1
  have := H_pos hp
  positivity

theorem N2_pos (hp : p.Admissible) : 0 < N2 p := by
  unfold N2
  have := H_pos hp
  positivity

theorem N1_sq (hp : p.Admissible) : N1 p ^ 2 = X1 p ^ 2 + p.H ^ 2 := by
  unfold N1
  exact sq_sqrt (by positivity)

theorem N2_sq (hp : p.Admissible) : N2 p ^ 2 = X2 p ^ 2 + p.H ^ 2 := by
  unfold N2
  exact sq_sqrt (by positivity)

theorem unit0 (hp : p.Admissible) : (X1 p / N1 p) ^ 2 + (p.H / N1 p) ^ 2 = 1 := by
  have h := N1_pos hp
  rw [div_pow, div_pow, ← add_div, ← N1_sq hp, div_self (by positivity)]

theorem unit1 (hp : p.Admissible) : (X2 p / N2 p) ^ 2 + (-(p.H / N2 p)) ^ 2 = 1 := by
  have h := N2_pos hp
  rw [neg_sq, div_pow, div_pow, ← add_div, ← N2_sq hp, div_self (by positivity)]

/-! ## The horizontal walls -/

theorem scaledPole_hw (h : Fin 3) : p.scaledPole (hw h) = p.horizPole h := by
  fin_cases h <;> rfl

theorem n_sq (h : Fin 3) : p.n₁ h ^ 2 + p.n₂ h ^ 2 = 1 := by
  fin_cases h <;> simp [Params.n₁, Params.n₂, cos_sq_add_sin_sq]

theorem z_pos (hp : p.Admissible) (h : Fin 3) : 0 < p.z h :=
  cos_pos_of_mem_Ioo ⟨by linarith [hp.A_pos h, pi_pos], hp.A_lt h⟩

theorem z_le_one (h : Fin 3) : p.z h ≤ 1 := cos_le_one _

theorem one_add_Mf_pos (hp : p.Admissible) (z : ℝ) : 0 < 1 + Mf p * z ^ 2 := by
  have := mul_nonneg (Mf_nonneg hp) (sq_nonneg z)
  linarith

theorem norm_horizPole (hp : p.Admissible) (h : Fin 3) :
    ‖p.horizPole h‖ = √(1 + Mf p * p.z h ^ 2) / (p.s * p.z h) := by
  have hsz : 0 < p.s * p.z h := mul_pos (s_pos hp) (z_pos hp h)
  have hsz' := hsz.ne'
  show ‖(!₂[-(p.α * p.H0), 0, p.n₁ h / (p.s * p.z h), p.n₂ h / (p.s * p.z h)] : Vec 4)‖ = _
  rw [norm_vec4]
  have e : (-(p.α * p.H0)) ^ 2 + 0 ^ 2 + (p.n₁ h / (p.s * p.z h)) ^ 2 +
      (p.n₂ h / (p.s * p.z h)) ^ 2 = (1 + Mf p * p.z h ^ 2) / (p.s * p.z h) ^ 2 := by
    calc _ = (p.α * p.H0) ^ 2 + (p.n₁ h ^ 2 + p.n₂ h ^ 2) / (p.s * p.z h) ^ 2 := by ring
      _ = (p.α * p.H0) ^ 2 + 1 / (p.s * p.z h) ^ 2 := by rw [n_sq]
      _ = (1 + p.s ^ 2 * (p.α * p.H0) ^ 2 * p.z h ^ 2) / (p.s * p.z h) ^ 2 := by
        have h2 : (p.s * p.z h) ^ 2 ≠ 0 := pow_ne_zero 2 hsz'
        rw [eq_div_iff h2, add_mul, div_mul_cancel₀ _ h2]
        ring
      _ = (1 + Mf p * p.z h ^ 2) / (p.s * p.z h) ^ 2 := by
        rw [s_sq hp, Mf]
  rw [e, sqrt_div (one_add_Mf_pos hp _).le, sqrt_sq hsz.le]

theorem width_hw (hp : p.Admissible) (h : Fin 3) : p.width (hw h) = bz p.s (Mf p) (p.z h) := by
  show arcsin (1 / ‖p.scaledPole (hw h)‖) = arcsin (p.s * p.z h / √(1 + Mf p * p.z h ^ 2))
  rw [scaledPole_hw, norm_horizPole hp h, one_div_div]

theorem q_hw (hp : p.Admissible) (h : Fin 3) (c σ : ℝ) :
    √(⟪p.pole (hw h), (!₂[c, σ, 0, 0] : Vec 4)⟫ ^ 2 + p.pole (hw h) 2 ^ 2 +
      p.pole (hw h) 3 ^ 2) = qz (Mf p) (c ^ 2) (p.z h) := by
  have hsz : 0 < p.s * p.z h := mul_pos (s_pos hp) (z_pos hp h)
  have hμ := one_add_Mf_pos hp (p.z h)
  have hμs := sqrt_pos.mpr hμ
  have hsz' := hsz.ne'
  have hμs' := hμs.ne'
  have hpole : p.pole (hw h) = (√(1 + Mf p * p.z h ^ 2) / (p.s * p.z h))⁻¹ •
      (!₂[-(p.α * p.H0), 0, p.n₁ h / (p.s * p.z h), p.n₂ h / (p.s * p.z h)] : Vec 4) := by
    show ‖p.scaledPole (hw h)‖⁻¹ • p.scaledPole (hw h) = _
    rw [scaledPole_hw, norm_horizPole hp h]
    rfl
  have hP0 : ⟪p.pole (hw h), (!₂[c, σ, 0, 0] : Vec 4)⟫ =
      -(p.α * p.H0) * (p.s * p.z h) / √(1 + Mf p * p.z h ^ 2) * c := by
    rw [hpole, real_inner_smul_left, inner_vec4, inv_div]
    ring
  have hP2 : p.pole (hw h) 2 = p.n₁ h / √(1 + Mf p * p.z h ^ 2) := by
    rw [hpole, PiLp.smul_apply, vec4_apply2, smul_eq_mul, inv_div, div_mul_div_comm,
      mul_comm (p.s * p.z h), mul_div_mul_right _ _ hsz']
  have hP3 : p.pole (hw h) 3 = p.n₂ h / √(1 + Mf p * p.z h ^ 2) := by
    rw [hpole, PiLp.smul_apply, vec4_apply3, smul_eq_mul, inv_div, div_mul_div_comm,
      mul_comm (p.s * p.z h), mul_div_mul_right _ _ hsz']
  rw [hP0, hP2, hP3]
  unfold qz
  congr 1
  have e : (-(p.α * p.H0) * (p.s * p.z h) / √(1 + Mf p * p.z h ^ 2) * c) ^ 2 +
      (p.n₁ h / √(1 + Mf p * p.z h ^ 2)) ^ 2 + (p.n₂ h / √(1 + Mf p * p.z h ^ 2)) ^ 2 =
      ((p.α * p.H0) ^ 2 * (p.s * p.z h) ^ 2 * c ^ 2 + (p.n₁ h ^ 2 + p.n₂ h ^ 2)) /
        √(1 + Mf p * p.z h ^ 2) ^ 2 := by
    ring
  rw [e, n_sq, sq_sqrt hμ.le]
  congr 1
  have hs2 := s_sq hp
  unfold Mf
  linear_combination (p.α * p.H0) ^ 2 * p.z h ^ 2 * c ^ 2 * hs2

/-! ## The program's data, unfolded -/

/-- The clipped program's `t`, `R`, `H₀`, `h_m`. -/
def cT (a x : ℝ) : ℝ := 1 / 1600 + x * ((1 - 2 * a) / 2 - 1 / 1600)
def cR (a t : ℝ) : ℝ := 4 - (1 - 2 * a) - 4 * (t / (1 - 2 * a))
def cH0 (a t : ℝ) : ℝ := √((1 - 2 * a) * (1 - t) / (t * cR a t)) / a
def chm (a t : ℝ) : ℝ := a * (1 + 2 * a) * t / ((1 - 2 * a) * (1 - t))
def cV1 (a x : ℝ) : ℝ := (1 - chm a (cT a x)) * cH0 a (cT a x)
def cV2 (a x : ℝ) : ℝ := chm a (cT a x) * cH0 a (cT a x)
def cD (a x : ℝ) : ℝ := 1 / √(1 - cT a x)
def cN1 (a x : ℝ) : ℝ := √(cV1 a x ^ 2 + cD a x ^ 2)
def cN2 (a x : ℝ) : ℝ := √(cV2 a x ^ 2 + cD a x ^ 2)

theorem clipped_u1e0 (a x : ℝ) : (Checks.clippedData a x).u1e0 = cV1 a x / cN1 a x := rfl
theorem clipped_u2e0 (a x : ℝ) : (Checks.clippedData a x).u2e0 = cV2 a x / cN2 a x := rfl
theorem clipped_u12 (a x : ℝ) : (Checks.clippedData a x).u12 =
    (1 / cN1 a x) / (1 / cN2 a x) * ((1 - 2 * a) * (1 + a)) / (a * (3 + 2 * a)) := rfl
theorem clipped_b1 (a x : ℝ) : (Checks.clippedData a x).b1 = arcsin (1 / cN1 a x) := rfl
theorem clipped_b2 (a x : ℝ) : (Checks.clippedData a x).b2 = arcsin (1 / cN2 a x) := rfl
theorem clipped_M (a x : ℝ) : (Checks.clippedData a x).M =
    (1 - 2 * a) * (1 - cT a x) / cR a (cT a x) := rfl
theorem clipped_F (a x : ℝ) : (Checks.clippedData a x).F =
    arctan (√(cT a x * cR a (cT a x) /
      (4 * (1 - cT a x) * (1 - cT a x / (1 - 2 * a))))) := rfl

/-- The interior program's `t`, `δ`. -/
def iT (a h : ℝ) : ℝ := (1 - 2 * a) / (1 + 2 * a) - h ^ 2 * ((1 - 2 * a) / (1 + 2 * a) - (1 - 2 * a) / 2)
def iδ (a h : ℝ) : ℝ := (1 - 2 * a) * h * √((1 + 2 * a) / (8 * (1 - iT a h)))
def iV1 (a h : ℝ) : ℝ := (1 / 2 + iδ a h) * (1 / a)
def iV2 (a h : ℝ) : ℝ := (1 / 2 - iδ a h) * (1 / a)
def iD (a h : ℝ) : ℝ := 1 / √(1 - iT a h)
def iN1 (a h : ℝ) : ℝ := √(iV1 a h ^ 2 + iD a h ^ 2)
def iN2 (a h : ℝ) : ℝ := √(iV2 a h ^ 2 + iD a h ^ 2)

theorem interior_u1e0 (a h : ℝ) : (Checks.interiorData a h).u1e0 = iV1 a h / iN1 a h := rfl
theorem interior_u2e0 (a h : ℝ) : (Checks.interiorData a h).u2e0 = iV2 a h / iN2 a h := rfl
theorem interior_u12 (a h : ℝ) : (Checks.interiorData a h).u12 =
    (1 / iN1 a h) * (1 / iN2 a h) * (1 + 1 / a) * (iT a h / (1 - iT a h)) := rfl
theorem interior_b1 (a h : ℝ) : (Checks.interiorData a h).b1 = arcsin (1 / iN1 a h) := rfl
theorem interior_b2 (a h : ℝ) : (Checks.interiorData a h).b2 = arcsin (1 / iN2 a h) := rfl
theorem interior_M (a h : ℝ) : (Checks.interiorData a h).M = iT a h := rfl
theorem interior_F (a h : ℝ) : (Checks.interiorData a h).F = arctan (√(iT a h)) := rfl

end FiveZones.Direction
