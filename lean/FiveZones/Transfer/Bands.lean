/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Transfer.Fit
public import FiveZones.Family
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! # Transfer of the band check (Appendix A.3) to the family, for sorted angles

On the band `13/25 ≤ t ≤ 197/200` the family is on its interior branch. In the program
coordinates `h = √(1 - t)`, `k = √(1 - 2α(1 + t)/(1 - t))` and the `(u, v)` of Section 5.1, the
program's unit poles and half-widths are exactly those of the family: each program vector is a
positive multiple of the family's scaled pole (2.3). So `Checks.BandCheck` bounds `total` from
below. -/

@[expose] public section
noncomputable section
namespace FiveZones

open Real Set SphericalZones
open scoped RealInnerProductSpace BigOperators

namespace Bands

/-! ## Vectors of `Vec 4` -/

theorem vec4_congr {a b c e a' b' c' e' : ℝ} (ha : a = a') (hb : b = b') (hc : c = c')
    (he : e = e') : (!₂[a, b, c, e] : Vec 4) = !₂[a', b', c', e'] := by
  subst ha hb hc he
  rfl

theorem smul_vec4 (r a b c e : ℝ) :
    r • (!₂[a, b, c, e] : Vec 4) = !₂[r * a, r * b, r * c, r * e] := by
  ext i
  fin_cases i <;> simp

theorem norm_vec4 (a b c e : ℝ) :
    ‖(!₂[a, b, c, e] : Vec 4)‖ = √(a ^ 2 + b ^ 2 + c ^ 2 + e ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_four]
  simp [sq_abs]

theorem vec4_ne_zero_of_fst {a b c e : ℝ} (ha : a ≠ 0) : (!₂[a, b, c, e] : Vec 4) ≠ 0 := by
  intro h0
  apply ha
  simpa using congrArg (fun x : Vec 4 => x 0) h0

theorem vec4_ne_zero_of_snd {a b c e : ℝ} (hb : b ≠ 0) : (!₂[a, b, c, e] : Vec 4) ≠ 0 := by
  intro h0
  apply hb
  simpa using congrArg (fun x : Vec 4 => x 1) h0

theorem unit_of_ne {v : Vec 4} (hv : v ≠ 0) : ‖‖v‖⁻¹ • v‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

/-- Normalizing a positive multiple. -/
theorem normalize_smul {v : Vec 4} {c : ℝ} (hc : 0 < c) : ‖c • v‖⁻¹ • (c • v) = ‖v‖⁻¹ • v := by
  rw [norm_smul, Real.norm_of_nonneg hc.le, smul_smul]
  congr 1
  rw [mul_inv, mul_comm c⁻¹, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]

/-- The sine of the half-width seen through a positive multiple. -/
theorem div_norm_smul {v : Vec 4} {c : ℝ} (hc : 0 < c) : c / ‖c • v‖ = 1 / ‖v‖ := by
  rw [norm_smul, Real.norm_of_nonneg hc.le, div_mul_eq_div_div, div_self hc.ne']

/-- The program's normalization of a vector of the distinguished plane. -/
theorem div_vec4_plane (a b n : ℝ) (hn : ‖(!₂[a, b, 0, 0] : Vec 4)‖ = n) :
    (!₂[a / n, b / n, 0, 0] : Vec 4) = ‖(!₂[a, b, 0, 0] : Vec 4)‖⁻¹ • !₂[a, b, 0, 0] := by
  rw [smul_vec4, hn]
  exact vec4_congr (div_eq_inv_mul a n) (div_eq_inv_mul b n) (mul_zero _).symm (mul_zero _).symm

/-- The program's normalization of a horizontal pole. -/
theorem div_vec4_horiz (a b c n : ℝ) (hn : ‖(!₂[a, 0, b, c] : Vec 4)‖ = n) :
    (!₂[a / n, 0, b / n, c / n] : Vec 4) = ‖(!₂[a, 0, b, c] : Vec 4)‖⁻¹ • !₂[a, 0, b, c] := by
  rw [smul_vec4, hn]
  exact vec4_congr (div_eq_inv_mul a n) (mul_zero _).symm (div_eq_inv_mul b n)
    (div_eq_inv_mul c n)

/-! ## The program's poles and half-widths, written out -/

theorem prog_zero (h k u v α P J : ℝ) (hα : (1 - k ^ 2) * h ^ 2 / (2 * (2 - h ^ 2)) = α)
    (hP : 1 / 2 + k * √(1 + 2 * α) / 2 = P) (hJ : (1 - k ^ 2) * h / (2 * (2 - h ^ 2)) = J) :
    Checks.bandPole h k u v 0 = !₂[P / √(P ^ 2 + J ^ 2), J / √(P ^ 2 + J ^ 2), 0, 0] ∧
    Checks.bandWidth h k u v 0 = arcsin (α / √(P ^ 2 + J ^ 2)) := by
  subst hα hP hJ
  exact ⟨rfl, rfl⟩

theorem prog_one (h k u v α P b0 : ℝ) (hα : (1 - k ^ 2) * h ^ 2 / (2 * (2 - h ^ 2)) = α)
    (hP : 1 / 2 + k * √(1 + 2 * α) / 2 = P) (hb : 1 - (1 + k ^ 2) * h ^ 2 / 2 = b0) :
    Checks.bandPole h k u v 1 =
      !₂[b0 / √(b0 ^ 2 + (P * h) ^ 2), -(P * h) / √(b0 ^ 2 + (P * h) ^ 2), 0, 0] ∧
    Checks.bandWidth h k u v 1 = arcsin (P * h ^ 2 / √(b0 ^ 2 + (P * h) ^ 2)) := by
  subst hα hP hb
  exact ⟨rfl, rfl⟩

theorem prog_hw (h k u v x N₁ N₂ : ℝ) (c : Fin 3)
    (hx : √(1 - h ^ 2) * sin (Checks.yAngle u v c) = x)
    (h₁ : (Checks.normal u v c).1 = N₁) (h₂ : (Checks.normal u v c).2 = N₂) :
    Checks.bandPole h k u v (hw c) =
      !₂[-x / √(1 + x ^ 2), 0, N₁ / √(1 + x ^ 2), N₂ / √(1 + x ^ 2)] ∧
    Checks.bandWidth h k u v (hw c) = arctan x := by
  subst hx h₁ h₂
  fin_cases c <;> exact ⟨rfl, rfl⟩

/-! ## The algebra of the program coordinates -/

theorem prog_alpha_mul {α t h k : ℝ} (hh2 : h ^ 2 = 1 - t)
    (hk2 : k ^ 2 * (1 - t) = 1 - t - 2 * α * (1 + t)) :
    (1 - k ^ 2) * h ^ 2 = 2 * α * (2 - h ^ 2) := by
  linear_combination (-1 : ℝ) * hk2 + (1 - k ^ 2 + 2 * α) * hh2

theorem prog_alpha {α t h k : ℝ} (ht0 : 0 < t) (hh2 : h ^ 2 = 1 - t)
    (hk2 : k ^ 2 * (1 - t) = 1 - t - 2 * α * (1 + t)) :
    (1 - k ^ 2) * h ^ 2 / (2 * (2 - h ^ 2)) = α := by
  have h2 : 2 * (2 - h ^ 2) ≠ 0 := by rw [hh2]; linarith
  rw [div_eq_iff h2]
  linear_combination prog_alpha_mul hh2 hk2

theorem prog_J {α h k : ℝ} (hh : 0 < h) (hα : (1 - k ^ 2) * h ^ 2 / (2 * (2 - h ^ 2)) = α) :
    (1 - k ^ 2) * h / (2 * (2 - h ^ 2)) = α / h := by
  rw [eq_div_iff hh.ne', ← hα]
  ring

theorem prog_δ {α t k : ℝ} (ht1 : t < 1) (hk : 0 ≤ k)
    (hk2 : k ^ 2 * (1 - t) = 1 - t - 2 * α * (1 + t)) :
    k * √(1 + 2 * α) / 2 = 1 / 2 * √((1 - 4 * α ^ 2 - (1 + 2 * α) ^ 2 * t) / (1 - t)) := by
  have hrad : (1 - 4 * α ^ 2 - (1 + 2 * α) ^ 2 * t) / (1 - t) = k ^ 2 * (1 + 2 * α) := by
    rw [div_eq_iff (by linarith)]
    linear_combination (-(1 + 2 * α)) * hk2
  rw [hrad, Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk]
  ring

/-- `P (1 - P) h² = α b₀`. -/
theorem prog_key {α h k δ : ℝ} (hαeq : (1 - k ^ 2) * h ^ 2 = 2 * α * (2 - h ^ 2))
    (hδ2 : δ ^ 2 = k ^ 2 * (1 + 2 * α) / 4) :
    (1 / 2 + δ) * (1 / 2 - δ) * h ^ 2 = α * (1 - (1 + k ^ 2) * h ^ 2 / 2) := by
  linear_combination (-h ^ 2) * hδ2 + (1 / 4) * hαeq

/-! ## The family on the band -/

section Family

variable (p : Params)

theorem not_le_tj (hp : p.Admissible) (ht : 13 / 25 ≤ p.t) : ¬ p.t ≤ p.tj := by
  unfold Params.tj Params.e
  have := hp.α_pos
  intro h
  linarith

theorem tm_ineq (hp : p.Admissible) : 2 * p.α * (1 + p.t) ≤ 1 - p.t := by
  have h1 := hp.t_le
  have hα := hp.α_pos
  unfold Params.tm at h1
  rw [le_div_iff₀ (by linarith)] at h1
  linarith

theorem t_lt_one (hp : p.Admissible) : p.t < 1 := by
  have := tm_ineq p hp
  have := hp.α_pos
  have := hp.t_pos
  nlinarith

theorem H0_eq (hp : p.Admissible) (ht : 13 / 25 ≤ p.t) : p.H0 = 1 / p.α := by
  unfold Params.H0 Params.invH0sq
  split_ifs with hc
  · exact absurd hc (not_le_tj p hp ht)
  · rw [Real.sqrt_sq hp.α_pos.le]

theorem δ_eq (hp : p.Admissible) (ht : 13 / 25 ≤ p.t) :
    p.δ = 1 / 2 * √((1 - 4 * p.α ^ 2 - (1 + 2 * p.α) ^ 2 * p.t) / (1 - p.t)) := by
  unfold Params.δ
  split_ifs with hc
  · exact absurd hc (not_le_tj p hp ht)
  · rfl

theorem αH0_eq (hp : p.Admissible) (ht : 13 / 25 ≤ p.t) : p.α * p.H0 = 1 := by
  rw [H0_eq p hp ht]
  field_simp [hp.α_pos.ne']

theorem H_pos (hp : p.Admissible) : 0 < p.H := by
  unfold Params.H
  have := t_lt_one p hp
  exact one_div_pos.mpr (Real.sqrt_pos.mpr (by linarith))

theorem s_pos (hp : p.Admissible) : 0 < p.s := Real.sqrt_pos.mpr hp.t_pos

theorem z_pos (hp : p.Admissible) (c : Fin 3) : 0 < p.z c :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [hp.A_pos c, Real.pi_pos], hp.A_lt c⟩

theorem scaledPole_hw (c : Fin 3) : p.scaledPole (hw c) = p.horizPole c := by
  fin_cases c <;> rfl

theorem n_sq (c : Fin 3) : p.n₁ c ^ 2 + p.n₂ c ^ 2 = 1 := by
  fin_cases c
  · show (-1 : ℝ) ^ 2 + 0 ^ 2 = 1
    norm_num
  · show cos (p.A 2) ^ 2 + sin (p.A 2) ^ 2 = 1
    exact cos_sq_add_sin_sq _
  · show cos (p.A 1) ^ 2 + (-sin (p.A 1)) ^ 2 = 1
    rw [neg_sq]
    exact cos_sq_add_sin_sq _

variable {p}

theorem normal_fst {u v : ℝ} (hy : ∀ c, Checks.yAngle u v c = π / 2 - p.A c) (c : Fin 3) :
    (Checks.normal u v c).1 = p.n₁ c := by
  fin_cases c
  · rfl
  · show sin (Checks.yAngle u v 2) = cos (p.A 2)
    rw [hy 2, Real.sin_pi_div_two_sub]
  · show sin (Checks.yAngle u v 1) = cos (p.A 1)
    rw [hy 1, Real.sin_pi_div_two_sub]

theorem normal_snd {u v : ℝ} (hy : ∀ c, Checks.yAngle u v c = π / 2 - p.A c) (c : Fin 3) :
    (Checks.normal u v c).2 = p.n₂ c := by
  fin_cases c
  · rfl
  · show cos (Checks.yAngle u v 2) = sin (p.A 2)
    rw [hy 2, Real.cos_pi_div_two_sub]
  · show -cos (Checks.yAngle u v 1) = -sin (p.A 1)
    rw [hy 1, Real.cos_pi_div_two_sub]

variable (p)

/-- The family's unit poles are unit vectors on the band. -/
theorem pole_unit (hp : p.Admissible) (ht : 13 / 25 ≤ p.t) (i : Fin 5) : ‖p.pole i‖ = 1 := by
  show ‖‖p.scaledPole i‖⁻¹ • p.scaledPole i‖ = 1
  apply unit_of_ne
  have hH := H_pos p hp
  have hhor : ∀ c, p.horizPole c ≠ 0 := fun c =>
    vec4_ne_zero_of_fst (by rw [αH0_eq p hp ht]; norm_num)
  fin_cases i
  · exact vec4_ne_zero_of_snd hH.ne'
  · exact vec4_ne_zero_of_snd (neg_ne_zero.mpr hH.ne')
  · exact hhor 0
  · exact hhor 1
  · exact hhor 2

theorem width_nonneg (i : Fin 5) : 0 ≤ p.width i :=
  Real.arcsin_nonneg.mpr (by positivity)

theorem width_le (i : Fin 5) : p.width i ≤ π / 2 := Real.arcsin_le_pi_div_two _

/-! ## The identification of the program's poles and half-widths -/

theorem identify_zero (hp : p.Admissible) (ht : 13 / 25 ≤ p.t) (h k u v : ℝ) (hh : 0 < h)
    (hh2 : h ^ 2 = 1 - p.t) (hk : 0 ≤ k)
    (hk2 : k ^ 2 * (1 - p.t) = 1 - p.t - 2 * p.α * (1 + p.t)) :
    Checks.bandPole h k u v 0 = p.pole 0 ∧ Checks.bandWidth h k u v 0 = p.width 0 := by
  have hα0 := hp.α_pos
  have ht1 := t_lt_one p hp
  have hα := prog_alpha hp.t_pos hh2 hk2
  have hδ : k * √(1 + 2 * p.α) / 2 = p.δ := by
    rw [δ_eq p hp ht]
    exact prog_δ ht1 hk hk2
  have hP : 1 / 2 + k * √(1 + 2 * p.α) / 2 = 1 / 2 + p.δ := by rw [hδ]
  obtain ⟨hpole, hwidth⟩ := prog_zero h k u v p.α (1 / 2 + p.δ) (p.α / h) hα hP (prog_J hh hα)
  have hH : p.H = 1 / h := by
    unfold Params.H
    rw [← hh2, Real.sqrt_sq hh.le]
  have hw : (!₂[1 / 2 + p.δ, p.α / h, 0, 0] : Vec 4) = p.α • p.scaledPole 0 := by
    show _ = p.α • !₂[(1 / 2 + p.δ) * p.H0, p.H, 0, 0]
    rw [smul_vec4, H0_eq p hp ht, hH]
    refine vec4_congr ?_ ?_ (mul_zero _).symm (mul_zero _).symm
    · field_simp [hα0.ne']
    · ring
  have hn : ‖(!₂[1 / 2 + p.δ, p.α / h, 0, 0] : Vec 4)‖ =
      √((1 / 2 + p.δ) ^ 2 + (p.α / h) ^ 2) := by
    rw [norm_vec4]
    congr 1
    ring
  constructor
  · rw [hpole, div_vec4_plane _ _ _ hn, hw, normalize_smul hα0]
    rfl
  · rw [hwidth, ← hn, hw, div_norm_smul hα0]
    rfl

theorem identify_one (hp : p.Admissible) (ht : 13 / 25 ≤ p.t) (h k u v : ℝ) (hh : 0 < h)
    (hh2 : h ^ 2 = 1 - p.t) (hk : 0 ≤ k)
    (hk2 : k ^ 2 * (1 - p.t) = 1 - p.t - 2 * p.α * (1 + p.t)) :
    Checks.bandPole h k u v 1 = p.pole 1 ∧ Checks.bandWidth h k u v 1 = p.width 1 := by
  have hα0 := hp.α_pos
  have ht1 := t_lt_one p hp
  have hα := prog_alpha hp.t_pos hh2 hk2
  have hδ : k * √(1 + 2 * p.α) / 2 = p.δ := by
    rw [δ_eq p hp ht]
    exact prog_δ ht1 hk hk2
  have hP : 1 / 2 + k * √(1 + 2 * p.α) / 2 = 1 / 2 + p.δ := by rw [hδ]
  have hδ0 : 0 ≤ p.δ := by
    rw [← hδ]
    positivity
  have hδ2 : p.δ ^ 2 = k ^ 2 * (1 + 2 * p.α) / 4 := by
    rw [← hδ, div_pow, mul_pow, Real.sq_sqrt (by linarith)]
    ring
  have hkey := prog_key (prog_alpha_mul hh2 hk2) hδ2
  obtain ⟨hpole, hwidth⟩ :=
    prog_one h k u v p.α (1 / 2 + p.δ) (1 - (1 + k ^ 2) * h ^ 2 / 2) hα hP rfl
  have hH : p.H = 1 / h := by
    unfold Params.H
    rw [← hh2, Real.sqrt_sq hh.le]
  have hc : 0 < (1 / 2 + p.δ) * h ^ 2 := by positivity
  have hw : (!₂[1 - (1 + k ^ 2) * h ^ 2 / 2, -((1 / 2 + p.δ) * h), 0, 0] : Vec 4) =
      ((1 / 2 + p.δ) * h ^ 2) • p.scaledPole 1 := by
    show _ = ((1 / 2 + p.δ) * h ^ 2) • !₂[(1 / 2 - p.δ) * p.H0, -p.H, 0, 0]
    rw [smul_vec4, H0_eq p hp ht, hH]
    refine vec4_congr ?_ ?_ (mul_zero _).symm (mul_zero _).symm
    · rw [show (1 / 2 + p.δ) * h ^ 2 * ((1 / 2 - p.δ) * (1 / p.α)) =
          (1 / 2 + p.δ) * (1 / 2 - p.δ) * h ^ 2 / p.α by ring, hkey]
      field_simp [hα0.ne']
    · field_simp [hh.ne']
  have hn : ‖(!₂[1 - (1 + k ^ 2) * h ^ 2 / 2, -((1 / 2 + p.δ) * h), 0, 0] : Vec 4)‖ =
      √((1 - (1 + k ^ 2) * h ^ 2 / 2) ^ 2 + ((1 / 2 + p.δ) * h) ^ 2) := by
    rw [norm_vec4]
    congr 1
    ring
  constructor
  · rw [hpole, div_vec4_plane _ _ _ hn, hw, normalize_smul hc]
    rfl
  · rw [hwidth, ← hn, hw, div_norm_smul hc]
    rfl

theorem identify_hw (hp : p.Admissible) (ht : 13 / 25 ≤ p.t) (h k u v : ℝ)
    (hh2 : h ^ 2 = 1 - p.t) (hy : ∀ c, Checks.yAngle u v c = π / 2 - p.A c) (c : Fin 3) :
    Checks.bandPole h k u v (hw c) = p.pole (hw c) ∧
      Checks.bandWidth h k u v (hw c) = p.width (hw c) := by
  have hz : sin (Checks.yAngle u v c) = p.z c := by
    rw [hy c, Real.sin_pi_div_two_sub]
    rfl
  have hst : √(1 - h ^ 2) = p.s := by
    rw [hh2, sub_sub_cancel]
    rfl
  have hx : √(1 - h ^ 2) * sin (Checks.yAngle u v c) = p.s * p.z c := by rw [hz, hst]
  obtain ⟨hpole, hwidth⟩ :=
    prog_hw h k u v (p.s * p.z c) (p.n₁ c) (p.n₂ c) c hx (normal_fst hy c) (normal_snd hy c)
  have hs0 := s_pos p hp
  have hz0 := z_pos p hp c
  have hxpos : 0 < p.s * p.z c := mul_pos hs0 hz0
  have hw' : (!₂[-(p.s * p.z c), 0, p.n₁ c, p.n₂ c] : Vec 4) =
      (p.s * p.z c) • p.scaledPole (hw c) := by
    rw [scaledPole_hw]
    show _ = (p.s * p.z c) •
      !₂[-(p.α * p.H0), 0, p.n₁ c / (p.s * p.z c), p.n₂ c / (p.s * p.z c)]
    rw [smul_vec4, αH0_eq p hp ht]
    refine vec4_congr (by ring) (mul_zero _).symm ?_ ?_
    · field_simp [hs0.ne', hz0.ne']
    · field_simp [hs0.ne', hz0.ne']
  have hn : ‖(!₂[-(p.s * p.z c), 0, p.n₁ c, p.n₂ c] : Vec 4)‖ = √(1 + (p.s * p.z c) ^ 2) := by
    rw [norm_vec4]
    congr 1
    linear_combination n_sq p c
  constructor
  · rw [hpole, div_vec4_horiz _ _ _ _ hn, hw', normalize_smul hxpos]
    rfl
  · rw [hwidth, Real.arctan_eq_arcsin, ← hn, hw', div_norm_smul hxpos]
    rfl

theorem identify (hp : p.Admissible) (ht : 13 / 25 ≤ p.t) (h k u v : ℝ) (hh : 0 < h)
    (hh2 : h ^ 2 = 1 - p.t) (hk : 0 ≤ k)
    (hk2 : k ^ 2 * (1 - p.t) = 1 - p.t - 2 * p.α * (1 + p.t))
    (hy : ∀ c, Checks.yAngle u v c = π / 2 - p.A c) :
    Checks.bandPole h k u v = p.pole ∧ Checks.bandWidth h k u v = p.width := by
  have h0 := identify_zero p hp ht h k u v hh hh2 hk hk2
  have h1 := identify_one p hp ht h k u v hh hh2 hk hk2
  have hH := fun c => identify_hw p hp ht h k u v hh2 hy c
  constructor
  · funext i
    fin_cases i
    · exact h0.1
    · exact h1.1
    · exact (hH 0).1
    · exact (hH 1).1
    · exact (hH 2).1
  · funext i
    fin_cases i
    · exact h0.2
    · exact h1.2
    · exact (hH 0).2
    · exact (hH 1).2
    · exact (hH 2).2

/-! ## The angle coordinates `(u, v)` of Section 5.1 -/

theorem exists_uv (hp : p.Admissible) (hs : p.A 0 ≤ p.A 1 ∧ p.A 1 ≤ p.A 2) :
    ∃ u v : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ 0 ≤ v ∧ v ≤ 1 ∧ ∀ c, Checks.yAngle u v c = π / 2 - p.A c := by
  have hsum := hp.A_sum
  have hA2 := hp.A_lt 2
  have hpi : π ≠ 0 := Real.pi_ne_zero
  obtain ⟨y₁, hy₁⟩ : ∃ y : ℝ, y = π / 2 - p.A 1 := ⟨_, rfl⟩
  obtain ⟨y₂, hy₂⟩ : ∃ y : ℝ, y = π / 2 - p.A 2 := ⟨_, rfl⟩
  have hpos : 0 < 2 * y₁ + y₂ := by rw [hy₁, hy₂]; linarith [hs.2]
  have hne : 2 * y₁ + y₂ ≠ 0 := hpos.ne'
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = 2 * (2 * y₁ + y₂) / π := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = 3 * y₂ / (2 * y₁ + y₂) := ⟨_, rfl⟩
  have e0 : u * (π / 4 + v * (π / 12)) = y₁ + y₂ := by
    rw [hu, hv]
    field_simp
    ring
  have e1 : u * (π / 4 - v * (π / 12)) = y₁ := by
    rw [hu, hv]
    field_simp
    ring
  have e2 : u * v * (π / 6) = y₂ := by
    rw [hu, hv]
    field_simp
    ring
  refine ⟨u, v, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hu]
    exact div_nonneg (by linarith) Real.pi_pos.le
  · rw [hu, div_le_one Real.pi_pos]
    rw [hy₁, hy₂]
    linarith [hs.1]
  · rw [hv]
    exact div_nonneg (by rw [hy₂]; linarith) hpos.le
  · rw [hv, div_le_one hpos]
    rw [hy₁, hy₂]
    linarith [hs.2]
  · intro c
    fin_cases c
    · show π / 2 - u * (π / 4 + v * (π / 12)) = π / 2 - p.A 0
      rw [e0, hy₁, hy₂]
      linarith
    · show u * (π / 4 - v * (π / 12)) = π / 2 - p.A 1
      rw [e1, hy₁]
    · show u * v * (π / 6) = π / 2 - p.A 2
      rw [e2, hy₂]

end Family

end Bands

open Bands in
/-- **Goal 1** (sorted angles): on `13/25 ≤ t ≤ 197/200`, with `A 0 ≤ A 1 ≤ A 2`, the computer
check A.3 gives `π / 2 ≤ total`. -/
theorem bands_sorted (hB : Checks.BandCheck) (p : Params) (hp : p.Admissible) (ht : 13 / 25 ≤ p.t)
    (ht' : p.t ≤ 197 / 200) (hs : p.A 0 ≤ p.A 1 ∧ p.A 1 ≤ p.A 2) :
    π / 2 ≤ total p.pole p.width := by
  obtain ⟨u, v, hu0, hu1, hv0, hv1, hy⟩ := exists_uv p hp hs
  have ht1 := t_lt_one p hp
  have h1t : 0 < 1 - p.t := by linarith
  have hfrac : 0 ≤ 2 * p.α * (1 + p.t) / (1 - p.t) :=
    div_nonneg (mul_nonneg (mul_nonneg zero_le_two hp.α_pos.le) (by linarith [hp.t_pos])) h1t.le
  have hrad : 0 ≤ 1 - 2 * p.α * (1 + p.t) / (1 - p.t) := by
    rw [sub_nonneg, div_le_one h1t]
    exact tm_ineq p hp
  have hh : 0 < √(1 - p.t) := Real.sqrt_pos.mpr h1t
  have hh2 : √(1 - p.t) ^ 2 = 1 - p.t := Real.sq_sqrt h1t.le
  have hk : 0 ≤ √(1 - 2 * p.α * (1 + p.t) / (1 - p.t)) := Real.sqrt_nonneg _
  have hk1 : √(1 - 2 * p.α * (1 + p.t) / (1 - p.t)) ≤ 1 := by
    calc √(1 - 2 * p.α * (1 + p.t) / (1 - p.t)) ≤ √1 := Real.sqrt_le_sqrt (by linarith)
      _ = 1 := Real.sqrt_one
  have hk2 : √(1 - 2 * p.α * (1 + p.t) / (1 - p.t)) ^ 2 * (1 - p.t) =
      1 - p.t - 2 * p.α * (1 + p.t) := by
    rw [Real.sq_sqrt hrad, sub_mul, one_mul, div_mul_cancel₀ _ h1t.ne']
  obtain ⟨hpole, hwidth⟩ := identify p hp ht _ _ u v hh hh2 hk hk2 hy
  have hok := hB _ _ u v hh.le (by rw [hh2]; linarith) (by rw [hh2]; linarith) hk hk1
    hu0 hu1 hv0 hv1
  unfold Checks.BandOK at hok
  rw [hpole, hwidth] at hok
  rcases hok with hsum | ⟨S, Y, r, hcert, hgt⟩
  · exact hsum.trans (width_sum_le_total _ _)
  · have := total_ge_of_certified p.pole p.width (pole_unit p hp ht) (width_nonneg p) S Y r hcert
    linarith

end FiveZones
