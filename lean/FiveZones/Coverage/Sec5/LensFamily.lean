/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Coverage.Sec5.Horiz
public import FiveZones.Coverage.Sec5.LensRadius
public import FiveZones.Coverage.Sec5.Dist
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! # Section 5.2, the family: the two lenses of walls `j, k`

With `d` the angle between `u_j, u_k`: `cos d = (t x V - z)/(d_j d_k)`, `sin d = D/(d_j d_k)`,
`cos (β_j + β_k) = (1 - t x V)/(d_j d_k)`, `sin (β_j + β_k) = s (x + V)/(d_j d_k)`. Then
`β_j + β_k < d < π - β_j - β_k` (neither cap contains the other, both lenses nonempty), so the
two-zone inradius formula gives `2 r_s = π - d - β_j - β_k` and `2 r_o = d - β_j - β_k`; the
half-angle formula `tan r = sin 2r/(1 + cos 2r)` and the triangle identity give
`tan r_s = (1 - z)/G`, `tan r_o = (1 + z - 2 t x V)/G`. -/

@[expose] public section
noncomputable section
namespace FiveZones.Coverage.Sec5

open Real Set SphericalZones InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

/-- `tan r = N/G` from `sin 2r · G = N (1 + cos 2r)` when `cos r > 0`. -/
theorem tan_of_double {r G N : ℝ} (hc : 0 < cos r) (hG : 0 < G)
    (h : sin (2 * r) * G = N * (1 + cos (2 * r))) : tan r = N / G := by
  rw [sin_two_mul, cos_two_mul] at h
  rw [tan_eq_sin_div_cos, div_eq_div_iff hc.ne' hG.ne']
  have h2 : cos r * (sin r * G - N * cos r) = 0 := by linear_combination h / 2
  rcases mul_eq_zero.mp h2 with h0 | h0
  · exact absurd h0 hc.ne'
  · linarith

/-- The trigonometry of the two lenses, in the real variables of `Lens.Base`. -/
theorem lens_tan_core {s x V z D d : ℝ} (hb : Lens.Base s x V z D)
    (hcd : cos d = (s ^ 2 * x * V - z) / (√(1 + (s * x) ^ 2) * √(1 + (s * V) ^ 2)))
    (hd0 : 0 ≤ d) (hdπ : d ≤ π) :
    arctan (s * x) + arctan (s * V) < d ∧ d < π - (arctan (s * x) + arctan (s * V)) ∧
    tan ((π - arctan (s * x) - arctan (s * V) - d) / 2) = (1 - z) / (D + s * (V + x)) ∧
    tan ((π - arctan (s * x) - arctan (s * V) - (π - d)) / 2) =
      (1 + z - 2 * s ^ 2 * x * V) / (D + s * (V + x)) := by
  have hs := hb.s_pos
  have hx := hb.x_pos
  have hV := hb.V_pos
  have hz := hb.z_pos
  have hD := hb.D_pos
  obtain ⟨dj, hdj⟩ : ∃ y, y = √(1 + (s * x) ^ 2) := ⟨_, rfl⟩
  obtain ⟨dk, hdk⟩ : ∃ y, y = √(1 + (s * V) ^ 2) := ⟨_, rfl⟩
  have hdj0 : 0 < dj := by rw [hdj]; positivity
  have hdk0 : 0 < dk := by rw [hdk]; positivity
  have hdj2 : dj ^ 2 = 1 + (s * x) ^ 2 := by rw [hdj]; exact Real.sq_sqrt (by positivity)
  have hdk2 : dk ^ 2 = 1 + (s * V) ^ 2 := by rw [hdk]; exact Real.sq_sqrt (by positivity)
  rw [← hdj, ← hdk] at hcd
  have hK : 0 < dj * dk := mul_pos hdj0 hdk0
  obtain ⟨βj, hβj⟩ : ∃ y, y = arctan (s * x) := ⟨_, rfl⟩
  obtain ⟨βk, hβk⟩ : ∃ y, y = arctan (s * V) := ⟨_, rfl⟩
  rw [← hβj, ← hβk]
  -- the four scaled trigonometric values
  have hcj : cos βj * dj = 1 := by rw [hβj, cos_arctan, ← hdj]; exact div_mul_cancel₀ 1 hdj0.ne'
  have hsj : sin βj * dj = s * x := by
    rw [hβj, sin_arctan, ← hdj]; exact div_mul_cancel₀ _ hdj0.ne'
  have hck : cos βk * dk = 1 := by rw [hβk, cos_arctan, ← hdk]; exact div_mul_cancel₀ 1 hdk0.ne'
  have hsk : sin βk * dk = s * V := by
    rw [hβk, sin_arctan, ← hdk]; exact div_mul_cancel₀ _ hdk0.ne'
  have hcd' : cos d * (dj * dk) = s ^ 2 * x * V - z := by
    rw [hcd]; exact div_mul_cancel₀ _ hK.ne'
  have hA : (dj * dk) ^ 2 - (s ^ 2 * x * V - z) ^ 2 = D ^ 2 := by
    rw [mul_pow, hdj2, hdk2, hb.D_sq]
    linear_combination s ^ 2 * hb.tri
  have hsd' : sin d * (dj * dk) = D := by
    have hsd0 : 0 ≤ sin d := sin_nonneg_of_nonneg_of_le_pi hd0 hdπ
    have hsq : (sin d * (dj * dk)) ^ 2 = D ^ 2 := by
      have e : (sin d * (dj * dk)) ^ 2 = (dj * dk) ^ 2 - (cos d * (dj * dk)) ^ 2 := by
        linear_combination (dj * dk) ^ 2 * sin_sq_add_cos_sq d
      rw [e, hcd', hA]
    exact le_antisymm (le_of_sq_le hD.le hsq.le) (le_of_sq_le (mul_nonneg hsd0 hK.le) hsq.ge)
  have hcB' : cos (βj + βk) * (dj * dk) = 1 - s ^ 2 * x * V := by
    rw [cos_add]
    linear_combination (cos βk * dk) * hcj + hck - (sin βk * dk) * hsj - (s * x) * hsk
  have hsB' : sin (βj + βk) * (dj * dk) = s * (x + V) := by
    rw [sin_add]
    linear_combination (cos βk * dk) * hsj + (s * x) * hck + (sin βk * dk) * hcj + hsk
  -- the two strict inequalities
  have hβj0 : 0 ≤ βj := by rw [hβj]; exact arctan_nonneg.mpr (by positivity)
  have hβk0 : 0 ≤ βk := by rw [hβk]; exact arctan_nonneg.mpr (by positivity)
  have hβjL : βj < π / 2 := by rw [hβj]; exact arctan_lt_pi_div_two _
  have hβkL : βk < π / 2 := by rw [hβk]; exact arctan_lt_pi_div_two _
  have hs2lt : s ^ 2 < 1 := by
    have := hb.s_lt
    linarith [mul_lt_mul_of_pos_left this hs]
  have hxV := hb.xV_le
  have hz2 : z ^ 2 < 1 := by
    have := mul_pos (mul_pos hx hV) hz
    have := pow_pos hV 2
    have := pow_pos hx 2
    linarith [hb.tri]
  have hz1 : z < 1 := by
    rcases lt_or_ge z 1 with hlt | hge
    · exact hlt
    · linarith [mul_le_mul hge hge zero_le_one hz.le]
  have hB_lt : βj + βk < d := by
    rcases lt_or_ge (βj + βk) d with hlt | hle
    · exact hlt
    exfalso
    have hc := cos_le_cos_of_nonneg_of_le_pi hd0 (by linarith) hle
    have := mul_le_mul_of_nonneg_right hc hK.le
    rw [hcB', hcd'] at this
    linarith [mul_pos (sub_pos.2 hs2lt) (mul_pos hx hV)]
  have hd_lt : d < π - (βj + βk) := by
    rcases lt_or_ge d (π - (βj + βk)) with hlt | hle
    · exact hlt
    exfalso
    have hc := cos_le_cos_of_nonneg_of_le_pi (by linarith) hdπ hle
    rw [cos_pi_sub] at hc
    have := mul_le_mul_of_nonneg_right hc hK.le
    rw [neg_mul, hcB', hcd'] at this
    linarith
  have hG : 0 < D + s * (V + x) := by have := mul_pos hs (add_pos hV hx); linarith
  have hK2 : (dj * dk) ^ 2 ≠ 0 := pow_ne_zero 2 hK.ne'
  refine ⟨hB_lt, hd_lt, ?_, ?_⟩
  · -- the equal-sign lens: `2 r_s = π - (β_j + β_k + d)`
    have hcos : 0 < cos ((π - βj - βk - d) / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have h2r : 2 * ((π - βj - βk - d) / 2) = π - (βj + βk + d) := by ring
    have e1 : sin (2 * ((π - βj - βk - d) / 2)) * (dj * dk) ^ 2 =
        s * (x + V) * (s ^ 2 * x * V - z) + (1 - s ^ 2 * x * V) * D := by
      rw [h2r, sin_pi_sub, sin_add]
      linear_combination (cos d * (dj * dk)) * hsB' + (s * (x + V)) * hcd' +
        (sin d * (dj * dk)) * hcB' + (1 - s ^ 2 * x * V) * hsd'
    have e2 : (1 + cos (2 * ((π - βj - βk - d) / 2))) * (dj * dk) ^ 2 =
        (dj * dk) ^ 2 - (1 - s ^ 2 * x * V) * (s ^ 2 * x * V - z) + s * (x + V) * D := by
      rw [h2r, cos_pi_sub, cos_add]
      linear_combination (-(cos d * (dj * dk))) * hcB' - (1 - s ^ 2 * x * V) * hcd' +
        (sin d * (dj * dk)) * hsB' + (s * (x + V)) * hsd'
    have key : (s * (x + V) * (s ^ 2 * x * V - z) + (1 - s ^ 2 * x * V) * D) * (D + s * (V + x)) =
        (1 - z) * ((dj * dk) ^ 2 - (1 - s ^ 2 * x * V) * (s ^ 2 * x * V - z) + s * (x + V) * D) := by
      linear_combination (s ^ 2 * (s ^ 2 * x * V - z)) * hb.tri - (s ^ 2 * x * V - z) * hb.D_sq -
        (1 - z) * hA
    apply tan_of_double hcos hG
    apply mul_right_cancel₀ hK2
    linear_combination (D + s * (V + x)) * e1 - (1 - z) * e2 + key
  · -- the opposite-sign lens: `2 r_o = d - (β_j + β_k)`
    have hcos : 0 < cos ((π - βj - βk - (π - d)) / 2) :=
      cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have h2r : 2 * ((π - βj - βk - (π - d)) / 2) = d - (βj + βk) := by ring
    have e1 : sin (2 * ((π - βj - βk - (π - d)) / 2)) * (dj * dk) ^ 2 =
        D * (1 - s ^ 2 * x * V) - (s ^ 2 * x * V - z) * (s * (x + V)) := by
      rw [h2r, sin_sub]
      linear_combination (cos (βj + βk) * (dj * dk)) * hsd' + D * hcB' -
        (sin (βj + βk) * (dj * dk)) * hcd' - (s ^ 2 * x * V - z) * hsB'
    have e2 : (1 + cos (2 * ((π - βj - βk - (π - d)) / 2))) * (dj * dk) ^ 2 =
        (dj * dk) ^ 2 + (s ^ 2 * x * V - z) * (1 - s ^ 2 * x * V) + D * (s * (x + V)) := by
      rw [h2r, cos_sub]
      linear_combination (cos (βj + βk) * (dj * dk)) * hcd' + (s ^ 2 * x * V - z) * hcB' +
        (sin (βj + βk) * (dj * dk)) * hsd' + D * hsB'
    have key : (D * (1 - s ^ 2 * x * V) - (s ^ 2 * x * V - z) * (s * (x + V))) *
        (D + s * (V + x)) = (1 + z - 2 * s ^ 2 * x * V) *
          ((dj * dk) ^ 2 + (s ^ 2 * x * V - z) * (1 - s ^ 2 * x * V) + D * (s * (x + V))) := by
      linear_combination (s ^ 2 * x * V - z) * hb.D_sq - (s ^ 2 * (s ^ 2 * x * V - z)) * hb.tri -
        (1 + z - 2 * s ^ 2 * x * V) * hA
    apply tan_of_double hcos hG
    apply mul_right_cancel₀ hK2
    linear_combination (D + s * (V + x)) * e1 - (1 + z - 2 * s ^ 2 * x * V) * e2 + key

theorem cov_lens_family_proved (p : Params) (hp : p.Admissible) (ht : 63 / 64 ≤ p.t)
    (h j k : Fin 3)
    (hhj : h ≠ j) (hhk : h ≠ k) (hjk : j ≠ k) (hzhj : p.z h ≤ p.z j) (hzjk : p.z j ≤ p.z k) :
    let u : Fin 2 → Vec 4 := ![p.pole (hw j), p.pole (hw k)]
    let β : Fin 2 → ℝ := ![p.width (hw j), p.width (hw k)]
    let G := √((1 + p.t) * (1 - p.z h ^ 2)) + p.s * (p.z k + p.z j)
    tan (inradius (cell u β ![false, false])) = (1 - p.z h) / G ∧
    tan (inradius (cell u β ![true, false])) = (1 + p.z h - 2 * p.t * p.z j * p.z k) / G ∧
    inradius (cell u β ![false, false]) + inradius (cell u β ![true, false]) =
      π / 2 - p.width (hw j) - p.width (hw k) := by
  intro u β G
  have hb := base_of hp ht hhj hhk hjk hzhj hzjk
  have hcd := cos_angle_poles hp ht hhj hhk hjk
  obtain ⟨hlt1, hlt2, htan_s, htan_o⟩ :=
    lens_tan_core hb hcd (angle_nonneg _ _) (angle_le_pi _ _)
  have hwj := Lens.width_hw hp ht j
  have hwk := Lens.width_hw hp ht k
  rw [← hwj, ← hwk] at hlt1 hlt2 htan_s htan_o
  rw [Lens.s_sq hp ht] at htan_o
  -- the two-zone data
  have hu : ∀ i, ‖u i‖ = 1 :=
    Fin.forall_fin_two.mpr ⟨Lens.pole_unit hp ht _, Lens.pole_unit hp ht _⟩
  have hβ0 : ∀ i, 0 ≤ β i :=
    Fin.forall_fin_two.mpr ⟨Lens.width_nonneg hp ht _, Lens.width_nonneg hp ht _⟩
  have hβL : ∀ i, β i < π / 2 := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · show p.width (hw j) < π / 2
      rw [hwj]; exact arctan_lt_pi_div_two _
    · show p.width (hw k) < π / 2
      rw [hwk]; exact arctan_lt_pi_div_two _
  have hβ_0 : β 0 = p.width (hw j) := rfl
  have hβ_1 : β 1 = p.width (hw k) := rfl
  have hj0 := Lens.width_nonneg hp ht (hw j)
  have hk0 := Lens.width_nonneg hp ht (hw k)
  have of0 : oriented u ![false, false] 0 = -p.pole (hw j) := rfl
  have of1 : oriented u ![false, false] 1 = -p.pole (hw k) := rfl
  have ot0 : oriented u ![true, false] 0 = p.pole (hw j) := rfl
  have ot1 : oriented u ![true, false] 1 = -p.pole (hw k) := rfl
  have hrs := cov_lens_radius_proved (d := 4) (by norm_num) u β hu hβ0 hβL ![false, false]
    (by
      rw [of0, of1, angle_neg_neg, hβ_0, hβ_1, abs_le]
      constructor <;> linarith)
    (by
      rw [of0, of1, angle_neg_neg, hβ_0, hβ_1]
      linarith)
  have hro := cov_lens_radius_proved (d := 4) (by norm_num) u β hu hβ0 hβL ![true, false]
    (by
      rw [ot0, ot1, angle_neg_right, hβ_0, hβ_1, abs_le]
      constructor <;> linarith)
    (by
      rw [ot0, ot1, angle_neg_right, hβ_0, hβ_1]
      linarith)
  rw [of0, of1, angle_neg_neg, hβ_0, hβ_1] at hrs
  rw [ot0, ot1, angle_neg_right, hβ_0, hβ_1] at hro
  rw [hrs, hro]
  exact ⟨htan_s, htan_o, by ring⟩

end FiveZones.Coverage.Sec5
