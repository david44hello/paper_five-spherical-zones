/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Coverage.Disc.Lim6Num

/-! # Section 6: the cells of the limit arrangement

A ball of radius `arctan u` (`u = 9/200`) fitted in the cell positive on wall `j` or `k` gives,
after scaling its centre by `√(1 + u²)`, a point excluded by the Cauchy–Schwarz estimate
(`excl6`); so those two cells are empty at that radius. The point `(1/2, -1/2, 1/2, -1/2)` has the
printed signed scalar products in the third cell and clears every wall by more than
`arctan (1/8)`. -/

@[expose] public section
noncomputable section
namespace FiveZones.Coverage.Disc

open Real Set SphericalZones FiveZones FiveZones.Discussion InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

/-! ## Reading a fitted ball wall by wall -/

theorem wall_read6 {u : Fin 5 → Vec 4} {β : Fin 5 → ℝ} {e : Signs 5} {x : Vec 4} {r : ℝ}
    (hfit : Fits u β e x r) (i : Fin 5) (hn : ‖oriented u e i‖ = 1) (hb : 0 ≤ β i)
    (hr : 0 ≤ r) : sin (β i + r) ≤ ⟪oriented u e i, x⟫ :=
  ((angle_add_le_iff hfit.1 hn hb hr).mp (hfit.2 i)).1

theorem u6_arctan_nonneg : 0 ≤ arctan u6 := Real.arctan_nonneg.mpr (by norm_num [u6])

/-- A horizontal wall of the limit arrangement: `f + u ≤ √(1 + u²) ⟪w, x⟫`. -/
theorem read_h6 {e : Signs 5} {x : Vec 4} (hfit : Fits U6 β6 e x (arctan u6)) (i : Fin 5)
    (hβ : β6 i = arctan f6) (w : Vec 4) (hw : ‖w‖ = √(1 + f6 ^ 2))
    (hor : oriented U6 e i = (√(1 + f6 ^ 2))⁻¹ • w) :
    f6 + u6 ≤ √(1 + u6 ^ 2) * ⟪w, x⟫ := by
  have hN := N6_pos
  have hR := R6_pos
  have hn : ‖oriented U6 e i‖ = 1 := by
    rw [hor, norm_smul, norm_inv, Real.norm_of_nonneg hN.le, hw, inv_mul_cancel₀ hN.ne']
  have h := wall_read6 hfit i hn (by rw [hβ]; exact Real.arctan_nonneg.mpr f6_pos.le)
    u6_arctan_nonneg
  rw [hor, real_inner_smul_left, hβ, Real.sin_add, Real.sin_arctan, Real.cos_arctan,
    Real.sin_arctan, Real.cos_arctan] at h
  have hN' : √(1 + f6 ^ 2) ≠ 0 := hN.ne'
  have hR' : √(1 + u6 ^ 2) ≠ 0 := hR.ne'
  have key : f6 + u6 = √(1 + f6 ^ 2) * √(1 + u6 ^ 2) *
      (f6 / √(1 + f6 ^ 2) * (1 / √(1 + u6 ^ 2)) + 1 / √(1 + f6 ^ 2) * (u6 / √(1 + u6 ^ 2))) := by
    field_simp
  have key2 : √(1 + u6 ^ 2) * ⟪w, x⟫ =
      √(1 + f6 ^ 2) * √(1 + u6 ^ 2) * ((√(1 + f6 ^ 2))⁻¹ * ⟪w, x⟫) := by
    field_simp
  calc f6 + u6 = _ := key
    _ ≤ _ := mul_le_mul_of_nonneg_left h (mul_pos hN hR).le
    _ = _ := key2.symm

/-- The second distinguished wall: `1 + √15 u / 2 ≤ √(1 + u²) (b x₀ - H x₁)`. -/
theorem read_16 {e : Signs 5} {x : Vec 4} (hfit : Fits U6 β6 e x (arctan u6)) (he : e 1 = true) :
    1 + √15 * u6 / 2 ≤ √(1 + u6 ^ 2) * (b6 * x 0 - H6 * x 1) := by
  have hW := W6_pos
  have hR := R6_pos
  have hor : oriented U6 e 1 = (√(b6 ^ 2 + H6 ^ 2))⁻¹ • !₂[b6, -H6, 0, 0] := by
    rw [oriented_true' he]; rfl
  have hw : ‖(!₂[b6, -H6, 0, 0] : Vec 4)‖ = √(b6 ^ 2 + H6 ^ 2) := by
    rw [norm_vec4]; congr 1; ring
  have hn : ‖oriented U6 e 1‖ = 1 := by
    rw [hor, norm_smul, norm_inv, Real.norm_of_nonneg hW.le, hw, inv_mul_cancel₀ hW.ne']
  have h := wall_read6 hfit 1 hn (Real.arcsin_nonneg.mpr (by positivity)) u6_arctan_nonneg
  have hβ : β6 1 = arcsin (1 / √(b6 ^ 2 + H6 ^ 2)) := rfl
  rw [hβ, sin_arcsin_inv_add_arctan' W6_gt_one, W6_cot, hor, real_inner_smul_left,
    inner_lit] at h
  have hW' : √(b6 ^ 2 + H6 ^ 2) ≠ 0 := hW.ne'
  have hR' : √(1 + u6 ^ 2) ≠ 0 := hR.ne'
  have key : 1 + √15 * u6 / 2 = √(b6 ^ 2 + H6 ^ 2) * √(1 + u6 ^ 2) *
      ((1 + u6 * (√15 / 2)) / (√(b6 ^ 2 + H6 ^ 2) * √(1 + u6 ^ 2))) := by
    field_simp
  have key2 : √(1 + u6 ^ 2) * (b6 * x 0 - H6 * x 1) = √(b6 ^ 2 + H6 ^ 2) * √(1 + u6 ^ 2) *
      ((√(b6 ^ 2 + H6 ^ 2))⁻¹ * (b6 * x 0 + -H6 * x 1 + 0 * x 2 + 0 * x 3)) := by
    field_simp; ring
  calc 1 + √15 * u6 / 2 = _ := key
    _ ≤ _ := mul_le_mul_of_nonneg_left h (mul_pos hW hR).le
    _ = _ := key2.symm

theorem hw_lit2 : ‖(!₂[-f6, 0, -1, 0] : Vec 4)‖ = √(1 + f6 ^ 2) := by
  rw [norm_vec4]; congr 1; ring

theorem hw_lit3 : ‖-(!₂[-f6, 0, 0, 1] : Vec 4)‖ = √(1 + f6 ^ 2) := by
  rw [norm_neg, norm_vec4]; congr 1; ring

theorem hw_lit2' : ‖-(!₂[-f6, 0, -1, 0] : Vec 4)‖ = √(1 + f6 ^ 2) := by
  rw [norm_neg, hw_lit2]

theorem hw_lit3' : ‖(!₂[-f6, 0, 0, 1] : Vec 4)‖ = √(1 + f6 ^ 2) := by
  rw [norm_vec4]; congr 1; ring

/-! ## The two empty cells -/

theorem empty6_zero (x : Vec 4) : ¬ Fits U6 β6 (onlyPos 0) x (arctan u6) := by
  intro hfit
  have h1 := read_16 hfit (by decide)
  have h2 := read_h6 hfit 2 rfl (!₂[-f6, 0, -1, 0]) hw_lit2
    (by rw [oriented_true' (e := onlyPos 0) (i := 2) (by decide)]; rfl)
  have h3 := read_h6 hfit 3 rfl (-!₂[-f6, 0, 0, 1]) hw_lit3
    (by rw [oriented_false' (e := onlyPos 0) (i := 3) (by decide), smul_neg]; rfl)
  rw [inner_lit] at h2
  rw [inner_neg_left, inner_lit] at h3
  have hu := unit_coords hfit.1
  apply excl6 (√(1 + u6 ^ 2) * x 0) (√(1 + u6 ^ 2) * x 1) (√(1 + u6 ^ 2) * -x 2)
    (√(1 + u6 ^ 2) * x 3)
  · calc _ = √(1 + u6 ^ 2) ^ 2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) := by ring
      _ = 1 + u6 ^ 2 := by rw [hu, mul_one, R6_sq]
  · refine ⟨?_, ?_, ?_⟩
    · linarith [h2]
    · linarith [h3]
    · linarith [h1]

theorem empty6_one (x : Vec 4) : ¬ Fits U6 β6 (onlyPos 1) x (arctan u6) := by
  intro hfit
  have h1 := read_16 hfit (by decide)
  have h2 := read_h6 hfit 2 rfl (-!₂[-f6, 0, -1, 0]) hw_lit2'
    (by rw [oriented_false' (e := onlyPos 1) (i := 2) (by decide), smul_neg]; rfl)
  have h3 := read_h6 hfit 3 rfl (!₂[-f6, 0, 0, 1]) hw_lit3'
    (by rw [oriented_true' (e := onlyPos 1) (i := 3) (by decide)]; rfl)
  rw [inner_neg_left, inner_lit] at h2
  rw [inner_lit] at h3
  have hu := unit_coords hfit.1
  apply excl6 (√(1 + u6 ^ 2) * x 0) (√(1 + u6 ^ 2) * x 1) (√(1 + u6 ^ 2) * x 3)
    (√(1 + u6 ^ 2) * -x 2)
  · calc _ = √(1 + u6 ^ 2) ^ 2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) := by ring
      _ = 1 + u6 ^ 2 := by rw [hu, mul_one, R6_sq]
  · refine ⟨?_, ?_, ?_⟩
    · linarith [h3]
    · linarith [h2]
    · linarith [h1]

/-! ## The third cell: the test point and its clearance -/

theorem x6_norm : ‖x6‖ = 1 := by
  rw [x6, norm_vec4]; norm_num

theorem x6_in0 : ⟪oriented U6 (onlyPos 2) 0, x6⟫ = 1 / 2 := by
  rw [oriented_true' (e := onlyPos 2) (i := 0) (by decide)]
  show ⟪(!₂[1, 0, 0, 0] : Vec 4), !₂[1 / 2, -1 / 2, 1 / 2, -1 / 2]⟫ = 1 / 2
  rw [inner_lit_lit]; norm_num

theorem x6_in1 : ⟪oriented U6 (onlyPos 2) 1, x6⟫ = (b6 + H6) / (2 * √(b6 ^ 2 + H6 ^ 2)) := by
  rw [oriented_true' (e := onlyPos 2) (i := 1) (by decide)]
  show ⟪(√(b6 ^ 2 + H6 ^ 2))⁻¹ • (!₂[b6, -H6, 0, 0] : Vec 4), !₂[1 / 2, -1 / 2, 1 / 2, -1 / 2]⟫ = _
  rw [real_inner_smul_left, inner_lit_lit]
  have := W6_pos.ne'
  field_simp; ring

theorem x6_in4 : ⟪oriented U6 (onlyPos 2) 4, x6⟫ = 1 / √2 := by
  rw [oriented_true' (e := onlyPos 2) (i := 4) (by decide)]
  show ⟪(!₂[0, 0, 1 / √2, -1 / √2] : Vec 4), !₂[1 / 2, -1 / 2, 1 / 2, -1 / 2]⟫ = _
  rw [inner_lit_lit]; ring

theorem x6_in2 : ⟪oriented U6 (onlyPos 2) 2, x6⟫ = (1 + f6) / (2 * √(1 + f6 ^ 2)) := by
  rw [oriented_false' (e := onlyPos 2) (i := 2) (by decide)]
  show ⟪-((√(1 + f6 ^ 2))⁻¹ • (!₂[-f6, 0, -1, 0] : Vec 4)), !₂[1 / 2, -1 / 2, 1 / 2, -1 / 2]⟫ = _
  rw [inner_neg_left, real_inner_smul_left, inner_lit_lit]
  have := N6_pos.ne'
  field_simp; ring

theorem x6_in3 : ⟪oriented U6 (onlyPos 2) 3, x6⟫ = (1 + f6) / (2 * √(1 + f6 ^ 2)) := by
  rw [oriented_false' (e := onlyPos 2) (i := 3) (by decide)]
  show ⟪-((√(1 + f6 ^ 2))⁻¹ • (!₂[-f6, 0, 0, 1] : Vec 4)), !₂[1 / 2, -1 / 2, 1 / 2, -1 / 2]⟫ = _
  rw [inner_neg_left, real_inner_smul_left, inner_lit_lit]
  have := N6_pos.ne'
  field_simp; ring

/-- A wall of half-width `β` and a reading `c` with `1/8 + sin β < c` leave room `arctan (1/8)`. -/
theorem gap6 {β c : ℝ} (hβ0 : 0 ≤ β) (hβ : arctan (1 / 8) + β < π / 2) (hs : 0 ≤ sin β)
    (hc : 0 ≤ cos β) (h : 1 / 8 + sin β < c) : arctan (1 / 8) < arcsin c - β := by
  have h8 : 0 ≤ arctan (1 / 8) := Real.arctan_nonneg.mpr (by norm_num)
  have hx : arctan (1 / 8) + β ∈ Ico (-(π / 2)) (π / 2) := ⟨by linarith [Real.pi_pos], hβ⟩
  have key : sin (arctan (1 / 8) + β) < c := by
    rw [Real.sin_add, Real.sin_arctan, Real.cos_arctan]
    have hS : 1 ≤ √(1 + (1 / 8 : ℝ) ^ 2) := Real.le_sqrt_of_sq_le (by norm_num)
    have hS0 : 0 < √(1 + (1 / 8 : ℝ) ^ 2) := by positivity
    have e1 : (1 / 8) / √(1 + (1 / 8 : ℝ) ^ 2) ≤ 1 / 8 := div_le_self (by norm_num) hS
    have e2 : 1 / √(1 + (1 / 8 : ℝ) ^ 2) ≤ 1 := by rw [div_le_one hS0]; exact hS
    have hcos1 : cos β ≤ 1 := Real.cos_le_one β
    have e3 := mul_le_mul e1 hcos1 hc (by norm_num)
    have e4 := mul_le_mul_of_nonneg_right e2 hs
    linarith
  have := (Real.lt_arcsin_iff_sin_lt' hx).mpr key
  linarith

theorem clear6_zero : arctan (1 / 8) < arcsin ⟪oriented U6 (onlyPos 2) 0, x6⟫ - β6 0 := by
  rw [x6_in0]
  apply gap6 (β := 0) le_rfl (by rw [add_zero]; exact Real.arctan_lt_pi_div_two _)
    (by rw [Real.sin_zero]) (by rw [Real.cos_zero]; norm_num)
  rw [Real.sin_zero]; norm_num

theorem clear6_four : arctan (1 / 8) < arcsin ⟪oriented U6 (onlyPos 2) 4, x6⟫ - β6 4 := by
  rw [x6_in4]
  apply gap6 (β := 0) le_rfl (by rw [add_zero]; exact Real.arctan_lt_pi_div_two _)
    (by rw [Real.sin_zero]) (by rw [Real.cos_zero]; norm_num)
  rw [Real.sin_zero, add_zero]
  have h2 := sqrt2_bounds
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith [h2.2])

theorem clear6_one : arctan (1 / 8) < arcsin ⟪oriented U6 (onlyPos 2) 1, x6⟫ - β6 1 := by
  rw [x6_in1]
  have hW := W6_pos
  have h01 : 1 / √(b6 ^ 2 + H6 ^ 2) ≤ 1 := by rw [div_le_one hW]; exact W6_gt_one.le
  apply gap6 (β := arcsin (1 / √(b6 ^ 2 + H6 ^ 2))) (Real.arcsin_nonneg.mpr (by positivity))
  · rw [β6_one]
    have : arctan (1 / 8) < arctan (√15 / 2) := by
      rw [Real.arctan_lt_arctan_iff]; linarith [s15_lo]
    linarith
  · rw [Real.sin_arcsin (by linarith [one_div_pos.mpr hW]) h01]; positivity
  · exact Real.cos_arcsin_nonneg _
  · rw [Real.sin_arcsin (by linarith [one_div_pos.mpr hW]) h01]
    have hW' : √(b6 ^ 2 + H6 ^ 2) ≠ 0 := hW.ne'
    have key : (b6 + H6) / (2 * √(b6 ^ 2 + H6 ^ 2)) - (1 / 8 + 1 / √(b6 ^ 2 + H6 ^ 2)) =
        (4 * (b6 + H6) - √(b6 ^ 2 + H6 ^ 2) - 8) / (8 * √(b6 ^ 2 + H6 ^ 2)) := by
      field_simp; ring
    have hb : b6 = 3 / 2 := rfl
    have hpos : 0 < (4 * (b6 + H6) - √(b6 ^ 2 + H6 ^ 2) - 8) / (8 * √(b6 ^ 2 + H6 ^ 2)) :=
      div_pos (by linarith [hb, H6_lo, W6_hi]) (by positivity)
    linarith

theorem clear6_h {i : Fin 5} (hβ : β6 i = arctan f6)
    (hin : ⟪oriented U6 (onlyPos 2) i, x6⟫ = (1 + f6) / (2 * √(1 + f6 ^ 2))) :
    arctan (1 / 8) < arcsin ⟪oriented U6 (onlyPos 2) i, x6⟫ - β6 i := by
  rw [hin, hβ]
  have hN := N6_pos
  apply gap6 (Real.arctan_nonneg.mpr f6_pos.le)
  · have h8 : arctan (1 / 8) = π / 2 - arctan 8 := by
      rw [one_div, Real.arctan_inv_of_pos (by norm_num)]
    have : arctan f6 < arctan 8 := by rw [Real.arctan_lt_arctan_iff]; linarith [f6_hi]
    linarith
  · rw [Real.sin_arctan]; have := f6_pos; positivity
  · rw [Real.cos_arctan]; positivity
  · rw [Real.sin_arctan]
    have hN' : √(1 + f6 ^ 2) ≠ 0 := hN.ne'
    have key : (1 + f6) / (2 * √(1 + f6 ^ 2)) - (1 / 8 + f6 / √(1 + f6 ^ 2)) =
        (4 - 4 * f6 - √(1 + f6 ^ 2)) / (8 * √(1 + f6 ^ 2)) := by
      field_simp; ring
    have hpos : 0 < (4 - 4 * f6 - √(1 + f6 ^ 2)) / (8 * √(1 + f6 ^ 2)) :=
      div_pos (by linarith [f6_hi, N6_hi]) (by positivity)
    linarith

theorem clear6 : ∀ i, arctan (1 / 8) < arcsin ⟪oriented U6 (onlyPos 2) i, x6⟫ - β6 i := by
  intro i
  fin_cases i
  · exact clear6_zero
  · exact clear6_one
  · exact clear6_h rfl x6_in2
  · exact clear6_h rfl x6_in3
  · exact clear6_four

end FiveZones.Coverage.Disc
