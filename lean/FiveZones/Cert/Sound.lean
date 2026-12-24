/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Checks
public import FiveZones.Cert.Taylor
public import FiveZones.Cert.Reduce
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-! # Soundness of the rational checker for A.4

`checkBox_sound`: if `checkBox b = true`, then `Checks.EndpointOK u v` holds for every `(u, v)` in
the rectangle of `b`. The witness is the right disjunct: `S` = the nonempty slots, `Y c` = the
slot's center, `r c` = the slot's radius. -/

@[expose] public section
noncomputable section
namespace FiveZones.Cert

open Real SphericalZones FiveZones.Checks
open scoped RealInnerProductSpace

/-! ## Vectors and the statement's formulas -/

theorem inner_vec3 (y w : Vec 3) : ⟪y, w⟫ = y 0 * w 0 + y 1 * w 1 + y 2 * w 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]
  ring

theorem norm_sq_vec3 (y : Vec 3) : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_vec3]
  ring

/-- The center of a cell. -/
def cellY (cl : Cell) : Vec 3 := !₂[(cl.y0 : ℝ), cl.y1, cl.y2]

theorem cellY_zero (cl : Cell) : cellY cl 0 = cl.y0 := rfl
theorem cellY_one (cl : Cell) : cellY cl 1 = cl.y1 := rfl
theorem cellY_two (cl : Cell) : cellY cl 2 = cl.y2 := rfl

theorem norm_cellY_le {cl : Cell} (hN : (0 : ℝ) ≤ cl.N)
    (h : (cl.y0 : ℝ) ^ 2 + (cl.y1 : ℝ) ^ 2 + (cl.y2 : ℝ) ^ 2 ≤ (cl.N : ℝ) ^ 2) :
    ‖cellY cl‖ ≤ cl.N := by
  have e := norm_sq_vec3 (cellY cl)
  rw [cellY_zero, cellY_one, cellY_two] at e
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hN two_ne_zero).1 (by rw [e]; exact h)

theorem norm_cellY_pos {cl : Cell} (hy : (0 : ℝ) < cl.y0) : 0 < ‖cellY cl‖ := by
  have e := norm_sq_vec3 (cellY cl)
  rw [cellY_zero, cellY_one, cellY_two] at e
  have h2 : 0 < ‖cellY cl‖ ^ 2 := by
    rw [e]; nlinarith [sq_nonneg (cl.y1 : ℝ), sq_nonneg (cl.y2 : ℝ)]
  rcases (norm_nonneg (cellY cl)).eq_or_lt with h0 | h0
  · rw [← h0] at h2; norm_num at h2
  · exact h0

theorem yAngle_zero (u v : ℝ) : yAngle u v 0 = π / 2 - u * (π / 4 + v * (π / 12)) := rfl
theorem yAngle_one (u v : ℝ) : yAngle u v 1 = u * (π / 4 - v * (π / 12)) := rfl
theorem yAngle_two (u v : ℝ) : yAngle u v 2 = u * v * (π / 6) := rfl

theorem normal_zero (u v : ℝ) : normal u v 0 = (-1, 0) := rfl
theorem normal_one (u v : ℝ) : normal u v 1 = (sin (yAngle u v 2), cos (yAngle u v 2)) := rfl
theorem normal_two (u v : ℝ) : normal u v 2 = (sin (yAngle u v 1), -cos (yAngle u v 1)) := rfl

theorem endPole_inner (u v : ℝ) (i : Fin 3) (Y : Vec 3) :
    ⟪endPole u v i, Y⟫ = (-sin (yAngle u v i) * Y 0 + (normal u v i).1 * Y 1 +
      (normal u v i).2 * Y 2) / √(1 + sin (yAngle u v i) ^ 2) := by
  have e0 : endPole u v i 0 = -sin (yAngle u v i) / √(1 + sin (yAngle u v i) ^ 2) := rfl
  have e1 : endPole u v i 1 = (normal u v i).1 / √(1 + sin (yAngle u v i) ^ 2) := rfl
  have e2 : endPole u v i 2 = (normal u v i).2 / √(1 + sin (yAngle u v i) ^ 2) := rfl
  rw [inner_vec3, e0, e1, e2]
  ring

theorem fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (i : Fin 3) : P i := by
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem cast_le_of {a b : ℚ} (h : a ≤ b) : (a : ℝ) ≤ b := Rat.cast_le.2 h

theorem cast_lt_of {a b : ℚ} (h : a < b) : (a : ℝ) < b := Rat.cast_lt.2 h

/-! ## The rectangle: enclosures of `x_i`, `z_i = sin x_i`, `cos x₁`, `cos x₂` -/

theorem piLo_pos : (0 : ℚ) < piLo := by unfold piLo; norm_num

theorem x_bounds {b : Box} (h1 : 0 ≤ b.ulo) (h2 : 0 ≤ b.vlo) (h3 : b.vhi ≤ 1)
    (h4 : 0 ≤ 1 / 2 - b.uhi / 4 - b.uhi * b.vhi / 12) {u v : ℝ} (hu0 : (b.ulo : ℝ) ≤ u)
    (hu1 : u ≤ b.uhi) (hv0 : (b.vlo : ℝ) ≤ v) (hv1 : v ≤ b.vhi) :
    ((b.x0l : ℝ) ≤ yAngle u v 0 ∧ yAngle u v 0 ≤ b.x0h) ∧
    ((b.x1l : ℝ) ≤ yAngle u v 1 ∧ yAngle u v 1 ≤ b.x1h) ∧
    ((b.x2l : ℝ) ≤ yAngle u v 2 ∧ yAngle u v 2 ≤ b.x2h) := by
  have r1 : (0 : ℝ) ≤ b.ulo := by exact_mod_cast h1
  have r2 : (0 : ℝ) ≤ b.vlo := by exact_mod_cast h2
  have r3 : (b.vhi : ℝ) ≤ 1 := by exact_mod_cast h3
  have r4 : (0 : ℝ) ≤ 1 / 2 - (b.uhi : ℝ) / 4 - (b.uhi : ℝ) * b.vhi / 12 := by
    have h := cast_le_of h4
    push_cast at h
    linarith
  have pl := piLo_lt
  have ph := lt_piHi
  have pp := pi_pos
  have u0 : 0 ≤ u := r1.trans hu0
  have v0 : 0 ≤ v := r2.trans hv0
  have uh0 : (0 : ℝ) ≤ b.uhi := u0.trans hu1
  have uv1 : u * v ≤ b.uhi * b.vhi := mul_le_mul hu1 hv1 v0 uh0
  have uv0 : (b.ulo : ℝ) * b.vlo ≤ u * v := mul_le_mul hu0 hv0 r2 u0
  rw [yAngle_zero, yAngle_one, yAngle_two]
  simp only [Box.x0l, Box.x0h, Box.x1l, Box.x1h, Box.x2l, Box.x2h]
  push_cast
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have A1 := mul_le_mul_of_nonneg_right pl.le r4
    have A2 : π * (1 / 2 - (b.uhi : ℝ) / 4 - b.uhi * b.vhi / 12) ≤ π * (1 / 2 - u / 4 - u * v / 12) :=
      mul_le_mul_of_nonneg_left (by linarith) pp.le
    linarith
  · have K : (0 : ℝ) ≤ 1 / 2 - (b.ulo : ℝ) / 4 - b.ulo * b.vlo / 12 := by linarith
    have A1 := mul_le_mul_of_nonneg_right ph.le K
    have A2 : π * (1 / 2 - u / 4 - u * v / 12) ≤ π * (1 / 2 - (b.ulo : ℝ) / 4 - b.ulo * b.vlo / 12) :=
      mul_le_mul_of_nonneg_left (by linarith) pp.le
    linarith
  · have K : (0 : ℝ) ≤ 1 / 4 - (b.vhi : ℝ) / 12 := by linarith
    have X : (b.ulo : ℝ) * (1 / 4 - b.vhi / 12) ≤ u * (1 / 4 - v / 12) :=
      mul_le_mul hu0 (by linarith) K u0
    have A1 := mul_le_mul_of_nonneg_right pl.le (mul_nonneg r1 K)
    have A2 := mul_le_mul_of_nonneg_left X pp.le
    linarith
  · have K : (0 : ℝ) ≤ 1 / 4 - v / 12 := by linarith
    have X : u * (1 / 4 - v / 12) ≤ (b.uhi : ℝ) * (1 / 4 - b.vlo / 12) :=
      mul_le_mul hu1 (by linarith) K uh0
    have X0 : (0 : ℝ) ≤ (b.uhi : ℝ) * (1 / 4 - b.vlo / 12) := le_trans (mul_nonneg u0 K) X
    have A1 := mul_le_mul_of_nonneg_right ph.le X0
    have A2 := mul_le_mul_of_nonneg_left X pp.le
    linarith
  · have X0 : (0 : ℝ) ≤ (b.ulo : ℝ) * b.vlo / 6 := by positivity
    have A1 := mul_le_mul_of_nonneg_right pl.le X0
    have A2 : π * ((b.ulo : ℝ) * b.vlo / 6) ≤ π * (u * v / 6) :=
      mul_le_mul_of_nonneg_left (by linarith) pp.le
    linarith
  · have X0 : (0 : ℝ) ≤ (b.uhi : ℝ) * b.vhi / 6 := by
      have := mul_nonneg u0 v0
      linarith
    have A1 := mul_le_mul_of_nonneg_right ph.le X0
    have A2 : π * (u * v / 6) ≤ π * ((b.uhi : ℝ) * b.vhi / 6) :=
      mul_le_mul_of_nonneg_left (by linarith) pp.le
    linarith

theorem x0l_nonneg {b : Box} (h4 : 0 ≤ 1 / 2 - b.uhi / 4 - b.uhi * b.vhi / 12) : 0 ≤ b.x0l :=
  mul_nonneg piLo_pos.le h4

theorem x1l_nonneg {b : Box} (h1 : 0 ≤ b.ulo) (h3 : b.vhi ≤ 1) : 0 ≤ b.x1l :=
  mul_nonneg piLo_pos.le (mul_nonneg h1 (by linarith))

theorem x2l_nonneg {b : Box} (h1 : 0 ≤ b.ulo) (h2 : 0 ≤ b.vlo) : 0 ≤ b.x2l :=
  mul_nonneg piLo_pos.le (by positivity)

theorem sin_encl {lo hi : ℚ} {x : ℝ} (h0 : 0 ≤ lo) (hlo : (lo : ℝ) ≤ x) (hhi : x ≤ hi)
    (h2 : hi ≤ 3 / 2) : (sinLo lo : ℝ) ≤ sin x ∧ sin x ≤ sinUp hi := by
  have r0 : (0 : ℝ) ≤ lo := by exact_mod_cast h0
  have r2 : (hi : ℝ) ≤ 3 / 2 := by
    have h := cast_le_of h2
    push_cast at h
    linarith
  have hlh : lo ≤ hi := by exact_mod_cast hlo.trans hhi
  have pg := pi_gt_three
  constructor
  · calc (sinLo lo : ℝ) ≤ sin lo := sinLo_le h0 (by linarith)
      _ ≤ sin x := sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hlo
  · calc sin x ≤ sin hi := sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hhi
      _ ≤ sinUp hi := le_sinUp (h0.trans hlh) (by linarith)

theorem cos_encl {lo hi : ℚ} {x : ℝ} (h0 : 0 ≤ lo) (hlo : (lo : ℝ) ≤ x) (hhi : x ≤ hi)
    (h1 : hi ≤ 1) : (cosLo hi : ℝ) ≤ cos x ∧ cos x ≤ cosUp lo := by
  have r0 : (0 : ℝ) ≤ lo := by exact_mod_cast h0
  have r1 : (hi : ℝ) ≤ 1 := by exact_mod_cast h1
  have hlh : lo ≤ hi := by exact_mod_cast hlo.trans hhi
  have pg := pi_gt_three
  constructor
  · calc (cosLo hi : ℝ) ≤ cos hi := cosLo_le (h0.trans hlh) h1
      _ ≤ cos x := cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) hhi
  · calc cos x ≤ cos lo := cos_le_cos_of_nonneg_of_le_pi r0 (by linarith) hlo
      _ ≤ cosUp lo := le_cosUp h0 (hlh.trans h1)

/-- The real facts about a point `(u, v)` of an accepted rectangle. -/
structure BoxFacts (b : Box) (u v : ℝ) : Prop where
  z0l : (b.z0l : ℝ) ≤ sin (yAngle u v 0)
  z0h : sin (yAngle u v 0) ≤ b.z0h
  z1l : (b.z1l : ℝ) ≤ sin (yAngle u v 1)
  z1h : sin (yAngle u v 1) ≤ b.z1h
  z2l : (b.z2l : ℝ) ≤ sin (yAngle u v 2)
  z2h : sin (yAngle u v 2) ≤ b.z2h
  c1l : (b.c1l : ℝ) ≤ cos (yAngle u v 1)
  c1h : cos (yAngle u v 1) ≤ b.c1h
  c2l : (b.c2l : ℝ) ≤ cos (yAngle u v 2)
  c2h : cos (yAngle u v 2) ≤ b.c2h
  l0 : (0 : ℝ) ≤ b.z0l
  l1 : (0 : ℝ) ≤ b.z1l
  l2 : (0 : ℝ) ≤ b.z2l

theorem boxFacts {b : Box} (hb : rangeOK b = true) {u v : ℝ} (hu0 : (b.ulo : ℝ) ≤ u)
    (hu1 : u ≤ b.uhi) (hv0 : (b.vlo : ℝ) ≤ v) (hv1 : v ≤ b.vhi) : BoxFacts b u v := by
  simp only [rangeOK, Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := hb
  obtain ⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩⟩ := x_bounds h1 h2 h3 h4 hu0 hu1 hv0 hv1
  have n0 := x0l_nonneg h4
  have n1 := x1l_nonneg h1 h3
  have n2 := x2l_nonneg h1 h2
  have S0 := sin_encl n0 a0 b0 h5
  have S1 := sin_encl n1 a1 b1 (by linarith)
  have S2 := sin_encl n2 a2 b2 (by linarith)
  have C1 := cos_encl n1 a1 b1 h6
  have C2 := cos_encl n2 a2 b2 h7
  exact ⟨S0.1, S0.2, S1.1, S1.2, S2.1, S2.2, C1.1, C1.2, C2.1, C2.2,
    by exact_mod_cast h8, by exact_mod_cast h9, by exact_mod_cast h10⟩

theorem BoxFacts.z_nonneg {b : Box} {u v : ℝ} (F : BoxFacts b u v) :
    ∀ i, 0 ≤ sin (yAngle u v i) := by
  refine fin3_cases ?_ ?_ ?_
  · exact F.l0.trans F.z0l
  · exact F.l1.trans F.z1l
  · exact F.l2.trans F.z2l

/-! ## Walls, the distinguished bound, the total -/

/-- `P/d ≤ Q/d/M` from `P M ≤ Q`. -/
theorem div_rearr {P d M Q : ℝ} (hd : 0 < d) (hM : 0 < M) (h : P * M ≤ Q) : P / d ≤ Q / d / M := by
  rw [div_div, le_div_iff₀ (mul_pos hd hM)]
  have e : P / d * (d * M) = P * M := by field_simp
  rw [e]
  exact h

theorem wall_sound {cl : Cell} {sg : ℚ} {w : Wall} (hw : wallOK cl sg w = true)
    (hr0 : 0 < cl.r) (hr1 : cl.r < 3 / 4) {M : ℝ} (hM : 0 < M) (hMN : M ≤ cl.N)
    {z n1 n2 : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (hzl : (w.zl : ℝ) ≤ z) (hzh : z ≤ w.zh)
    (hal : (w.al : ℝ) ≤ n1) (hah : n1 ≤ w.ah) (hbl : (w.bl : ℝ) ≤ n2) (hbh : n2 ≤ w.bh) :
    (cl.r : ℝ) + arctan z ≤
      arcsin (sg * ((-z * cl.y0 + n1 * cl.y1 + n2 * cl.y2) / √(1 + z ^ 2)) / M) := by
  simp only [wallOK, decide_eq_true_eq] at hw
  have hw' : (0 : ℝ) ≤ ((minLin (-sg * cl.y0 - cosUp cl.r * cl.N) w.zl w.zh : ℚ) : ℝ) +
      ((minLin (sg * cl.y1) w.al w.ah : ℚ) : ℝ) + ((minLin (sg * cl.y2) w.bl w.bh : ℚ) : ℝ) -
      (sinUp cl.r : ℝ) * cl.N := by exact_mod_cast hw
  have m1 := minLin_le (a := -sg * cl.y0 - cosUp cl.r * cl.N) hzl hzh
  have m2 := minLin_le (a := sg * cl.y1) hal hah
  have m3 := minLin_le (a := sg * cl.y2) hbl hbh
  push_cast at m1 m2 m3
  have hr0' : (0 : ℝ) < cl.r := by exact_mod_cast hr0
  have hr1' : (cl.r : ℝ) < 3 / 4 := by
    have h := cast_lt_of hr1
    push_cast at h
    linarith
  have hsu : sin (cl.r : ℝ) ≤ sinUp cl.r := le_sinUp hr0.le (by linarith)
  have hcu : cos (cl.r : ℝ) ≤ cosUp cl.r := le_cosUp hr0.le (by linarith)
  have hs0 := sin_nonneg_small hr0'.le hr1'
  have hc0 := cos_nonneg_small hr0'.le hr1'
  have hP : 0 ≤ sin (cl.r : ℝ) + z * cos cl.r := add_nonneg hs0 (mul_nonneg hz0 hc0)
  have k1 : (sin (cl.r : ℝ) + z * cos cl.r) * M ≤ ((sinUp cl.r : ℝ) + z * cosUp cl.r) * cl.N := by
    have hzc : z * cos (cl.r : ℝ) ≤ z * cosUp cl.r := mul_le_mul_of_nonneg_left hcu hz0
    calc (sin (cl.r : ℝ) + z * cos cl.r) * M ≤ (sin (cl.r : ℝ) + z * cos cl.r) * cl.N :=
          mul_le_mul_of_nonneg_left hMN hP
      _ ≤ ((sinUp cl.r : ℝ) + z * cosUp cl.r) * cl.N :=
          mul_le_mul_of_nonneg_right (by linarith) (hM.le.trans hMN)
  have key : (sin (cl.r : ℝ) + z * cos cl.r) * M ≤
      (sg : ℝ) * (-z * cl.y0 + n1 * cl.y1 + n2 * cl.y2) := by
    linarith
  apply wall_real hr0' hr1' hz0 hz1
  rw [← mul_div_assoc]
  exact div_rearr (by positivity) hM key

theorem dist_sound {cl : Cell}
    (hd : 4033 * ((63 * sinUp cl.r + cosUp cl.r) * cl.N) ^ 2 ≤ 3970 * (63 * cl.y0) ^ 2)
    (hr0 : 0 < cl.r) (hr1 : cl.r < 3 / 4) (hy : 0 < cl.y0) {M : ℝ} (hM : 0 < M)
    (hMN : M ≤ cl.N) : (cl.r : ℝ) + arctan (1 / 63) ≤ arcsin (63 / √4033 * cl.y0 / M) := by
  have hr0' : (0 : ℝ) < cl.r := by exact_mod_cast hr0
  have hr1' : (cl.r : ℝ) < 3 / 4 := by
    have h := cast_lt_of hr1
    push_cast at h
    linarith
  have hy' : (0 : ℝ) < cl.y0 := by exact_mod_cast hy
  have hd' : 4033 * ((63 * (sinUp cl.r : ℝ) + cosUp cl.r) * cl.N) ^ 2 ≤
      3970 * (63 * (cl.y0 : ℝ)) ^ 2 := by exact_mod_cast hd
  have hsu : sin (cl.r : ℝ) ≤ sinUp cl.r := le_sinUp hr0.le (by linarith)
  have hcu : cos (cl.r : ℝ) ≤ cosUp cl.r := le_cosUp hr0.le (by linarith)
  have hs0 := sin_nonneg_small hr0'.le hr1'
  have hc0 := cos_nonneg_small hr0'.le hr1'
  apply dist_real hr0' hr1' hy' hM
  have hP : 0 ≤ (63 * sin (cl.r : ℝ) + cos cl.r) * M := mul_nonneg (by linarith) hM.le
  have hle : (63 * sin (cl.r : ℝ) + cos cl.r) * M ≤ (63 * (sinUp cl.r : ℝ) + cosUp cl.r) * cl.N :=
    mul_le_mul (by linarith) hMN hM.le (by linarith)
  have := pow_le_pow_left₀ hP hle 2
  linarith

theorem total_sound {b : Box} {u v : ℝ} (F : BoxFacts b u v) (ht : totalOK b = true) :
    π / 2 < arctan (sin (yAngle u v 0)) + arctan (sin (yAngle u v 1)) +
      arctan (sin (yAngle u v 2)) + (b.R : ℝ) := by
  simp only [totalOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ht
  obtain ⟨⟨⟨hR0, hR1⟩, hs0⟩, hor⟩ := ht
  refine total_real F.l0 F.l1 F.l2 F.z0l F.z1l F.z2l (by exact_mod_cast hR0)
    (by have h := cast_lt_of hR1; push_cast at h; linarith) (sinLo_le hR0.le (by linarith)) (by exact_mod_cast hs0) ?_
  rcases hor with h | h
  · left
    have h' : ((b.num : ℚ) : ℝ) ≤ 0 := by exact_mod_cast h
    simp only [Box.num] at h'
    push_cast at h'
    exact h'
  · right
    have h' : ((b.num : ℚ) : ℝ) ^ 2 < ((sinLo b.R : ℚ) : ℝ) ^ 2 *
        ((1 + (b.z0l : ℝ) ^ 2) * (1 + (b.z1l : ℝ) ^ 2) * (1 + (b.z2l : ℝ) ^ 2)) := by
      exact_mod_cast h
    simp only [Box.num] at h'
    push_cast at h'
    exact h'

/-! ## Cells and slots -/

theorem cell_sound {b : Box} {u v : ℝ} (F : BoxFacts b u v) {sg0 sg1 sg2 : ℚ} {cl : Cell}
    (hc : cellOK b sg0 sg1 sg2 cl = true) (c : Fin 3) (hs0 : endSign c 0 = (sg0 : ℝ))
    (hs1 : endSign c 1 = (sg1 : ℝ)) (hs2 : endSign c 2 = (sg2 : ℝ)) :
    0 < (cl.r : ℝ) ∧ 0 < cellY cl 0 ∧
      (cl.r : ℝ) + arctan (1 / 63) ≤ arcsin (63 / √4033 * cellY cl 0 / ‖cellY cl‖) ∧
      ∀ i, (cl.r : ℝ) + arctan (sin (yAngle u v i)) ≤
        arcsin (endSign c i * ⟪endPole u v i, cellY cl⟫ / ‖cellY cl‖) := by
  simp only [cellOK, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hr0, hr1⟩, hy⟩, hN⟩, hnorm⟩, hd⟩, hw0⟩, hw1⟩, hw2⟩ := hc
  have hy' : (0 : ℝ) < cl.y0 := by exact_mod_cast hy
  have hM := norm_cellY_pos hy'
  have hMN : ‖cellY cl‖ ≤ cl.N := norm_cellY_le (by exact_mod_cast hN) (by exact_mod_cast hnorm)
  refine ⟨by exact_mod_cast hr0, by rw [cellY_zero]; exact hy', ?_, ?_⟩
  · rw [cellY_zero]
    exact dist_sound hd hr0 hr1 hy hM hMN
  · have hz1 : ∀ i, sin (yAngle u v i) ≤ 1 := fun i => sin_le_one _
    refine fin3_cases ?_ ?_ ?_
    · rw [endPole_inner, cellY_zero, cellY_one, cellY_two, hs0]
      refine wall_sound hw0 hr0 hr1 hM hMN (F.z_nonneg 0) (hz1 0) F.z0l F.z0h ?_ ?_ ?_ ?_ <;>
        simp [normal_zero, Box.wall0]
    · rw [endPole_inner, cellY_zero, cellY_one, cellY_two, hs1]
      refine wall_sound hw1 hr0 hr1 hM hMN (F.z_nonneg 1) (hz1 1) F.z1l F.z1h ?_ ?_ ?_ ?_
      · rw [normal_one]; exact F.z2l
      · rw [normal_one]; exact F.z2h
      · rw [normal_one]; exact F.c2l
      · rw [normal_one]; exact F.c2h
    · rw [endPole_inner, cellY_zero, cellY_one, cellY_two, hs2]
      refine wall_sound hw2 hr0 hr1 hM hMN (F.z_nonneg 2) (hz1 2) F.z2l F.z2h ?_ ?_ ?_ ?_
      · rw [normal_two]; exact F.z1l
      · rw [normal_two]; exact F.z1h
      · rw [normal_two]
        have := F.c1h
        show ((-b.c1h : ℚ) : ℝ) ≤ -cos (yAngle u v 1)
        push_cast
        linarith
      · rw [normal_two]
        have := F.c1l
        show -cos (yAngle u v 1) ≤ ((-b.c1l : ℚ) : ℝ)
        push_cast
        linarith

/-- The center of a slot. -/
def slotY : Option Cell → Vec 3
  | none => 0
  | some cl => cellY cl

/-- The slots of a rectangle, indexed by the sign `c`. -/
def Box.slot (b : Box) : Fin 3 → Option Cell := ![b.s0, b.s1, b.s2]

theorem slot_sound {b : Box} {u v : ℝ} (F : BoxFacts b u v) {sg0 sg1 sg2 : ℚ} {s : Option Cell}
    (hs : slotOK b sg0 sg1 sg2 s = true) (c : Fin 3) (h0 : endSign c 0 = (sg0 : ℝ))
    (h1 : endSign c 1 = (sg1 : ℝ)) (h2 : endSign c 2 = (sg2 : ℝ)) (hsome : s.isSome = true) :
    0 < ((slotR s : ℚ) : ℝ) ∧ 0 < slotY s 0 ∧
      ((slotR s : ℚ) : ℝ) + arctan (1 / 63) ≤ arcsin (63 / √4033 * slotY s 0 / ‖slotY s‖) ∧
      ∀ i, ((slotR s : ℚ) : ℝ) + arctan (sin (yAngle u v i)) ≤
        arcsin (endSign c i * ⟪endPole u v i, slotY s⟫ / ‖slotY s‖) := by
  cases s with
  | none => simp at hsome
  | some cl => exact cell_sound F hs c h0 h1 h2

theorem sum_slots (b : Box) :
    ∑ c ∈ Finset.univ.filter (fun c => (b.slot c).isSome = true), ((slotR (b.slot c) : ℚ) : ℝ) =
      (b.R : ℝ) := by
  rw [Finset.sum_filter_of_ne]
  · rw [Fin.sum_univ_three, Box.R]
    push_cast
    rfl
  · intro c _ hne
    cases h : b.slot c with
    | none => simp [h, slotR] at hne
    | some cl => rfl

/-! ## Soundness -/

/-- **Soundness of the checker.** An accepted rectangle satisfies `Checks.EndpointOK` at each of its
points. -/
theorem checkBox_sound (b : Box) (hb : checkBox b = true) {u v : ℝ} (hu0 : (b.ulo : ℝ) ≤ u)
    (hu1 : u ≤ b.uhi) (hv0 : (b.vlo : ℝ) ≤ v) (hv1 : v ≤ b.vhi) : EndpointOK u v := by
  simp only [checkBox, Bool.and_eq_true] at hb
  obtain ⟨⟨⟨⟨hr, h0⟩, h1⟩, h2⟩, ht⟩ := hb
  have F := boxFacts hr hu0 hu1 hv0 hv1
  right
  refine ⟨Finset.univ.filter (fun c => (b.slot c).isSome = true), fun c => slotY (b.slot c),
    fun c => ((slotR (b.slot c) : ℚ) : ℝ), ?_, ?_⟩
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    revert c
    refine fin3_cases ?_ ?_ ?_
    · intro hc
      exact slot_sound F h0 0 (by simp [endSign]) (by simp [endSign]) (by simp [endSign]) hc
    · intro hc
      exact slot_sound F h1 1 (by simp [endSign]) (by simp [endSign]) (by simp [endSign]) hc
    · intro hc
      exact slot_sound F h2 2 (by simp [endSign]) (by simp [endSign]) (by simp [endSign]) hc
  · rw [sum_slots, Fin.sum_univ_three]
    exact total_sound F ht

end FiveZones.Cert
