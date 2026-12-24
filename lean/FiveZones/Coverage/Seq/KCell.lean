/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Coverage.Seq.Lens
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-! # The cell positive on the widest wall (Section 6), as an exact bound

For `t ≥ 63/64`, `{h, j, k} = {0, 1, 2}` and a ball of radius `r` fitting in the cell positive on
`k` (`onlyPos k`): `sin² r ≤ (1 - t) + 4 z_h + 2 max 0 (z_j² - z_k²)` (`kcell_sin_sq`). This is the
finite form of the paper's limit argument: with `c = X₀`, `y = n_j · X`, `w = n_k · X`, the walls give
`c ≥ sin r`, `y ≤ s z_j (c - cos r) - sin r`, `w ≥ s z_k (c + cos r) + sin r`, and the plane identity
`(1 - z_h²) |P|² = y² + w² + 2 z_h y w` with `c² + |P|² ≤ 1` bounds `sin r`.
Hence `radius (onlyPos k) ≤ arcsin √(that bound)` (`kcell_radius`). -/

@[expose] public section
noncomputable section
namespace FiveZones.Coverage.Seq

open Real Set SphericalZones InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

/-- A fitting ball gives `sin (β_i + r) ≤ ⟪o_i, X⟫` for a unit oriented pole `o_i`. -/
theorem fits_inner {n d : ℕ} {u : Fin n → Vec d} {β : Fin n → ℝ} {e : Signs n} {X : Vec d}
    {r : ℝ} (hF : Fits u β e X r) (i : Fin n) (ho : ‖oriented u e i‖ = 1) (hb : 0 ≤ β i)
    (hr : 0 ≤ r) : sin (β i + r) ≤ ⟪oriented u e i, X⟫ := by
  have h1 := hF.2 i
  simp only [SphericalZones.L] at h1
  have ha := angle_nonneg X (oriented u e i)
  have hc := cos_le_cos_of_nonneg_of_le_pi ha (by linarith [pi_pos])
    (show angle X (oriented u e i) ≤ π / 2 - (β i + r) by linarith)
  rw [cos_pi_div_two_sub, cos_angle, hF.1, ho, mul_one, div_one, real_inner_comm] at hc
  exact hc

/-- The pure algebra of the k-cell bound. -/
theorem kcell_algebra {c q y w η C t zh zj zk aj ak : ℝ} (hnorm : c ^ 2 + q ≤ 1) (hc0 : 0 ≤ c)
    (hη : 0 < η) (hC : 0 ≤ C) (hCη : C ^ 2 + η ^ 2 = 1) (hy : y ≤ aj * (c - C) - η)
    (hw : ak * (c + C) + η ≤ w) (haj : 0 < aj) (hak : 0 < ak) (haj2 : aj ^ 2 = t * zj ^ 2)
    (hak2 : ak ^ 2 = t * zk ^ 2) (hgram : (1 - zh ^ 2) * q = y ^ 2 + w ^ 2 + 2 * zh * y * w)
    (hyq : y ^ 2 ≤ q) (hwq : w ^ 2 ≤ q) (hzh : 0 ≤ zh) (hzh1 : zh ≤ 1)
    (hjk : 1 - 2 * zh ≤ zj ^ 2 + zk ^ 2) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    η ^ 2 ≤ (1 - t) + 4 * zh + 2 * max 0 (zj ^ 2 - zk ^ 2) := by
  have hq0 : 0 ≤ q := le_trans (sq_nonneg y) hyq
  have hc2 : c ^ 2 ≤ 1 := by linarith
  have hq1 : q ≤ 1 := by linarith [sq_nonneg c]
  have hc1 : c ≤ 1 := (abs_le_of_sq_le_sq' (by linarith) zero_le_one).2
  have hC1 : C ≤ 1 := (abs_le_of_sq_le_sq' (by linarith [sq_nonneg η]) zero_le_one).2
  by_cases hcC : c ≤ C
  · have hB : 0 ≤ aj * (C - c) + η := by
      have : 0 ≤ aj * (C - c) := mul_nonneg haj.le (by linarith)
      linarith
    have hB' : 0 ≤ ak * (c + C) + η := by
      have : 0 ≤ ak * (c + C) := mul_nonneg hak.le (by linarith)
      linarith
    have hy2 : (aj * (C - c) + η) ^ 2 ≤ y ^ 2 := by
      have := pow_le_pow_left₀ hB (show aj * (C - c) + η ≤ -y by linarith) 2
      rwa [neg_sq] at this
    have hw2 : (ak * (c + C) + η) ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ hB' hw 2
    have hyw : -1 ≤ y * w := by
      have h1 : (y * w) ^ 2 ≤ 1 ^ 2 := by
        rw [mul_pow, one_pow]
        have := mul_le_mul hyq hwq (sq_nonneg w) hq0
        have : q * q ≤ 1 := by nlinarith only [hq1, hq0]
        linarith
      exact (abs_le_of_sq_le_sq' h1 zero_le_one).1
    have hqlow : y ^ 2 + w ^ 2 - 2 * zh ≤ q := by
      have a1 : 0 ≤ zh ^ 2 * q := mul_nonneg (sq_nonneg _) hq0
      have a2 := mul_le_mul_of_nonneg_left hyw (show 0 ≤ 2 * zh by linarith)
      have a3 : (1 - zh ^ 2) * q = q - zh ^ 2 * q := by ring
      have a4 : 2 * zh * (y * w) = 2 * zh * y * w := by ring
      linarith
    have e1 : t * zj ^ 2 * (C - c) ^ 2 + η ^ 2 ≤ (aj * (C - c) + η) ^ 2 := by
      have x1 : (aj * (C - c) + η) ^ 2 = aj ^ 2 * (C - c) ^ 2 + 2 * (aj * (C - c)) * η + η ^ 2 := by
        ring
      have x2 : 0 ≤ 2 * (aj * (C - c)) * η :=
        mul_nonneg (mul_nonneg zero_le_two (mul_nonneg haj.le (by linarith))) hη.le
      rw [x1, haj2]
      linarith
    have e2 : t * zk ^ 2 * (c + C) ^ 2 + η ^ 2 ≤ (ak * (c + C) + η) ^ 2 := by
      have x1 : (ak * (c + C) + η) ^ 2 = ak ^ 2 * (c + C) ^ 2 + 2 * (ak * (c + C)) * η + η ^ 2 := by
        ring
      have x2 : 0 ≤ 2 * (ak * (c + C)) * η :=
        mul_nonneg (mul_nonneg zero_le_two (mul_nonneg hak.le (by linarith))) hη.le
      rw [x1, hak2]
      linarith
    obtain ⟨m, hm⟩ : ∃ m, m = max 0 (zj ^ 2 - zk ^ 2) := ⟨_, rfl⟩
    rw [← hm]
    have hm0 : 0 ≤ m := hm ▸ le_max_left _ _
    have hm1 : zj ^ 2 - zk ^ 2 ≤ m := hm ▸ le_max_right _ _
    have hCc : 0 ≤ 2 * C * c := mul_nonneg (mul_nonneg zero_le_two hC) hc0
    have hCc1 : 2 * C * c ≤ 2 := by
      have : C * c ≤ 1 := by nlinarith only [hC1, hc0, hc1, hC]
      linarith
    have e3 : (1 - 2 * zh) * (1 - η ^ 2 + c ^ 2) - 2 * m ≤
        zj ^ 2 * (C - c) ^ 2 + zk ^ 2 * (c + C) ^ 2 := by
      have i1 : (1 - 2 * zh) * (C ^ 2 + c ^ 2) ≤ (zj ^ 2 + zk ^ 2) * (C ^ 2 + c ^ 2) :=
        mul_le_mul_of_nonneg_right hjk (by positivity)
      have i2 : 2 * C * c * (-m) ≤ 2 * C * c * (zk ^ 2 - zj ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hCc
      have i3 : -2 * m ≤ 2 * C * c * (-m) := by
        have := mul_le_mul_of_nonneg_right hCc1 hm0
        linarith
      have i4 : zj ^ 2 * (C - c) ^ 2 + zk ^ 2 * (c + C) ^ 2 =
          (zj ^ 2 + zk ^ 2) * (C ^ 2 + c ^ 2) + 2 * C * c * (zk ^ 2 - zj ^ 2) := by ring
      have i5 : C ^ 2 = 1 - η ^ 2 := by linarith
      rw [i4, i5]
      rw [i5] at i1
      linarith
    have hmain : c ^ 2 + t * ((1 - 2 * zh) * (1 - η ^ 2 + c ^ 2) - 2 * m) + 2 * η ^ 2 - 2 * zh ≤ 1 := by
      have := mul_le_mul_of_nonneg_left e3 ht0
      have x3 : t * (zj ^ 2 * (C - c) ^ 2 + zk ^ 2 * (c + C) ^ 2) =
          t * zj ^ 2 * (C - c) ^ 2 + t * zk ^ 2 * (c + C) ^ 2 := by ring
      linarith
    have f1 : t * zh ≤ zh := mul_le_of_le_one_left hzh ht1
    have f2 : t * m ≤ m := mul_le_of_le_one_left hm0 ht1
    have f3 : 0 ≤ η ^ 2 * (1 - t * (1 - 2 * zh)) := by
      apply mul_nonneg (sq_nonneg _)
      have : t * (1 - 2 * zh) ≤ t := by nlinarith only [ht0, hzh]
      linarith
    have f4 : 0 ≤ c ^ 2 * (1 + t * (1 - 2 * zh)) := by
      apply mul_nonneg (sq_nonneg _)
      have : -t ≤ t * (1 - 2 * zh) := by nlinarith only [ht0, hzh1]
      linarith
    linarith
  · push Not at hcC
    have hwη : η < w := by
      have : 0 < ak * (c + C) := mul_pos hak (by linarith)
      linarith
    have hw2 : η ^ 2 < w ^ 2 := pow_lt_pow_left₀ hwη hη.le two_ne_zero
    have hcC2 : C ^ 2 < c ^ 2 := pow_lt_pow_left₀ hcC hC two_ne_zero
    linarith

/-- The six labelings of the triangle. -/
theorem perm3_cases : ∀ h j k : Fin 3, h ≠ j → j ≠ k → h ≠ k →
    (h = 0 ∧ j = 1 ∧ k = 2) ∨ (h = 0 ∧ j = 2 ∧ k = 1) ∨ (h = 1 ∧ j = 0 ∧ k = 2) ∨
      (h = 1 ∧ j = 2 ∧ k = 0) ∨ (h = 2 ∧ j = 0 ∧ k = 1) ∨ (h = 2 ∧ j = 1 ∧ k = 0) := by
  decide

/-- `f h + f j + f k = f 0 + f 1 + f 2` for `{h, j, k} = {0, 1, 2}`. -/
theorem perm3_sum {h j k : Fin 3} (hhj : h ≠ j) (hjk : j ≠ k) (hhk : h ≠ k) (f : Fin 3 → ℝ) :
    f h + f j + f k = f 0 + f 1 + f 2 := by
  rcases perm3_cases h j k hhj hjk hhk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> ring

/-- `f h * f j * f k = f 0 * f 1 * f 2` for `{h, j, k} = {0, 1, 2}`. -/
theorem perm3_prod {h j k : Fin 3} (hhj : h ≠ j) (hjk : j ≠ k) (hhk : h ≠ k) (f : Fin 3 → ℝ) :
    f h * f j * f k = f 0 * f 1 * f 2 := by
  rcases perm3_cases h j k hhj hjk hhk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> ring

/-- The plane identity `(1 - z²) |P|² = y² + w² + 2 z y w` for unit `n_j, n_k` with `n_j · n_k = -z`. -/
theorem gram2 {a1 a2 b1 b2 x y z : ℝ} (ha : a1 ^ 2 + a2 ^ 2 = 1) (hb : b1 ^ 2 + b2 ^ 2 = 1)
    (hab : a1 * b1 + a2 * b2 = -z) :
    (1 - z ^ 2) * (x ^ 2 + y ^ 2) = (a1 * x + a2 * y) ^ 2 + (b1 * x + b2 * y) ^ 2 +
      2 * z * (a1 * x + a2 * y) * (b1 * x + b2 * y) := by
  have key : ((a1 ^ 2 + a2 ^ 2) * (b1 ^ 2 + b2 ^ 2) - (a1 * b1 + a2 * b2) ^ 2) * (x ^ 2 + y ^ 2) =
      (b1 ^ 2 + b2 ^ 2) * (a1 * x + a2 * y) ^ 2 + (a1 ^ 2 + a2 ^ 2) * (b1 * x + b2 * y) ^ 2 -
        2 * (a1 * b1 + a2 * b2) * (a1 * x + a2 * y) * (b1 * x + b2 * y) := by ring
  rw [ha, hb, hab] at key
  linear_combination key

/-- Cauchy-Schwarz in the plane for a unit vector. -/
theorem cs2 {a1 a2 x y : ℝ} (ha : a1 ^ 2 + a2 ^ 2 = 1) : (a1 * x + a2 * y) ^ 2 ≤ x ^ 2 + y ^ 2 := by
  nlinarith [sq_nonneg (a1 * y - a2 * x)]

/-- From the triangle identity: `1 - 2 z_h ≤ z_j² + z_k²`. -/
theorem z_pair_bound {zh zj zk : ℝ} (htri : zh ^ 2 + zj ^ 2 + zk ^ 2 + 2 * zh * zj * zk = 1)
    (hh : 0 < zh) (hj : 0 < zj) (hk : 0 < zk) (hh1 : zh ≤ 1) : 1 - 2 * zh ≤ zj ^ 2 + zk ^ 2 := by
  have p3 : 0 < zh * zj * zk := mul_pos (mul_pos hh hj) hk
  have a : zj ^ 2 + zk ^ 2 ≤ 1 := by nlinarith [sq_nonneg zh]
  have b : 2 * (zj * zk) ≤ 1 := by nlinarith [sq_nonneg (zj - zk)]
  have c : zh ^ 2 ≤ zh := by nlinarith
  have d := mul_le_mul_of_nonneg_left b hh.le
  have e : zh * (2 * (zj * zk)) = 2 * zh * zj * zk := by ring
  linarith

theorem scaledPole0_apply (p : Params) (X : Vec 4) :
    ⟪p.scaledPole 0, X⟫ = Lens.la p * X 0 + p.H * X 1 := by
  rw [Lens.inner4]
  show Lens.la p * X 0 + p.H * X 1 + 0 * X 2 + 0 * X 3 = _
  ring

theorem scaledPole1_apply (p : Params) (X : Vec 4) :
    ⟪p.scaledPole 1, X⟫ = Lens.lb p * X 0 - p.H * X 1 := by
  rw [Lens.inner4]
  show Lens.lb p * X 0 + -p.H * X 1 + 0 * X 2 + 0 * X 3 = _
  ring

theorem inner_pole (p : Params) (i : Fin 5) (X : Vec 4) :
    ⟪p.pole i, X⟫ = ‖p.scaledPole i‖⁻¹ * ⟪p.scaledPole i, X⟫ := by
  unfold Params.pole
  rw [real_inner_smul_left]

section Interior

variable {p : Params} (hp : p.Admissible) (ht : 63 / 64 ≤ p.t)
include hp ht

/-- The horizontal scaled pole against `X`, on the interior branch. -/
theorem inner_vh (h : Fin 3) (X : Vec 4) :
    ⟪p.scaledPole (hw h), X⟫ = -X 0 + (p.n₁ h * X 2 + p.n₂ h * X 3) / (p.s * p.z h) := by
  rw [Lens.scaledPole_hw, FamilyFacts.inner_horizPole, Lens.αH0 hp ht]
  ring

/-- A fitting ball has `r ≤ π/2`. -/
theorem fits_r_le {e : Signs 5} {X : Vec 4} {r : ℝ} (hF : Fits p.pole p.width e X r) : r ≤ π / 2 := by
  have hF0 := hF.2 0
  simp only [SphericalZones.L] at hF0
  linarith [angle_nonneg X (oriented p.pole e 0), Lens.width_nonneg hp ht 0]

/-- A horizontal wall of a fitting ball, in the plane coordinates:
`C + η/(s z) ≤ ε (-X₀ + (n · X)/(s z))` for the wall's sign `ε`. -/
theorem horiz_wall {e : Signs 5} {X : Vec 4} {r : ℝ} (hF : Fits p.pole p.width e X r) (hr : 0 ≤ r)
    (h : Fin 3) :
    cos r + sin r / (p.s * p.z h) ≤
      (if e (hw h) then 1 else -1) * (-X 0 + (p.n₁ h * X 2 + p.n₂ h * X 3) / (p.s * p.z h)) := by
  have hN := Lens.norm_vh_pos hp ht h
  have ho : ‖oriented p.pole e (hw h)‖ = 1 := by
    unfold oriented; split_ifs <;> simp [Lens.pole_unit hp ht]
  have hi := fits_inner hF (hw h) ho (Lens.width_nonneg hp ht _) hr
  obtain ⟨cosj, sinj⟩ := width_cos_sin hp ht h
  rw [sin_add, cosj, sinj] at hi
  have hlhs : 1 / ‖p.scaledPole (hw h)‖ * cos r + 1 / (p.s * p.z h) / ‖p.scaledPole (hw h)‖ * sin r =
      (cos r + sin r / (p.s * p.z h)) / ‖p.scaledPole (hw h)‖ := by ring
  have hrhs : ⟪oriented p.pole e (hw h), X⟫ = (if e (hw h) then 1 else -1) *
      (-X 0 + (p.n₁ h * X 2 + p.n₂ h * X 3) / (p.s * p.z h)) / ‖p.scaledPole (hw h)‖ := by
    unfold oriented
    split_ifs
    · rw [inner_pole, inner_vh hp ht]; ring
    · rw [inner_neg_left, inner_pole, inner_vh hp ht]; ring
  rw [hlhs, hrhs, div_le_div_iff_of_pos_right hN] at hi
  exact hi

/-- A negative horizontal wall: `n_j · X ≤ s z_j (X₀ - cos r) - sin r`. -/
theorem neg_wall {e : Signs 5} {X : Vec 4} {r : ℝ} (hF : Fits p.pole p.width e X r) (hr : 0 ≤ r)
    (j : Fin 3) (he : e (hw j) = false) :
    p.n₁ j * X 2 + p.n₂ j * X 3 ≤ p.s * p.z j * (X 0 - cos r) - sin r := by
  have wj := horiz_wall hp ht hF hr j
  rw [he] at wj
  simp only [Bool.false_eq_true, ↓reduceIte] at wj
  have hsj := Lens.sz_pos hp ht j
  have := mul_le_mul_of_nonneg_left wj hsj.le
  have e1 : p.s * p.z j * (cos r + sin r / (p.s * p.z j)) = p.s * p.z j * cos r + sin r := by
    rw [mul_add, mul_div_cancel₀ _ hsj.ne']
  have e2 : p.s * p.z j * (-1 * (-X 0 + (p.n₁ j * X 2 + p.n₂ j * X 3) / (p.s * p.z j))) =
      p.s * p.z j * X 0 - (p.n₁ j * X 2 + p.n₂ j * X 3) := by
    rw [show -1 * (-X 0 + (p.n₁ j * X 2 + p.n₂ j * X 3) / (p.s * p.z j)) =
        X 0 - (p.n₁ j * X 2 + p.n₂ j * X 3) / (p.s * p.z j) by ring, mul_sub,
      mul_div_cancel₀ _ hsj.ne']
  linarith

/-- A positive horizontal wall: `s z_k (X₀ + cos r) + sin r ≤ n_k · X`. -/
theorem pos_wall {e : Signs 5} {X : Vec 4} {r : ℝ} (hF : Fits p.pole p.width e X r) (hr : 0 ≤ r)
    (k : Fin 3) (he : e (hw k) = true) :
    p.s * p.z k * (X 0 + cos r) + sin r ≤ p.n₁ k * X 2 + p.n₂ k * X 3 := by
  have wk := horiz_wall hp ht hF hr k
  rw [he] at wk
  simp only [↓reduceIte, one_mul] at wk
  have hsk := Lens.sz_pos hp ht k
  have := mul_le_mul_of_nonneg_left wk hsk.le
  have e1 : p.s * p.z k * (cos r + sin r / (p.s * p.z k)) = p.s * p.z k * cos r + sin r := by
    rw [mul_add, mul_div_cancel₀ _ hsk.ne']
  have e2 : p.s * p.z k * (-X 0 + (p.n₁ k * X 2 + p.n₂ k * X 3) / (p.s * p.z k)) =
      -(p.s * p.z k * X 0) + (p.n₁ k * X 2 + p.n₂ k * X 3) := by
    rw [mul_add, mul_div_cancel₀ _ hsk.ne']
    ring
  linarith

/-- The two distinguished walls, both positive: `sin r ≤ X₀`. -/
theorem dist_walls {e : Signs 5} {X : Vec 4} {r : ℝ} (hF : Fits p.pole p.width e X r) (hr : 0 < r)
    (he0 : e 0 = true) (he1 : e 1 = true) : sin r ≤ X 0 := by
  have hβ0 := Lens.width_nonneg hp ht 0
  have hβ1 := Lens.width_nonneg hp ht 1
  have hη : 0 < sin r := sin_pos_of_pos_of_lt_pi hr (by linarith [fits_r_le hp ht hF, pi_pos])
  have o0 : oriented p.pole e 0 = p.pole 0 := by unfold oriented; rw [he0]; rfl
  have o1 : oriented p.pole e 1 = p.pole 1 := by unfold oriented; rw [he1]; rfl
  have i0 := fits_inner hF 0 (by rw [o0]; exact Lens.pole_unit hp ht 0) hβ0 hr.le
  have i1 := fits_inner hF 1 (by rw [o1]; exact Lens.pole_unit hp ht 1) hβ1 hr.le
  rw [o0, inner_pole, scaledPole0_apply] at i0
  rw [o1, inner_pole, scaledPole1_apply] at i1
  have hF0 := hF.2 0
  have hF1 := hF.2 1
  simp only [SphericalZones.L] at hF0 hF1
  rw [o0] at hF0
  rw [o1] at hF1
  have s0 : sin r ≤ sin (p.width 0 + r) :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos])
      (by linarith [angle_nonneg X (p.pole 0)]) (by linarith)
  have s1 : sin r ≤ sin (p.width 1 + r) :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos])
      (by linarith [angle_nonneg X (p.pole 1)]) (by linarith)
  have hN0 := Lens.norm_v0_pos hp ht
  have hN1 := Lens.norm_v1_pos hp ht
  have tl := Lens.t_lt_one hp ht
  have la0 : 0 < Lens.la p := by
    have := Lens.la_ge hp ht
    nlinarith
  have lb0 : 0 < Lens.lb p := by
    have := Lens.lb_ge hp ht
    nlinarith
  have hNa : Lens.la p ≤ ‖p.scaledPole 0‖ := by
    have := Lens.normsq_v0 p
    exact (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg p.H]) (norm_nonneg _)).2
  have hNb : Lens.lb p ≤ ‖p.scaledPole 1‖ := by
    have := Lens.normsq_v1 p
    exact (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg p.H]) (norm_nonneg _)).2
  have j0 : ‖p.scaledPole 0‖ * sin r ≤ Lens.la p * X 0 + p.H * X 1 := by
    have := le_trans s0 i0
    rw [inv_mul_eq_div, le_div_iff₀ hN0] at this
    linarith
  have j1 : ‖p.scaledPole 1‖ * sin r ≤ Lens.lb p * X 0 - p.H * X 1 := by
    have := le_trans s1 i1
    rw [inv_mul_eq_div, le_div_iff₀ hN1] at this
    linarith
  have a1 := mul_le_mul_of_nonneg_right hNa hη.le
  have a2 := mul_le_mul_of_nonneg_right hNb hη.le
  have hsum : (Lens.la p + Lens.lb p) * sin r ≤ (Lens.la p + Lens.lb p) * X 0 := by linarith
  exact le_of_mul_le_mul_left hsum (by linarith)

/-- **The k-cell bound.** A ball of radius `r > 0` in the cell positive on `k` has
`sin² r ≤ (1 - t) + 4 z_h + 2 max 0 (z_j² - z_k²)`. -/
theorem kcell_sin_sq {h j k : Fin 3} (hhj : h ≠ j) (hjk : j ≠ k) (hhk : h ≠ k) {X : Vec 4} {r : ℝ}
    (hr : 0 < r) (hF : Fits p.pole p.width (onlyPos k) X r) :
    sin r ^ 2 ≤ (1 - p.t) + 4 * p.z h + 2 * max 0 (p.z j ^ 2 - p.z k ^ 2) := by
  have hrπ := fits_r_le hp ht hF
  have hη : 0 < sin r := sin_pos_of_pos_of_lt_pi hr (by linarith [pi_pos])
  have hC : 0 ≤ cos r := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [pi_pos]) hrπ
  have hc := dist_walls hp ht hF hr (by unfold onlyPos; simp) (by unfold onlyPos; simp)
  have hyb := neg_wall hp ht hF hr.le j (by rw [onlyPos_hw]; exact decide_eq_false hjk)
  have hwb := pos_wall hp ht hF hr.le k (by rw [onlyPos_hw]; exact decide_eq_true rfl)
  have hjj : p.n₁ j ^ 2 + p.n₂ j ^ 2 = 1 := by
    have := Lens.nd_self p j; unfold Lens.nd at this; linarith
  have hkk : p.n₁ k ^ 2 + p.n₂ k ^ 2 = 1 := by
    have := Lens.nd_self p k; unfold Lens.nd at this; linarith
  have hjk' : p.n₁ j * p.n₁ k + p.n₂ j * p.n₂ k = -p.z h := by
    have := nd_eq p hp.A_sum hhj hjk hhk; unfold Lens.nd at this; exact this
  have hgram := gram2 (x := X 2) (y := X 3) hjj hkk hjk'
  have hyq := cs2 (x := X 2) (y := X 3) hjj
  have hwq := cs2 (x := X 2) (y := X 3) hkk
  have hnorm : X 0 ^ 2 + (X 2 ^ 2 + X 3 ^ 2) ≤ 1 := by
    have := Lens.normsq4 X
    rw [hF.1] at this
    nlinarith [sq_nonneg (X 1)]
  have htri : p.z h ^ 2 + p.z j ^ 2 + p.z k ^ 2 + 2 * p.z h * p.z j * p.z k = 1 := by
    have a := Lens.z_tri p hp.A_sum
    have b := perm3_sum hhj hjk hhk (fun i => p.z i ^ 2)
    have c := perm3_prod hhj hjk hhk p.z
    linear_combination a + b + 2 * c
  have hjkz := z_pair_bound htri (Lens.z_pos hp ht h) (Lens.z_pos hp ht j) (Lens.z_pos hp ht k)
    (Lens.z_le_one hp ht h)
  have hs2 := Lens.s_sq hp ht
  exact kcell_algebra hnorm (hη.le.trans hc) hη hC (cos_sq_add_sin_sq r) hyb hwb
    (Lens.sz_pos hp ht j) (Lens.sz_pos hp ht k) (by rw [mul_pow, hs2]) (by rw [mul_pow, hs2])
    hgram hyq hwq (Lens.z_pos hp ht h).le (Lens.z_le_one hp ht h) hjkz (by linarith)
    (Lens.t_lt_one hp ht).le

/-- **The k-cell radius.** `radius (onlyPos k) ≤ arcsin √((1 - t) + 4 z_h + 2 max 0 (z_j² - z_k²))`. -/
theorem kcell_radius {h j k : Fin 3} (hhj : h ≠ j) (hjk : j ≠ k) (hhk : h ≠ k) :
    radius p.pole p.width (onlyPos k) ≤
      arcsin √((1 - p.t) + 4 * p.z h + 2 * max 0 (p.z j ^ 2 - p.z k ^ 2)) := by
  refine radius_le_of (arcsin_nonneg.2 (Real.sqrt_nonneg _)) fun X r hr hF => ?_
  have hb := kcell_sin_sq hp ht hhj hjk hhk hr hF
  have hrπ := fits_r_le hp ht hF
  have hη : 0 ≤ sin r := sin_nonneg_of_nonneg_of_le_pi hr.le (by linarith [pi_pos])
  have hs : sin r ≤ √((1 - p.t) + 4 * p.z h + 2 * max 0 (p.z j ^ 2 - p.z k ^ 2)) := by
    rw [← Real.sqrt_sq hη]
    exact Real.sqrt_le_sqrt hb
  calc r = arcsin (sin r) := (arcsin_sin (by linarith [pi_pos]) hrπ).symm
    _ ≤ _ := arcsin_le_arcsin hs

end Interior

end FiveZones.Coverage.Seq
