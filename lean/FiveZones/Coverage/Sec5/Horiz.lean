/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Lens.Numeric
public import FiveZones.Lens.Setup
public import FiveZones.Collar.Poles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Section 5.2: the horizontal walls `h, j, k` in order of increasing cosine

For any labelling `{h, j, k} = {0, 1, 2}` with `z_h ≤ z_j ≤ z_k`, the standing real hypotheses
`Lens.Base s x V z D` hold with `(x, V, z) = (z_j, z_k, z_h)` and `D = √((1 + t)(1 - z_h²))`, and
the angle `d` between the unit poles `u_j, u_k` has `cos d = (t x V - z)/(d_j d_k)`,
`d_i = √(1 + t z_i²)`. -/

@[expose] public section
noncomputable section
namespace FiveZones.Coverage.Sec5

open Real Set SphericalZones InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

/-- The six labelings of the triangle. -/
theorem perm3 : ∀ h j k : Fin 3, h ≠ j → j ≠ k → h ≠ k →
    (h = 0 ∧ j = 1 ∧ k = 2) ∨ (h = 0 ∧ j = 2 ∧ k = 1) ∨ (h = 1 ∧ j = 0 ∧ k = 2) ∨
      (h = 1 ∧ j = 2 ∧ k = 0) ∨ (h = 2 ∧ j = 0 ∧ k = 1) ∨ (h = 2 ∧ j = 1 ∧ k = 0) := by
  decide

/-- `n_j · n_k = -z_h` for `{h, j, k} = {0, 1, 2}`. -/
theorem nd_eq (p : Params) (hsum : p.A 0 + p.A 1 + p.A 2 = π) {h j k : Fin 3} (hhj : h ≠ j)
    (hjk : j ≠ k) (hhk : h ≠ k) : p.n₁ j * p.n₁ k + p.n₂ j * p.n₂ k = -p.z h := by
  have symm (a b : Fin 3) : Lens.nd p a b = Lens.nd p b a := by unfold Lens.nd; ring
  have e10 := Lens.nd_10 p
  have e01 := Lens.nd_01 p
  have e20 := Lens.nd_20 p
  have e21 := Lens.nd_21 p hsum
  have e02 : Lens.nd p 0 2 = -p.z 1 := by rw [symm]; exact e20
  have e12 : Lens.nd p 1 2 = -p.z 0 := by rw [symm]; exact e21
  show Lens.nd p j k = -p.z h
  rcases perm3 h j k hhj hjk hhk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact e12
  · exact e21
  · exact e02
  · exact e20
  · exact e01
  · exact e10

section Family

variable {p : Params} (hp : p.Admissible) (ht : 63 / 64 ≤ p.t)
include hp ht

omit ht in
/-- The triangle identity in the order `(V, x, z) = (z_k, z_j, z_h)`. -/
theorem tri_hjk {h j k : Fin 3} (hhj : h ≠ j) (hhk : h ≠ k) (hjk : j ≠ k) :
    p.z k ^ 2 + p.z j ^ 2 + p.z h ^ 2 + 2 * p.z j * p.z k * p.z h = 1 := by
  have t := Lens.z_tri p hp.A_sum
  rcases perm3 h j k hhj hjk hhk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> linear_combination t

/-- The standing hypotheses of Sections 5.3-5.4 for the walls `h, j, k`. -/
theorem base_of {h j k : Fin 3} (hhj : h ≠ j) (hhk : h ≠ k) (hjk : j ≠ k)
    (hzhj : p.z h ≤ p.z j) (hzjk : p.z j ≤ p.z k) :
    Lens.Base p.s (p.z j) (p.z k) (p.z h) (√((1 + p.t) * (1 - p.z h ^ 2))) := by
  have hs2 := Lens.s_sq hp ht
  have htri := tri_hjk hp hhj hhk hjk
  have hzh := Lens.z_pos hp ht h
  have hzj := Lens.z_pos hp ht j
  have hzk := Lens.z_pos hp ht k
  have hz1 : p.z h ^ 2 < 1 := by
    have := mul_pos (mul_pos hzj hzk) hzh
    have := pow_pos hzk 2
    have := pow_pos hzj 2
    linarith
  have hX : 0 < (1 + p.t) * (1 - p.z h ^ 2) := mul_pos (by linarith [hp.t_pos]) (by linarith)
  refine ⟨Lens.s_ge hp ht, Lens.s_lt hp ht, ?_, hzh, hzhj, hzjk, Lens.z_le_one hp ht k, htri,
    Real.sqrt_pos.mpr hX, ?_⟩
  · rw [hs2]; exact ht
  · rw [Real.sq_sqrt hX.le, hs2]

/-- `cos d = (t z_j z_k - z_h)/(d_j d_k)` for the angle `d` between the unit poles `u_j, u_k`. -/
theorem cos_angle_poles {h j k : Fin 3} (hhj : h ≠ j) (hhk : h ≠ k) (hjk : j ≠ k) :
    cos (angle (p.pole (hw j)) (p.pole (hw k))) =
      (p.s ^ 2 * p.z j * p.z k - p.z h) /
        (√(1 + (p.s * p.z j) ^ 2) * √(1 + (p.s * p.z k) ^ 2)) := by
  have hnd := nd_eq p hp.A_sum hhj hjk hhk
  have hsj := Lens.sz_pos hp ht j
  have hsk := Lens.sz_pos hp ht k
  have hsj' := hsj.ne'
  have hsk' := hsk.ne'
  have hs0 := (Lens.s_pos hp ht).ne'
  have hzj0 := (Lens.z_pos hp ht j).ne'
  have hzk0 := (Lens.z_pos hp ht k).ne'
  have hdj : 0 < √(1 + (p.s * p.z j) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hdk : 0 < √(1 + (p.s * p.z k) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hdj' := hdj.ne'
  have hdk' := hdk.ne'
  have key : p.n₁ j / (p.s * p.z j) * (p.n₁ k / (p.s * p.z k)) +
      p.n₂ j / (p.s * p.z j) * (p.n₂ k / (p.s * p.z k)) =
        -p.z h / (p.s * p.z j * (p.s * p.z k)) := by
    rw [div_mul_div_comm, div_mul_div_comm, ← add_div, hnd]
  have hv : ⟪p.horizPole j, p.horizPole k⟫ = 1 + -p.z h / (p.s * p.z j * (p.s * p.z k)) := by
    rw [Collar.horizPole_eq p hp ht j, Collar.horizPole_eq p hp ht k, Collar.inner4, ← key]
    ring
  rw [cos_angle, Lens.pole_unit hp ht, Lens.pole_unit hp ht, mul_one, div_one, Params.pole,
    Params.pole, real_inner_smul_left, real_inner_smul_right, Collar.scaledPole_hw,
    Collar.scaledPole_hw, hv, Collar.norm_horizPole p hp ht j, Collar.norm_horizPole p hp ht k]
  field_simp
  ring

end Family

end FiveZones.Coverage.Sec5
