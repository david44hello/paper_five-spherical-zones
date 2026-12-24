/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Class.Endpoint
public import FiveZones.Family
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases

/-! # Three parallel triangles (Section 2.1)

In the canonical frame of Lemma 2.1 (walls `0, 1` distinguished, horizontal walls `2, 3, 4`), the nine
tangent signs `B_h`, `C_{0h}`, `C_{1h}` have unit witnesses `X_h`, `Y_h`, `Z_h` with distinguished
readings `(1,1)`, `(-1,1)`, `(1,-1)` and reading one on the horizontal walls other than `h`. With
`S_X = ∑ p_h X_h` etc. we put `m₁ = (S_X - S_Y)/(2P)`, `m₂ = (S_X - S_Z)/(2P)` (readings `(1,0,-p₀/P)`,
`(0,1,-p₁/P)`) and `D_h = (X_h - S_X/P)/ρ_X`. Then
`X_h = m₁ + m₂ + ρ_X D_h`, `Y_h = -m₁ + m₂ + ρ_Y D_h`, `Z_h = m₁ - m₂ + ρ_Z D_h`, and the nine unit norms
force `⟪m_i, D_h⟫ = 0`, `|D_h|² = t` for one `t`, `p₀ = p₁ (= α P)`, `|m₁+m₂|² + (1+2α)² t = 1`,
`|m₂-m₁|² + t = 1` and `⟪m₁, m₂⟫ = -α(1+α)t`. -/

@[expose] public section
noncomputable section
namespace FiveZones.Class

open Real Set SphericalZones FiveZones
open scoped RealInnerProductSpace BigOperators

variable {d : ℕ} {u : Fin 5 → Vec d} {β : Fin 5 → ℝ} {p : Fin 5 → ℝ}

/-- The canonical frame of Lemma 2.1. -/
structure Canon (u : Fin 5 → Vec d) (β : Fin 5 → ℝ) (p : Fin 5 → ℝ) : Prop where
  hs : ∀ i, 0 < sin (β i)
  hp : ∀ i, 0 < p i
  dep : ∑ i, p i • scaled u β i = 0
  absent : ∀ f, Absent u β f ↔ CA f
  live : ∀ f, Live u β f ↔ CL f

/-- What the sections give. `D h` is the reference vertex of horizontal wall `h + 2`. -/
structure SecData (u : Fin 5 → Vec d) (β : Fin 5 → ℝ) (p : Fin 5 → ℝ)
    (m1 m2 : Vec d) (D : Fin 3 → Vec d) (t : ℝ) : Prop where
  m1_mem : m1 ∈ Submodule.span ℝ (Set.range u)
  m2_mem : m2 ∈ Submodule.span ℝ (Set.range u)
  D_mem : ∀ h, D h ∈ Submodule.span ℝ (Set.range u)
  p01 : p 0 = p 1
  rd_m1 : rd u β 0 m1 = 1 ∧ rd u β 1 m1 = 0 ∧ ∀ l : Fin 3, rd u β (hw l) m1 = -(p 0 / (p 2 + p 3 + p 4))
  rd_m2 : rd u β 0 m2 = 0 ∧ rd u β 1 m2 = 1 ∧ ∀ l : Fin 3, rd u β (hw l) m2 = -(p 1 / (p 2 + p 3 + p 4))
  rd_D : ∀ h, rd u β 0 (D h) = 0 ∧ rd u β 1 (D h) = 0 ∧ ∀ l, l ≠ h → rd u β (hw l) (D h) = 1
  sumD : ∑ h, p (hw h) • D h = 0
  orth : ∀ h, ⟪m1, D h⟫ = 0 ∧ ⟪m2, D h⟫ = 0
  normD : ∀ h, ⟪D h, D h⟫ = t
  t_pos : 0 < t
  t_lt : t < 1
  sec11 : ⟪m1 + m2, m1 + m2⟫ + (1 + 2 * (p 0 / (p 2 + p 3 + p 4))) ^ 2 * t = 1
  secmp : ⟪m2 - m1, m2 - m1⟫ + t = 1
  cross : ⟪m1, m2⟫ = -(p 0 / (p 2 + p 3 + p 4)) * (1 + p 0 / (p 2 + p 3 + p 4)) * t
  D_ne : ∀ h l, h ≠ l → D h ≠ D l

/-- A statement about the three horizontal walls, one by one. -/
theorem fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i, P i := by
  intro i; fin_cases i
  exacts [h0, h1, h2]

theorem inner_add_smul_self (a D : Vec d) (c : ℝ) :
    ⟪a + c • D, a + c • D⟫ = ⟪a, a⟫ + 2 * c * ⟪a, D⟫ + c ^ 2 * ⟪D, D⟫ := by
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm a D]
  ring

/-- **Section 2.1.** -/
theorem sections (hc : Canon u β p) :
    ∃ m1 m2 : Vec d, ∃ D : Fin 3 → Vec d, ∃ t : ℝ, SecData u β p m1 m2 D t := by
  have hs := hc.hs
  have hs0 : ∀ i, sin (β i) ≠ 0 := fun i => (hs i).ne'
  have hp := hc.hp
  have hdep := hc.dep
  -- the nine witnesses
  obtain ⟨X2, hX2w, hX2s, hX2⟩ := witness_of hs hc.absent hc.live (minusOn {2}) 2 (by decide)
    (by decide) (by decide)
  obtain ⟨X3, hX3w, hX3s, hX3⟩ := witness_of hs hc.absent hc.live (minusOn {3}) 3 (by decide)
    (by decide) (by decide)
  obtain ⟨X4, hX4w, hX4s, hX4⟩ := witness_of hs hc.absent hc.live (minusOn {4}) 4 (by decide)
    (by decide) (by decide)
  obtain ⟨Y2, hY2w, hY2s, hY2⟩ := witness_of hs hc.absent hc.live (minusOn {0, 2}) 2 (by decide)
    (by decide) (by decide)
  obtain ⟨Y3, hY3w, hY3s, hY3⟩ := witness_of hs hc.absent hc.live (minusOn {0, 3}) 3 (by decide)
    (by decide) (by decide)
  obtain ⟨Y4, hY4w, hY4s, hY4⟩ := witness_of hs hc.absent hc.live (minusOn {0, 4}) 4 (by decide)
    (by decide) (by decide)
  obtain ⟨Z2, hZ2w, hZ2s, hZ2⟩ := witness_of hs hc.absent hc.live (minusOn {1, 2}) 2 (by decide)
    (by decide) (by decide)
  obtain ⟨Z3, hZ3w, hZ3s, hZ3⟩ := witness_of hs hc.absent hc.live (minusOn {1, 3}) 3 (by decide)
    (by decide) (by decide)
  obtain ⟨Z4, hZ4w, hZ4s, hZ4⟩ := witness_of hs hc.absent hc.live (minusOn {1, 4}) 4 (by decide)
    (by decide) (by decide)
  -- their known readings
  have x20 : rd u β 0 X2 = 1 := by simpa [minusOn] using hX2 0 (by decide)
  have x21 : rd u β 1 X2 = 1 := by simpa [minusOn] using hX2 1 (by decide)
  have x23 : rd u β 3 X2 = 1 := by simpa [minusOn] using hX2 3 (by decide)
  have x24 : rd u β 4 X2 = 1 := by simpa [minusOn] using hX2 4 (by decide)
  have x30 : rd u β 0 X3 = 1 := by simpa [minusOn] using hX3 0 (by decide)
  have x31 : rd u β 1 X3 = 1 := by simpa [minusOn] using hX3 1 (by decide)
  have x32 : rd u β 2 X3 = 1 := by simpa [minusOn] using hX3 2 (by decide)
  have x34 : rd u β 4 X3 = 1 := by simpa [minusOn] using hX3 4 (by decide)
  have x40 : rd u β 0 X4 = 1 := by simpa [minusOn] using hX4 0 (by decide)
  have x41 : rd u β 1 X4 = 1 := by simpa [minusOn] using hX4 1 (by decide)
  have x42 : rd u β 2 X4 = 1 := by simpa [minusOn] using hX4 2 (by decide)
  have x43 : rd u β 3 X4 = 1 := by simpa [minusOn] using hX4 3 (by decide)
  have y20 : rd u β 0 Y2 = -1 := by simpa [minusOn] using hY2 0 (by decide)
  have y21 : rd u β 1 Y2 = 1 := by simpa [minusOn] using hY2 1 (by decide)
  have y23 : rd u β 3 Y2 = 1 := by simpa [minusOn] using hY2 3 (by decide)
  have y24 : rd u β 4 Y2 = 1 := by simpa [minusOn] using hY2 4 (by decide)
  have y30 : rd u β 0 Y3 = -1 := by simpa [minusOn] using hY3 0 (by decide)
  have y31 : rd u β 1 Y3 = 1 := by simpa [minusOn] using hY3 1 (by decide)
  have y32 : rd u β 2 Y3 = 1 := by simpa [minusOn] using hY3 2 (by decide)
  have y34 : rd u β 4 Y3 = 1 := by simpa [minusOn] using hY3 4 (by decide)
  have y40 : rd u β 0 Y4 = -1 := by simpa [minusOn] using hY4 0 (by decide)
  have y41 : rd u β 1 Y4 = 1 := by simpa [minusOn] using hY4 1 (by decide)
  have y42 : rd u β 2 Y4 = 1 := by simpa [minusOn] using hY4 2 (by decide)
  have y43 : rd u β 3 Y4 = 1 := by simpa [minusOn] using hY4 3 (by decide)
  have z20 : rd u β 0 Z2 = 1 := by simpa [minusOn] using hZ2 0 (by decide)
  have z21 : rd u β 1 Z2 = -1 := by simpa [minusOn] using hZ2 1 (by decide)
  have z23 : rd u β 3 Z2 = 1 := by simpa [minusOn] using hZ2 3 (by decide)
  have z24 : rd u β 4 Z2 = 1 := by simpa [minusOn] using hZ2 4 (by decide)
  have z30 : rd u β 0 Z3 = 1 := by simpa [minusOn] using hZ3 0 (by decide)
  have z31 : rd u β 1 Z3 = -1 := by simpa [minusOn] using hZ3 1 (by decide)
  have z32 : rd u β 2 Z3 = 1 := by simpa [minusOn] using hZ3 2 (by decide)
  have z34 : rd u β 4 Z3 = 1 := by simpa [minusOn] using hZ3 4 (by decide)
  have z40 : rd u β 0 Z4 = 1 := by simpa [minusOn] using hZ4 0 (by decide)
  have z41 : rd u β 1 Z4 = -1 := by simpa [minusOn] using hZ4 1 (by decide)
  have z42 : rd u β 2 Z4 = 1 := by simpa [minusOn] using hZ4 2 (by decide)
  have z43 : rd u β 3 Z4 = 1 := by simpa [minusOn] using hZ4 3 (by decide)
  -- the dependence fixes the remaining reading of each witness
  have dep5 (x : Vec d) := rd_dep hdep x
  simp only [Fin.sum_univ_five] at dep5
  have dX2 := dep5 X2; have dX3 := dep5 X3; have dX4 := dep5 X4
  have dY2 := dep5 Y2; have dY3 := dep5 Y3; have dY4 := dep5 Y4
  have dZ2 := dep5 Z2; have dZ3 := dep5 Z3; have dZ4 := dep5 Z4
  rw [x20, x21, x23, x24] at dX2; rw [x30, x31, x32, x34] at dX3; rw [x40, x41, x42, x43] at dX4
  rw [y20, y21, y23, y24] at dY2; rw [y30, y31, y32, y34] at dY3; rw [y40, y41, y42, y43] at dY4
  rw [z20, z21, z23, z24] at dZ2; rw [z30, z31, z32, z34] at dZ3; rw [z40, z41, z42, z43] at dZ4
  -- weighted sums of each section
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = p 2 + p 3 + p 4 := ⟨_, rfl⟩
  have hPpos : 0 < P := by rw [hP]; linarith [hp 2, hp 3, hp 4]
  have hP0 : P ≠ 0 := hPpos.ne'
  obtain ⟨SX, hSX⟩ : ∃ S : Vec d, S = p 2 • X2 + p 3 • X3 + p 4 • X4 := ⟨_, rfl⟩
  obtain ⟨SY, hSY⟩ : ∃ S : Vec d, S = p 2 • Y2 + p 3 • Y3 + p 4 • Y4 := ⟨_, rfl⟩
  obtain ⟨SZ, hSZ⟩ : ∃ S : Vec d, S = p 2 • Z2 + p 3 • Z3 + p 4 • Z4 := ⟨_, rfl⟩
  have rS (S X2' X3' X4' : Vec d) (h : S = p 2 • X2' + p 3 • X3' + p 4 • X4') (i : Fin 5) :
      rd u β i S = p 2 * rd u β i X2' + p 3 * rd u β i X3' + p 4 * rd u β i X4' := by
    rw [h, rd_add, rd_add, rd_smul, rd_smul, rd_smul]
  have sX0 : rd u β 0 SX = P := by rw [rS _ _ _ _ hSX, x20, x30, x40, hP]; ring
  have sX1 : rd u β 1 SX = P := by rw [rS _ _ _ _ hSX, x21, x31, x41, hP]; ring
  have sX2 : rd u β 2 SX = -(p 0 + p 1) := by rw [rS _ _ _ _ hSX, x32, x42]; linarith
  have sX3 : rd u β 3 SX = -(p 0 + p 1) := by rw [rS _ _ _ _ hSX, x23, x43]; linarith
  have sX4 : rd u β 4 SX = -(p 0 + p 1) := by rw [rS _ _ _ _ hSX, x24, x34]; linarith
  have sY0 : rd u β 0 SY = -P := by rw [rS _ _ _ _ hSY, y20, y30, y40, hP]; ring
  have sY1 : rd u β 1 SY = P := by rw [rS _ _ _ _ hSY, y21, y31, y41, hP]; ring
  have sY2 : rd u β 2 SY = p 0 - p 1 := by rw [rS _ _ _ _ hSY, y32, y42]; linarith
  have sY3 : rd u β 3 SY = p 0 - p 1 := by rw [rS _ _ _ _ hSY, y23, y43]; linarith
  have sY4 : rd u β 4 SY = p 0 - p 1 := by rw [rS _ _ _ _ hSY, y24, y34]; linarith
  have sZ0 : rd u β 0 SZ = P := by rw [rS _ _ _ _ hSZ, z20, z30, z40, hP]; ring
  have sZ1 : rd u β 1 SZ = -P := by rw [rS _ _ _ _ hSZ, z21, z31, z41, hP]; ring
  have sZ2 : rd u β 2 SZ = p 1 - p 0 := by rw [rS _ _ _ _ hSZ, z32, z42]; linarith
  have sZ3 : rd u β 3 SZ = p 1 - p 0 := by rw [rS _ _ _ _ hSZ, z23, z43]; linarith
  have sZ4 : rd u β 4 SZ = p 1 - p 0 := by rw [rS _ _ _ _ hSZ, z24, z34]; linarith
  -- membership in the pole span
  set W := Submodule.span ℝ (Set.range u) with hW
  have memS (S X2' X3' X4' : Vec d) (h : S = p 2 • X2' + p 3 • X3' + p 4 • X4') (h2 : X2' ∈ W)
      (h3 : X3' ∈ W) (h4 : X4' ∈ W) : S ∈ W := by
    rw [h]
    exact W.add_mem (W.add_mem (W.smul_mem _ h2) (W.smul_mem _ h3)) (W.smul_mem _ h4)
  have hSXs := memS _ _ _ _ hSX hX2s hX3s hX4s
  have hSYs := memS _ _ _ _ hSY hY2s hY3s hY4s
  have hSZs := memS _ _ _ _ hSZ hZ2s hZ3s hZ4s
  -- the centres and the reference vertices
  obtain ⟨m1, hm1⟩ : ∃ m : Vec d, m = (2 * P)⁻¹ • (SX - SY) := ⟨_, rfl⟩
  obtain ⟨m2, hm2⟩ : ∃ m : Vec d, m = (2 * P)⁻¹ • (SX - SZ) := ⟨_, rfl⟩
  have hm1s : m1 ∈ W := by rw [hm1]; exact W.smul_mem _ (W.sub_mem hSXs hSYs)
  have hm2s : m2 ∈ W := by rw [hm2]; exact W.smul_mem _ (W.sub_mem hSXs hSZs)
  have rm (S T : Vec d) (m : Vec d) (h : m = (2 * P)⁻¹ • (S - T)) (i : Fin 5) :
      rd u β i m = (rd u β i S - rd u β i T) / (2 * P) := by
    rw [h, rd_smul, rd_sub, inv_mul_eq_div]
  have m10 : rd u β 0 m1 = 1 := by rw [rm _ _ _ hm1, sX0, sY0]; field_simp; ring
  have m11 : rd u β 1 m1 = 0 := by rw [rm _ _ _ hm1, sX1, sY1]; ring
  have m20 : rd u β 0 m2 = 0 := by rw [rm _ _ _ hm2, sX0, sZ0]; ring
  have m21 : rd u β 1 m2 = 1 := by rw [rm _ _ _ hm2, sX1, sZ1]; field_simp; ring
  have m12 : rd u β 2 m1 = -(p 0 / P) := by rw [rm _ _ _ hm1, sX2, sY2]; field_simp; ring
  have m13 : rd u β 3 m1 = -(p 0 / P) := by rw [rm _ _ _ hm1, sX3, sY3]; field_simp; ring
  have m14 : rd u β 4 m1 = -(p 0 / P) := by rw [rm _ _ _ hm1, sX4, sY4]; field_simp; ring
  have m22 : rd u β 2 m2 = -(p 1 / P) := by rw [rm _ _ _ hm2, sX2, sZ2]; field_simp; ring
  have m23 : rd u β 3 m2 = -(p 1 / P) := by rw [rm _ _ _ hm2, sX3, sZ3]; field_simp; ring
  have m24 : rd u β 4 m2 = -(p 1 / P) := by rw [rm _ _ _ hm2, sX4, sZ4]; field_simp; ring
  -- the centre of the first section
  obtain ⟨cX, hcX⟩ : ∃ c : Vec d, c = P⁻¹ • SX := ⟨_, rfl⟩
  have hcXs : cX ∈ W := by rw [hcX]; exact W.smul_mem _ hSXs
  have rc (i : Fin 5) : rd u β i cX = rd u β i SX / P := by rw [hcX, rd_smul, inv_mul_eq_div]
  have hcm : cX = m1 + m2 := by
    refine eq_of_rd hs0 hcXs (W.add_mem hm1s hm2s) (fin5_cases ?_ ?_ ?_ ?_ ?_) <;> rw [rc, rd_add]
    · rw [sX0, m10, m20, div_self hP0]; ring
    · rw [sX1, m11, m21, div_self hP0]; ring
    · rw [sX2, m12, m22]; field_simp; ring
    · rw [sX3, m13, m23]; field_simp; ring
    · rw [sX4, m14, m24]; field_simp; ring
  -- the reference vertices
  obtain ⟨ρX, hρX⟩ : ∃ ρ : ℝ, ρ = (P + p 0 + p 1) / P := ⟨_, rfl⟩
  obtain ⟨ρY, hρY⟩ : ∃ ρ : ℝ, ρ = (P - p 0 + p 1) / P := ⟨_, rfl⟩
  obtain ⟨ρZ, hρZ⟩ : ∃ ρ : ℝ, ρ = (P + p 0 - p 1) / P := ⟨_, rfl⟩
  have hρXpos : 0 < ρX := by rw [hρX]; exact div_pos (by linarith [hp 0, hp 1]) hPpos
  have hρYZ : ρY + ρZ = 2 := by
    rw [hρY, hρZ, ← add_div, show P - p 0 + p 1 + (P + p 0 - p 1) = 2 * P by ring,
      mul_div_assoc, div_self hP0, mul_one]
  have hPq : P + p 0 + p 1 ≠ 0 := by linarith [hp 0, hp 1]
  obtain ⟨D2, hD2⟩ : ∃ D : Vec d, D = ρX⁻¹ • (X2 - cX) := ⟨_, rfl⟩
  obtain ⟨D3, hD3⟩ : ∃ D : Vec d, D = ρX⁻¹ • (X3 - cX) := ⟨_, rfl⟩
  obtain ⟨D4, hD4⟩ : ∃ D : Vec d, D = ρX⁻¹ • (X4 - cX) := ⟨_, rfl⟩
  have hDs (X D : Vec d) (hX : X ∈ W) (h : D = ρX⁻¹ • (X - cX)) : D ∈ W := by
    rw [h]; exact W.smul_mem _ (W.sub_mem hX hcXs)
  have hD2s := hDs _ _ hX2s hD2; have hD3s := hDs _ _ hX3s hD3; have hD4s := hDs _ _ hX4s hD4
  have rD (X D : Vec d) (h : D = ρX⁻¹ • (X - cX)) (i : Fin 5) :
      rd u β i D = (rd u β i X - rd u β i SX / P) / ρX := by
    rw [h, rd_smul, rd_sub, rc, inv_mul_eq_div]
  have rD0 (X D : Vec d) (h : D = ρX⁻¹ • (X - cX)) (h0 : rd u β 0 X = 1) : rd u β 0 D = 0 := by
    rw [rD _ _ h, h0, sX0, div_self hP0, sub_self, zero_div]
  have rD1 (X D : Vec d) (h : D = ρX⁻¹ • (X - cX)) (h1 : rd u β 1 X = 1) : rd u β 1 D = 0 := by
    rw [rD _ _ h, h1, sX1, div_self hP0, sub_self, zero_div]
  have rDl (X D : Vec d) (h : D = ρX⁻¹ • (X - cX)) (l : Fin 5) (hl : rd u β l X = 1)
      (hsl : rd u β l SX = -(p 0 + p 1)) : rd u β l D = 1 := by
    rw [rD _ _ h, hl, hsl, hρX]; field_simp; ring
  have hXdec (X D : Vec d) (h : D = ρX⁻¹ • (X - cX)) : X = (m1 + m2) + ρX • D := by
    rw [h, smul_smul, mul_inv_cancel₀ hρXpos.ne', one_smul, ← hcm]; abel
  have eX2 := hXdec _ _ hD2; have eX3 := hXdec _ _ hD3; have eX4 := hXdec _ _ hD4
  -- the other two sections
  have hYdec (Y D : Vec d) (hY : Y ∈ W) (hD : D ∈ W) (h : Fin 5) (hh : p h ≠ 0)
      (h0 : rd u β 0 Y = -1) (h1 : rd u β 1 Y = 1) (d0 : rd u β 0 D = 0) (d1 : rd u β 1 D = 0)
      (a b : Fin 5) (hab : ∀ l, l ≠ h → l ≠ 0 → l ≠ 1 → l = a ∨ l = b)
      (ra : rd u β a Y = 1 ∧ rd u β a D = 1 ∧ rd u β a m1 = -(p 0 / P) ∧ rd u β a m2 = -(p 1 / P))
      (rb : rd u β b Y = 1 ∧ rd u β b D = 1 ∧ rd u β b m1 = -(p 0 / P) ∧ rd u β b m2 = -(p 1 / P)) :
      Y = (m2 - m1) + ρY • D := by
    refine eq_of_rd_but hs0 hdep hh hY (W.add_mem (W.sub_mem hm2s hm1s) (W.smul_mem _ hD))
      fun i hi => ?_
    rw [rd_add, rd_sub, rd_smul]
    by_cases i0 : i = 0
    · subst i0; rw [h0, m10, m20, d0]; ring
    by_cases i1 : i = 1
    · subst i1; rw [h1, m11, m21, d1]; ring
    rcases hab i hi i0 i1 with rfl | rfl
    · rw [ra.1, ra.2.1, ra.2.2.1, ra.2.2.2, hρY]; field_simp; ring
    · rw [rb.1, rb.2.1, rb.2.2.1, rb.2.2.2, hρY]; field_simp; ring
  have hZdec (Z D : Vec d) (hZ : Z ∈ W) (hD : D ∈ W) (h : Fin 5) (hh : p h ≠ 0)
      (h0 : rd u β 0 Z = 1) (h1 : rd u β 1 Z = -1) (d0 : rd u β 0 D = 0) (d1 : rd u β 1 D = 0)
      (a b : Fin 5) (hab : ∀ l, l ≠ h → l ≠ 0 → l ≠ 1 → l = a ∨ l = b)
      (ra : rd u β a Z = 1 ∧ rd u β a D = 1 ∧ rd u β a m1 = -(p 0 / P) ∧ rd u β a m2 = -(p 1 / P))
      (rb : rd u β b Z = 1 ∧ rd u β b D = 1 ∧ rd u β b m1 = -(p 0 / P) ∧ rd u β b m2 = -(p 1 / P)) :
      Z = (m1 - m2) + ρZ • D := by
    refine eq_of_rd_but hs0 hdep hh hZ (W.add_mem (W.sub_mem hm1s hm2s) (W.smul_mem _ hD))
      fun i hi => ?_
    rw [rd_add, rd_sub, rd_smul]
    by_cases i0 : i = 0
    · subst i0; rw [h0, m10, m20, d0]; ring
    by_cases i1 : i = 1
    · subst i1; rw [h1, m11, m21, d1]; ring
    rcases hab i hi i0 i1 with rfl | rfl
    · rw [ra.1, ra.2.1, ra.2.2.1, ra.2.2.2, hρZ]; field_simp; ring
    · rw [rb.1, rb.2.1, rb.2.2.1, rb.2.2.2, hρZ]; field_simp; ring
  have d20 := rD0 _ _ hD2 x20; have d21 := rD1 _ _ hD2 x21
  have d30 := rD0 _ _ hD3 x30; have d31 := rD1 _ _ hD3 x31
  have d40 := rD0 _ _ hD4 x40; have d41 := rD1 _ _ hD4 x41
  have d23 := rDl _ _ hD2 3 x23 sX3; have d24 := rDl _ _ hD2 4 x24 sX4
  have d32 := rDl _ _ hD3 2 x32 sX2; have d34 := rDl _ _ hD3 4 x34 sX4
  have d42 := rDl _ _ hD4 2 x42 sX2; have d43 := rDl _ _ hD4 3 x43 sX3
  have eY2 := hYdec Y2 D2 hY2s hD2s 2 (hp 2).ne' y20 y21 d20 d21
    3 4 (by decide) ⟨y23, d23, m13, m23⟩ ⟨y24, d24, m14, m24⟩
  have eY3 := hYdec Y3 D3 hY3s hD3s 3 (hp 3).ne' y30 y31 d30 d31
    2 4 (by decide) ⟨y32, d32, m12, m22⟩ ⟨y34, d34, m14, m24⟩
  have eY4 := hYdec Y4 D4 hY4s hD4s 4 (hp 4).ne' y40 y41 d40 d41
    2 3 (by decide) ⟨y42, d42, m12, m22⟩ ⟨y43, d43, m13, m23⟩
  have eZ2 := hZdec Z2 D2 hZ2s hD2s 2 (hp 2).ne' z20 z21 d20 d21
    3 4 (by decide) ⟨z23, d23, m13, m23⟩ ⟨z24, d24, m14, m24⟩
  have eZ3 := hZdec Z3 D3 hZ3s hD3s 3 (hp 3).ne' z30 z31 d30 d31
    2 4 (by decide) ⟨z32, d32, m12, m22⟩ ⟨z34, d34, m14, m24⟩
  have eZ4 := hZdec Z4 D4 hZ4s hD4s 4 (hp 4).ne' z40 z41 d40 d41
    2 3 (by decide) ⟨z42, d42, m12, m22⟩ ⟨z43, d43, m13, m23⟩
  -- the nine unit norms
  have one {e : Signs 5} {X : Vec d} (h : X ∈ weakCell u β e) : ⟪X, X⟫ = 1 := inner_self_one h
  have nrm {e : Signs 5} {X a D : Vec d} {c : ℝ} (h : X ∈ weakCell u β e) (hX : X = a + c • D) :
      ⟪a, a⟫ + 2 * c * ⟪a, D⟫ + c ^ 2 * ⟪D, D⟫ = 1 := by
    rw [← inner_add_smul_self, ← hX]; exact one h
  have nX2 := nrm hX2w eX2; have nX3 := nrm hX3w eX3; have nX4 := nrm hX4w eX4
  have nY2 := nrm hY2w eY2; have nY3 := nrm hY3w eY3; have nY4 := nrm hY4w eY4
  have nZ2 := nrm hZ2w eZ2; have nZ3 := nrm hZ3w eZ3; have nZ4 := nrm hZ4w eZ4
  have hmm : ⟪m1 - m2, m1 - m2⟫ = ⟪m2 - m1, m2 - m1⟫ := by rw [← neg_sub, inner_neg_neg]
  have ip (D : Vec d) : ⟪m1 + m2, D⟫ = ⟪m1, D⟫ + ⟪m2, D⟫ ∧ ⟪m2 - m1, D⟫ = ⟪m2, D⟫ - ⟪m1, D⟫ ∧
      ⟪m1 - m2, D⟫ = ⟪m1, D⟫ - ⟪m2, D⟫ :=
    ⟨inner_add_left _ _ _, inner_sub_left _ _ _, inner_sub_left _ _ _⟩
  rw [(ip D2).1] at nX2; rw [(ip D3).1] at nX3; rw [(ip D4).1] at nX4
  rw [(ip D2).2.1] at nY2; rw [(ip D3).2.1] at nY3; rw [(ip D4).2.1] at nY4
  rw [(ip D2).2.2, hmm] at nZ2; rw [(ip D3).2.2, hmm] at nZ3; rw [(ip D4).2.2, hmm] at nZ4
  -- ρ_Y and ρ_Z are nonzero: otherwise two witnesses of one section coincide
  have hρY0 : ρY ≠ 0 := by
    intro h0
    apply weak_ne hs (i := 2) (by decide) hY2w hY3w
    rw [eY2, eY3, h0, zero_smul, zero_smul]
  have hρZ0 : ρZ ≠ 0 := by
    intro h0
    apply weak_ne hs (i := 2) (by decide) hZ2w hZ3w
    rw [eZ2, eZ3, h0, zero_smul, zero_smul]
  -- the differences between vertices: equal norms and equal products with the centres
  have diff (μa νa da μb νb db : ℝ)
      (xa : ⟪m1 + m2, m1 + m2⟫ + 2 * ρX * (μa + νa) + ρX ^ 2 * da = 1)
      (xb : ⟪m1 + m2, m1 + m2⟫ + 2 * ρX * (μb + νb) + ρX ^ 2 * db = 1)
      (ya : ⟪m2 - m1, m2 - m1⟫ + 2 * ρY * (νa - μa) + ρY ^ 2 * da = 1)
      (yb : ⟪m2 - m1, m2 - m1⟫ + 2 * ρY * (νb - μb) + ρY ^ 2 * db = 1)
      (za : ⟪m2 - m1, m2 - m1⟫ + 2 * ρZ * (μa - νa) + ρZ ^ 2 * da = 1)
      (zb : ⟪m2 - m1, m2 - m1⟫ + 2 * ρZ * (μb - νb) + ρZ ^ 2 * db = 1) :
      μa = μb ∧ νa = νb ∧ da = db := by
    have y' : 2 * (νa - μa) + ρY * da = 2 * (νb - μb) + ρY * db :=
      mul_left_cancel₀ hρY0 (by linear_combination ya - yb)
    have z' : 2 * (μa - νa) + ρZ * da = 2 * (μb - νb) + ρZ * db :=
      mul_left_cancel₀ hρZ0 (by linear_combination za - zb)
    have x' : 2 * (μa + νa) + ρX * da = 2 * (μb + νb) + ρX * db :=
      mul_left_cancel₀ hρXpos.ne' (by linear_combination xa - xb)
    have hd : da = db := by
      have : (ρY + ρZ) * (da - db) = 0 := by linear_combination y' + z'
      rw [hρYZ] at this; linarith
    subst hd
    refine ⟨by linarith, by linarith, rfl⟩
  obtain ⟨hμ3, hν3, hd3⟩ := diff _ _ _ _ _ _ nX2 nX3 nY2 nY3 nZ2 nZ3
  obtain ⟨hμ4, hν4, hd4⟩ := diff _ _ _ _ _ _ nX2 nX4 nY2 nY4 nZ2 nZ4
  -- the weighted sum of the vertices vanishes
  have hsum : p 2 • D2 + p 3 • D3 + p 4 • D4 = 0 := by
    have h1 : p 2 • D2 + p 3 • D3 + p 4 • D4 = ρX⁻¹ • (SX - P • cX) := by
      rw [hD2, hD3, hD4, hSX, hP]; module
    have h2 : SX - P • cX = 0 := by rw [hcX, smul_smul, mul_inv_cancel₀ hP0, one_smul, sub_self]
    rw [h1, h2, smul_zero]
  have hμ0 : ⟪m1, D2⟫ = 0 := by
    have := congrArg (fun z => ⟪m1, z⟫) hsum
    simp only [inner_add_right, real_inner_smul_right, inner_zero_right] at this
    rw [← hμ3, ← hμ4] at this
    have : P * ⟪m1, D2⟫ = 0 := by rw [hP]; linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hP0
    · exact h
  have hν0 : ⟪m2, D2⟫ = 0 := by
    have := congrArg (fun z => ⟪m2, z⟫) hsum
    simp only [inner_add_right, real_inner_smul_right, inner_zero_right] at this
    rw [← hν3, ← hν4] at this
    have : P * ⟪m2, D2⟫ = 0 := by rw [hP]; linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hP0
    · exact h
  -- the common squared radius is positive
  set t := ⟪D2, D2⟫ with ht
  have htpos : 0 < t := by
    rcases (real_inner_self_nonneg (x := D2)).lt_or_eq with h | h
    · exact h
    · exfalso
      have h2 : D2 = 0 := inner_self_eq_zero.mp h.symm
      have h3 : D3 = 0 := inner_self_eq_zero.mp (by rw [← hd3]; exact h.symm)
      apply weak_ne hs (i := 2) (by decide) hX2w hX3w
      rw [eX2, eX3, h2, h3]
  -- the two distinguished weights agree
  rw [hμ0, hν0] at nX2 nY2 nZ2
  have hρ : ρY = ρZ := by
    have : (ρY - ρZ) * ((ρY + ρZ) * t) = 0 := by linear_combination nY2 - nZ2
    rw [hρYZ] at this
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exfalso; linarith only [h, htpos]
  have hp01 : p 0 = p 1 := by
    rw [hρY, hρZ] at hρ
    field_simp at hρ
    linarith
  -- the outputs
  have hα : ρX = 1 + 2 * (p 0 / (p 2 + p 3 + p 4)) := by
    rw [hρX, ← hP, hp01]; field_simp; ring
  have hρY1 : ρY = 1 := by rw [hρY, hp01, sub_add_cancel, div_self hP0]
  have hNa : 0 < ⟪m2 - m1, m2 - m1⟫ := by
    rw [real_inner_self_eq_norm_sq]
    have hne : m2 - m1 ≠ 0 := by
      intro h
      have := congrArg (rd u β 0) h
      rw [rd_sub, m10, m20] at this
      simp [rd] at this
    positivity
  have s1 : ⟪m1 + m2, m1 + m2⟫ + (1 + 2 * (p 0 / (p 2 + p 3 + p 4))) ^ 2 * t = 1 := by
    rw [← hα]; linarith only [nX2]
  have s2 : ⟪m2 - m1, m2 - m1⟫ + t = 1 := by
    rw [hρY1] at nY2; linarith only [nY2]
  have e1 : ⟪m1 + m2, m1 + m2⟫ = ⟪m1, m1⟫ + 2 * ⟪m1, m2⟫ + ⟪m2, m2⟫ := by
    simp only [inner_add_left, inner_add_right, real_inner_comm m2 m1]; ring
  have e2 : ⟪m2 - m1, m2 - m1⟫ = ⟪m2, m2⟫ - 2 * ⟪m1, m2⟫ + ⟪m1, m1⟫ := by
    simp only [inner_sub_left, inner_sub_right, real_inner_comm m2 m1]; ring
  have hne23 : D2 ≠ D3 := fun h =>
    weak_ne hs (i := 2) (by decide) hX2w hX3w (by rw [eX2, eX3, h])
  have hne24 : D2 ≠ D4 := fun h =>
    weak_ne hs (i := 2) (by decide) hX2w hX4w (by rw [eX2, eX4, h])
  have hne34 : D3 ≠ D4 := fun h =>
    weak_ne hs (i := 3) (by decide) hX3w hX4w (by rw [eX3, eX4, h])
  refine ⟨m1, m2, ![D2, D3, D4], t, ⟨hm1s, hm2s, fin3_cases hD2s hD3s hD4s, hp01,
    ⟨m10, m11, fin3_cases (by rw [← hP]; exact m12) (by rw [← hP]; exact m13)
      (by rw [← hP]; exact m14)⟩,
    ⟨m20, m21, fin3_cases (by rw [← hP]; exact m22) (by rw [← hP]; exact m23)
      (by rw [← hP]; exact m24)⟩,
    fin3_cases ⟨d20, d21, fin3_cases (fun h => absurd rfl h) (fun _ => d23) (fun _ => d24)⟩
      ⟨d30, d31, fin3_cases (fun _ => d32) (fun h => absurd rfl h) (fun _ => d34)⟩
      ⟨d40, d41, fin3_cases (fun _ => d42) (fun _ => d43) (fun h => absurd rfl h)⟩,
    by rw [Fin.sum_univ_three]; exact hsum,
    fin3_cases ⟨hμ0, hν0⟩
      ⟨(by rw [← hμ3]; exact hμ0 : ⟪m1, D3⟫ = 0), (by rw [← hν3]; exact hν0 : ⟪m2, D3⟫ = 0)⟩
      ⟨(by rw [← hμ4]; exact hμ0 : ⟪m1, D4⟫ = 0), (by rw [← hν4]; exact hν0 : ⟪m2, D4⟫ = 0)⟩,
    fin3_cases rfl hd3.symm hd4.symm, htpos, by linarith only [s2, hNa], s1, s2,
    by linear_combination (-1 / 4 : ℝ) * e1 + (1 / 4 : ℝ) * e2 + (1 / 4 : ℝ) * s1 - (1 / 4 : ℝ) * s2,
    fin3_cases (fin3_cases (fun h => absurd rfl h) (fun _ => hne23) (fun _ => hne24))
      (fin3_cases (fun _ => hne23.symm) (fun h => absurd rfl h) (fun _ => hne34))
      (fin3_cases (fun _ => hne24.symm) (fun _ => hne34.symm) (fun h => absurd rfl h))⟩⟩

end FiveZones.Class

