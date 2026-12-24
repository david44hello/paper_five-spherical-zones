/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Basic
public import FiveZones.Assembly
public import FiveZones.Checks

/-! # From a certified clearance `r + β_i ≤ arcsin (σ_i ⟪u_i, Y⟫ / ‖Y‖)` to a fitted ball -/

@[expose] public section
noncomputable section
namespace FiveZones

open Real Set SphericalZones InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

variable {d n : ℕ}

/-- One wall: a clearance in arcsine form gives the angular fit. -/
theorem angle_fit_of_arcsin {x w : Vec d} (hx : ‖x‖ = 1) (hw : ‖w‖ = 1) {b r : ℝ} (hb : 0 ≤ b)
    (hr : 0 ≤ r) (h : r + b ≤ arcsin ⟪w, x⟫) : angle x w + b + r ≤ π / 2 := by
  have h2 : b + r ≤ π / 2 := by linarith [Real.arcsin_le_pi_div_two ⟪w, x⟫]
  refine (angle_add_le_iff hx hw hb hr).mpr ⟨?_, h2⟩
  have hin : ⟪w, x⟫ ∈ Icc (-1 : ℝ) 1 := by
    have := abs_real_inner_le_norm w x
    rw [hw, hx, mul_one] at this
    exact abs_le.mp this
  exact (Real.le_arcsin_iff_sin_le' ⟨by linarith [Real.pi_pos], h2⟩ |>.mp (by linarith))
    |>.trans (le_of_eq rfl)

/-- A certified center `Y` with signs `σ` (`oriented u e i = σ i • u i`, `σ i = ± 1`) gives a fitted
ball at `Y / ‖Y‖`. -/
theorem fits_of_clearance (u : Fin n → Vec d) (β : Fin n → ℝ) (hu : ∀ i, ‖u i‖ = 1)
    (hb : ∀ i, 0 ≤ β i) (e : Signs n) (σ : Fin n → ℝ) (hσ : ∀ i, oriented u e i = σ i • u i)
    (hn : 1 ≤ n) (Y : Vec d) (r : ℝ) (hr : 0 < r)
    (h : ∀ i, r + β i ≤ arcsin (σ i * ⟪u i, Y⟫ / ‖Y‖)) :
    Fits u β e (‖Y‖⁻¹ • Y) r := by
  have hY : Y ≠ 0 := by
    intro hY
    have := h ⟨0, hn⟩
    rw [hY, inner_zero_right, mul_zero, zero_div, Real.arcsin_zero] at this
    linarith [hb ⟨0, hn⟩]
  have hYn : ‖Y‖ ≠ 0 := norm_ne_zero_iff.mpr hY
  have hx : ‖‖Y‖⁻¹ • Y‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hYn]
  refine ⟨hx, fun i => ?_⟩
  have hw : ‖oriented u e i‖ = 1 := oriented_unit hu e i
  apply angle_fit_of_arcsin hx hw (hb i) hr.le
  have : ⟪oriented u e i, ‖Y‖⁻¹ • Y⟫ = σ i * ⟪u i, Y⟫ / ‖Y‖ := by
    rw [hσ i, real_inner_smul_left, real_inner_smul_right]
    field_simp
  rw [this]
  exact h i

/-- The cell `onlyPos c` has the program's signs `cellSign c`. -/
theorem oriented_onlyPos (u : Fin 5 → Vec d) (c : Fin 3) (i : Fin 5) :
    oriented u (onlyPos c) i = Checks.cellSign c i • u i := by
  unfold oriented onlyPos Checks.cellSign hw
  fin_cases c <;> fin_cases i <;> simp

/-- Certified radii in distinct cells `onlyPos c`, `c ∈ S`, bound `total` from below. -/
theorem total_ge_of_certified (u : Fin 5 → Vec d) (β : Fin 5 → ℝ) (hu : ∀ i, ‖u i‖ = 1)
    (hb : ∀ i, 0 ≤ β i) (S : Finset (Fin 3)) (Y : Fin 3 → Vec d) (r : Fin 3 → ℝ)
    (h : ∀ c ∈ S, 0 < r c ∧ ∀ i, r c + β i ≤ arcsin (Checks.cellSign c i * ⟪u i, Y c⟫ / ‖Y c‖)) :
    ∑ i, β i + ∑ c ∈ S, r c ≤ total u β := by
  classical
  have hinj : Set.InjOn onlyPos (S : Set (Fin 3)) := fun a _ b _ hab => onlyPos_injective hab
  let S' := S.image onlyPos
  have hS' : S' ⊆ pairReps := by
    intro e he
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp he
    exact onlyPos_mem_pairReps c
  let pick : Signs 5 → Fin 3 := fun e => if hc : ∃ c ∈ S, onlyPos c = e then hc.choose else 0
  have hpick : ∀ c ∈ S, pick (onlyPos c) = c := by
    intro c hc
    have hex : ∃ c' ∈ S, onlyPos c' = onlyPos c := ⟨c, hc, rfl⟩
    simp only [pick, dif_pos hex]
    exact onlyPos_injective hex.choose_spec.2
  let x : Signs 5 → Vec d := fun e => ‖Y (pick e)‖⁻¹ • Y (pick e)
  let rr : Signs 5 → ℝ := fun e => r (pick e)
  have hfit : ∀ e ∈ S', Fits u β e (x e) (rr e) := by
    intro e he
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp he
    simp only [x, rr, hpick c hc]
    exact fits_of_clearance u β hu hb (onlyPos c) (Checks.cellSign c) (oriented_onlyPos u c)
      (by norm_num) (Y c) (r c) (h c hc).1 (h c hc).2
  have := total_ge_of_fits u β S' hS' x rr hfit
  have hsum : ∑ e ∈ S', rr e = ∑ c ∈ S, r c := by
    rw [Finset.sum_image (fun a ha b hb hab => onlyPos_injective hab)]
    apply Finset.sum_congr rfl
    intro c hc
    simp only [rr, hpick c hc]
  linarith

end FiveZones
