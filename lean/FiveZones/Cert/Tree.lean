/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Cert.Sound
import Mathlib.Tactic.Linarith

/-! # Covering trees for A.4

A `Tree` cuts a rectangle of the `(u, v)` plane by vertical (`splitU`) and horizontal (`splitV`)
lines down to accepted rectangles (`leaf`). `covers t ulo uhi vlo vhi` checks that every leaf
passes `checkBox` and contains its region. `covers_sound` turns an accepted tree into
`RegionOK`: `Checks.EndpointOK` at every point of the rectangle. -/

@[expose] public section
namespace FiveZones.Cert

open FiveZones.Checks

/-- A guillotine cut of a rectangle down to accepted rectangles. -/
inductive Tree where
  | leaf (b : Box)
  | splitU (m : ℚ) (l r : Tree)
  | splitV (m : ℚ) (l r : Tree)

/-- `t` covers `[ulo, uhi] × [vlo, vhi]` by accepted rectangles. -/
def covers : Tree → ℚ → ℚ → ℚ → ℚ → Bool
  | .leaf b, ulo, uhi, vlo, vhi =>
    decide (b.ulo ≤ ulo) && decide (uhi ≤ b.uhi) && decide (b.vlo ≤ vlo) && decide (vhi ≤ b.vhi) &&
      checkBox b
  | .splitU m l r, ulo, uhi, vlo, vhi => covers l ulo m vlo vhi && covers r m uhi vlo vhi
  | .splitV m l r, ulo, uhi, vlo, vhi => covers l ulo uhi vlo m && covers r ulo uhi m vhi

/-- `Checks.EndpointOK` holds on the rectangle `[ulo, uhi] × [vlo, vhi]`. -/
def RegionOK (ulo uhi vlo vhi : ℚ) : Prop :=
  ∀ u v : ℝ, (ulo : ℝ) ≤ u → u ≤ uhi → (vlo : ℝ) ≤ v → v ≤ vhi → EndpointOK u v

theorem RegionOK.splitU {ulo m uhi vlo vhi : ℚ} (hl : RegionOK ulo m vlo vhi)
    (hr : RegionOK m uhi vlo vhi) : RegionOK ulo uhi vlo vhi := by
  intro u v h1 h2 h3 h4
  rcases le_total u m with h | h
  · exact hl u v h1 h h3 h4
  · exact hr u v h h2 h3 h4

theorem RegionOK.splitV {ulo uhi vlo m vhi : ℚ} (hl : RegionOK ulo uhi vlo m)
    (hr : RegionOK ulo uhi m vhi) : RegionOK ulo uhi vlo vhi := by
  intro u v h1 h2 h3 h4
  rcases le_total v m with h | h
  · exact hl u v h1 h2 h3 h
  · exact hr u v h1 h2 h h4

theorem covers_sound : ∀ (t : Tree) (ulo uhi vlo vhi : ℚ),
    covers t ulo uhi vlo vhi = true → RegionOK ulo uhi vlo vhi
  | .leaf b, ulo, uhi, vlo, vhi, h => by
    simp only [covers, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hb⟩ := h
    intro u v hu0 hu1 hv0 hv1
    have c1 : (b.ulo : ℝ) ≤ ulo := Rat.cast_le.2 h1
    have c2 : (uhi : ℝ) ≤ b.uhi := Rat.cast_le.2 h2
    have c3 : (b.vlo : ℝ) ≤ vlo := Rat.cast_le.2 h3
    have c4 : (vhi : ℝ) ≤ b.vhi := Rat.cast_le.2 h4
    exact checkBox_sound b hb (c1.trans hu0) (hu1.trans c2) (c3.trans hv0) (hv1.trans c4)
  | .splitU m l r, ulo, uhi, vlo, vhi, h => by
    simp only [covers, Bool.and_eq_true] at h
    exact RegionOK.splitU (covers_sound l _ _ _ _ h.1) (covers_sound r _ _ _ _ h.2)
  | .splitV m l r, ulo, uhi, vlo, vhi, h => by
    simp only [covers, Bool.and_eq_true] at h
    exact RegionOK.splitV (covers_sound l _ _ _ _ h.1) (covers_sound r _ _ _ _ h.2)

/-- The whole domain `[1/8, 1] × [1/32, 1]` of check A.4. -/
theorem endpointCheck_of_region (h : RegionOK (1 / 8) (1 / 1) (1 / 32) (1 / 1)) : EndpointCheck := by
  intro u v hu0 hu1 hv0 hv1
  refine h u v ?_ ?_ ?_ ?_ <;> push_cast <;> linarith

end FiveZones.Cert
