/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Class.Sections
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-! # The tenth contact (Section 2.2)

In the canonical frame the sign `minusOn {0, 1}` (signs `(-,-,+,+,+)`) is tangent. Its flips across the
horizontal walls are live, so its weak unit solution `x` is tight there. With `a = rd₀ x`, `b = rd₁ x`
(both `≤ -1`) the dependence gives `α (σ₀ + τ₀) = 1` for `σ₀ = -a`, `τ₀ = -b`, and
`x = -(σ₀ m₁ + τ₀ m₂)`. For every `σ` with `σ, T - σ ≥ 1` (`T = σ₀ + τ₀ = 1/α`), the vector
`-(σ m₁ + (T - σ) m₂)` meets the weak inequalities of the sign up to scale; as the sign is not live, the
norm is at least one. Writing the norm as `T² κ + (1 - t)(σ - T(1/2 + δ))²` with
`κ = (AB - C²)/(1 - t)` (the paper's `H₀⁻²`) and `δ = (B - A)/(2(1 - t))`, the minimum on the segment is
one. This gives `α < 1/2`, `κ > 0`, the section equation and the two branches of the tenth contact. -/

@[expose] public section
noncomputable section
namespace FiveZones.Class

open Real Set SphericalZones FiveZones
open scoped RealInnerProductSpace BigOperators

section General

variable {d n : ℕ} {u : Fin n → Vec d} {β : Fin n → ℝ}

/-- **Tight walls of a tangent sign, wall by wall.** A tangent sign has a unique weak unit solution,
and every wall whose flip is not absent is tight there. -/
theorem tangent_tight_at (hs : ∀ i, 0 < sin (β i)) (hn : 0 < n) {e : Signs n}
    (he : Tangent u β e) :
    ∃ x : Vec d, x ∈ weakCell u β e ∧ (∀ x' ∈ weakCell u β e, x' = x) ∧
      x ∈ Submodule.span ℝ (Set.range u) ∧
      ∀ i, ¬ Absent u β (flip e i) → ⟪oriented u e i, x⟫ = sin (β i) := by
  obtain ⟨l, hl⟩ := exists_nearest hn (sw u β e)
  have hy1 : ‖hullPt (sw u β e) l‖ ≤ 1 := by
    have := he.1; rw [live_iff hs, strictSol_iff hl] at this; linarith
  obtain ⟨x0, hx0⟩ := he.2
  have hw0 : ∀ i, 1 ≤ ⟪sw u β e i, x0⟫ := fun i => by
    rw [inner_sw, one_le_div (hs i)]; exact hx0.2 i
  obtain ⟨hxy, hn1⟩ := weakSol_unique hl hy1 hx0.1 hw0
  have hspan : x0 ∈ Submodule.span ℝ (Set.range u) := by
    rw [hxy]
    simp only [hullPt, sw]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ?_)
    have hu : u i ∈ Submodule.span ℝ (Set.range u) := Submodule.subset_span (Set.mem_range_self i)
    unfold oriented; split
    · exact hu
    · exact Submodule.neg_mem _ hu
  refine ⟨x0, hx0, fun x' hx' => ?_, hspan, fun i hi => ?_⟩
  · have hw' : ∀ i, 1 ≤ ⟪sw u β e i, x'⟫ := fun i => by
      rw [inner_sw, one_le_div (hs i)]; exact hx'.2 i
    rw [(weakSol_unique hl hy1 hx'.1 hw').1, ← hxy]
  · have hli : 0 < l i := by
      rcases (hl.1.1 i).lt_or_eq with h | h
      · exact h
      · exfalso
        apply hi
        rw [absent_iff hs, sw_flip]
        exact not_weakSol_flip hl hy1 h.symm
    have ht := nearest_tight hl hli
    rw [hn1, ← hxy, one_pow, real_inner_comm, inner_sw, div_eq_one_iff_eq (hs i).ne'] at ht
    exact ht

/-- The signed scaled pole read through the readings. -/
theorem inner_sw_rd (e : Signs n) (i : Fin n) (x : Vec d) :
    ⟪sw u β e i, x⟫ = if e i then rd u β i x else -rd u β i x := by
  unfold sw rd scaled oriented
  by_cases h : e i = true <;> simp [h, real_inner_smul_left, inner_neg_left]

/-- A weak solution meets every signed scaled pole with product at least one. -/
theorem one_le_sw_of_weak (hs : ∀ i, 0 < sin (β i)) {e : Signs n} {x : Vec d}
    (hx : x ∈ weakCell u β e) (i : Fin n) : 1 ≤ ⟪sw u β e i, x⟫ := by
  rw [inner_sw, one_le_div (hs i)]; exact hx.2 i

theorem rd_neg (i : Fin n) (x : Vec d) : rd u β i (-x) = -rd u β i x := by
  unfold rd; exact inner_neg_right _ _

theorem rd_zero (i : Fin n) : rd u β i (0 : Vec d) = 0 := by
  unfold rd; exact inner_zero_right _

end General

/-- **The minimum on the segment.** A quadratic `T² κ + L (σ - T(1/2 + δ))²` that is at least one on
`[1, T - 1]` and equal to one somewhere there satisfies one of the two branch relations. -/
theorem seg_min {α T L κ δ σ₀ : ℝ} (hαT : α * T = 1) (hL : 0 < L) (hT : 2 ≤ T)
    (hσ₀ : 1 ≤ σ₀) (hσ₀' : 1 ≤ T - σ₀)
    (h₀ : T ^ 2 * κ + L * (σ₀ - T * (1 / 2 + δ)) ^ 2 = 1)
    (hmin : ∀ σ, 1 ≤ σ → 1 ≤ T - σ → 1 ≤ T ^ 2 * κ + L * (σ - T * (1 / 2 + δ)) ^ 2) :
    (|δ| ≤ 1 / 2 - α ∧ κ = α ^ 2) ∨
      (1 / 2 - α < |δ| ∧ α ^ 2 = κ + L * (|δ| - 1 / 2 + α) ^ 2) := by
  have hT0 : 0 < T := by linarith
  have hα2 : α ^ 2 * T ^ 2 = 1 := by rw [← mul_pow, hαT, one_pow]
  have scale (s : ℝ) : α ^ 2 * (T ^ 2 * κ + L * (T * s) ^ 2) = κ + L * s ^ 2 := by
    linear_combination (κ + L * s ^ 2) * hα2
  rcases le_or_gt |δ| (1 / 2 - α) with hδ | hδ
  · -- the free minimum lies on the segment
    left
    refine ⟨hδ, ?_⟩
    have hab := abs_le.mp hδ
    have k1 : 0 ≤ T * (1 / 2 + δ - α) := mul_nonneg hT0.le (by linarith [hab.1])
    have k2 : 0 ≤ T * (1 / 2 - δ - α) := mul_nonneg hT0.le (by linarith [hab.2])
    have h1 := hmin (T * (1 / 2 + δ)) (by nlinarith) (by nlinarith)
    rw [sub_self, zero_pow two_ne_zero, mul_zero, add_zero] at h1
    have h2 : T ^ 2 * κ ≤ 1 := by nlinarith [mul_nonneg hL.le (sq_nonneg (σ₀ - T * (1 / 2 + δ)))]
    have hk : T ^ 2 * κ = 1 := le_antisymm h2 h1
    linear_combination (-κ) * hα2 + α ^ 2 * hk
  · right
    refine ⟨hδ, ?_⟩
    rcases le_or_gt 0 δ with hδ0 | hδ0
    · -- clipped at `σ = T - 1`
      rw [abs_of_nonneg hδ0] at hδ ⊢
      have h1 := hmin (T - 1) (by linarith) (by linarith)
      have hlt : T - 1 - T * (1 / 2 + δ) < 0 := by
        nlinarith [mul_pos hT0 (show 0 < δ - (1 / 2 - α) by linarith)]
      have hsq : (T - 1 - T * (1 / 2 + δ)) ^ 2 ≤ (σ₀ - T * (1 / 2 + δ)) ^ 2 := by
        nlinarith [mul_nonneg (show 0 ≤ (T - 1) - σ₀ by linarith)
          (show 0 ≤ -((σ₀ - T * (1 / 2 + δ)) + (T - 1 - T * (1 / 2 + δ))) by linarith)]
      have hg : T ^ 2 * κ + L * (T - 1 - T * (1 / 2 + δ)) ^ 2 = 1 :=
        le_antisymm (by nlinarith [mul_le_mul_of_nonneg_left hsq hL.le]) h1
      have hrw : T - 1 - T * (1 / 2 + δ) = T * -(δ - 1 / 2 + α) := by linear_combination hαT
      rw [hrw] at hg
      have := scale (-(δ - 1 / 2 + α))
      rw [hg, mul_one, neg_sq] at this
      exact this
    · -- clipped at `σ = 1`
      rw [abs_of_neg hδ0] at hδ ⊢
      have h1 := hmin 1 le_rfl (by linarith)
      have hlt : 0 < 1 - T * (1 / 2 + δ) := by
        nlinarith [mul_pos hT0 (show 0 < -δ - (1 / 2 - α) by linarith)]
      have hsq : (1 - T * (1 / 2 + δ)) ^ 2 ≤ (σ₀ - T * (1 / 2 + δ)) ^ 2 := by
        nlinarith [mul_nonneg (show 0 ≤ σ₀ - 1 by linarith)
          (show 0 ≤ (σ₀ - T * (1 / 2 + δ)) + (1 - T * (1 / 2 + δ)) by linarith)]
      have hg : T ^ 2 * κ + L * (1 - T * (1 / 2 + δ)) ^ 2 = 1 :=
        le_antisymm (by nlinarith [mul_le_mul_of_nonneg_left hsq hL.le]) h1
      have hrw : 1 - T * (1 / 2 + δ) = T * (-δ - 1 / 2 + α) := by
        linear_combination (-1 : ℝ) * hαT
      rw [hrw] at hg
      have := scale (-δ - 1 / 2 + α)
      rw [hg, mul_one] at this
      exact this

/-- What the tenth contact gives, in terms of `α = p₀/P`, `t`, the offset
`δ = (B - A)/(2(1 - t))` and `κ = (AB - C²)/(1 - t)` (`A = |m₁|²`, `B = |m₂|²`, `C = ⟪m₁, m₂⟫`);
`κ` is the paper's `H₀⁻²`. -/
structure TenthData (α t δ κ : ℝ) : Prop where
  α_pos : 0 < α
  α_lt : α < 1 / 2
  κ_pos : 0 < κ
  sec : 4 * κ + 4 * δ ^ 2 * (1 - t) + (1 + 2 * α) ^ 2 * t = 1
  branch : (|δ| ≤ 1 / 2 - α ∧ κ = α ^ 2) ∨
    (1 / 2 - α < |δ| ∧ α ^ 2 = κ + (1 - t) * (|δ| - 1 / 2 + α) ^ 2)

variable {d : ℕ} {u : Fin 5 → Vec d} {β : Fin 5 → ℝ} {p : Fin 5 → ℝ}

/-- **The segment of the tenth contact.** With `T = 1/α`, the points `σ m₁ + (T - σ) m₂`,
`σ, T - σ ≥ 1`, lie outside the open unit ball, one of them on the sphere; the line misses `0`. -/
theorem tenth_segment {m1 m2 : Vec d} {D : Fin 3 → Vec d} {t : ℝ} (hc : Canon u β p)
    (hd : SecData u β p m1 m2 D t) :
    ∃ T σ₀ : ℝ, p 0 / (p 2 + p 3 + p 4) * T = 1 ∧ 2 ≤ T ∧ 1 ≤ σ₀ ∧ 1 ≤ T - σ₀ ∧
      ⟪σ₀ • m1 + (T - σ₀) • m2, σ₀ • m1 + (T - σ₀) • m2⟫ = 1 ∧
      (∀ σ : ℝ, 1 ≤ σ → 1 ≤ T - σ → 1 ≤ ⟪σ • m1 + (T - σ) • m2, σ • m1 + (T - σ) • m2⟫) ∧
      ∀ σ : ℝ, σ • m1 + (T - σ) • m2 ≠ 0 := by
  have hs := hc.hs
  have hs0 : ∀ i, sin (β i) ≠ 0 := fun i => (hs i).ne'
  have hp := hc.hp
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = p 2 + p 3 + p 4 := ⟨_, rfl⟩
  have hPpos : 0 < P := by rw [hP]; linarith [hp 2, hp 3, hp 4]
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = p 0 / (p 2 + p 3 + p 4) := ⟨_, rfl⟩
  -- readings of the two centres
  obtain ⟨m10, m11, m1h⟩ := hd.rd_m1
  obtain ⟨m20, m21, m2h⟩ := hd.rd_m2
  have hp01 := hd.p01
  have m12 : rd u β 2 m1 = -α := by rw [hα]; exact m1h 0
  have m13 : rd u β 3 m1 = -α := by rw [hα]; exact m1h 1
  have m14 : rd u β 4 m1 = -α := by rw [hα]; exact m1h 2
  have m22 : rd u β 2 m2 = -α := by rw [hα, hp01]; exact m2h 0
  have m23 : rd u β 3 m2 = -α := by rw [hα, hp01]; exact m2h 1
  have m24 : rd u β 4 m2 = -α := by rw [hα, hp01]; exact m2h 2
  -- the tenth sign is tangent
  have e0 : (minusOn {0, 1} : Signs 5) 0 = false := by decide
  have e1 : (minusOn {0, 1} : Signs 5) 1 = false := by decide
  have e2 : (minusOn {0, 1} : Signs 5) 2 = true := by decide
  have e3 : (minusOn {0, 1} : Signs 5) 3 = true := by decide
  have e4 : (minusOn {0, 1} : Signs 5) 4 = true := by decide
  have hnl : ¬ Live u β (minusOn {0, 1}) := by rw [hc.live]; decide
  have hT : Tangent u β (minusOn {0, 1}) := by
    refine ⟨hnl, ?_⟩
    have : ¬ Absent u β (minusOn {0, 1}) := by rw [hc.absent]; decide
    unfold Absent at this
    exact not_not.mp this
  obtain ⟨x, hxw, -, hxs, hxt⟩ := tangent_tight_at hs (by norm_num) hT
  -- the horizontal walls are tight
  have x2 : rd u β 2 x = 1 := by
    simpa [minusOn] using rd_of_tight hs (hxt 2 (by rw [hc.absent]; decide))
  have x3 : rd u β 3 x = 1 := by
    simpa [minusOn] using rd_of_tight hs (hxt 3 (by rw [hc.absent]; decide))
  have x4 : rd u β 4 x = 1 := by
    simpa [minusOn] using rd_of_tight hs (hxt 4 (by rw [hc.absent]; decide))
  -- the distinguished readings
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = rd u β 0 x := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = rd u β 1 x := ⟨_, rfl⟩
  have w0 := one_le_sw_of_weak hs hxw 0
  have w1 := one_le_sw_of_weak hs hxw 1
  rw [inner_sw_rd] at w0 w1
  simp only [e0, e1, Bool.false_eq_true, ↓reduceIte] at w0 w1
  rw [← ha] at w0
  rw [← hb] at w1
  -- the dependence: `α (σ₀ + τ₀) = 1`
  have hdep5 := rd_dep hc.dep x
  simp only [Fin.sum_univ_five] at hdep5
  rw [x2, x3, x4, ← ha, ← hb, ← hp01] at hdep5
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = -(a + b) := ⟨_, rfl⟩
  have hαT : α * T = 1 := by
    rw [hα, hTdef, div_mul_eq_mul_div, div_eq_one_iff_eq (by rw [← hP]; exact hPpos.ne')]
    linear_combination -hdep5
  have hT2 : 2 ≤ T := by rw [hTdef]; linarith only [w0, w1]
  -- the segment `z σ = σ m₁ + (T - σ) m₂`
  have rz (σ : ℝ) (i : Fin 5) : rd u β i (σ • m1 + (T - σ) • m2) =
      σ * rd u β i m1 + (T - σ) * rd u β i m2 := by
    rw [rd_add, rd_smul, rd_smul]
  have rz0 (σ : ℝ) : rd u β 0 (σ • m1 + (T - σ) • m2) = σ := by rw [rz, m10, m20]; ring
  have rz1 (σ : ℝ) : rd u β 1 (σ • m1 + (T - σ) • m2) = T - σ := by rw [rz, m11, m21]; ring
  have rzh (σ : ℝ) (i : Fin 5) (h1 : rd u β i m1 = -α) (h2 : rd u β i m2 = -α) :
      rd u β i (σ • m1 + (T - σ) • m2) = -1 := by
    rw [rz, h1, h2]; linear_combination (-1 : ℝ) * hαT
  have hzs (σ : ℝ) : σ • m1 + (T - σ) • m2 ∈ Submodule.span ℝ (Set.range u) :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ hd.m1_mem) (Submodule.smul_mem _ _ hd.m2_mem)
  have hz0 (σ : ℝ) : σ • m1 + (T - σ) • m2 ≠ 0 := by
    intro h
    have h0 := congrArg (rd u β 0) h
    have h1 := congrArg (rd u β 1) h
    rw [rz0, rd_zero] at h0
    rw [rz1, rd_zero] at h1
    linarith only [h0, h1, hT2]
  -- the weak solution is the reversed point `-z(σ₀)` with `σ₀ = -a`
  have hxz : x = -((-a) • m1 + (T - -a) • m2) := by
    refine eq_of_rd hs0 hxs (Submodule.neg_mem _ (hzs _)) (fin5_cases ?_ ?_ ?_ ?_ ?_) <;>
      rw [rd_neg]
    · rw [rz0, ← ha]; ring
    · rw [rz1, ← hb, hTdef]; ring
    · rw [rzh _ _ m12 m22, x2]; ring
    · rw [rzh _ _ m13 m23, x3]; ring
    · rw [rzh _ _ m14 m24, x4]; ring
  have hg0 : ⟪(-a) • m1 + (T - -a) • m2, (-a) • m1 + (T - -a) • m2⟫ = 1 := by
    rw [← inner_neg_neg, ← hxz]; exact inner_self_one hxw
  -- the segment stays outside the open ball: the tenth sign is not live
  have hmin : ∀ σ : ℝ, 1 ≤ σ → 1 ≤ T - σ →
      1 ≤ ⟪σ • m1 + (T - σ) • m2, σ • m1 + (T - σ) • m2⟫ := by
    intro σ h1 h2
    by_contra hlt
    push Not at hlt
    have hw : ∀ i, ⟪sw u β (minusOn {0, 1}) i, σ • m1 + (T - σ) • m2⟫ ≤ -1 := by
      refine fin5_cases ?_ ?_ ?_ ?_ ?_ <;> rw [inner_sw_rd]
      · simp only [e0, Bool.false_eq_true, ↓reduceIte]; rw [rz0]; linarith only [h1]
      · simp only [e1, Bool.false_eq_true, ↓reduceIte]; rw [rz1]; linarith only [h2]
      · simp only [e2, ↓reduceIte]; exact (rzh σ 2 m12 m22).le
      · simp only [e3, ↓reduceIte]; exact (rzh σ 3 m13 m23).le
      · simp only [e4, ↓reduceIte]; exact (rzh σ 4 m14 m24).le
    obtain ⟨z, hz⟩ : ∃ z : Vec d, z = σ • m1 + (T - σ) • m2 := ⟨_, rfl⟩
    rw [← hz] at hw hlt
    have hn : 0 < ‖z‖ := norm_pos_iff.mpr (by rw [hz]; exact hz0 σ)
    have hn1 : ‖z‖ < 1 := by
      rw [real_inner_self_eq_norm_sq] at hlt
      nlinarith only [hlt, hn]
    have hinv : 1 < ‖z‖⁻¹ := by
      have := mul_inv_cancel₀ hn.ne'
      nlinarith only [this, hn, hn1]
    apply hnl
    rw [live_iff hs]
    refine ⟨(-‖z‖⁻¹) • z, ?_, fun i => ?_⟩
    · rw [norm_smul, norm_neg, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    · rw [real_inner_smul_right]
      have := hw i
      nlinarith only [hinv, mul_nonneg (inv_nonneg.mpr hn.le)
        (show 0 ≤ -1 - ⟪sw u β (minusOn {0, 1}) i, z⟫ by linarith only [this])]
  exact ⟨T, -a, by rw [← hα]; exact hαT, hT2, w0, by rw [hTdef]; linarith only [w1], hg0, hmin,
    hz0⟩

/-- The quadratic along the segment, centred at its free minimum. -/
theorem quad_id {A B C L T σ : ℝ} (hLd : L = A + B - 2 * C) (hL : L ≠ 0) :
    T ^ 2 * ((A * B - C ^ 2) / L) + L * (σ - T * (1 / 2 + (B - A) / (2 * L))) ^ 2 =
      σ ^ 2 * A + 2 * σ * (T - σ) * C + (T - σ) ^ 2 * B := by
  field_simp
  subst hLd
  ring

/-- The section equation in the coordinates `κ`, `δ`. -/
theorem sec_id {A B C L : ℝ} (hLd : L = A + B - 2 * C) (hL : L ≠ 0) :
    4 * ((A * B - C ^ 2) / L) + 4 * ((B - A) / (2 * L)) ^ 2 * L = A + B + 2 * C := by
  field_simp
  subst hLd
  ring

/-- The real algebra of the tenth contact: `A = |m₁|²`, `B = |m₂|²`, `C = ⟪m₁, m₂⟫`. -/
theorem tenth_alg {α t T σ₀ A B C : ℝ} (hαpos : 0 < α) (hαT : α * T = 1) (hT2 : 2 ≤ T)
    (ht0 : 0 < t) (ht1 : t < 1) (hσ₀ : 1 ≤ σ₀) (hσ₀' : 1 ≤ T - σ₀)
    (hsec : A + 2 * C + B + (1 + 2 * α) ^ 2 * t = 1) (hmp : B - 2 * C + A + t = 1)
    (hg0 : σ₀ ^ 2 * A + 2 * σ₀ * (T - σ₀) * C + (T - σ₀) ^ 2 * B = 1)
    (hmin : ∀ σ, 1 ≤ σ → 1 ≤ T - σ → 1 ≤ σ ^ 2 * A + 2 * σ * (T - σ) * C + (T - σ) ^ 2 * B)
    (hpos : ∀ σ, 0 < σ ^ 2 * A + 2 * σ * (T - σ) * C + (T - σ) ^ 2 * B) :
    TenthData α t ((B - A) / (2 * (1 - t))) ((A * B - C ^ 2) / (1 - t)) := by
  have hLt : 1 - t = A + B - 2 * C := by linarith only [hmp]
  have hL : 0 < 1 - t := by linarith only [ht1]
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = (B - A) / (2 * (1 - t)) := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = (A * B - C ^ 2) / (1 - t) := ⟨_, rfl⟩
  rw [← hδ, ← hκ]
  have key (σ : ℝ) : T ^ 2 * κ + (1 - t) * (σ - T * (1 / 2 + δ)) ^ 2 =
      σ ^ 2 * A + 2 * σ * (T - σ) * C + (T - σ) ^ 2 * B := by
    rw [hκ, hδ]; exact quad_id hLt hL.ne'
  have hS : 4 * κ + 4 * δ ^ 2 * (1 - t) = A + B + 2 * C := by
    rw [hκ, hδ]; exact sec_id hLt hL.ne'
  -- the minimum relation
  have h₀ : T ^ 2 * κ + (1 - t) * (σ₀ - T * (1 / 2 + δ)) ^ 2 = 1 := by rw [key]; exact hg0
  have hmin' : ∀ σ, 1 ≤ σ → 1 ≤ T - σ → 1 ≤ T ^ 2 * κ + (1 - t) * (σ - T * (1 / 2 + δ)) ^ 2 :=
    fun σ h1 h2 => by rw [key]; exact hmin σ h1 h2
  have hbr := seg_min hαT hL hT2 hσ₀ hσ₀' h₀ hmin'
  -- `α < 1/2`: at `α = 1/2` the segment is the single point `m₁ + m₂`, inside the ball
  have hαle : α ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_left hT2 hαpos.le
    linarith only [this, hαT]
  have hαlt : α < 1 / 2 := by
    rcases hαle.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [h] at hαT hsec
      have hT2' : T = 2 := by linarith only [hαT]
      have hs1 : σ₀ = 1 := by linarith only [hσ₀, hσ₀', hT2']
      rw [hs1, hT2'] at hg0
      have ht00 : t = 0 := by linear_combination (1 / 4 : ℝ) * hsec - (1 / 4 : ℝ) * hg0
      linarith only [ht00, ht0]
  -- `κ > 0`: the line of the segment misses the origin
  have hκpos : 0 < κ := by
    have h := key (T * (1 / 2 + δ))
    rw [sub_self, zero_pow two_ne_zero, mul_zero, add_zero] at h
    have hp := hpos (T * (1 / 2 + δ))
    rw [← h] at hp
    by_contra hk
    push Not at hk
    nlinarith only [hp, mul_nonneg (sq_nonneg T) (neg_nonneg.mpr hk)]
  exact ⟨hαpos, hαlt, hκpos, by linear_combination hS + hsec, hbr⟩

/-- **The tenth contact (Section 2.2).** -/
theorem tenth {m1 m2 : Vec d} {D : Fin 3 → Vec d} {t : ℝ} (hc : Canon u β p)
    (hd : SecData u β p m1 m2 D t) :
    TenthData (p 0 / (p 2 + p 3 + p 4)) t ((⟪m2, m2⟫ - ⟪m1, m1⟫) / (2 * (1 - t)))
      ((⟪m1, m1⟫ * ⟪m2, m2⟫ - ⟪m1, m2⟫ ^ 2) / (1 - t)) := by
  obtain ⟨T, σ₀, hαT, hT2, hσ₀, hσ₀', hg0, hmin, hz0⟩ := tenth_segment hc hd
  have hg (σ : ℝ) : ⟪σ • m1 + (T - σ) • m2, σ • m1 + (T - σ) • m2⟫ =
      σ ^ 2 * ⟪m1, m1⟫ + 2 * σ * (T - σ) * ⟪m1, m2⟫ + (T - σ) ^ 2 * ⟪m2, m2⟫ := by
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm m1 m2]
    ring
  have e1' : ⟪m1 + m2, m1 + m2⟫ = ⟪m1, m1⟫ + 2 * ⟪m1, m2⟫ + ⟪m2, m2⟫ := by
    simp only [inner_add_left, inner_add_right, real_inner_comm m2 m1]; ring
  have e2' : ⟪m2 - m1, m2 - m1⟫ = ⟪m2, m2⟫ - 2 * ⟪m1, m2⟫ + ⟪m1, m1⟫ := by
    simp only [inner_sub_left, inner_sub_right, real_inner_comm m2 m1]; ring
  have hsec := hd.sec11
  rw [e1'] at hsec
  have hmp := hd.secmp
  rw [e2'] at hmp
  have hpos (σ : ℝ) :
      0 < σ ^ 2 * ⟪m1, m1⟫ + 2 * σ * (T - σ) * ⟪m1, m2⟫ + (T - σ) ^ 2 * ⟪m2, m2⟫ := by
    rw [← hg, real_inner_self_eq_norm_sq]; exact pow_pos (norm_pos_iff.mpr (hz0 σ)) 2
  rw [hg] at hg0
  simp only [hg] at hmin
  exact tenth_alg (div_pos (hc.hp 0) (by linarith only [hc.hp 2, hc.hp 3, hc.hp 4])) hαT hT2
    hd.t_pos hd.t_lt hσ₀ hσ₀' hsec hmp hg0 hmin hpos


end FiveZones.Class
