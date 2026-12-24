/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Coverage.Sec.Canon
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-! # Three parallel triangles (Section 2.1), for every arrangement of Theorem 1.1

In the canonical frame (`canon_of`), the sections `m₁, m₂, D_h` of `FiveZones.Class.sections` give
everything. `𝓔 = span (v₀, v₁)`; `D_h` has zero distinguished readings, so it lies in
`𝓥 = 𝓔^⊥ ∩ span u`, and `w_h · D_k = v_h · D_k` (`w_h = v_h - proj_𝓔 v_h`), which is `1` for `h ≠ k`
and negative for `h = k` (the dependence). Hence the `w_h` are pairwise independent, `T = D` is the
reference triangle (equal norms `√t`, positive combination `∑ p_h D_h = 0`). `∑ p_h w_h = 0` because
`∑ p_h v_h = -(p₀ v₀ + p₁ v₁) ∈ 𝓔`. The readings on `𝓔` come from `𝓔 = span (m₁, m₂)`
(`rd_hw_E`). Each of the nine section signs is tangent; its witness is tight on every wall but
`h`, so it is the vector of the pole span with those readings, `x + ρ D_h`. -/

@[expose] public section
noncomputable section
namespace FiveZones.Coverage.Sec

open Real Set SphericalZones FiveZones FiveZones.Class
open scoped RealInnerProductSpace BigOperators

variable {d : ℕ} {u : Fin 5 → Vec d} {β : Fin 5 → ℝ} {p : Fin 5 → ℝ}
  {m1 m2 : Vec d} {D : Fin 3 → Vec d} {t : ℝ}

/-- The distinguished plane `𝓔`. -/
abbrev Ep (u : Fin 5 → Vec d) (β : Fin 5 → ℝ) : Submodule ℝ (Vec d) :=
  Submodule.span ℝ {scaled u β 0, scaled u β 1}

/-- `w_h = v_h - proj_𝓔 v_h`. -/
abbrev wv (u : Fin 5 → Vec d) (β : Fin 5 → ℝ) (h : Fin 3) : Vec d :=
  scaled u β (hw h) - (Ep u β).starProjection (scaled u β (hw h))

/-! ### Sign facts -/

theorem third : ∀ h j : Fin 3, h ≠ j → ∃ k, k ≠ h ∧ k ≠ j := by decide

theorem fin5_split : ∀ (h : Fin 3) (i : Fin 5), i ≠ hw h → i = 0 ∨ i = 1 ∨ ∃ l, l ≠ h ∧ i = hw l := by
  decide

theorem signs_B : ∀ h : Fin 3, ¬ CL (minusOn {hw h}) ∧ ¬ CA (minusOn {hw h}) ∧
    (∀ x, x ≠ hw h → ¬ CA (flip (minusOn {hw h}) x)) ∧
    (∀ l, l ≠ h → minusOn {hw h} (hw l) = true) ∧
    minusOn {hw h} 0 = true ∧ minusOn {hw h} 1 = true := by
  decide +kernel

theorem signs_Y : ∀ h : Fin 3, ¬ CL (minusOn {0, hw h}) ∧ ¬ CA (minusOn {0, hw h}) ∧
    (∀ x, x ≠ hw h → ¬ CA (flip (minusOn {0, hw h}) x)) ∧
    (∀ l, l ≠ h → minusOn {0, hw h} (hw l) = true) ∧
    minusOn {0, hw h} 0 = false ∧ minusOn {0, hw h} 1 = true := by
  decide +kernel

theorem signs_Z : ∀ h : Fin 3, ¬ CL (minusOn {1, hw h}) ∧ ¬ CA (minusOn {1, hw h}) ∧
    (∀ x, x ≠ hw h → ¬ CA (flip (minusOn {1, hw h}) x)) ∧
    (∀ l, l ≠ h → minusOn {1, hw h} (hw l) = true) ∧
    minusOn {1, hw h} 0 = true ∧ minusOn {1, hw h} 1 = false := by
  decide +kernel

/-! ### The reference triangle -/

theorem D_mem_V (hd : SecData u β p m1 m2 D t) (h : Fin 3) :
    D h ∈ (Ep u β)ᗮ ⊓ Submodule.span ℝ (Set.range u) :=
  Submodule.mem_inf.mpr ⟨mem_Eperp (hd.rd_D h).1 (hd.rd_D h).2.1, hd.D_mem h⟩

/-- `w_j · D_h = v_j · D_h`. -/
theorem inner_wv_D (hd : SecData u β p m1 m2 D t) (j h : Fin 3) :
    ⟪wv u β j, D h⟫ = rd u β (hw j) (D h) := by
  have h0 : ⟪(Ep u β).starProjection (scaled u β (hw j)), D h⟫ = 0 :=
    Submodule.inner_right_of_mem_orthogonal (Submodule.starProjection_apply_mem _ _)
      (mem_Eperp (hd.rd_D h).1 (hd.rd_D h).2.1)
  rw [inner_sub_left, h0, sub_zero]
  rfl

/-- The reading of a vertex on its own wall is negative (the dependence). -/
theorem rho_neg (hc : Canon u β p) (hd : SecData u β p m1 m2 D t) :
    ∀ h, rd u β (hw h) (D h) < 0 := by
  have hp := hc.hp
  refine fin3_cases ?_ ?_ ?_
  · have dep := rd_dep hc.dep (D 0)
    simp only [Fin.sum_univ_five] at dep
    obtain ⟨d0, d1, dl⟩ := hd.rd_D 0
    have e3 : rd u β 3 (D 0) = 1 := dl 1 (by decide)
    have e4 : rd u β 4 (D 0) = 1 := dl 2 (by decide)
    rw [d0, d1, e3, e4] at dep
    show rd u β 2 (D 0) < 0
    nlinarith [hp 2, hp 3, hp 4]
  · have dep := rd_dep hc.dep (D 1)
    simp only [Fin.sum_univ_five] at dep
    obtain ⟨d0, d1, dl⟩ := hd.rd_D 1
    have e2 : rd u β 2 (D 1) = 1 := dl 0 (by decide)
    have e4 : rd u β 4 (D 1) = 1 := dl 2 (by decide)
    rw [d0, d1, e2, e4] at dep
    show rd u β 3 (D 1) < 0
    nlinarith [hp 2, hp 3, hp 4]
  · have dep := rd_dep hc.dep (D 2)
    simp only [Fin.sum_univ_five] at dep
    obtain ⟨d0, d1, dl⟩ := hd.rd_D 2
    have e2 : rd u β 2 (D 2) = 1 := dl 0 (by decide)
    have e3 : rd u β 3 (D 2) = 1 := dl 1 (by decide)
    rw [d0, d1, e2, e3] at dep
    show rd u β 4 (D 2) < 0
    nlinarith [hp 2, hp 3, hp 4]

/-- Every two `w_h` are independent. -/
theorem wv_indep (hc : Canon u β p) (hd : SecData u β p m1 m2 D t) :
    ∀ h j, h ≠ j → LinearIndependent ℝ ![wv u β h, wv u β j] := by
  intro h j hhj
  rw [LinearIndependent.pair_iff]
  intro s s' hss
  obtain ⟨k, hkh, hkj⟩ := third h j hhj
  have ek := congrArg (fun z => ⟪z, D k⟫) hss
  have eh := congrArg (fun z => ⟪z, D h⟫) hss
  simp only [inner_add_left, real_inner_smul_left, inner_zero_left] at ek eh
  rw [inner_wv_D hd, inner_wv_D hd, (hd.rd_D k).2.2 h (Ne.symm hkh),
    (hd.rd_D k).2.2 j (Ne.symm hkj)] at ek
  rw [inner_wv_D hd, inner_wv_D hd, (hd.rd_D h).2.2 j (Ne.symm hhj)] at eh
  have hρ := rho_neg hc hd h
  have hmul : s * (rd u β (hw h) (D h) - 1) = 0 := by linear_combination eh - ek
  have hs0 : s = 0 := by
    rcases mul_eq_zero.mp hmul with h0 | h0
    · exact h0
    · exfalso; linarith
  refine ⟨hs0, ?_⟩
  rw [hs0] at ek
  linarith

/-- `∑ p_h w_h = 0`. -/
theorem sum_wv (hc : Canon u β p) : ∑ h, p (hw h) • wv u β h = 0 := by
  have hS : ∑ h, p (hw h) • scaled u β (hw h) = -(p 0 • scaled u β 0 + p 1 • scaled u β 1) := by
    have h5 := hc.dep
    rw [Fin.sum_univ_five] at h5
    rw [Fin.sum_univ_three]
    show p 2 • scaled u β 2 + p 3 • scaled u β 3 + p 4 • scaled u β 4 = _
    rw [eq_neg_iff_add_eq_zero, ← h5]
    abel
  have hmem : ∑ h, p (hw h) • scaled u β (hw h) ∈ Ep u β := by
    rw [hS]
    exact Submodule.neg_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ v0_mem_E)
      (Submodule.smul_mem _ _ v1_mem_E))
  have hlin : ∑ h, p (hw h) • wv u β h = ∑ h, p (hw h) • scaled u β (hw h) -
      (Ep u β).starProjection (∑ h, p (hw h) • scaled u β (hw h)) := by
    rw [map_sum]
    simp only [wv, map_smul, smul_sub, Finset.sum_sub_distrib]
  rw [hlin, Submodule.starProjection_eq_self_iff.mpr hmem, sub_self]

theorem D_norm (hd : SecData u β p m1 m2 D t) (a b : Fin 3) : ‖D a‖ = ‖D b‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, hd.normD, hd.normD]

theorem D_inj (hd : SecData u β p m1 m2 D t) : Function.Injective D := by
  intro a b hab
  by_contra hne
  exact hd.D_ne a b hne hab

/-! ### The nine section witnesses -/

/-- A section sign of wall `h` with distinguished readings `σ, τ` has the single weak solution
`x + ρ D_h`, `ρ = 1 + a₁ σ + a₂ τ`, for `x ∈ 𝓔` with readings `σ, τ`. -/
theorem weak_sec (hc : Canon u β p) (hd : SecData u β p m1 m2 D t) (h : Fin 3) (e : Signs 5)
    (hnl : ¬ CL e) (hna : ¬ CA e) (hfl : ∀ x, x ≠ hw h → ¬ CA (flip e x))
    (hel : ∀ l, l ≠ h → e (hw l) = true)
    {x : Vec d} (hx : x ∈ Ep u β)
    (h0 : rd u β 0 x = if e 0 then 1 else -1) (h1 : rd u β 1 x = if e 1 then 1 else -1)
    (ρ : ℝ) (hρ : ρ = 1 + (p 0 / ∑ l, p (hw l)) * rd u β 0 x + (p 1 / ∑ l, p (hw l)) * rd u β 1 x) :
    weakCell u β e = {x + ρ • D h} := by
  have hs := hc.hs
  have he : Tangent u β e := by
    refine ⟨by rwa [hc.live], ?_⟩
    have : ¬ Absent u β e := by rwa [hc.absent]
    unfold Absent at this
    exact not_not.mp this
  obtain ⟨X, hX, huniq, hspan, ht⟩ := tangent_tight hs (by norm_num) he (j₀ := hw h)
    (fun j hj => by rw [hc.absent]; exact hfl j hj)
  have hyW : x + ρ • D h ∈ Submodule.span ℝ (Set.range u) :=
    Submodule.add_mem _ (E_le hx) (Submodule.smul_mem _ _ (hd.D_mem h))
  obtain ⟨d0, d1, dl⟩ := hd.rd_D h
  have hXy : X = x + ρ • D h := by
    refine eq_of_rd_but (fun i => (hs i).ne') hc.dep (hc.hp (hw h)).ne' hspan hyW fun i hi => ?_
    rw [rd_of_tight hs (ht i hi), rd_add, rd_smul]
    rcases fin5_split h i hi with rfl | rfl | ⟨l, hl, rfl⟩
    · rw [d0, h0, mul_zero, add_zero]
    · rw [d1, h1, mul_zero, add_zero]
    · rw [hel l hl, dl l hl, rd_hw_E hc hd hx l, hρ]
      simp only [↓reduceIte]
      ring
  rw [← hXy]
  exact Set.eq_singleton_iff_unique_mem.mpr ⟨hX, huniq⟩

/-- **Section 2.1, three parallel triangles** (exact statement of `FiveZones.cov_sec`). -/
theorem cov_sec_proved (u : Fin 5 → Vec d) (β : Fin 5 → ℝ)
    (_hu : ∀ i, ‖u i‖ = 1) (hpos : ∀ i, 0 < β i) (hlt : ∀ i, β i < π / 2)
    (_hrank : Module.finrank ℝ (Submodule.span ℝ (Set.range u)) = 4)
    (hfour : ∀ s : Finset (Fin 5), s.card = 4 → LinearIndependent ℝ (fun i : s => u i))
    (hlive : (livePairs u β).card = 3) (_htan : (tangentPairs u β).card = 10)
    (p : Fin 5 → ℝ) (hp : ∀ i, 0 < p i) (hdep : ∑ i, p i • ((sin (β i))⁻¹ • u i) = 0)
    (habs : ∀ e : Signs 5, Absent u β e ↔
      (e ∈ ({minusOn {0}, minusOn ∅, minusOn {1}} : Finset (Signs 5)) ∨
        (fun i => !(e i)) ∈ ({minusOn {0}, minusOn ∅, minusOn {1}} : Finset (Signs 5)))) :
    let v : Fin 5 → Vec d := fun i => (sin (β i))⁻¹ • u i
    let E : Submodule ℝ (Vec d) := Submodule.span ℝ {v 0, v 1}
    let V : Submodule ℝ (Vec d) := Eᗮ ⊓ Submodule.span ℝ (Set.range u)
    let w : Fin 3 → Vec d := fun h => v (hw h) - E.starProjection (v (hw h))
    let a₁ : ℝ := p 0 / ∑ h, p (hw h)
    let a₂ : ℝ := p 1 / ∑ h, p (hw h)
    (∀ h j, h ≠ j → LinearIndependent ℝ ![w h, w j]) ∧
    ∑ h, p (hw h) • w h = 0 ∧
    (∀ x ∈ E, ∀ h, ⟪v (hw h), x⟫ = -a₁ * ⟪v 0, x⟫ - a₂ * ⟪v 1, x⟫) ∧
    ∃ T : Fin 3 → Vec d, Function.Injective T ∧ (∀ h, T h ∈ V) ∧
      (∀ h j, j ≠ h → ⟪w j, T h⟫ = 1) ∧ (∀ h, ⟪w h, T h⟫ < 1) ∧
      (∃ q : Fin 3 → ℝ, (∀ h, 0 < q h) ∧ ∑ h, q h • T h = 0) ∧
      ‖T 0‖ = ‖T 1‖ ∧ ‖T 1‖ = ‖T 2‖ ∧
      (∀ x ∈ E, ⟪v 0, x⟫ = 1 → ⟪v 1, x⟫ = 1 → ∀ h,
        weakCell u β (minusOn {hw h}) = {x + (1 + a₁ + a₂) • T h}) ∧
      (∀ x ∈ E, ⟪v 0, x⟫ = -1 → ⟪v 1, x⟫ = 1 → ∀ h,
        weakCell u β (minusOn {0, hw h}) = {x + (1 - a₁ + a₂) • T h}) ∧
      (∀ x ∈ E, ⟪v 0, x⟫ = 1 → ⟪v 1, x⟫ = -1 → ∀ h,
        weakCell u β (minusOn {1, hw h}) = {x + (1 + a₁ - a₂) • T h}) := by
  intro v E V w a₁ a₂
  have hc := canon_of u β hpos hlt hfour hlive p hp hdep habs
  obtain ⟨m1, m2, D, t, hd⟩ := sections hc
  refine ⟨wv_indep hc hd, sum_wv hc, fun x hx h => rd_hw_E hc hd hx h, D, D_inj hd,
    fun h => D_mem_V hd h, fun h j hjh => ?_, fun h => ?_,
    ⟨fun h => p (hw h), fun h => hp _, hd.sumD⟩, D_norm hd 0 1, D_norm hd 1 2, ?_, ?_, ?_⟩
  · show ⟪wv u β j, D h⟫ = 1
    rw [inner_wv_D hd]
    exact (hd.rd_D h).2.2 j hjh
  · show ⟪wv u β h, D h⟫ < 1
    rw [inner_wv_D hd]
    linarith [rho_neg hc hd h]
  · intro x hx hx0 hx1 h
    obtain ⟨n1, n2, n3, n4, n5, n6⟩ := signs_B h
    have r0 : rd u β 0 x = 1 := hx0
    have r1 : rd u β 1 x = 1 := hx1
    exact weak_sec hc hd h _ n1 n2 n3 n4 hx (by rw [r0, n5]; simp) (by rw [r1, n6]; simp) _
      (by rw [r0, r1]; ring)
  · intro x hx hx0 hx1 h
    obtain ⟨n1, n2, n3, n4, n5, n6⟩ := signs_Y h
    have r0 : rd u β 0 x = -1 := hx0
    have r1 : rd u β 1 x = 1 := hx1
    exact weak_sec hc hd h _ n1 n2 n3 n4 hx (by rw [r0, n5]; simp) (by rw [r1, n6]; simp) _
      (by rw [r0, r1]; ring)
  · intro x hx hx0 hx1 h
    obtain ⟨n1, n2, n3, n4, n5, n6⟩ := signs_Z h
    have r0 : rd u β 0 x = 1 := hx0
    have r1 : rd u β 1 x = -1 := hx1
    exact weak_sec hc hd h _ n1 n2 n3 n4 hx (by rw [r0, n5]; simp) (by rw [r1, n6]; simp) _
      (by rw [r0, r1]; ring)

end FiveZones.Coverage.Sec
