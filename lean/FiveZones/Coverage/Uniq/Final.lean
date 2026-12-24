/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Class.Converse
public import FiveZones.Assembly
public import FiveZones.Lens.Setup
public import FiveZones.FamilyFacts.Facts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-! # Uniqueness of the parameters (abstract and Proposition 2.2)

Two admissible parameter points whose arrangements agree up to an isometry `Φ`, a relabelling `σ`
and a reorientation `τ` of the poles have the same `α`, the same `t` and the same angles up to
order (`cov_uniq_proved`).

1. `σ` keeps the distinguished walls `{0, 1}`. A live sign of `p` pulls back to a live sign of `q`
   (`live_transport`). Every live sign of `q` has equal signs on the walls `0, 1`, and the three
   live signs `minusOn {2,3}, {2,4}, {3,4}` of `p` then force `{σ 0, σ 1} = {0, 1}` (`pair01`).
2. The half-widths give the norms of the scaled poles (`sin β = 1/|v|`), and the scaled Gram
   matrix agrees up to the signs `±1` of the reorientation (`gram_tr`). With `la, lb` the first
   coordinates of `v₀, v₁` (`la + lb = H₀`) and `g = α H₀`: `|v₀|² + |v₁|² = la² + lb² + 2H²`,
   `|⟨v₀, v_h⟩| + |⟨v₁, v_h⟩| = (la + lb) g`, `|⟨v₀, v_h⟩| |⟨v₁, v_h⟩| = la lb g²`, and the sign-free
   triple product `⟨v₀, v₁⟩⟨v₁, v_h⟩⟨v_h, v₀⟩ = (la lb - H²) la lb g²`. These determine `H₀`, `g`,
   `la lb` and `H²`, hence `α` and `t` (`uniq_algebra`), with no case split on the branch.
3. Then `|v_h|² = g² + 1/(s z_h)²` gives `z_h`, hence `A_h`, matching the horizontal walls by `σ`. -/

@[expose] public section
noncomputable section
namespace FiveZones.Coverage.Uniq

open Real Set SphericalZones
open scoped RealInnerProductSpace BigOperators

/-! ## Step 1: the relabelling keeps the distinguished walls -/

/-- A live sign of `p` pulls back to a live sign of `q`. -/
theorem live_transport {p q : Params} (Φ : Vec 4 ≃ₗᵢ[ℝ] Vec 4) (σ : Equiv.Perm (Fin 5))
    (τ : Fin 5 → Bool) (hpole : ∀ i, reorient σ τ p.pole i = Φ (q.pole i))
    (hwidth : ∀ i, p.width (σ i) = q.width i) (f : Signs 5) (hf : Live p.pole p.width f) :
    Live q.pole q.width ((signMap σ τ).symm f) := by
  obtain ⟨y, hy1, hy⟩ := hf
  refine ⟨Φ.symm y, by rw [LinearIsometryEquiv.norm_map]; exact hy1, fun i => ?_⟩
  have hfe : signMap σ τ ((signMap σ τ).symm f) = f := (signMap σ τ).apply_symm_apply f
  have h1 : Φ (oriented q.pole ((signMap σ τ).symm f) i) =
      oriented (reorient σ τ p.pole) ((signMap σ τ).symm f) i := by
    unfold oriented
    rw [hpole i]
    split_ifs <;> simp
  have h2 : ⟪oriented q.pole ((signMap σ τ).symm f) i, Φ.symm y⟫ = ⟪oriented p.pole f (σ i), y⟫ := by
    rw [← Φ.inner_map_map, Φ.apply_symm_apply, h1, oriented_reorient, hfe]
  rw [h2, ← hwidth i]
  exact hy (σ i)

/-- The live signs of the family have equal signs on the walls `0, 1`. -/
theorem cls_e01 : ∀ e : Signs 5,
    (e ∈ ({minusOn {2, 3}, minusOn {2, 4}, minusOn {3, 4}} : Finset (Signs 5)) ∨
      reverseSigns e ∈ ({minusOn {2, 3}, minusOn {2, 4}, minusOn {3, 4}} : Finset (Signs 5))) →
    e 0 = e 1 := by
  decide

/-- `{0, 1}` is the only pair of walls on which the relative sign of the three live signs
`minusOn {2,3}, {2,4}, {3,4}` is constant. -/
theorem pair01 : ∀ a b : Fin 5, ∀ s r : Bool, a ≠ b →
    decide ((minusOn {2, 3} : Signs 5) a = s) = decide ((minusOn {2, 3} : Signs 5) b = r) →
    decide ((minusOn {2, 4} : Signs 5) a = s) = decide ((minusOn {2, 4} : Signs 5) b = r) →
    decide ((minusOn {3, 4} : Signs 5) a = s) = decide ((minusOn {3, 4} : Signs 5) b = r) →
    (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by
  decide

theorem sigma01 {p q : Params} (hp : p.Admissible) (hq : q.Admissible) (Φ : Vec 4 ≃ₗᵢ[ℝ] Vec 4)
    (σ : Equiv.Perm (Fin 5)) (τ : Fin 5 → Bool) (hpole : ∀ i, reorient σ τ p.pole i = Φ (q.pole i))
    (hwidth : ∀ i, p.width (σ i) = q.width i) :
    (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0) := by
  have hLp := (Class.prop_2_2_converse_proof p hp).2.2.2.2.2.2.2.2
  have hLq := (Class.prop_2_2_converse_proof q hq).2.2.2.2.2.2.2.2
  have hcond : ∀ f : Signs 5,
      f ∈ ({minusOn {2, 3}, minusOn {2, 4}, minusOn {3, 4}} : Finset (Signs 5)) →
      decide (f (σ 0) = τ 0) = decide (f (σ 1) = τ 1) := by
    intro f hf
    have hl := live_transport Φ σ τ hpole hwidth f ((hLp f).2 (Or.inl hf))
    exact cls_e01 _ ((hLq _).1 hl)
  exact pair01 (σ 0) (σ 1) (τ 0) (τ 1) (σ.injective.ne (by decide))
    (hcond _ (by decide)) (hcond _ (by decide)) (hcond _ (by decide))

theorem hw_inj : ∀ a b : Fin 3, hw a = hw b → a = b := by decide

theorem hw_ne0 : ∀ h : Fin 3, hw h ≠ 0 := by decide

theorem hw_ne1 : ∀ h : Fin 3, hw h ≠ 1 := by decide

/-- The relabelling maps horizontal walls to horizontal walls. -/
theorem sigma_hw {σ : Equiv.Perm (Fin 5)} (h01 : (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0))
    (h : Fin 3) : ∃ k : Fin 3, σ (hw h) = hw k := by
  have n0 : σ (hw h) ≠ σ 0 := σ.injective.ne (hw_ne0 h)
  have n1 : σ (hw h) ≠ σ 1 := σ.injective.ne (hw_ne1 h)
  rcases FamilyFacts.fin5_cases (σ (hw h)) with e | e | ⟨k, e⟩
  · rcases h01 with ⟨a, b⟩ | ⟨a, b⟩
    exacts [absurd (e.trans a.symm) n0, absurd (e.trans b.symm) n1]
  · rcases h01 with ⟨a, b⟩ | ⟨a, b⟩
    exacts [absurd (e.trans b.symm) n1, absurd (e.trans a.symm) n0]
  · exact ⟨k, e⟩

/-! ## Step 2: norms and the scaled Gram matrix -/

/-- The sign `±1` of a reorientation. -/
def sg (b : Bool) : ℝ := if b then 1 else -1

theorem sg_sq (b : Bool) : sg b * sg b = 1 := by
  cases b <;> norm_num [sg]

theorem sg_triple (a b c : Bool) (x y z : ℝ) :
    sg a * sg b * x * (sg b * sg c * y) * (sg c * sg a * z) = x * y * z := by
  calc sg a * sg b * x * (sg b * sg c * y) * (sg c * sg a * z) =
      (sg a * sg a) * (sg b * sg b) * (sg c * sg c) * (x * y * z) := by ring
    _ = x * y * z := by rw [sg_sq, sg_sq, sg_sq]; ring

theorem eq_of_sg {a b : Bool} {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : -x = sg a * sg b * -y) :
    x = y := by
  cases a <;> cases b <;> norm_num [sg] at h <;> linarith

theorem norm_tr {p q : Params} (hp : p.Admissible) (hq : q.Admissible) {σ : Equiv.Perm (Fin 5)}
    (hwidth : ∀ i, p.width (σ i) = q.width i) (i : Fin 5) :
    ‖q.scaledPole i‖ = ‖p.scaledPole (σ i)‖ := by
  have h := (Class.psin hp (σ i)).symm.trans ((congrArg sin (hwidth i)).trans (Class.psin hq i))
  have h0 := Class.norm_v_gt hp (σ i)
  have h1 := Class.norm_v_gt hq i
  rw [div_eq_div_iff (by linarith) (by linarith)] at h
  linarith

theorem gram_tr {p q : Params} (hp : p.Admissible) (hq : q.Admissible) (Φ : Vec 4 ≃ₗᵢ[ℝ] Vec 4)
    (σ : Equiv.Perm (Fin 5)) (τ : Fin 5 → Bool) (hpole : ∀ i, reorient σ τ p.pole i = Φ (q.pole i))
    (hwidth : ∀ i, p.width (σ i) = q.width i) (i j : Fin 5) :
    ⟪q.scaledPole i, q.scaledPole j⟫ =
      sg (τ i) * sg (τ j) * ⟪p.scaledPole (σ i), p.scaledPole (σ j)⟫ := by
  have hu : ∀ i, Φ (q.pole i) = sg (τ i) • p.pole (σ i) := by
    intro i
    rw [← hpole i]
    unfold reorient sg
    cases τ i <;> simp
  have hN := norm_tr hp hq hwidth
  have hq_i := Class.v_eq_pole hq i
  have hq_j := Class.v_eq_pole hq j
  have hp_i := Class.v_eq_pole hp (σ i)
  have hp_j := Class.v_eq_pole hp (σ j)
  calc ⟪q.scaledPole i, q.scaledPole j⟫ =
      ‖q.scaledPole i‖ * ‖q.scaledPole j‖ * ⟪Φ (q.pole i), Φ (q.pole j)⟫ := by
        rw [Φ.inner_map_map]
        conv_lhs => rw [hq_i, hq_j]
        rw [real_inner_smul_left, real_inner_smul_right]
        ring
    _ = sg (τ i) * sg (τ j) *
        ⟪‖p.scaledPole (σ i)‖ • p.pole (σ i), ‖p.scaledPole (σ j)‖ • p.pole (σ j)⟫ := by
        rw [hu i, hu j, hN i, hN j, real_inner_smul_left, real_inner_smul_right,
          real_inner_smul_left, real_inner_smul_right]
        ring
    _ = sg (τ i) * sg (τ j) * ⟪p.scaledPole (σ i), p.scaledPole (σ j)⟫ := by
        rw [← hp_i, ← hp_j]

/-! ## The family values -/

theorem inner01 (p : Params) :
    ⟪p.scaledPole 0, p.scaledPole 1⟫ = Lens.la p * Lens.lb p - p.H ^ 2 := by
  rw [Class.rd0x]
  show (1 / 2 + p.δ) * p.H0 * ((1 / 2 - p.δ) * p.H0) + p.H * -p.H = _
  unfold Lens.la Lens.lb
  ring

theorem inner0h (p : Params) (m : Fin 3) :
    ⟪p.scaledPole 0, p.scaledPole (hw m)⟫ = -(Lens.la p * (p.α * p.H0)) := by
  rw [Class.rd0x, FamilyFacts.scaledPole_hw, FamilyFacts.horizPole_apply_zero]
  show (1 / 2 + p.δ) * p.H0 * -(p.α * p.H0) + p.H * 0 = _
  unfold Lens.la
  ring

theorem inner1h (p : Params) (m : Fin 3) :
    ⟪p.scaledPole 1, p.scaledPole (hw m)⟫ = -(Lens.lb p * (p.α * p.H0)) := by
  rw [Class.rd1x, FamilyFacts.scaledPole_hw, FamilyFacts.horizPole_apply_zero]
  show (1 / 2 - p.δ) * p.H0 * -(p.α * p.H0) - p.H * 0 = _
  unfold Lens.lb
  ring

theorem normsq_h (p : Params) (m : Fin 3) :
    ‖p.scaledPole (hw m)‖ ^ 2 = (p.α * p.H0) ^ 2 + 1 / (p.s * p.z m) ^ 2 := by
  rw [FamilyFacts.scaledPole_hw, FamilyFacts.norm_sq_horizPole]

theorem fam_pos {p : Params} (hp : p.Admissible) :
    0 < Lens.la p ∧ 0 < Lens.lb p ∧ 0 < p.α * p.H0 := by
  have F := Class.famFacts hp
  have hδ := F.S.δ_nonneg
  have hM := F.S.M
  have hαt := mul_pos F.S.α_pos F.S.t_pos
  have h1t : 0 < 1 - p.t := by linarith [F.t1]
  have hD : 0 < 1 / 2 - p.δ := by
    by_contra hneg
    push Not at hneg
    nlinarith
  refine ⟨?_, ?_, mul_pos F.S.α_pos F.P_pos⟩
  · unfold Lens.la; exact mul_pos (by linarith) F.P_pos
  · unfold Lens.lb; exact mul_pos hD F.P_pos

/-! ## The algebra -/

/-- `H₀`, `g = α H₀` and `H²` from the sign-free data; `X₀, X₁` are `la, lb` in some order. -/
theorem uniq_algebra {la lb H g H0 α la' lb' H' g' H0' α' X0 X1 : ℝ}
    (hs : la + lb = H0) (hs' : la' + lb' = H0') (hg : g = α * H0) (hg' : g' = α' * H0')
    (hla : 0 < la) (hlb : 0 < lb) (hg0 : 0 < g) (hla' : 0 < la') (hlb' : 0 < lb')
    (hX : X0 + X1 = la + lb) (hXX : X0 * X1 = la * lb)
    (e1 : la' ^ 2 + H' ^ 2 + (lb' ^ 2 + H' ^ 2) = X0 ^ 2 + H ^ 2 + (X1 ^ 2 + H ^ 2))
    (c0 : la' * g' = X0 * g) (c1 : lb' * g' = X1 * g)
    (e4 : (la' * lb' - H' ^ 2) * (lb' * g') * (la' * g') =
      (X0 * X1 - H ^ 2) * (X1 * g) * (X0 * g)) :
    α' = α ∧ H' ^ 2 = H ^ 2 ∧ g' = g := by
  have hH0 : 0 < H0 := by linarith
  have hH0' : 0 < H0' := by linarith
  have hP : 0 < X0 * X1 * (g * g) := by rw [hXX]; positivity
  have ed : la' * lb' - H' ^ 2 = X0 * X1 - H ^ 2 := by
    have e4' : (la' * lb' - H' ^ 2) * (X0 * X1 * (g * g)) =
        (X0 * X1 - H ^ 2) * (X0 * X1 * (g * g)) := by
      rw [c0, c1] at e4
      linear_combination e4
    exact mul_right_cancel₀ hP.ne' e4'
  have hsq : H0' ^ 2 = H0 ^ 2 := by
    rw [← hs, ← hs']
    linear_combination e1 + 2 * ed + (X0 + X1 + la + lb) * hX
  have hHH : H0' = H0 := (pow_left_inj₀ hH0'.le hH0.le two_ne_zero).1 hsq
  have hgg : g' = g := by
    have h2 : g' * H0' = g * H0 := by
      rw [← hs', ← hs]
      linear_combination c0 + c1 + g * hX
    rw [hHH] at h2
    exact mul_right_cancel₀ hH0.ne' h2
  have hαα : α' = α := by
    have h3 : α' * H0 = α * H0 := by linear_combination (-α') * hHH - hg' + hgg + hg
    exact mul_right_cancel₀ hH0.ne' h3
  have hl0 : la' = X0 := by
    rw [hgg] at c0
    exact mul_right_cancel₀ hg0.ne' c0
  have hl1 : lb' = X1 := by
    rw [hgg] at c1
    exact mul_right_cancel₀ hg0.ne' c1
  refine ⟨hαα, ?_, hgg⟩
  rw [hl0, hl1] at ed
  linarith

/-! ## Step 2 assembled, step 3 and the theorem -/

/-- `α`, `H²` and `α H₀` agree, for `σ 0 = A`, `σ 1 = B` with matched family values `X₀, X₁`
(`la, lb` in the order of `A, B`). -/
theorem core {p q : Params} (hp : p.Admissible) (hq : q.Admissible) (Φ : Vec 4 ≃ₗᵢ[ℝ] Vec 4)
    (σ : Equiv.Perm (Fin 5)) (τ : Fin 5 → Bool) (hpole : ∀ i, reorient σ τ p.pole i = Φ (q.pole i))
    (hwidth : ∀ i, p.width (σ i) = q.width i) {A B : Fin 5} (hA : σ 0 = A) (hB : σ 1 = B)
    {k : Fin 3} (hk : σ (hw 0) = hw k) {X0 X1 : ℝ}
    (hX0 : ‖p.scaledPole A‖ ^ 2 = X0 ^ 2 + p.H ^ 2) (hX1 : ‖p.scaledPole B‖ ^ 2 = X1 ^ 2 + p.H ^ 2)
    (hAB : ⟪p.scaledPole A, p.scaledPole B⟫ = X0 * X1 - p.H ^ 2)
    (hAk : ⟪p.scaledPole A, p.scaledPole (hw k)⟫ = -(X0 * (p.α * p.H0)))
    (hBk : ⟪p.scaledPole B, p.scaledPole (hw k)⟫ = -(X1 * (p.α * p.H0)))
    (hX0p : 0 < X0) (hX1p : 0 < X1)
    (hX : X0 + X1 = Lens.la p + Lens.lb p) (hXX : X0 * X1 = Lens.la p * Lens.lb p) :
    q.α = p.α ∧ q.H ^ 2 = p.H ^ 2 ∧ q.α * q.H0 = p.α * p.H0 := by
  obtain ⟨pla, plb, pg⟩ := fam_pos hp
  obtain ⟨qla, qlb, qg⟩ := fam_pos hq
  have hN := norm_tr hp hq hwidth
  have hG := gram_tr hp hq Φ σ τ hpole hwidth
  have n0 : ‖q.scaledPole 0‖ ^ 2 = X0 ^ 2 + p.H ^ 2 := by rw [hN 0, hA, hX0]
  have n1 : ‖q.scaledPole 1‖ ^ 2 = X1 ^ 2 + p.H ^ 2 := by rw [hN 1, hB, hX1]
  rw [Lens.normsq_v0] at n0
  rw [Lens.normsq_v1] at n1
  have g0 := hG 0 (hw 0)
  rw [hA, hk, hAk, inner0h] at g0
  have g1 := hG 1 (hw 0)
  rw [hB, hk, hBk, inner1h] at g1
  have c0 := eq_of_sg (mul_pos qla qg) (mul_pos hX0p pg) g0
  have c1 := eq_of_sg (mul_pos qlb qg) (mul_pos hX1p pg) g1
  have t3 : ⟪q.scaledPole 0, q.scaledPole 1⟫ * ⟪q.scaledPole 1, q.scaledPole (hw 0)⟫ *
      ⟪q.scaledPole (hw 0), q.scaledPole 0⟫ = ⟪p.scaledPole A, p.scaledPole B⟫ *
      ⟪p.scaledPole B, p.scaledPole (hw k)⟫ * ⟪p.scaledPole (hw k), p.scaledPole A⟫ := by
    rw [hG 0 1, hG 1 (hw 0), hG (hw 0) 0, sg_triple, hA, hB, hk]
  rw [inner01, inner1h, real_inner_comm (q.scaledPole 0) (q.scaledPole (hw 0)), inner0h, hAB, hBk,
    real_inner_comm (p.scaledPole A) (p.scaledPole (hw k)), hAk] at t3
  exact uniq_algebra (la := Lens.la p) (lb := Lens.lb p) (H := p.H) (g := p.α * p.H0)
    (H0 := p.H0) (α := p.α) (la' := Lens.la q) (lb' := Lens.lb q) (H' := q.H)
    (g' := q.α * q.H0) (H0' := q.H0) (α' := q.α)
    (by unfold Lens.la Lens.lb; ring) (by unfold Lens.la Lens.lb; ring) rfl rfl
    pla plb pg qla qlb hX hXX (by linarith) c0 c1 (by linear_combination t3)

/-- **Uniqueness of the parameters** (abstract and Proposition 2.2): two admissible parameter points whose arrangements agree up
to an isometry, a relabelling and a reorientation of the poles have the same `α`, the same `t` and
the same angles up to order. -/
theorem cov_uniq_proved (p q : Params) (hp : p.Admissible) (hq : q.Admissible)
    (Φ : Vec 4 ≃ₗᵢ[ℝ] Vec 4) (σ : Equiv.Perm (Fin 5)) (τ : Fin 5 → Bool)
    (hpole : ∀ i, reorient σ τ p.pole i = Φ (q.pole i)) (hwidth : ∀ i, p.width (σ i) = q.width i) :
    p.α = q.α ∧ p.t = q.t ∧ ∃ ρ : Equiv.Perm (Fin 3), ∀ h, p.A (ρ h) = q.A h := by
  have h01 := sigma01 hp hq Φ σ τ hpole hwidth
  choose ρf hρf using sigma_hw h01
  obtain ⟨pla, plb, pg⟩ := fam_pos hp
  have key : q.α = p.α ∧ q.H ^ 2 = p.H ^ 2 ∧ q.α * q.H0 = p.α * p.H0 := by
    rcases h01 with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact core hp hq Φ σ τ hpole hwidth ha hb (hρf 0) (Lens.normsq_v0 p) (Lens.normsq_v1 p)
        (inner01 p) (inner0h p _) (inner1h p _) pla plb rfl rfl
    · exact core hp hq Φ σ τ hpole hwidth ha hb (hρf 0) (Lens.normsq_v1 p) (Lens.normsq_v0 p)
        (by rw [real_inner_comm, inner01]; ring) (inner1h p _) (inner0h p _) plb pla (by ring)
        (by ring)
  obtain ⟨hα, hH, hg⟩ := key
  have Fp := Class.famFacts hp
  have Fq := Class.famFacts hq
  have htt : p.t = q.t := by
    have h1 : q.H ^ 2 * (1 - q.t) = q.H ^ 2 * (1 - p.t) := by rw [Fq.hH, hH, Fp.hH]
    have := mul_left_cancel₀ (pow_pos Fq.H_pos 2).ne' h1
    linarith
  refine ⟨hα.symm, htt, ?_⟩
  have hinj : Function.Injective ρf := fun a b hab =>
    hw_inj a b (σ.injective ((hρf a).trans ((congrArg hw hab).trans (hρf b).symm)))
  refine ⟨Equiv.ofBijective ρf ⟨hinj, Finite.injective_iff_surjective.1 hinj⟩, fun h => ?_⟩
  show p.A (ρf h) = q.A h
  have hn := norm_tr hp hq hwidth (hw h)
  rw [hρf h] at hn
  have hn2 : ‖q.scaledPole (hw h)‖ ^ 2 = ‖p.scaledPole (hw (ρf h))‖ ^ 2 := by rw [hn]
  rw [normsq_h, normsq_h, hg] at hn2
  have hss : q.s = p.s := by unfold Params.s; rw [htt]
  have h1 : 1 / (q.s * q.z h) ^ 2 = 1 / (p.s * p.z (ρf h)) ^ 2 := by linarith
  rw [div_eq_div_iff (pow_pos (mul_pos Fq.s_pos (Fq.z_pos h)) 2).ne'
    (pow_pos (mul_pos Fp.s_pos (Fp.z_pos (ρf h))) 2).ne', hss] at h1
  have hz2 : p.z (ρf h) ^ 2 = q.z h ^ 2 := by
    have h2 : p.s ^ 2 * p.z (ρf h) ^ 2 = p.s ^ 2 * q.z h ^ 2 := by linear_combination h1
    exact mul_left_cancel₀ (pow_pos Fp.s_pos 2).ne' h2
  have hz : p.z (ρf h) = q.z h :=
    (pow_left_inj₀ (Fp.z_pos _).le (Fq.z_pos h).le two_ne_zero).1 hz2
  exact Real.injOn_cos ⟨(hp.A_pos _).le, by linarith [hp.A_lt (ρf h), pi_pos]⟩
    ⟨(hq.A_pos h).le, by linarith [hq.A_lt h, pi_pos]⟩ hz

end FiveZones.Coverage.Uniq
