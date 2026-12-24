/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Equal.Inter
public import FiveZones.Equal.Rows
public import Mathlib.Analysis.Real.Pi.Bounds

/-! # Sections 4.3-4.4: the interior rows satisfy the row bounds -/

@[expose] public section
noncomputable section
namespace FiveZones
namespace Equal

open Real SphericalZones

/-- Inequality (S4τ) at `E = s²/(1-s²)`, `K₀ = s/(1-s²)`, `τ² = K₀² + ep/eq`, from its polynomial
form (multiplied by `eq (1 - s²)³`). -/
theorem S4_of_poly {α s ep eq : ℝ} (hD : 0 < 1 - s ^ 2) (heq : 0 < eq)
    (hc : eq * (s ^ 2 + α) ^ 2 * (1 - s ^ 2) + eq * s ^ 2 * (1 - s ^ 2) ^ 2 +
        eq * α ^ 2 * (1 - s ^ 2) ^ 3 - (eq * s ^ 2 + ep * (1 - s ^ 2) ^ 2) * (1 - s ^ 2) +
        2 * α * s ^ 2 * (eq * s ^ 2 + ep * (1 - s ^ 2) ^ 2) +
        2 * α ^ 2 * (eq * s ^ 2 + ep * (1 - s ^ 2) ^ 2) ≤
      2 * α * (1 + α) * s * (eq * (1 - s ^ 2) ^ 2 + (eq * s ^ 2 + ep * (1 - s ^ 2) ^ 2))) :
    (α * (1 + s ^ 2 / (1 - s ^ 2)) + s ^ 2 / (1 - s ^ 2)) ^ 2 + s ^ 2 / (1 - s ^ 2) + α ^ 2 -
        ((s / (1 - s ^ 2)) ^ 2 + ep / eq) *
          (1 - 2 * α * (α * (1 + 2 * (s ^ 2 / (1 - s ^ 2))) + s ^ 2 / (1 - s ^ 2)) +
            2 * α ^ 2 * (s ^ 2 / (1 - s ^ 2))) ≤
      2 * α * (1 + ((s / (1 - s ^ 2)) ^ 2 + ep / eq)) * (s / (1 - s ^ 2)) * (1 + α) := by
  have hD0 := hD.ne'
  have heq0 := heq.ne'
  have hM : 0 < eq * (1 - s ^ 2) ^ 3 := by positivity
  apply le_of_mul_le_mul_right _ hM
  have e1 : ((α * (1 + s ^ 2 / (1 - s ^ 2)) + s ^ 2 / (1 - s ^ 2)) ^ 2 + s ^ 2 / (1 - s ^ 2) +
      α ^ 2 - ((s / (1 - s ^ 2)) ^ 2 + ep / eq) *
        (1 - 2 * α * (α * (1 + 2 * (s ^ 2 / (1 - s ^ 2))) + s ^ 2 / (1 - s ^ 2)) +
          2 * α ^ 2 * (s ^ 2 / (1 - s ^ 2)))) * (eq * (1 - s ^ 2) ^ 3) =
      eq * (s ^ 2 + α) ^ 2 * (1 - s ^ 2) + eq * s ^ 2 * (1 - s ^ 2) ^ 2 +
        eq * α ^ 2 * (1 - s ^ 2) ^ 3 - (eq * s ^ 2 + ep * (1 - s ^ 2) ^ 2) * (1 - s ^ 2) +
        2 * α * s ^ 2 * (eq * s ^ 2 + ep * (1 - s ^ 2) ^ 2) +
        2 * α ^ 2 * (eq * s ^ 2 + ep * (1 - s ^ 2) ^ 2) := by
    field_simp <;> ring
  have e2 : (2 * α * (1 + ((s / (1 - s ^ 2)) ^ 2 + ep / eq)) * (s / (1 - s ^ 2)) * (1 + α)) *
      (eq * (1 - s ^ 2) ^ 3) =
      2 * α * (1 + α) * s * (eq * (1 - s ^ 2) ^ 2 + (eq * s ^ 2 + ep * (1 - s ^ 2) ^ 2)) := by
    field_simp <;> ring
  rw [e1, e2]
  exact hc

/-- `√τ² cos (s D₀) ≤ sin (s D₀)` from the polynomial comparison of the Taylor bounds. -/
theorem tan_of_poly {s t D0 ε : ℝ} (hs2 : s ^ 2 = t) (hs : 0 ≤ s) (hD0 : 0 ≤ D0)
    (ht1 : 0 < 1 - t) (hε : 0 ≤ ε) (hsD : s * D0 ≤ 3 / 2)
    (hc : (t + ε * (1 - t) ^ 2) *
        (1 - t * D0 ^ 2 / 2 + t ^ 2 * D0 ^ 4 / 24 - t ^ 3 * D0 ^ 6 / 720 + t ^ 4 * D0 ^ 8 / 40320) ^ 2
        ≤ t * D0 ^ 2 * (1 - t * D0 ^ 2 / 6 + t ^ 2 * D0 ^ 4 / 120 - t ^ 3 * D0 ^ 6 / 5040) ^ 2 *
          (1 - t) ^ 2) :
    √((s / (1 - t)) ^ 2 + ε) * cos (s * D0) ≤ sin (s * D0) := by
  set x := s * D0 with hx
  have hx0 : 0 ≤ x := by positivity
  set Q := 1 - t * D0 ^ 2 / 2 + t ^ 2 * D0 ^ 4 / 24 - t ^ 3 * D0 ^ 6 / 720 + t ^ 4 * D0 ^ 8 / 40320
    with hQ
  set P := 1 - t * D0 ^ 2 / 6 + t ^ 2 * D0 ^ 4 / 120 - t ^ 3 * D0 ^ 6 / 5040 with hP
  have hC8 : 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 = Q := by
    rw [hQ, hx, ← hs2]; ring
  have hS7 : x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 = s * D0 * P := by
    rw [hP, hx, ← hs2]; ring
  have hcos : cos x ≤ Q := hC8 ▸ cos_le8 hx0
  have hsin : s * D0 * P ≤ sin x := hS7 ▸ sin_ge7 hx0
  have hS0 : 0 ≤ s * D0 * P := by
    rw [← hS7]
    have hx2 : x ^ 2 ≤ (3 / 2) ^ 2 := pow_le_pow_left₀ hx0 hsD 2
    have h1 : 0 ≤ x * (1 - x ^ 2 / 6) := mul_nonneg hx0 (by linarith)
    have h2 : 0 ≤ x ^ 5 * (1 / 120 - x ^ 2 / 5040) := mul_nonneg (pow_nonneg hx0 5) (by linarith)
    linarith
  set τ := √((s / (1 - t)) ^ 2 + ε) with hτ
  have hτ0 : 0 ≤ τ := Real.sqrt_nonneg _
  have hτ2 : τ ^ 2 = (s / (1 - t)) ^ 2 + ε := Real.sq_sqrt (by positivity)
  have hτQ : τ * Q ≤ s * D0 * P := by
    apply le_of_sq_le_sq' hS0
    rw [mul_pow, hτ2, mul_pow, mul_pow, hs2]
    have e : ((s / (1 - t)) ^ 2 + ε) = (t + ε * (1 - t) ^ 2) / (1 - t) ^ 2 := by
      rw [div_pow, hs2]; field_simp
    rw [e, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith [hc]
  calc τ * cos x ≤ τ * Q := mul_le_mul_of_nonneg_left hcos hτ0
    _ ≤ s * D0 * P := hτQ
    _ ≤ sin x := hsin

set_option maxHeartbeats 4000000 in
/-- **The row bounds on the interior branch.** -/
theorem inter_rowB {p : Params} (A : InterA p) (c : RowC)
    (tlo thi Elo Ehi bhi slo glo ep eq : ℝ)
    (htlo : tlo ≤ p.t) (hthi : p.t ≤ thi)
    (hsh : thi ≤ c.sh ^ 2) (hsh0 : 0 ≤ c.sh) (hslo : slo ^ 2 ≤ tlo) (hslo0 : 0 ≤ slo)
    (hElo : Elo ≤ tlo * (1 + Elo)) (hEhi : thi * (1 + Ehi) ≤ Ehi) (hElo0 : 0 ≤ Elo)
    (hEhi0 : 0 ≤ Ehi)
    (h3 : 2 * (Ehi + (1 + 2 * Ehi) / 10) ≤ 3)
    (hbhi : ∀ b E : ℝ, 1 ≤ b → b ≤ 3 → E ≤ Ehi → 0 ≤ b ^ 2 - 10 * b + 12 * E + 1 → b ≤ bhi)
    (hK : c.K = 0)
    (hcr0 : 0 ≤ c.cr) (hcr : 1 ≤ c.cr ^ 2 * (2 + Elo))
    (hIlo0 : 0 ≤ c.Ilo)
    (hI : ∀ b E : ℝ, 1 ≤ b → E ≤ b → b ≤ bhi → Elo ≤ E → E ≤ Ehi →
      0 ≤ b ^ 2 - 10 * b + 12 * E + 1 → c.Ilo * (b ^ 2 + 1 + E) ≤ b)
    (hκ0 : 0 ≤ c.κ)
    (hg : ∀ b E : ℝ, 1 ≤ b → E ≤ b → b ≤ bhi → Elo ≤ E → E ≤ Ehi →
      0 ≤ b ^ 2 - 10 * b + 12 * E + 1 → E * (b ^ 2 + E) ≤ c.κ ^ 2 * (1 + E))
    (hVs0 : 0 ≤ c.Vs)
    (hV : ∀ b E : ℝ, 1 ≤ b → E ≤ b → b ≤ bhi → Elo ≤ E → E ≤ Ehi →
      0 ≤ b ^ 2 - 10 * b + 12 * E + 1 → c.Vs ^ 2 * E * (b ^ 2 + 1 + E) ≤ (b ^ 2 + E) * (1 + E))
    (hF4 : ∀ b E : ℝ, 1 ≤ b → E ≤ b → b ≤ bhi → Elo ≤ E → E ≤ Ehi →
      0 ≤ b ^ 2 - 10 * b + 12 * E + 1 →
      E * (3 * c.Vs * (b ^ 2 + 1 + E) + (3 * b - (b ^ 2 + 1 + E)) * (1 + c.κ * c.Ym)) ^ 2 ≤
        9 * (b ^ 2 + 1 + E) * (b ^ 2 + E) * (1 + E))
    (hF4s : ∀ b E : ℝ, 1 ≤ b → E ≤ b → b ≤ bhi → Elo ≤ E → E ≤ Ehi →
      0 ≤ c.Vs + (b / (b ^ 2 + 1 + E) - 1 / 3) * (1 + c.κ * c.Ym))
    (hW1 : 1 / 2 * (1 + c.κ * c.Ym) ≤ 1) (hYm0 : 0 ≤ c.Ym)
    (hglo0 : 0 ≤ glo) (hglo : glo ^ 2 ≤ tlo * (1 + Elo))
    (hC1a : ∀ b E : ℝ, 1 ≤ b → E ≤ b → b ≤ bhi → Elo ≤ E → E ≤ Ehi →
      0 ≤ b ^ 2 - 10 * b + 12 * E + 1 → (b - E) * (b ^ 2 + 1 + E) ≤ (1 + E + b + b ^ 2) * E)
    (hC1b : ∀ b E : ℝ, 1 ≤ b → E ≤ b → b ≤ bhi → Elo ≤ E → E ≤ Ehi →
      0 ≤ b ^ 2 - 10 * b + 12 * E + 1 →
      ((b - E) + c.sh * c.Ym * (1 + 2 * E + b ^ 2)) * (b ^ 2 + 1 + E) ≤
        (1 + glo * c.Ym) * (1 + E + b + b ^ 2) * E)
    (heq : 0 < eq) (hep : 0 ≤ ep)
    (hS4 : ∀ a s : ℝ, 0 ≤ a → a ≤ 1 / 10 → slo ≤ s → s ≤ c.sh →
      eq * (s ^ 2 + a) ^ 2 * (1 - s ^ 2) + eq * s ^ 2 * (1 - s ^ 2) ^ 2 +
        eq * a ^ 2 * (1 - s ^ 2) ^ 3 - (eq * s ^ 2 + ep * (1 - s ^ 2) ^ 2) * (1 - s ^ 2) +
        2 * a * s ^ 2 * (eq * s ^ 2 + ep * (1 - s ^ 2) ^ 2) +
        2 * a ^ 2 * (eq * s ^ 2 + ep * (1 - s ^ 2) ^ 2) ≤
      2 * a * (1 + a) * s * (eq * (1 - s ^ 2) ^ 2 + (eq * s ^ 2 + ep * (1 - s ^ 2) ^ 2)))
    (hD00 : 0 ≤ c.D0) (hshD : c.sh * c.D0 ≤ 3 / 2)
    (htan : ∀ t : ℝ, tlo ≤ t → t ≤ thi →
      (t + ep / eq * (1 - t) ^ 2) *
        (1 - t * c.D0 ^ 2 / 2 + t ^ 2 * c.D0 ^ 4 / 24 - t ^ 3 * c.D0 ^ 6 / 720 +
          t ^ 4 * c.D0 ^ 8 / 40320) ^ 2 ≤
        t * c.D0 ^ 2 * (1 - t * c.D0 ^ 2 / 6 + t ^ 2 * c.D0 ^ 4 / 120 - t ^ 3 * c.D0 ^ 6 / 5040) ^ 2 *
          (1 - t) ^ 2) :
    RowB p c := by
  have ha := A.α0
  have ha1 := A.α1
  have ht := A.t0
  have ht1 := A.t1
  have hs := s_pos p ht
  have hs2 := s_sq p ht.le
  have hE0 := fE_pos p ht (by linarith)
  have hb1 := A.b_ge_one
  have hbE := A.E_le_b
  have hq := A.αcond
  -- `Elo ≤ (fE p) ≤ Ehi`
  have hEt : (fE p) = p.t / (1 - p.t) := rfl
  have hElo' : Elo ≤ (fE p) := by
    rw [hEt, le_div_iff₀ ht1]
    have := mul_le_mul_of_nonneg_right htlo (show 0 ≤ 1 + Elo by linarith)
    linarith
  have hEhi' : (fE p) ≤ Ehi := by
    rw [hEt, div_le_iff₀ ht1]
    have := mul_le_mul_of_nonneg_right hthi (show 0 ≤ 1 + Ehi by linarith)
    linarith
  have hb3 := A.b_le_three Ehi hEhi' h3
  have hbhi' : (cb p) ≤ bhi := hbhi (cb p) (fE p) hb1 hb3 hEhi' hq
  have hN : fN2 p = (cb p) ^ 2 + 1 + (fE p) := A.N_eq
  have hNpos : 0 < (cb p) ^ 2 + 1 + (fE p) := by positivity
  -- the scalars
  have hshs : p.s ≤ c.sh := by
    calc p.s = √p.t := rfl
      _ ≤ √(c.sh ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = c.sh := Real.sqrt_sq hsh0
  have hslos : slo ≤ p.s := by
    calc slo = √(slo ^ 2) := (Real.sqrt_sq hslo0).symm
      _ ≤ √p.t := Real.sqrt_le_sqrt (by linarith)
  have hc2sq := A.c2_sq
  have hc2 : 0 < fc2 p := by unfold fc2; apply Real.sqrt_pos.mpr; positivity
  have hg2 : fg p ^ 2 = p.t * ((cb p) ^ 2 + (fE p)) := by
    unfold fg; rw [mul_pow, hs2, hc2sq]
  have hg0 : 0 ≤ fg p := by unfold fg; positivity
  have hgk : fg p ≤ c.κ := by
    apply le_of_sq_le_sq' hκ0
    rw [hg2]
    have h := hg (cb p) (fE p) hb1 hbE hbhi' hElo' hEhi' hq
    have htE := A.tE
    have : p.t * ((cb p) ^ 2 + (fE p)) * (1 + (fE p)) ≤ c.κ ^ 2 * (1 + (fE p)) := by
      have e : p.t * ((cb p) ^ 2 + (fE p)) * (1 + (fE p)) = (fE p) * ((cb p) ^ 2 + (fE p)) := by
        linear_combination ((cb p) ^ 2 + (fE p)) * htE
      rw [e]; exact h
    exact le_of_mul_le_mul_right this (by linarith)
  have hglo' : glo ≤ fg p := by
    apply le_of_sq_le_sq' hg0
    rw [hg2]
    have hb2 : 1 ≤ (cb p) ^ 2 := one_le_pow₀ hb1
    have h1 : 1 + Elo ≤ (cb p) ^ 2 + (fE p) := by linarith
    have h2 := mul_le_mul htlo h1 (by linarith) (by linarith [A.t0])
    linarith
  have hIeq := A.I_eq
  have hIval : fI p = (cb p) / ((cb p) ^ 2 + 1 + (fE p)) := hIeq
  have hV2 := A.V_sq
  have hV0 : 0 ≤ fV p := by
    unfold fV; have := N2_pos p ht (by linarith); positivity
  have hVs : c.Vs ≤ fV p := by
    apply le_of_sq_le_sq' hV0
    rw [hV2, le_div_iff₀ (by positivity)]
    have h := hV (cb p) (fE p) hb1 hbE hbhi' hElo' hEhi' hq
    have htE := A.tE
    have e : c.Vs ^ 2 * (p.t * ((cb p) ^ 2 + 1 + (fE p))) * (1 + (fE p)) = c.Vs ^ 2 * (fE p) * ((cb p) ^ 2 + 1 + (fE p)) := by
      linear_combination c.Vs ^ 2 * ((cb p) ^ 2 + 1 + (fE p)) * htE
    have : c.Vs ^ 2 * (p.t * ((cb p) ^ 2 + 1 + (fE p))) * (1 + (fE p)) ≤ ((cb p) ^ 2 + (fE p)) * (1 + (fE p)) := by rw [e]; exact h
    exact le_of_mul_le_mul_right this (by linarith)
  -- `V ≥ Vs + (I - 1/3) λ`
  obtain ⟨lam, hlam⟩ : ∃ l : ℝ, l = 1 + c.κ * c.Ym := ⟨_, rfl⟩
  have hVF : c.Vs + (fI p - 1 / 3) * lam ≤ fV p := by
    apply le_of_sq_le_sq' hV0
    rw [hV2, hIval, le_div_iff₀ (by positivity)]
    obtain ⟨N, hNdef⟩ : ∃ N : ℝ, N = (cb p) ^ 2 + 1 + (fE p) := ⟨_, rfl⟩
    rw [← hNdef]
    have hN0 : 0 < N := by rw [hNdef]; exact hNpos
    obtain ⟨Y, hYdef⟩ : ∃ Y : ℝ, Y = c.Vs + ((cb p) / N - 1 / 3) * lam := ⟨_, rfl⟩
    rw [← hYdef]
    have h := hF4 (cb p) (fE p) hb1 hbE hbhi' hElo' hEhi' hq
    rw [← hlam, ← hNdef] at h
    have hY3 : 3 * c.Vs * N + (3 * (cb p) - N) * lam = 3 * N * Y := by
      have hN0' : N ≠ 0 := hN0.ne'
      rw [hYdef]; field_simp <;> ring
    rw [hY3] at h
    have htE := A.tE
    have e : (fE p) * (3 * N * Y) ^ 2 = (Y ^ 2 * (p.t * N)) * (9 * N * (1 + (fE p))) := by
      linear_combination (-(9 * N ^ 2 * Y ^ 2)) * htE
    have h' : (Y ^ 2 * (p.t * N)) * (9 * N * (1 + (fE p))) ≤
        ((cb p) ^ 2 + (fE p)) * (9 * N * (1 + (fE p))) := by
      rw [← e]; linarith
    exact le_of_mul_le_mul_right h' (by positivity)
  have hI0 : 0 ≤ fI p := by rw [hIval]; positivity
  have hIhalf : fI p ≤ 1 / 2 := by
    rw [hIval, div_le_iff₀ hNpos]; linarith [sq_nonneg ((cb p) - 1), hE0.le]
  refine
    { t1 := by linarith
      s0 := hs
      sh := hshs
      K0 := by rw [A.K_eq]
      K := by rw [A.K_eq, hK]
      cc := ?_
      Ilo0 := hIlo0
      I := ?_
      g0 := hg0
      κ0 := hκ0
      V := hVs
      W := ?_
      W1 := ?_
      G := ?_
      C1 := ?_ }
  · -- `cos U ≤ cr`
    apply le_of_sq_le_sq' hcr0
    unfold fcc
    have hNp := N2_pos p ht (by linarith)
    rw [div_pow, one_pow, Real.sq_sqrt hNp.le, hN, div_le_iff₀ hNpos]
    have hb2 : 1 ≤ (cb p) ^ 2 := one_le_pow₀ hb1
    have := mul_le_mul_of_nonneg_left (show 2 + Elo ≤ (cb p) ^ 2 + 1 + (fE p) by linarith)
      (sq_nonneg c.cr)
    linarith
  · rw [hIval, le_div_iff₀ hNpos]
    exact hI (cb p) (fE p) hb1 hbE hbhi' hElo' hEhi' hq
  · intro y hy0 hyY
    unfold fW
    have h1 : fI p * (1 + fg p * y) ≤ fI p * (1 + c.κ * y) :=
      mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_right hgk hy0]) hI0
    rcases le_total (fI p) (1 / 3) with hle | hge
    · have : fI p * (1 + c.κ * y) ≤ 1 / 3 * (1 + c.κ * y) :=
        mul_le_mul_of_nonneg_right hle (by positivity)
      linarith
    · have h2 : (fI p - 1 / 3) * (1 + c.κ * y) ≤ (fI p - 1 / 3) * lam := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        rw [hlam]; linarith [mul_le_mul_of_nonneg_left hyY hκ0]
      have e : fI p * (1 + c.κ * y) = (1 + c.κ * y) / 3 + (fI p - 1 / 3) * (1 + c.κ * y) := by ring
      linarith
  · intro y hy0 hyY
    unfold fW
    have h1 : fI p * (1 + fg p * y) ≤ 1 / 2 * (1 + c.κ * c.Ym) := by
      apply mul_le_mul hIhalf _ (by positivity) (by norm_num)
      linarith [mul_le_mul_of_nonneg_right hgk hy0, mul_le_mul_of_nonneg_left hyY hκ0]
    linarith
  · -- the deficit
    set τ2 := (p.s / (1 - p.t)) ^ 2 + ep / eq with hτ2
    have hS := S4_of_poly (α := p.α) (s := p.s) (ep := ep) (eq := eq) (by rw [hs2]; linarith)
      heq (hS4 p.α p.s ha.le ha1 hslos hshs)
    rw [hs2] at hS
    have hsD : 0 ≤ p.s * c.D0 := by positivity
    have hsD' : p.s * c.D0 ≤ 3 / 2 := by
      have := mul_le_mul_of_nonneg_right hshs hD00; linarith
    refine inter_G A τ2 c.D0 (by positivity) ?_ hsD (by linarith [pi_gt_three]) ?_
    · exact hS
    · exact tan_of_poly hs2 hs.le hD00 ht1 (by positivity) hsD' (htan p.t htlo hthi)
  · -- the first wall
    intro y hy0 hyY
    have hcacb := A.cacb
    have hc1 : 0 < fc1 p := by
      unfold fc1; apply Real.sqrt_pos.mpr
      have := A.αa; have := A.δ_nonneg
      have : 0 < ca p := by
        have h' : 0 < p.α * ca p := by linarith
        exact pos_of_mul_pos_right h' ha.le
      positivity
    -- `α c₁ ≤ 1`
    have hαc1 : p.α * fc1 p ≤ 1 := by
      apply le_of_sq_le_sq' zero_le_one
      rw [mul_pow, A.c1_sq]
      have h1 : p.α * ca p = 1 - p.α * (cb p) := by have := A.hsum; linarith
      have e : p.α ^ 2 * (ca p ^ 2 + (fE p)) = (1 - p.α * (cb p)) ^ 2 + p.α ^ 2 * (fE p) := by
        rw [← h1]; ring
      rw [e]
      have hab := A.αb_le
      have hab0 : 0 ≤ p.α * (cb p) := by positivity
      have k1 := mul_le_mul_of_nonneg_left hab hab0
      have k2 : p.α ^ 2 * (fE p) ≤ p.α ^ 2 * (cb p) :=
        mul_le_mul_of_nonneg_left hbE (sq_nonneg p.α)
      have k3 : p.α ^ 2 * (cb p) = p.α * (p.α * (cb p)) := by ring
      have k4 := mul_le_mul_of_nonneg_right ha1 hab0
      linarith
    rw [hN, hcacb]
    -- multiply through by `α`
    have hden : ((cb p) ^ 2 + 1 + (fE p)) ≠ 0 := hNpos.ne'
    have hid := A.b_id
    have hα' : p.α * (1 + 2 * (fE p) + (cb p) ^ 2) = (cb p) - (fE p) := by linear_combination hid
    have hD : 0 < 1 + 2 * (fE p) + (cb p) ^ 2 := by positivity
    have hαv : p.α = ((cb p) - (fE p)) / (1 + 2 * (fE p) + (cb p) ^ 2) := by
      rw [eq_div_iff hD.ne']; linarith
    -- linear in `y`: endpoints `0` and `Ym`
    have hA0 := hC1a (cb p) (fE p) hb1 hbE hbhi' hElo' hEhi' hq
    have hA1 := hC1b (cb p) (fE p) hb1 hbE hbhi' hElo' hEhi' hq
    have hM : 0 ≤ (1 + p.α) * (fE p) / ((cb p) ^ 2 + 1 + (fE p)) := by positivity
    -- `α ≤ M` and `α + sh Ym ≤ (1 + glo Ym) M`
    have k0 : p.α ≤ (1 + p.α) * (fE p) / ((cb p) ^ 2 + 1 + (fE p)) := by
      rw [le_div_iff₀ hNpos, hαv]
      rw [div_mul_eq_mul_div, div_le_iff₀ hD]
      have e : (1 + ((cb p) - (fE p)) / (1 + 2 * (fE p) + (cb p) ^ 2)) * (fE p) * (1 + 2 * (fE p) + (cb p) ^ 2) =
          (1 + (fE p) + (cb p) + (cb p) ^ 2) * (fE p) := by field_simp <;> ring
      rw [e]; linarith
    have k1 : p.α + c.sh * c.Ym ≤ (1 + glo * c.Ym) * ((1 + p.α) * (fE p) / ((cb p) ^ 2 + 1 + (fE p))) := by
      rw [mul_div_assoc', le_div_iff₀ hNpos, hαv]
      have e1 : (((cb p) - (fE p)) / (1 + 2 * (fE p) + (cb p) ^ 2) + c.sh * c.Ym) * ((cb p) ^ 2 + 1 + (fE p)) =
          (((cb p) - (fE p)) + c.sh * c.Ym * (1 + 2 * (fE p) + (cb p) ^ 2)) * ((cb p) ^ 2 + 1 + (fE p)) /
            (1 + 2 * (fE p) + (cb p) ^ 2) := by field_simp
      have e2 : (1 + glo * c.Ym) * ((1 + ((cb p) - (fE p)) / (1 + 2 * (fE p) + (cb p) ^ 2)) * (fE p)) =
          (1 + glo * c.Ym) * (1 + (fE p) + (cb p) + (cb p) ^ 2) * (fE p) / (1 + 2 * (fE p) + (cb p) ^ 2) := by field_simp <;> ring
      rw [e1, e2, div_le_div_iff_of_pos_right hD]
      exact hA1
    -- the wall inequality times `α`
    have hgoalα : p.α * (1 + p.s * y * fc1 p) ≤
        p.α * ((1 + p.s * y * fc2 p) / ((cb p) ^ 2 + 1 + (fE p)) * ((fE p) * (1 + p.α) / p.α)) := by
      have eR : p.α * ((1 + p.s * y * fc2 p) / ((cb p) ^ 2 + 1 + (fE p)) * ((fE p) * (1 + p.α) / p.α)) =
          (1 + y * fg p) * ((1 + p.α) * (fE p) / ((cb p) ^ 2 + 1 + (fE p))) := by
        unfold fg; field_simp <;> ring
      have eL : p.α * (1 + p.s * y * fc1 p) = p.α + y * p.s * (p.α * fc1 p) := by ring
      rw [eR, eL]
      have hY1 : y * p.s * (p.α * fc1 p) ≤ y * c.sh := by
        have h0 := mul_le_mul hshs hαc1 (by positivity) hsh0
        have := mul_le_mul_of_nonneg_left h0 hy0
        linarith
      have hY2 : y * glo * ((1 + p.α) * (fE p) / ((cb p) ^ 2 + 1 + (fE p))) ≤
          y * fg p * ((1 + p.α) * (fE p) / ((cb p) ^ 2 + 1 + (fE p))) := by
        apply mul_le_mul_of_nonneg_right _ hM
        exact mul_le_mul_of_nonneg_left hglo' hy0
      -- convex combination of the endpoint inequalities
      have hcomb : p.α + y * c.sh ≤ (1 + y * glo) * ((1 + p.α) * (fE p) / ((cb p) ^ 2 + 1 + (fE p))) := by
        rcases (show (0 : ℝ) ≤ c.Ym from hYm0).eq_or_lt with h0 | hpos
        · have : y = 0 := le_antisymm (h0 ▸ hyY) hy0
          rw [this]; linarith
        · have w1 : 0 ≤ y / c.Ym := by positivity
          have w2 : y / c.Ym ≤ 1 := (div_le_one hpos).mpr hyY
          have ey : y = (y / c.Ym) * c.Ym := by field_simp
          have := mul_le_mul_of_nonneg_left k1 w1
          have := mul_le_mul_of_nonneg_left k0 (show 0 ≤ 1 - y / c.Ym by linarith)
          rw [ey]; linarith
      linarith
    exact le_of_mul_le_mul_left hgoalα ha

end Equal
end FiveZones
