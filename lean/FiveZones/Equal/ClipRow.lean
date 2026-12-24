/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Equal.Clip
public import FiveZones.Equal.Rows
public import Mathlib.Analysis.Real.Pi.Bounds

/-! # Section 4.2: the clipped rows satisfy the row bounds -/

@[expose] public section
noncomputable section
namespace FiveZones
namespace Equal

open Real SphericalZones

set_option maxHeartbeats 4000000 in
/-- **The row bounds on the clipped branch**, from the closed forms and the row inequalities
(stated in the variables `a = α`, `t`). -/
theorem clip_rowB {p : Params} (A : ClipA p) (c : RowC) (tlo thi v3 : ℝ)
    (htlo : tlo ≤ p.t) (hthi : p.t ≤ thi)
    (hsh : thi ≤ c.sh ^ 2) (hsh0 : 0 ≤ c.sh)
    (hK : ∀ a t : ℝ, 0 ≤ a → 0 ≤ 1 - 10 * a → 0 ≤ t → 0 ≤ 1 - 2 * a - 2 * t → tlo ≤ t →
      t ≤ thi → (1 - 2 * a - 2 * t) ^ 2 ≤ c.K * ((1 - 2 * a) * (3 + 2 * a) - 4 * t))
    (hcr0 : 0 ≤ c.cr) (hcr : 3 * (1 - c.cr ^ 2) ≤ 4 * tlo)
    (hIlo0 : 0 ≤ c.Ilo) (hIlo : c.Ilo ≤ 1 / 3)
    (hκ0 : 0 ≤ c.κ)
    (hg : ∀ a t : ℝ, 0 ≤ a → 0 ≤ 1 - 10 * a → 0 ≤ t → 0 ≤ 1 - 2 * a - 2 * t → tlo ≤ t →
      t ≤ thi → 4 * t ^ 2 ≤ c.κ ^ 2 * ((1 - 2 * a) * (3 + 2 * a) - 4 * t))
    (hVs0 : 0 ≤ c.Vs)
    (hW : ∀ a : ℝ, 0 ≤ a → 0 ≤ 1 - 10 * a →
      (1 - 2 * a) * (3 + 2 * a) * (c.Vs + 4 / 9 * (1 + c.κ * c.Ym) * a) ^ 2 ≤ 4)
    (hW1 : 17 / 45 * (1 + c.κ * c.Ym) ≤ 1) (hYm0 : 0 ≤ c.Ym) (hYm : c.Ym ≤ 1 / 4)
    (hD0 : ∀ t : ℝ, 0 ≤ t → t ≤ thi →
      v3 ≤ c.D0 - t * c.D0 ^ 3 / 6 + t ^ 2 * c.D0 ^ 5 / 120 - t ^ 3 * c.D0 ^ 7 / 5040)
    (hv3 : 4 / 3 ≤ v3 ^ 2) (hv30 : 0 ≤ v3) (hD00 : 0 ≤ c.D0) (hshD : c.sh * c.D0 ≤ 3 / 2) :
    RowB p c := by
  have ha := A.α0
  have ha1 := A.α1
  have ht := A.t0
  have ht1 := A.t1
  have hω := A.om_pos
  have hC := A.C_pos
  have hCe := A.C_eq
  have he := A.e_eq
  obtain ⟨g0, g1, g2, g3⟩ := A.gens
  have hs := s_pos p ht
  have hs2 := s_sq p ht.le
  -- `fg ≤ κ`
  have hgk : fg p ≤ c.κ := by
    apply le_of_sq_le_sq' hκ0
    rw [A.g_sq, div_le_iff₀ hω, hCe]
    exact hg _ _ g0 g1 g2 g3 htlo hthi
  -- `I ≤ 1/3 + 4α/9`
  have hI_eq := A.I_eq
  have hIup : fI p ≤ 1 / 3 + 4 / 9 * p.α := by
    rw [hI_eq, div_le_iff₀ (by linarith)]; linarith [sq_nonneg p.α]
  have hIlo' : 1 / 3 ≤ fI p := by
    rw [hI_eq, le_div_iff₀ (by linarith)]; linarith
  have hI0 : 0 ≤ fI p := by linarith
  -- `V ≥ Vs + λ α`
  obtain ⟨lam, hlam⟩ : ∃ l : ℝ, l = 4 / 9 * (1 + c.κ * c.Ym) := ⟨_, rfl⟩
  have hlam0 : 0 ≤ lam := by rw [hlam]; positivity
  have hVge : c.Vs + lam * p.α ≤ fV p := by
    apply le_of_sq_le_sq' A.V_nonneg
    rw [A.V_sq, le_div_iff₀ hC, hCe]
    have := hW p.α g0 g1
    rw [← hlam] at this
    linarith
  have hVs : c.Vs ≤ fV p := by linarith [mul_nonneg hlam0 ha.le]
  refine
    { t1 := by linarith
      s0 := hs
      sh := ?_
      K0 := ?_
      K := ?_
      cc := ?_
      Ilo0 := hIlo0
      I := hIlo.trans hIlo'
      g0 := A.g_nonneg
      κ0 := hκ0
      V := hVs
      W := ?_
      W1 := ?_
      G := ?_
      C1 := ?_ }
  · calc p.s = √p.t := rfl
      _ ≤ √(c.sh ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = c.sh := Real.sqrt_sq hsh0
  · rw [A.K_eq]; positivity
  · rw [A.K_eq, div_le_iff₀ hω, he, hCe]
    have := hK _ _ g0 g1 g2 g3 htlo hthi
    linarith
  · apply le_of_sq_le_sq' hcr0
    rw [A.cc_sq, div_le_iff₀ hC]
    have hC3 : p.C ≤ 3 := by rw [hCe]; linarith [sq_nonneg p.α]
    rcases le_total (c.cr ^ 2) 1 with h | h
    · linarith [mul_le_mul_of_nonneg_right hC3 (sub_nonneg.2 h)]
    · linarith [mul_nonneg hC.le (sub_nonneg.2 h)]
  · intro y hy0 hyY
    unfold fW
    have h1 : fI p * (1 + fg p * y) ≤ fI p * (1 + c.κ * y) :=
      mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_right hgk hy0]) hI0
    have h2 : fI p * (1 + c.κ * y) ≤ (1 / 3 + 4 / 9 * p.α) * (1 + c.κ * y) :=
      mul_le_mul_of_nonneg_right hIup (by positivity)
    have h3 : 4 / 9 * p.α * (1 + c.κ * y) ≤ lam * p.α := by
      rw [hlam]
      have := mul_le_mul_of_nonneg_left hyY hκ0
      have := mul_le_mul_of_nonneg_left this (show 0 ≤ 4 / 9 * p.α by positivity)
      linarith
    have h4 : (1 / 3 + 4 / 9 * p.α) * (1 + c.κ * y) = (1 + c.κ * y) / 3 + 4 / 9 * p.α * (1 + c.κ * y) := by
      ring
    linarith
  · intro y hy0 hyY
    unfold fW
    have h1 : fI p * (1 + fg p * y) ≤ fI p * (1 + c.κ * c.Ym) := by
      apply mul_le_mul_of_nonneg_left _ hI0
      linarith [mul_le_mul_of_nonneg_right hgk hy0, mul_le_mul_of_nonneg_left hyY hκ0]
    have h2 : fI p * (1 + c.κ * c.Ym) ≤ 17 / 45 * (1 + c.κ * c.Ym) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  · -- the deficit
    have hG := clip_G A
    have h3 : (0 : ℝ) < √3 := by positivity
    have h33 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hx0 : 2 * p.s / √3 ≤ p.s * v3 := by
      rw [div_le_iff₀ h3]
      have h2 : 2 ≤ v3 * √3 := by
        apply le_of_sq_le_sq' (by positivity)
        rw [mul_pow, h33]; linarith
      have := mul_le_mul_of_nonneg_left h2 hs.le
      linarith
    have hsD : 0 ≤ p.s * c.D0 := by positivity
    have hsD' : p.s * c.D0 ≤ 3 / 2 := by
      have := mul_le_mul_of_nonneg_right (show p.s ≤ c.sh by
        calc p.s = √p.t := rfl
          _ ≤ √(c.sh ^ 2) := Real.sqrt_le_sqrt (by linarith)
          _ = c.sh := Real.sqrt_sq hsh0) hD00
      linarith
    have hsin : p.s * v3 ≤ sin (p.s * c.D0) := by
      have h7 := sin_ge7 hsD
      have hd := hD0 p.t ht.le hthi
      have e7 : p.s * c.D0 - (p.s * c.D0) ^ 3 / 6 + (p.s * c.D0) ^ 5 / 120 -
          (p.s * c.D0) ^ 7 / 5040 = p.s * (c.D0 - p.t * c.D0 ^ 3 / 6 + p.t ^ 2 * c.D0 ^ 5 / 120 -
            p.t ^ 3 * c.D0 ^ 7 / 5040) := by
        rw [← hs2]; ring
      have := mul_le_mul_of_nonneg_left hd hs.le
      linarith
    have hx01 : 2 * p.s / √3 ≤ 1 := by
      have := sin_le_one (p.s * c.D0)
      linarith
    have hxnn : 0 ≤ 2 * p.s / √3 := by positivity
    have hm1 : (-1 : ℝ) ≤ 2 * p.s / √3 := by linarith
    have hy1 : -(π / 2) ≤ p.s * c.D0 := by linarith [pi_pos]
    have hy2 : p.s * c.D0 ≤ π / 2 := by linarith [pi_gt_three]
    have harc : arcsin (2 * p.s / √3) ≤ p.s * c.D0 := by
      rw [arcsin_le_iff_le_sin ⟨hm1, hx01⟩ ⟨hy1, hy2⟩]
      linarith
    linarith
  · -- the first wall
    intro y hy0 hyY
    have hc1 := A.c1_pos
    have hc2 := A.c2_pos
    have hN := N2_pos p ht (by linarith)
    set M1 := (1 + p.α) * p.e ^ 2 / (p.α * p.C) with hM1
    have hRHS : (1 + p.s * y * fc2 p) / fN2 p * (ca p * cb p - p.H ^ 2) =
        (1 + p.s * y * fc2 p) * M1 := by
      rw [A.cacb, A.N2_eq, hM1]
      have hωne := A.om_ne
      have hCne := A.C_ne
      have hαne := A.α_ne
      generalize p.C - 4 * p.t = ω at *
      field_simp
    rw [hRHS]
    -- `M1 - 1 ≥ 0`
    have hM1v : M1 - 1 = ((1 + p.α) * p.e ^ 2 - p.α * p.C) / (p.α * p.C) := by
      have hCne := A.C_ne
      have hαne := A.α_ne
      rw [hM1]; field_simp
    have hnum : 0 ≤ (1 + p.α) * p.e ^ 2 - p.α * p.C := by
      rw [he, hCe]
      have e : (1 + p.α) * (1 - 2 * p.α) ^ 2 - p.α * ((1 - 2 * p.α) * (3 + 2 * p.α)) =
          (1 - 2 * p.α) * (1 - 4 * p.α - 4 * p.α ^ 2) := by ring
      rw [e]
      have := mul_le_mul_of_nonneg_left ha1 ha.le
      exact mul_nonneg (by linarith) (by linarith)
    have hM10 : 0 ≤ M1 - 1 := by rw [hM1v]; positivity
    -- `s c₁ / 4 ≤ M1 - 1` from the certificate
    have hsc : p.s * fc1 p / 4 ≤ M1 - 1 := by
      apply le_of_sq_le_sq' hM10
      have hcs := A.c1_sq
      have hpc := cert_pc2 p.α p.t g0 g1 g2 g3
      rw [hM1v, div_pow, div_pow, le_div_iff₀ (by positivity)]
      rw [show (p.s * fc1 p) ^ 2 = p.t * fc1 p ^ 2 by rw [mul_pow, hs2]]
      have hpos : 0 < p.α ^ 2 * (1 - p.t) * (p.C - 4 * p.t) := by positivity
      have key : p.t * fc1 p ^ 2 / 4 ^ 2 * (p.α * p.C) ^ 2 *
          (p.α ^ 2 * (1 - p.t) * (p.C - 4 * p.t)) ≤
          ((1 + p.α) * p.e ^ 2 - p.α * p.C) ^ 2 * (p.α ^ 2 * (1 - p.t) * (p.C - 4 * p.t)) := by
        have eq1 : p.t * fc1 p ^ 2 / 4 ^ 2 * (p.α * p.C) ^ 2 *
            (p.α ^ 2 * (1 - p.t) * (p.C - 4 * p.t)) =
            p.α ^ 2 * p.C ^ 2 / 16 * (p.t * fc1 p ^ 2 * (p.α ^ 2 * (1 - p.t) * (p.C - 4 * p.t))) := by
          ring
        rw [eq1, hcs, he, hCe]
        have hα2 : 0 ≤ p.α ^ 2 := sq_nonneg _
        have := mul_le_mul_of_nonneg_left hpc hα2
        linarith
      have := le_of_mul_le_mul_right key hpos
      linarith
    have h1 : p.s * y * fc1 p ≤ p.s * fc1 p / 4 := by
      have := mul_le_mul_of_nonneg_left (hyY.trans hYm) (mul_nonneg hs.le hc1.le)
      linarith
    have h2 : 0 ≤ p.s * y * fc2 p * M1 := by
      have : 0 ≤ M1 := by linarith
      positivity
    have e : (1 + p.s * y * fc2 p) * M1 = M1 + p.s * y * fc2 p * M1 := by ring
    linarith

end Equal
end FiveZones
