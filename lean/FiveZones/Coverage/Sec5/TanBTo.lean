/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Coverage.Sec5.Horiz
import Mathlib.Tactic.Linarith

/-! # Section 5.4, one small cosine: the opposite-sign lens is small

With `z ≤ 0.02 < 0.14 < x + z`, `G > 2.48` gives `T_o = (1 + z - 2 t x V)/G ≤ 0.40323 (w + 2z + q²)`
(`Lens.Base.c2_TO`); if `0.404 q² ≤ 0.58 w + 0.18 z` this is below `0.984 w + 0.988 z`. -/

@[expose] public section
noncomputable section
namespace FiveZones.Coverage.Sec5

open Real Set SphericalZones

theorem cov_tanb_To_proved (p : Params) (hp : p.Admissible) (ht : 63 / 64 ≤ p.t) (h j k : Fin 3)
    (hhj : h ≠ j) (hhk : h ≠ k) (hjk : j ≠ k) (hzhj : p.z h ≤ p.z j) (hzjk : p.z j ≤ p.z k)
    (hz : p.z h ≤ 2 / 100) (hxz : 14 / 100 < p.z h + p.z j) :
    let w := 1 - p.t
    let q := p.z k - p.z j
    let G := √((1 + p.t) * (1 - p.z h ^ 2)) + p.s * (p.z k + p.z j)
    404 / 1000 * q ^ 2 ≤ 58 / 100 * w + 18 / 100 * p.z h →
      (1 + p.z h - 2 * p.t * p.z j * p.z k) / G < 984 / 1000 * w + 988 / 1000 * p.z h := by
  dsimp only
  intro hq
  have hb := base_of hp ht hhj hhk hjk hzhj hzjk
  have hs2 := Lens.s_sq hp ht
  have ht1 := Lens.t_lt_one hp ht
  have hG : 0 < √((1 + p.t) * (1 - p.z h ^ 2)) + p.s * (p.z k + p.z j) := by
    have := hb.D_pos
    have := mul_pos hb.s_pos (add_pos hb.V_pos hb.x_pos)
    linarith
  have hnum : 0 ≤ 1 + p.z h - 2 * p.t * p.z j * p.z k := by
    have h1 := hb.xV_le
    have h2 : p.t * (p.z j * p.z k) ≤ p.z j * p.z k :=
      mul_le_of_le_one_left (mul_pos hb.x_pos hb.V_pos).le ht1.le
    have h3 := hb.z_pos
    linarith
  have hT := hb.c2_TO (by linarith) (by linarith)
    ((1 + p.z h - 2 * p.t * p.z j * p.z k) / (√((1 + p.t) * (1 - p.z h ^ 2)) +
      p.s * (p.z k + p.z j))) (div_nonneg hnum hG.le) (by
        rw [show √((1 + p.t) * (1 - p.z h ^ 2)) + p.s * (p.z j + p.z k) =
          √((1 + p.t) * (1 - p.z h ^ 2)) + p.s * (p.z k + p.z j) by ring,
          div_mul_cancel₀ _ hG.ne', hs2])
  rw [hs2] at hT
  have hq2 := sq_nonneg (p.z k - p.z j)
  have hzpos := hb.z_pos
  linarith

end FiveZones.Coverage.Sec5
