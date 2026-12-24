/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Equal.ClipRow
public import FiveZones.Equal.InterRow

/-! # Section 4: the five rows satisfy their bounds

Rows `rC1`, `rC2`, `rC3` cover the clipped branch `t ≤ 1/4`, `1/4 ≤ t ≤ 2/5`, `2/5 ≤ t ≤ t_j`;
rows `rI1`, `rI2` cover the interior branch `t_j < t ≤ 1/2`, `1/2 ≤ t ≤ 13/25`. -/

@[expose] public section
noncomputable section
namespace FiveZones
namespace Equal

open Real SphericalZones

/-- The bound `2/√3 ≤ 1.1547006`, squared. -/
theorem v3_sq : (4 : ℝ) / 3 ≤ (11547006 / 10000000 : ℝ) ^ 2 := by norm_num

set_option maxHeartbeats 4000000 in
theorem rowB_rC1 {p : Params} (A : ClipA p) (ht : p.t ≤ 1 / 4) : RowB p rC1 := by
  refine clip_rowB A rC1 0 (1 / 4) (11547006 / 10000000) A.t0.le ht (by norm_num [rC1])
    (by norm_num [rC1]) ?_ (by norm_num [rC1]) (by norm_num [rC1]) (by norm_num [rC1])
    (by norm_num [rC1]) (by norm_num [rC1]) ?_ (by norm_num [rC1]) ?_ (by norm_num [rC1])
    (by norm_num [rC1]) (by norm_num [rC1]) ?_ v3_sq (by norm_num) (by norm_num [rC1])
    (by norm_num [rC1])
  · intro a t g0 g1 g2 g3 h4 h5
    have := cert_rC1_K a t g0 g1 g2 g3 (by linarith) (by linarith)
    simp only [rC1]; linarith
  · intro a t g0 g1 g2 g3 h4 h5
    have := cert_rC1_g a t g0 g1 g2 g3 (by linarith) (by linarith)
    simp only [rC1]; ring_nf; ring_nf at this; linarith
  · intro a g0 g1
    have := cert_rC1_W a g0 g1
    simp only [rC1]; ring_nf; ring_nf at this; linarith
  · intro t g0 g1
    have := cert_rC1_D0 t g0 (by linarith)
    simp only [rC1]; ring_nf; ring_nf at this; linarith

set_option maxHeartbeats 4000000 in
theorem rowB_rC2 {p : Params} (A : ClipA p) (ht1 : 1 / 4 ≤ p.t) (ht2 : p.t ≤ 2 / 5) :
    RowB p rC2 := by
  refine clip_rowB A rC2 (1 / 4) (2 / 5) (11547006 / 10000000) ht1 ht2 (by norm_num [rC2])
    (by norm_num [rC2]) ?_ (by norm_num [rC2]) (by norm_num [rC2]) (by norm_num [rC2])
    (by norm_num [rC2]) (by norm_num [rC2]) ?_ (by norm_num [rC2]) ?_ (by norm_num [rC2])
    (by norm_num [rC2]) (by norm_num [rC2]) ?_ v3_sq (by norm_num) (by norm_num [rC2])
    (by norm_num [rC2])
  · intro a t g0 g1 g2 g3 h4 h5
    have := cert_rC2_K a t g0 g1 g2 g3 (by linarith) (by linarith)
    simp only [rC2]; ring_nf; ring_nf at this; linarith
  · intro a t g0 g1 g2 g3 h4 h5
    have := cert_rC2_g a t g0 g1 g2 g3 (by linarith) (by linarith)
    simp only [rC2]; ring_nf; ring_nf at this; linarith
  · intro a g0 g1
    have := cert_rC2_W a g0 g1
    simp only [rC2]; ring_nf; ring_nf at this; linarith
  · intro t g0 g1
    have := cert_rC2_D0 t g0 (by linarith)
    simp only [rC2]; ring_nf; ring_nf at this; linarith

set_option maxHeartbeats 4000000 in
theorem rowB_rC3 {p : Params} (A : ClipA p) (ht1 : 2 / 5 ≤ p.t) : RowB p rC3 := by
  have ht2 : p.t ≤ 1 / 2 := by have := A.two_t; have := A.α0; linarith
  refine clip_rowB A rC3 (2 / 5) (1 / 2) (11547006 / 10000000) ht1 ht2 (by norm_num [rC3])
    (by norm_num [rC3]) ?_ (by norm_num [rC3]) (by norm_num [rC3]) (by norm_num [rC3])
    (by norm_num [rC3]) (by norm_num [rC3]) ?_ (by norm_num [rC3]) ?_ (by norm_num [rC3])
    (by norm_num [rC3]) (by norm_num [rC3]) ?_ v3_sq (by norm_num) (by norm_num [rC3])
    (by norm_num [rC3])
  · intro a t g0 g1 g2 g3 h4 h5
    have := cert_rC3_K a t g0 g1 g2 g3 (by linarith) (by linarith)
    simp only [rC3]; ring_nf; ring_nf at this; linarith
  · intro a t g0 g1 g2 g3 h4 h5
    have := cert_rC3_g a t g0 g1 g2 g3 (by linarith) (by linarith)
    simp only [rC3]; ring_nf; ring_nf at this; linarith
  · intro a g0 g1
    have := cert_rC3_W a g0 g1
    simp only [rC3]; ring_nf; ring_nf at this; linarith
  · intro t g0 g1
    have := cert_rC3_D0 t g0 (by linarith)
    simp only [rC3]; ring_nf; ring_nf at this; linarith

set_option maxHeartbeats 4000000 in
theorem rowB_rI1 {p : Params} (A : InterA p) (ht : p.t ≤ 1 / 2) : RowB p rI1 := by
  have htlo : 2 / 5 ≤ p.t := by have := A.t_ge; have := A.α1; linarith
  refine inter_rowB A rI1 (2 / 5) (1 / 2) (2 / 3) 1 (192 / 125) (1581 / 2500) (2041 / 2500) 1 500
    htlo ht (by norm_num [rI1]) (by norm_num [rI1]) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num [rI1]) (by norm_num [rI1])
    (by norm_num [rI1]) (by norm_num [rI1]) ?_ (by norm_num [rI1]) ?_ (by norm_num [rI1]) ?_ ?_ ?_
    (by norm_num [rI1]) (by norm_num [rI1]) (by norm_num) (by norm_num) ?_ ?_ (by norm_num)
    (by norm_num) ?_ (by norm_num [rI1]) (by norm_num [rI1]) ?_
  · intro b E h1 h2 h3 h4; nlinarith
  · intro b E h0 h1 h2 h3 h4 h5
    have := cert_rI1_I b E (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith)
    simp only [rI1]; ring_nf; ring_nf at this; linarith
  · intro b E h0 h1 h2 h3 h4 h5
    have := cert_rI1_g b E (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith)
    simp only [rI1]; ring_nf; ring_nf at this; linarith
  · intro b E h0 h1 h2 h3 h4 h5
    have := cert_rI1_V b E (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith)
    simp only [rI1]; ring_nf; ring_nf at this; linarith
  · intro b E h0 h1 h2 h3 h4 h5
    have := cert_rI1_F4 b E (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith)
    simp only [rI1]; ring_nf; ring_nf at this; linarith
  · intro b E h0 h1 h2 h3 h4
    have hx : 0 ≤ b / (b ^ 2 + 1 + E) := div_nonneg (by linarith) (by nlinarith)
    generalize b / (b ^ 2 + 1 + E) = x at hx ⊢
    norm_num [rI1]; linarith
  · intro b E h0 h1 h2 h3 h4 h5
    have := cert_rI1_C1a b E (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith)
    ring_nf; ring_nf at this; linarith
  · intro b E h0 h1 h2 h3 h4 h5
    have := cert_rI1_C1b b E (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith)
    simp only [rI1]; ring_nf; ring_nf at this; linarith
  · intro a s h0 h1 h2 h3
    simp only [rI1] at h3
    have := cert_rI1_S4 a s h0 (by linarith) (by linarith) (by linarith)
    ring_nf; ring_nf at this; linarith
  · intro t h0 h1
    have := cert_rI1_tan t (by linarith) (by linarith)
    simp only [rI1]; ring_nf; ring_nf at this; linarith

set_option maxHeartbeats 4000000 in
theorem rowB_rI2 {p : Params} (A : InterA p) (ht : 1 / 2 ≤ p.t) : RowB p rI2 := by
  refine inter_rowB A rI2 (1 / 2) (13 / 25) 1 (13 / 12) (3367 / 2000) (7071 / 10000) 1 3 250
    ht A.t52 (by norm_num [rI2]) (by norm_num [rI2]) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num [rI2]) (by norm_num [rI2])
    (by norm_num [rI2]) (by norm_num [rI2]) ?_ (by norm_num [rI2]) ?_ (by norm_num [rI2]) ?_ ?_ ?_
    (by norm_num [rI2]) (by norm_num [rI2]) (by norm_num) (by norm_num) ?_ ?_ (by norm_num)
    (by norm_num) ?_ (by norm_num [rI2]) (by norm_num [rI2]) ?_
  · intro b E h1 h2 h3 h4; nlinarith
  · intro b E h0 h1 h2 h3 h4 h5
    have := cert_rI2_I b E (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith)
    simp only [rI2]; ring_nf; ring_nf at this; linarith
  · intro b E h0 h1 h2 h3 h4 h5
    have := cert_rI2_g b E (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith)
    simp only [rI2]; ring_nf; ring_nf at this; linarith
  · intro b E h0 h1 h2 h3 h4 h5
    have := cert_rI2_V b E (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith)
    simp only [rI2]; ring_nf; ring_nf at this; linarith
  · intro b E h0 h1 h2 h3 h4 h5
    have := cert_rI2_F4 b E (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith)
    simp only [rI2]; ring_nf; ring_nf at this; linarith
  · intro b E h0 h1 h2 h3 h4
    have hx : 0 ≤ b / (b ^ 2 + 1 + E) := div_nonneg (by linarith) (by nlinarith)
    generalize b / (b ^ 2 + 1 + E) = x at hx ⊢
    norm_num [rI2]; linarith
  · intro b E h0 h1 h2 h3 h4 h5
    have := cert_rI2_C1a b E (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith)
    ring_nf; ring_nf at this; linarith
  · intro b E h0 h1 h2 h3 h4 h5
    have := cert_rI2_C1b b E (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith)
    simp only [rI2]; ring_nf; ring_nf at this; linarith
  · intro a s h0 h1 h2 h3
    simp only [rI2] at h3
    have := cert_rI2_S4 a s h0 (by linarith) (by linarith) (by linarith)
    ring_nf; ring_nf at this; linarith
  · intro t h0 h1
    have := cert_rI2_tan t (by linarith) (by linarith)
    simp only [rI2]; ring_nf; ring_nf at this; linarith

end Equal
end FiveZones
