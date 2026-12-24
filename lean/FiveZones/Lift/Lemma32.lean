/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Assembly
public import FiveZones.Basic
public import FiveZones.Family

/-! # Lemma 3.2: merging the two distinguished zones and lifting the four-zone balls

Lemma 3.2 is stated and proved in Section 3.2 of the paper.

The reduced configuration lives on the unit sphere of the three-dimensional subspace
`ℝ m + 𝓥` of `Vec 4`, written in the coordinates `(m, V₁, V₂)`: `proj3 m y = (⟪y, m⟫, y₂, y₃)` and
its isometric inverse `emb3 m x = x₀ m + x₁ e₂ + x₂ e₃`. The merged zone has pole `m` and
half-width `max (b'₀, b'₁)`; the three horizontal zones have the normalized projected poles and
half-widths `b'_h`. The four-zone theorem gives fitted balls whose radii (after truncation at `L`)
sum to at least `L` per antipodal half, and every such ball lifts with the merged sign copied to
both distinguished poles. -/

@[expose] public section
noncomputable section
namespace FiveZones

open Real Set SphericalZones InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

/-! ## Lifting fitted balls through an injective sign map, truncated at `L` -/

section Truncate

variable {d d' n k : ℕ}

/-- If every fitted ball of radius at most `L` lifts, the lifted sign has radius at least
`min (radius v b s) L`. -/
theorem min_radius_le_of_lift (u : Fin n → Vec d) (β : Fin n → ℝ) (v : Fin k → Vec d')
    (b : Fin k → ℝ) (hn : 1 ≤ n) (s : Signs k) (t : Signs n) (Ψ : Vec d' → Vec d) (L : ℝ)
    (h : ∀ x r, 0 < r → r ≤ L → Fits v b s x r → Fits u β t (Ψ x) r) :
    min (radius v b s) L ≤ radius u β t := by
  by_contra H
  rw [not_le] at H
  have h0 : 0 ≤ radius u β t := radius_nonneg u β t
  set c := (radius u β t + min (radius v b s) L) / 2 with hc
  have hc1 : radius u β t < c := by linarith
  have hc2 : c < min (radius v b s) L := by linarith
  have hcρ : c < radius v b s := lt_of_lt_of_le hc2 (min_le_left _ _)
  have hcL : c ≤ L := (lt_of_lt_of_le hc2 (min_le_right _ _)).le
  have hcpos : 0 < c := lt_of_le_of_lt h0 hc1
  unfold radius at hcρ
  obtain ⟨r, hr, hcr⟩ := exists_lt_of_lt_csSup
    (s := {r : ℝ | r = 0 ∨ (0 < r ∧ ∃ x : Vec d', Fits v b s x r)}) ⟨0, Or.inl rfl⟩ hcρ
  rcases hr with hr0 | ⟨_, x, hx⟩
  · rw [hr0] at hcr
    linarith
  · have := le_radius_of_fits hn (h x c hcpos hcL (hx.mono hcr.le))
    linarith

/-- Truncating every radius at `L` keeps the sum over all signs at least `2 L`. -/
theorem two_mul_le_sum_min (v : Fin (k + 1) → Vec d') (b : Fin (k + 1) → ℝ) (L : ℝ)
    (hL : 0 ≤ L) (hsum : 2 * L ≤ ∑ s, radius v b s) :
    2 * L ≤ ∑ s, min (radius v b s) L := by
  classical
  by_cases hbig : ∃ s, L ≤ radius v b s
  · obtain ⟨s, hs⟩ := hbig
    have hs' : L ≤ radius v b (reverseSigns s) := by rwa [radius_neg_sign]
    have hne : s ≠ reverseSigns s := (reverseSigns_ne (Nat.succ_pos k) s).symm
    calc 2 * L = ∑ t ∈ ({s, reverseSigns s} : Finset (Signs (k + 1))),
          min (radius v b t) L := by
          rw [Finset.sum_pair hne, min_eq_right hs, min_eq_right hs']
          ring
      _ ≤ ∑ t, min (radius v b t) L :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun t _ _ => le_min (radius_nonneg _ _ _) hL)
  · simp only [not_exists, not_le] at hbig
    calc 2 * L ≤ ∑ s, radius v b s := hsum
      _ = ∑ s, min (radius v b s) L :=
          Finset.sum_congr rfl (fun s _ => (min_eq_left (hbig s).le).symm)

/-- **Comparison through a lift.** If the reduced arrangement `(v, b)` has `total v b - ∑ b ≥ L`
and every fitted ball of radius `r ≤ L` lifts along an injective sign map, then
`∑ β + L ≤ total u β`. -/
theorem total_ge_of_lift (u : Fin n → Vec d) (β : Fin n → ℝ) (v : Fin (k + 1) → Vec d')
    (b : Fin (k + 1) → ℝ) (hn : 1 ≤ n) (φ : Signs (k + 1) → Signs n)
    (hφ : Function.Injective φ) (Ψ : Vec d' → Vec d) (L : ℝ) (hL : 0 ≤ L)
    (hv : L ≤ total v b - ∑ i, b i)
    (h : ∀ s x r, 0 < r → r ≤ L → Fits v b s x r → Fits u β (φ s) (Ψ x) r) :
    ∑ i, β i + L ≤ total u β := by
  classical
  have hsum : 2 * L ≤ ∑ s, radius v b s := by
    unfold total at hv
    linarith
  have hmin := two_mul_le_sum_min v b L hL hsum
  have hcmp : ∑ s, min (radius v b s) L ≤ ∑ t, radius u β t := by
    calc ∑ s, min (radius v b s) L ≤ ∑ s, radius u β (φ s) :=
          Finset.sum_le_sum fun s _ => min_radius_le_of_lift u β v b hn s (φ s) Ψ L (h s)
      _ = ∑ t ∈ Finset.univ.image φ, radius u β t := (Finset.sum_image hφ.injOn).symm
      _ ≤ ∑ t, radius u β t := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun t _ _ => radius_nonneg _ _ _)
  unfold total
  linarith

end Truncate

/-! ## One wall: the ratio `sin (β + r) / sin (b' + r)` -/

/-- `b' = arcsin (sin (β + L) / q) - L` lies in `[β, π/2 - L]`. -/
theorem arcsin_sub_bounds {β L q : ℝ} (hβ : 0 ≤ β) (hL : 0 < L) (hβL : β + L ≤ π / 2)
    (hq1 : q ≤ 1) (hqs : sin (β + L) ≤ q) :
    β ≤ arcsin (sin (β + L) / q) - L ∧ arcsin (sin (β + L) / q) - L ≤ π / 2 - L := by
  have hS : 0 < sin (β + L) :=
    sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  have hq : 0 < q := lt_of_lt_of_le hS hqs
  have hle : sin (β + L) ≤ sin (β + L) / q := le_div_self hS.le hq hq1
  have h1 : arcsin (sin (β + L)) = β + L := arcsin_sin (by linarith [pi_pos]) hβL
  refine ⟨?_, by linarith [arcsin_le_pi_div_two (sin (β + L) / q)]⟩
  have := arcsin_le_arcsin hle
  linarith

/-- The sine identity behind the monotonicity of `sin (β + r) / sin (b' + r)`. -/
theorem sin_mul_sub_sin_mul (β b L r : ℝ) :
    sin (β + L) * sin (b + r) - sin (β + r) * sin (b + L) = sin (b - β) * sin (L - r) := by
  simp only [sin_add, sin_sub]
  ring

/-- For `0 ≤ r ≤ L`: `sin (β + r) ≤ q sin (b' + r)` with `b' = arcsin (sin (β + L) / q) - L`;
equality at `r = L`. -/
theorem sin_le_mul_sin {β L q r : ℝ} (hβ : 0 ≤ β) (hL : 0 < L) (hβL : β + L ≤ π / 2)
    (hq1 : q ≤ 1) (hqs : sin (β + L) ≤ q) (hr : 0 ≤ r) (hrL : r ≤ L) :
    sin (β + r) ≤ q * sin ((arcsin (sin (β + L) / q) - L) + r) := by
  set b' := arcsin (sin (β + L) / q) - L with hb'
  obtain ⟨hb'ge, hb'le⟩ := arcsin_sub_bounds hβ hL hβL hq1 hqs
  have hS : 0 < sin (β + L) :=
    sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  have hq : 0 < q := lt_of_lt_of_le hS hqs
  have hy1 : sin (β + L) / q ≤ 1 := (div_le_one hq).mpr hqs
  have hy0 : -1 ≤ sin (β + L) / q := by
    have : 0 ≤ sin (β + L) / q := div_nonneg hS.le hq.le
    linarith
  have hsa : sin (b' + L) = sin (β + L) / q := by
    rw [hb', sub_add_cancel, sin_arcsin hy0 hy1]
  have hd : 0 ≤ sin (b' - β) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos])
  have hs : 0 ≤ sin (L - r) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos])
  have key := sin_mul_sub_sin_mul β b' L r
  rw [hsa] at key
  have hle : sin (β + r) * (sin (β + L) / q) ≤ sin (β + L) * sin (b' + r) := by
    nlinarith [mul_nonneg hd hs]
  have h2 : sin (β + r) * sin (β + L) ≤ q * sin (b' + r) * sin (β + L) := by
    calc sin (β + r) * sin (β + L) = (sin (β + r) * (sin (β + L) / q)) * q := by
          field_simp
      _ ≤ (sin (β + L) * sin (b' + r)) * q := mul_le_mul_of_nonneg_right hle hq.le
      _ = q * sin (b' + r) * sin (β + L) := by ring
  exact le_of_mul_le_mul_right h2 hS

/-- **One wall of the lift.** A ball of radius `r ≤ L` clearing the reduced wall `W` of half-width
`c ≥ b'` at `x` clears the original wall `U` of half-width `β` at `X`, when
`⟪U, X⟫ = q ⟪W, x⟫`. -/
theorem wall_lift {d₁ d₂ : ℕ} {X U : Vec d₁} {x W : Vec d₂} (hX : ‖X‖ = 1) (hU : ‖U‖ = 1)
    (hx : ‖x‖ = 1) (hW : ‖W‖ = 1) {β L q c r : ℝ} (hβ : 0 ≤ β) (hL : 0 < L)
    (hβL : β + L ≤ π / 2) (hq1 : q ≤ 1) (hqs : sin (β + L) ≤ q) (hr : 0 ≤ r) (hrL : r ≤ L)
    (hc : arcsin (sin (β + L) / q) - L ≤ c) (hinner : ⟪U, X⟫ = q * ⟪W, x⟫)
    (hfit : angle x W + c + r ≤ π / 2) : angle X U + β + r ≤ π / 2 := by
  set b' := arcsin (sin (β + L) / q) - L with hb'
  obtain ⟨hb'ge, -⟩ := arcsin_sub_bounds hβ hL hβL hq1 hqs
  have hc0 : 0 ≤ c := by linarith
  obtain ⟨hsin, hcr⟩ := (angle_add_le_iff hx hW hc0 hr).mp hfit
  have hS : 0 < sin (β + L) :=
    sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  have hq : 0 < q := lt_of_lt_of_le hS hqs
  have hmono : sin (b' + r) ≤ sin (c + r) :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hcr (by linarith)
  have hkey : sin (β + r) ≤ q * sin (b' + r) := sin_le_mul_sin hβ hL hβL hq1 hqs hr hrL
  refine (angle_add_le_iff hX hU hβ hr).mpr ⟨?_, by linarith⟩
  rw [hinner]
  calc sin (β + r) ≤ q * sin (b' + r) := hkey
    _ ≤ q * sin (c + r) := mul_le_mul_of_nonneg_left hmono hq.le
    _ ≤ q * ⟪W, x⟫ := mul_le_mul_of_nonneg_left hsin hq.le

/-! ## The subspace `ℝ m + 𝓥` in coordinates -/

/-- Coordinates of `ℝ m + 𝓥`: `proj3 m y = (⟪y, m⟫, y₂, y₃)`. -/
def proj3 (m y : Vec 4) : Vec 3 := !₂[⟪y, m⟫, y 2, y 3]

/-- The embedding `emb3 m x = x₀ m + x₁ e₂ + x₂ e₃`, written for `m` in the distinguished plane. -/
def emb3 (m : Vec 4) (x : Vec 3) : Vec 4 := !₂[x 0 * m 0, x 0 * m 1, x 1, x 2]

/-- The first coordinate vector of `Vec 3`: the merged pole `m` in the coordinates `(m, V₁, V₂)`. -/
def e3₀ : Vec 3 := !₂[1, 0, 0]

theorem inner_vec4_coords (y z : Vec 4) : ⟪y, z⟫ = y 0 * z 0 + y 1 * z 1 + y 2 * z 2 + y 3 * z 3 := by
  simp [PiLp.inner_apply, Fin.sum_univ_four]
  ring

theorem inner_vec3 (y z : Vec 3) : ⟪y, z⟫ = y 0 * z 0 + y 1 * z 1 + y 2 * z 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]
  ring

theorem inner_emb3 (m y : Vec 4) (x : Vec 3) (hm2 : m 2 = 0) (hm3 : m 3 = 0) :
    ⟪y, emb3 m x⟫ = ⟪proj3 m y, x⟫ := by
  rw [inner_vec4_coords, inner_vec3]
  simp [emb3, proj3, inner_vec4_coords, hm2, hm3]
  ring

theorem unit_plane (m : Vec 4) (hm : ‖m‖ = 1) (hm2 : m 2 = 0) (hm3 : m 3 = 0) :
    m 0 ^ 2 + m 1 ^ 2 = 1 := by
  have h := real_inner_self_eq_norm_sq m
  rw [inner_vec4_coords, hm, hm2, hm3] at h
  nlinarith

theorem norm_eq_of_sq_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 = b ^ 2) : a = b := by
  have := congrArg Real.sqrt h
  rwa [Real.sqrt_sq ha, Real.sqrt_sq hb] at this

theorem norm_emb3 (m : Vec 4) (hm : ‖m‖ = 1) (hm2 : m 2 = 0) (hm3 : m 3 = 0) (x : Vec 3) :
    ‖emb3 m x‖ = ‖x‖ := by
  have h1 := unit_plane m hm hm2 hm3
  apply norm_eq_of_sq_eq (norm_nonneg _) (norm_nonneg _)
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_vec4_coords, inner_vec3]
  simp only [emb3, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  linear_combination (x 0 ^ 2) * h1

theorem norm_proj3 (m y : Vec 4) :
    ‖proj3 m y‖ = √(⟪y, m⟫ ^ 2 + y 2 ^ 2 + y 3 ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, inner_vec3]
  congr 1
  simp [proj3]
  ring

theorem norm_proj3_le (m y : Vec 4) (hm : ‖m‖ = 1) (hm2 : m 2 = 0) (hm3 : m 3 = 0)
    (hy : ‖y‖ = 1) : ‖proj3 m y‖ ≤ 1 := by
  have h := inner_emb3 m y (proj3 m y) hm2 hm3
  rw [real_inner_self_eq_norm_sq] at h
  have hcs := real_inner_le_norm y (emb3 m (proj3 m y))
  rw [hy, norm_emb3 m hm hm2 hm3, one_mul, h] at hcs
  nlinarith [norm_nonneg (proj3 m y)]

theorem norm_e3₀ : ‖e3₀‖ = 1 := by
  apply norm_eq_of_sq_eq (norm_nonneg _) zero_le_one
  rw [← real_inner_self_eq_norm_sq, inner_vec3]
  simp [e3₀]

theorem inner_e3₀ (x : Vec 3) : ⟪e3₀, x⟫ = x 0 := by
  rw [inner_vec3]
  simp [e3₀]

/-- A pole of the distinguished plane meets `emb3 m x` in `⟪y, m⟫ ⟪e3₀, x⟫`. -/
theorem inner_emb3_of_plane (m y : Vec 4) (x : Vec 3) (hm2 : m 2 = 0) (hm3 : m 3 = 0)
    (hy2 : y 2 = 0) (hy3 : y 3 = 0) : ⟪y, emb3 m x⟫ = ⟪y, m⟫ * ⟪e3₀, x⟫ := by
  rw [inner_emb3 m y x hm2 hm3, inner_e3₀, inner_vec3]
  simp [proj3, hy2, hy3]

/-! ## The sign map: the merged sign is copied to both distinguished poles -/

/-- The reduced index of a wall: both distinguished walls go to the merged wall `0`, the horizontal
wall `hw h` to `h.succ`. -/
def idx : Fin 5 → Fin 4 := ![0, 0, 1, 2, 3]

theorem idx_zero : idx 0 = 0 := rfl
theorem idx_one : idx 1 = 0 := rfl
theorem idx_hw (h : Fin 3) : idx (hw h) = h.succ := by
  fin_cases h <;> rfl

/-- The lifted sign. -/
def liftSigns (s : Signs 4) : Signs 5 := fun i => s (idx i)

theorem liftSigns_injective : Function.Injective liftSigns := by
  intro s s' h
  funext j
  refine Fin.cases ?_ (fun hh => ?_) j
  · simpa [liftSigns, idx_zero] using congrFun h 0
  · simpa [liftSigns, idx_hw] using congrFun h (hw hh)

theorem fin5_split (i : Fin 5) : i = 0 ∨ i = 1 ∨ ∃ h : Fin 3, i = hw h := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr ⟨0, rfl⟩)
  · exact Or.inr (Or.inr ⟨1, rfl⟩)
  · exact Or.inr (Or.inr ⟨2, rfl⟩)

theorem hw_ne_zero (h : Fin 3) : hw h ≠ 0 := by
  fin_cases h <;> decide

theorem hw_ne_one (h : Fin 3) : hw h ≠ 1 := by
  fin_cases h <;> decide

/-- Orienting both sides by the lifted sign. -/
theorem inner_oriented_lift {u : Fin 5 → Vec 4} {w : Fin 4 → Vec 3} {q : Fin 5 → ℝ}
    {Ψ : Vec 3 → Vec 4} (hbase : ∀ i x, ⟪u i, Ψ x⟫ = q i * ⟪w (idx i), x⟫) (s : Signs 4)
    (i : Fin 5) (x : Vec 3) :
    ⟪oriented u (liftSigns s) i, Ψ x⟫ = q i * ⟪oriented w s (idx i), x⟫ := by
  unfold oriented liftSigns
  split_ifs <;> simp [inner_neg_left, hbase]

/-! ## The core of Lemma 3.2 for unit poles -/

theorem lemma_3_2_core (u : Fin 5 → Vec 4) (β : Fin 5 → ℝ) (hu : ∀ i, ‖u i‖ = 1)
    (hβ : ∀ i, 0 < β i) (m : Vec 4) (hm : ‖m‖ = 1) (hm2 : m 2 = 0) (hm3 : m 3 = 0)
    (h02 : u 0 2 = 0) (h03 : u 0 3 = 0) (h12 : u 1 2 = 0) (h13 : u 1 3 = 0)
    (L : ℝ) (hLdef : L = π / 2 - ∑ i, β i) (hLpos : 0 < L)
    (q : Fin 5 → ℝ) (hq0 : q 0 = ⟪u 0, m⟫) (hq1 : q 1 = ⟪u 1, m⟫)
    (hqh : ∀ h, q (hw h) = √(⟪u (hw h), m⟫ ^ 2 + u (hw h) 2 ^ 2 + u (hw h) 3 ^ 2))
    (b' : Fin 5 → ℝ) (hb' : ∀ i, b' i = arcsin (sin (β i + L) / q i) - L)
    (hq : ∀ i, sin (β i + L) ≤ q i)
    (hsum : max (b' 0) (b' 1) + ∑ h, b' (hw h) ≤ ∑ i, β i) :
    π / 2 ≤ total u β := by
  -- elementary facts about each wall
  have hβ0 : ∀ i, 0 ≤ β i := fun i => (hβ i).le
  have hβL : ∀ i, β i + L ≤ π / 2 := by
    intro i
    have := Finset.single_le_sum (fun j _ => hβ0 j) (Finset.mem_univ i)
    linarith
  have hS : ∀ i, 0 < sin (β i + L) := fun i =>
    sin_pos_of_pos_of_lt_pi (by linarith [hβ i]) (by linarith [hβL i, pi_pos])
  have hqpos : ∀ i, 0 < q i := fun i => lt_of_lt_of_le (hS i) (hq i)
  have hqP : ∀ h, q (hw h) = ‖proj3 m (u (hw h))‖ := fun h => by
    rw [hqh h, norm_proj3]
  have hqle : ∀ i, q i ≤ 1 := by
    intro i
    rcases fin5_split i with rfl | rfl | ⟨h, rfl⟩
    · rw [hq0]
      simpa [hu 0, hm] using real_inner_le_norm (u 0) m
    · rw [hq1]
      simpa [hu 1, hm] using real_inner_le_norm (u 1) m
    · rw [hqP h]
      exact norm_proj3_le m _ hm hm2 hm3 (hu _)
  have hbnd : ∀ i, β i ≤ b' i ∧ b' i ≤ π / 2 - L := fun i => by
    rw [hb' i]
    exact arcsin_sub_bounds (hβ0 i) hLpos (hβL i) (hqle i) (hq i)
  -- the reduced four-zone arrangement on the sphere of `ℝ m + 𝓥`
  let w : Fin 4 → Vec 3 :=
    Fin.cons e3₀ (fun h : Fin 3 => (q (hw h))⁻¹ • proj3 m (u (hw h)))
  let c : Fin 4 → ℝ := Fin.cons (max (b' 0) (b' 1)) (fun h : Fin 3 => b' (hw h))
  have hw0 : w 0 = e3₀ := rfl
  have hwh : ∀ h : Fin 3, w h.succ = (q (hw h))⁻¹ • proj3 m (u (hw h)) := fun h => rfl
  have hc0 : c 0 = max (b' 0) (b' 1) := rfl
  have hch : ∀ h : Fin 3, c h.succ = b' (hw h) := fun h => rfl
  have hwunit : ∀ j, ‖w j‖ = 1 := by
    intro j
    refine Fin.cases ?_ (fun h => ?_) j
    · rw [hw0, norm_e3₀]
    · rw [hwh, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (hqpos _), ← hqP h,
        inv_mul_cancel₀ (hqpos _).ne']
  have hcpos : ∀ j, 0 < c j := by
    intro j
    refine Fin.cases ?_ (fun h => ?_) j
    · rw [hc0]
      exact lt_of_lt_of_le (hβ 0) ((hbnd 0).1.trans (le_max_left _ _))
    · rw [hch]
      exact lt_of_lt_of_le (hβ _) (hbnd _).1
  have hcle : ∀ j, c j ≤ SphericalZones.L := by
    intro j
    show c j ≤ π / 2
    refine Fin.cases ?_ (fun h => ?_) j
    · rw [hc0]
      exact max_le (by linarith [(hbnd 0).2]) (by linarith [(hbnd 1).2])
    · rw [hch]
      linarith [(hbnd (hw h)).2]
  have hcsum : ∑ j, c j = max (b' 0) (b' 1) + ∑ h, b' (hw h) := by
    rw [Fin.sum_univ_succ, hc0, Finset.sum_congr rfl fun h _ => hch h]
  have hfour : SphericalZones.L ≤ total w c :=
    SphericalZones.four_sign_bound w c two_pair_bound (by norm_num) (by norm_num) le_rfl
      hwunit hcpos hcle
  -- each original pole meets the embedded point as `q i` times the reduced pole
  have hbase : ∀ i x, ⟪u i, emb3 m x⟫ = q i * ⟪w (idx i), x⟫ := by
    intro i x
    rcases fin5_split i with rfl | rfl | ⟨h, rfl⟩
    · rw [idx_zero, hw0, hq0]
      exact inner_emb3_of_plane m (u 0) x hm2 hm3 h02 h03
    · rw [idx_one, hw0, hq1]
      exact inner_emb3_of_plane m (u 1) x hm2 hm3 h12 h13
    · rw [idx_hw, hwh, inner_emb3 m _ x hm2 hm3, real_inner_smul_left, ← mul_assoc,
        mul_inv_cancel₀ (hqpos _).ne', one_mul]
  -- the merged half-width covers both distinguished requirements
  have hcover : ∀ i, b' i ≤ c (idx i) := by
    intro i
    rcases fin5_split i with rfl | rfl | ⟨h, rfl⟩
    · rw [idx_zero, hc0]
      exact le_max_left _ _
    · rw [idx_one, hc0]
      exact le_max_right _ _
    · rw [idx_hw, hch]
  -- every reduced ball of radius `r ≤ L` lifts
  have hlift : ∀ s x r, 0 < r → r ≤ L → Fits w c s x r →
      Fits u β (liftSigns s) (emb3 m x) r := by
    intro s x r hr hrL hfit
    have hX : ‖emb3 m x‖ = 1 := by rw [norm_emb3 m hm hm2 hm3, hfit.1]
    refine ⟨hX, fun i => ?_⟩
    have hci : arcsin (sin (β i + L) / q i) - L ≤ c (idx i) := by
      rw [← hb' i]
      exact hcover i
    exact wall_lift hX (oriented_unit hu _ i) hfit.1 (oriented_unit hwunit s (idx i)) (hβ0 i)
      hLpos (hβL i) (hqle i) (hq i) hr.le hrL hci (inner_oriented_lift hbase s i x)
      (hfit.2 (idx i))
  have hv : L ≤ total w c - ∑ j, c j := by
    have : SphericalZones.L = π / 2 := rfl
    rw [hcsum]
    linarith
  have := total_ge_of_lift u β w c (by norm_num) liftSigns liftSigns_injective (emb3 m) L
    hLpos.le hv hlift
  linarith

/-! ## The family: unit poles, positive widths, distinguished poles in the plane `𝓔` -/

namespace Params

variable {p : Params}

theorem tm_lt_one (hp : p.Admissible) : p.tm < 1 := by
  unfold tm
  rw [div_lt_one (by linarith [hp.α_pos])]
  linarith [hp.α_pos]

theorem H_pos (hp : p.Admissible) : 0 < p.H := by
  unfold H
  have : 0 < 1 - p.t := by linarith [hp.t_le, tm_lt_one hp]
  positivity

theorem s_pos (hp : p.Admissible) : 0 < p.s := Real.sqrt_pos.mpr hp.t_pos

theorem z_pos (hp : p.Admissible) (h : Fin 3) : 0 < p.z h :=
  cos_pos_of_mem_Ioo ⟨by linarith [hp.A_pos h, pi_pos], hp.A_lt h⟩

theorem scaledPole_ne_zero (hp : p.Admissible) (i : Fin 5) : p.scaledPole i ≠ 0 := by
  intro h0
  have hsz : ∀ h, 0 < p.s * p.z h := fun h => mul_pos (s_pos hp) (z_pos hp h)
  fin_cases i
  · have := congrArg (fun v : Vec 4 => v 1) h0
    simp [scaledPole] at this
    linarith [H_pos hp]
  · have := congrArg (fun v : Vec 4 => v 1) h0
    simp [scaledPole] at this
    linarith [H_pos hp]
  · have := congrArg (fun v : Vec 4 => v 2) h0
    simp [scaledPole, horizPole, n₁] at this
    rcases this with h | h
    · linarith [s_pos hp]
    · linarith [z_pos hp 0]
  · have := congrArg (fun v : Vec 4 => v 3) h0
    have hs : 0 < sin (p.A 2) :=
      sin_pos_of_pos_of_lt_pi (hp.A_pos 2) (by linarith [hp.A_lt 2, pi_pos])
    simp [scaledPole, horizPole, n₂] at this
    rcases this with h | h | h
    · linarith
    · linarith [s_pos hp]
    · linarith [z_pos hp 1]
  · have := congrArg (fun v : Vec 4 => v 3) h0
    have hs : 0 < sin (p.A 1) :=
      sin_pos_of_pos_of_lt_pi (hp.A_pos 1) (by linarith [hp.A_lt 1, pi_pos])
    simp [scaledPole, horizPole, n₂] at this
    rcases this with h | h | h
    · linarith
    · linarith [s_pos hp]
    · linarith [z_pos hp 2]

theorem pole_unit (hp : p.Admissible) (i : Fin 5) : ‖p.pole i‖ = 1 := by
  unfold pole
  rw [norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (scaledPole_ne_zero hp i))]

theorem width_pos (hp : p.Admissible) (i : Fin 5) : 0 < p.width i := by
  unfold width
  rw [arcsin_pos]
  exact one_div_pos.mpr (norm_pos_iff.mpr (scaledPole_ne_zero hp i))

theorem width_le (i : Fin 5) : p.width i ≤ π / 2 := arcsin_le_pi_div_two _

theorem pole_zero_two : p.pole 0 2 = 0 := by simp [pole, scaledPole]
theorem pole_zero_three : p.pole 0 3 = 0 := by simp [pole, scaledPole]
theorem pole_one_two : p.pole 1 2 = 0 := by simp [pole, scaledPole]
theorem pole_one_three : p.pole 1 3 = 0 := by simp [pole, scaledPole]

end Params

/-! ## Lemma 3.2 -/

/-- **Lemma 3.2.** Let `L = π/2 - ∑ β > 0` and let `m` be a unit vector in the distinguished plane
with `u₁ · m, u₂ · m > 0`. Put `q_i = u_i · m` for the distinguished poles and `q_h` the length of the
projection of `u_h` to `𝓥 + ℝ m`. If `q_i ≥ sin (β_i + L)` for every `i` and, with
`b'_i = arcsin (sin (β_i + L) / q_i) - L`, `max (b'₁, b'₂) + ∑_h b'_h ≤ ∑ β`, then (1.1) holds. -/
theorem lemma_3_2_proved (p : Params) (hp : p.Admissible) (m : Vec 4) (hm : ‖m‖ = 1)
    (hm2 : m 2 = 0) (hm3 : m 3 = 0) (hm0 : 0 < ⟪p.pole 0, m⟫) (hm1 : 0 < ⟪p.pole 1, m⟫)
    (hL : ∑ i, p.width i < π / 2) :
    let L := π / 2 - ∑ i, p.width i
    let q : Fin 5 → ℝ := fun i =>
      if i = 0 ∨ i = 1 then ⟪p.pole i, m⟫
      else √(⟪p.pole i, m⟫ ^ 2 + p.pole i 2 ^ 2 + p.pole i 3 ^ 2)
    let b' : Fin 5 → ℝ := fun i => arcsin (sin (p.width i + L) / q i) - L
    (∀ i, sin (p.width i + L) ≤ q i) →
    max (b' 0) (b' 1) + ∑ h, b' (hw h) ≤ ∑ i, p.width i →
    π / 2 ≤ ∑ i, p.width i + ∑ e ∈ livePairs p.pole p.width, inradius (cell p.pole p.width e) := by
  intro L q b' hq hsum
  have hu : ∀ i, ‖p.pole i‖ = 1 := Params.pole_unit hp
  rw [width_add_live_eq_total (by norm_num) p.pole p.width hu
    (fun i => (Params.width_pos hp i).le) (fun i => Params.width_le i)]
  have hqh : ∀ h, q (hw h) =
      √(⟪p.pole (hw h), m⟫ ^ 2 + p.pole (hw h) 2 ^ 2 + p.pole (hw h) 3 ^ 2) := by
    intro h
    have hn : ¬ (hw h = 0 ∨ hw h = 1) := by
      rintro (h0 | h1)
      · exact hw_ne_zero h h0
      · exact hw_ne_one h h1
    simp only [q, hn, ↓reduceIte]
  exact lemma_3_2_core p.pole p.width hu (Params.width_pos hp) m hm hm2 hm3
    Params.pole_zero_two Params.pole_zero_three Params.pole_one_two Params.pole_one_three
    L rfl (by simp only [L]; linarith) q (by simp [q]) (by simp [q]) hqh b' (fun i => rfl)
    hq hsum

end FiveZones
