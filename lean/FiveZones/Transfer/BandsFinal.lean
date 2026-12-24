/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Transfer.Bands
public import FiveZones.Sort.Perm

/-! # The row `bands`: computer check A.3 on `13/25 ≤ t ≤ 197/200`

Sort the triangle's angles (`exists_sorted`), apply the sorted transfer `bands_sorted` to the
relabelled family, undo the relabelling (`total_perm_angles`) and convert `total` to the row's form
(`width_add_live_eq_total`). -/

@[expose] public section
noncomputable section
namespace FiveZones

open Real Set SphericalZones
open scoped RealInnerProductSpace BigOperators

namespace Bands

/-- Relabelling the triangle's angles keeps the parameters admissible. -/
theorem admissible_relabel (p : Params) (hp : p.Admissible) (σ : Equiv.Perm (Fin 3)) :
    (⟨p.α, p.t, p.A ∘ σ⟩ : Params).Admissible where
  α_pos := hp.α_pos
  α_lt := hp.α_lt
  t_pos := hp.t_pos
  t_le := hp.t_le
  A_pos h := hp.A_pos (σ h)
  A_lt h := hp.A_lt (σ h)
  A_sum := by
    have hperm := Equiv.sum_comp σ p.A
    simp only [Fin.sum_univ_three] at hperm
    show p.A (σ 0) + p.A (σ 1) + p.A (σ 2) = π
    rw [hperm]
    exact hp.A_sum

end Bands

/-- **The row `bands`** (Section 5.1, Appendix A.3): on `13/25 ≤ t ≤ 197/200` the computer check
A.3 gives (1.1). -/
theorem bands_proved (hB : Checks.BandCheck) (p : Params) (hp : p.Admissible) (ht : 13 / 25 ≤ p.t)
    (ht' : p.t ≤ 197 / 200) :
    π / 2 ≤ ∑ i, p.width i + ∑ e ∈ livePairs p.pole p.width, inradius (cell p.pole p.width e) := by
  obtain ⟨σ, hσ⟩ := exists_sorted p.A
  have hsorted := bands_sorted hB ⟨p.α, p.t, p.A ∘ σ⟩ (Bands.admissible_relabel p hp σ) ht ht' hσ
  rw [total_perm_angles p hp σ] at hsorted
  rw [width_add_live_eq_total (by norm_num) p.pole p.width (Bands.pole_unit p hp ht)
    (Bands.width_nonneg p) (Bands.width_le p)]
  exact hsorted

end FiveZones
