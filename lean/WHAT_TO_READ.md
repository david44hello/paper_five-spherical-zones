# A guide to the statements and the proofs

Start with [the 18 compared statements](RegistryChallenge.lean). The file imports only Mathlib. All its definitions are the same, word for word, as in [Defs/All.lean](FiveZones/Defs/All.lean), which the library uses.

The comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

Five closed zones on the unit sphere have unit poles `u i` and half-widths `0 < β i < π/2`. The poles span a four-dimensional space, and every four of them are linearly independent. Of the sixteen antipodal pairs of sign vectors, three are *live* (their open cell is nonempty) and ten are *tangent* (the weak inequalities have a solution but the strict ones have none). Then

- `main_theorem_given_two_checks`: `π/2 ≤ ∑ β i + ∑` of the inradii of the cells of the three live pairs;
- `main_theorem_components_given_two_checks`: the complement of the closed zones has finitely many components, and the full widths plus the inradii of all components sum to at least π.

**Both theorems have two hypotheses that Lean does not prove:** `hS : Checks.SliceCheck` is the computer check of Appendix A.2 of the paper, and `hB : Checks.BandCheck` that of Appendix A.3. The third check, A.4 (`Checks.EndpointCheck`), is proved (`endpoint_check` in [Paper/WithoutA4.lean](FiveZones/Paper/WithoutA4.lean), with the cover in [Cert](FiveZones/Cert/)). The two checks are needed only for `1/10 < α < 7/20` with `t > 1/1600` (A.2), and for `α ≤ 1/10` with `13/25 < t < 63/64` (A.3), where `α` and `t` are the parameters of Proposition 2.2. For all others `inequality_without_open_checks` proves the inequality without them. The library also has the older forms `main_theorem` and `main_theorem_components` with all three checks as hypotheses.

The twenty contact points of the ten tangent pairs lie on closed zones, so they belong to no component and add nothing to the sum of the inradii. They are isolated points only of the larger set that is left when the interiors of the zones are removed (`isolated_contacts`).

## Definitions

- **Zones, components and inradii** (namespace `SphericalZones`). `uncovered` is the set of unit vectors strictly outside every closed zone, `components` its connected components, `inradius` the supremum of the radii of the open balls contained in a set, with zero included (and 0 for the whole sphere). `cell u β e` is the open cell of the sign vector `e`. `componentBound` is the bound π over all components.
- **Signs** (namespace `FiveZones`). `weakCell` is the cell with weak inequalities. `Live`, `Tangent` and `Absent` are the three kinds of sign vectors. `pairReps` takes one sign vector from each antipodal pair, and `livePairs` and `tangentPairs` are counted on these.
- **The family.** `Params` has the parameters `α`, `t` and the three angles of a triangle. `Admissible` is the domain `0 < α < 1/2`, `0 < t ≤ t_m` with an acute triangle. `scaledPole`, `pole` and `width` are the arrangement (2.2), (2.3).
- **The computer checks** (namespace `FiveZones.Checks`). `SliceCheck`, `BandCheck` and `EndpointCheck` say that a test holds at every point of a range of real parameters. The tests are `SliceData.OK`, `BandOK` and `EndpointOK`. The boxes of the programs do not appear in them.

## How the proof is assembled

[Assembly](FiveZones/Assembly.lean) (`main_of`) follows the end of Section 5,
using Section 2.
Proposition 2.2 identifies any admissible arrangement, after relabelling,
reorienting and a linear isometric embedding `Vec 4 → Vec d`, with a family
member. The embedding preserves every cell's inradius (`pole_span_reduction`),
and relabelling and reorienting preserve the total. Then three ranges remain:

| Range | Theorem | Where |
|---|---|---|
| `α ≥ 1/10` | `prop_3_1` | Section 3 |
| `α < 1/10`, `t ≤ 13/25`, positive deficit `∑ β < π/2` | `prop_4_1`, two equal balls | Section 4 |
| `t ≥ 13/25` | `prop_5_1` | Section 5 |

The component form follows from the signed form by `geometric_iff_signed` of the
library `SphericalZones` and [Bridge](FiveZones/Bridge.lean)
(`width_add_live_eq_total`).

## Section 2: the classification

[Class](FiveZones/Class/) holds Lemma 2.1 (the sign graph; finite facts by kernel
`decide` in `Comb`), the unique positive dependence (`Dependence`), the weak
witnesses (`Hull`, `Witness`), Proposition 2.2 (`Sections`, `Tenth`, `Branch`,
`Triangle`, `FrameT`, `Frame`, `Prop22`) and its converse (`ConvScalar`,
`Converse`, one certificate per sign pair). [Gram](FiveZones/Gram.lean) turns
equal Gram matrices into a linear isometry. `Instance` gives a family member
with a positive deficit.

## Section 3: `α ≥ 1/10`

- `α ≥ 7/20`: the half-widths alone exceed π/2 ([Widths](FiveZones/Widths/)).
- `t ≤ 1/1600`: [SmallCap](FiveZones/SmallCap/) with Lemma 3.3, Bang's sign
  choice with inscribed balls ([Planks/Bang](FiveZones/Planks/Bang.lean)).
- Otherwise: [Direction](FiveZones/Direction/) identifies the slice program's
  quantities with the family's on both branches, applies `SliceCheck`, and finds
  a common direction for Lemma 3.2 ([Lift/Lemma32](FiveZones/Lift/Lemma32.lean)).
  Lemma 3.2 lifts the four-zone bound of the earlier paper (`four_sign_bound`,
  `two_pair_bound`) from a three-dimensional slice.

## Section 4: two equal balls

[Equal](FiveZones/Equal/) proves Proposition 4.1 by rational bounds on
74 subintervals of `z = cos θ` and 30 polynomial certificates, rather than the
printed 24 and 32 endpoint comparisons. The printed endpoint comparisons and
Table 2 bounds are stated and proved separately in
[Coverage](FiveZones/Paper/Coverage.lean) (`cov_eq42_comparisons`,
`cov_eq44_comparisons`, `cov_eq42_table2`, with their shared convexity step
`cov_interp_norm`).

## Section 5: `t ≥ 13/25`

- `13/25 ≤ t ≤ 197/200`: [Transfer/Bands](FiveZones/Transfer/Bands.lean) shows
  that the band program's poles and half-widths at `(h, k, u, v)` are exactly
  the family's, so `BandCheck` applies after sorting the angles
  ([Sort/Perm](FiveZones/Sort/Perm.lean)).
- `t ≥ 63/64`: [Transfer/Endpoint](FiveZones/Transfer/Endpoint.lean) sorts the
  angles and splits into the two lens strips ([Lens](FiveZones/Lens/)) and the
  rectangle `[1/8, 1] × [1/32, 1]`, where [Collar](FiveZones/Collar/) moves the
  balls certified at `t = 1` by `EndpointCheck` to `t`.
- Check A.4 in Lean: [Cert](FiveZones/Cert/) defines an exact rational interval
  checker, proves it sound against `Checks.EndpointOK`, and covers
  `[1/8, 1] × [1/32, 1]` by 2,988 rectangles accepted by the kernel
  (`decide +kernel`). [WithoutA4](FiveZones/Paper/WithoutA4.lean) uses
  `endpoint_check` to discharge `Checks.EndpointCheck` from the five theorems that
  took it.

## The other theorems

[Basic](FiveZones/Basic.lean) (Section 1 and the ball test (1.2)),
[Sphere](FiveZones/Sphere/) (the clearance and the circle),
[Contacts](FiveZones/Contacts/) (six components, isolated contacts),
[FamilyFacts](FiveZones/FamilyFacts/) and [Discussion](FiveZones/Discussion/)
(Figure 2, the infimum of the horizontal sum, the limit `t → 1`, Section 6).
[Coverage](FiveZones/Paper/Coverage.lean) (backed by [Coverage/](FiveZones/Coverage/))
proves 75 further theorems `cov_*`, and the compared theorem `cov_uniq`, on sentences of the text, captions and printed
proof steps where Lean takes another route. One claim in the text (nine
degrees of freedom of five labelled unit poles up to rotation) is not
formalized, because Mathlib has no dimension theorem for this quotient.
The [audit notes](AUDIT_NOTES.md) describe these differences.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](LICENSE).
