# The spherical zone–inradius conjecture for a four-parameter family of five zones: Lean proofs, given two computer checks

Dave Goel

Take closed zones around great spheres of the unit sphere. Do their angular widths and the inradii of all uncovered components together add up to at least π? This is the spherical zone–inradius conjecture. This repository contains Lean 4 proofs for the paper *The spherical zone–inradius conjecture holds for a four-parameter family of five zones* ([doi:10.5281/zenodo.25127861](https://doi.org/10.5281/zenodo.25127861)).

**Theorem 1.1 of the paper is proved here from two hypotheses, the computer checks of Appendix A.2 and Appendix A.3.** Programs of the paper carry out these two checks with interval arithmetic. They are not proved in Lean. The third computer check of the paper, Appendix A.4, is proved in Lean. The general conjecture remains open.

## The two computer checks

Each check is a definition of type `Prop` in [lean/RegistryChallenge.lean](lean/RegistryChallenge.lean). It is a statement about all real parameters in its range, and it stands among the hypotheses of every theorem that needs it. No axioms are added.

| Hypothesis | What it says | Compared theorems that need it |
| --- | --- | --- |
| `Checks.SliceCheck`, Appendix A.2 | For `1/10 ≤ α ≤ 7/20`, at every point of two rectangles, `β₁ + β₂ + F ≥ π/2`, or some conditions on the angles hold and three explicit numbers are positive. Here `β₁`, `β₂` are the first two half-widths, and `F` is a lower bound for the sum of the other three. The program `verify_slice.py` covers the rectangles with 38,234 boxes. | `main_theorem_given_two_checks`, `main_theorem_components_given_two_checks`, `prop_3_1` |
| `Checks.BandCheck`, Appendix A.3 | For `13/25 ≤ t ≤ 197/200` and three more parameters in `[0, 1]`, the half-widths reach π/2, or balls in some of three cells have radii that together with the half-widths exceed π/2. The programs `verify_piece2_interval_cert.py` and `verify_piece2_high_t_cert.py` cover the four-dimensional range with 77,894 boxes. | `main_theorem_given_two_checks`, `main_theorem_components_given_two_checks`, `prop_5_1_given_band_check` |

The programs are in the file `FiveZones-intervals-v1.zip` of the paper's Zenodo records ([doi:10.5281/zenodo.25127862](https://doi.org/10.5281/zenodo.25127862) for version 1.00; unchanged in [doi:10.5281/zenodo.25600949](https://doi.org/10.5281/zenodo.25600949) for version 2), not in this repository.

**Where the checks are needed.** Each arrangement of the theorem has two real parameters `α` and `t` (see the classification below). Lean proves the inequality without a check for `α ≥ 7/20`, for `α ≥ 1/10` with `t ≤ 1/1600`, for `α ≤ 1/10` with `t ≤ 13/25`, and for `t ≥ 63/64` (`inequality_without_open_checks`). So the two checks are needed only for `1/10 < α < 7/20` with `t > 1/1600` (A.2), and for `α ≤ 1/10` with `13/25 < t < 63/64` (A.3).

## The compared theorems

`lake comparator` checks 18 theorems against [lean/RegistryChallenge.lean](lean/RegistryChallenge.lean), a file that states them with all their definitions and imports only Mathlib. Four of them need one or both of the computer checks. The other 14 have no such hypothesis.

A sign vector chooses one side of each zone. A pair of opposite sign vectors is *live* if some unit vector lies strictly outside all zones on these sides, and *tangent* if the weak inequalities have a solution while the strict ones have none.

1. **Theorem 1.1** (`main_theorem_given_two_checks`, `main_theorem_components_given_two_checks`), given both checks. Five zones have half-widths strictly between 0 and π/2. Their unit poles span four dimensions, and every four of them are linearly independent. Three of the sixteen sign pairs are live and ten are tangent. Then the half-widths plus the inradii of the three live pairs sum to at least π/2. Equivalently, there are finitely many uncovered components, and the full widths plus all their inradii sum to at least π. `inequality_without_open_checks` is the inequality for the parameters above, without a check.
2. **The gaps** (`six_components`, `isolated_contacts`, `tangent_le_ten`, `hypotheses_nonvacuous`). There are exactly six uncovered components. Removing only the interiors of the zones leaves their closures and twenty isolated points. Ten is the largest possible number of tangent pairs in this setting. Such zones exist with half-widths that sum to less than π/2.
3. **The classification** (`lemma_2_1`, `prop_2_2`, `prop_2_2_converse`, `cov_uniq`). Up to isometry, order and signs, these arrangements are given by two real parameters `α`, `t` and an acute triangle up to similarity, and these are unique.
4. **Section 3** (`prop_3_1`, given check A.2, and `lemma_3_2`, `lemma_3_3`). The inequality for `α ≥ 1/10`, the comparison with four zones, and a bound for planks in a ball.
5. **Section 4** (`prop_4_1`). If the half-widths sum to `π/2 - L` with `L > 0`, `α ≤ 1/10` and `t ≤ 13/25`, then two cells contain balls of radius larger than `L/2`.
6. **Section 5** (`prop_5_1_given_band_check`, given check A.3, and `endpoint_check`). The inequality for `t ≥ 13/25`, and the computer check of Appendix A.4, proved in Lean with a cover by 2,988 rectangles.
7. **Section 6** (`no_uniform_surplus`). No constant larger than π/2 is possible in the inequality.

The library in `lean/` proves 111 further theorems, on sentences of the paper and on steps of its proofs. Five of them have check A.2 or A.3 among their hypotheses. They are not compared. The [map](lean/CLAIM_MAP.tsv) names the printed claim for each theorem.

## Files

- [lean/RegistryChallenge.lean](lean/RegistryChallenge.lean): the 18 statements with all their definitions. It leaves the proofs open.
- [lean/RegistrySolution.lean](lean/RegistrySolution.lean) and [lean/comparator.json](lean/comparator.json): the proofs from the library, and the configuration for `lake comparator`. It permits only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- [lean/README.md](lean/README.md): the library, a guide to its files, and how to check the proofs. Lean and Mathlib have version `v4.35.0`.
- [lean/formalization.yaml](lean/formalization.yaml): the description for the registry.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](LICENSE).
