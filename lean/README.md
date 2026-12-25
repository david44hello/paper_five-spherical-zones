<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-24-000329](https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000329&version=1).**

All main theorems of the paper are proved, given named external computer checks (listed below; zero custom Lean axioms).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again | registered December 24, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_five-spherical-zones/
<!-- LIVE-LINKS-END -->

# Lean 4 formalization

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_five-spherical-zones/


Theorem numbers as in version 2 of the paper.

Lean 4 source: https://github.com/david44hello/paper_five-spherical-zones/tree/main/lean

The paper is named on the [front page of this repository](../README.md).

14 of 18 compared statements are proved unconditionally using only Lean's three standard axioms (Lemma 2.1, Proposition 2.2 in three parts, Lemmas 3.2 and 3.3, Proposition 4.1, the interval bound of Appendix A.4, the inequality of Theorem 1.1 for all parameters where neither of the two computer checks below is needed, four statements on the hypotheses, contacts, and components in Section 1, and the statement in Section 6 that no uniform positive surplus is possible), and 4 (Theorem 1.1 in two forms, Proposition 3.1, and Proposition 5.1) are proved from explicit computer checks, namely the interval bounds of Appendix A.2 (`Checks.SliceCheck`, for Theorem 1.1 and Proposition 3.1) and Appendix A.3 (`Checks.BandCheck`, for Theorem 1.1 and Proposition 5.1), passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Checked with `lake comparator` using `nanoda 0.4.32`. The general spherical zone–inradius conjecture remains open.

## The compared theorems

Eighteen theorems of the namespace `FiveZones` are compared with [RegistryChallenge.lean](RegistryChallenge.lean), which repeats every definition that they use and imports only Mathlib.

| Result of the paper | Theorem in Lean | Computer checks among the hypotheses |
| --- | --- | --- |
| Theorem 1.1, inequality (1.1) | `main_theorem_given_two_checks` | A.2 and A.3 |
| Theorem 1.1, doubled, over all components | `main_theorem_components_given_two_checks` | A.2 and A.3 |
| Theorem 1.1 where no open check is needed | `inequality_without_open_checks` | none |
| Section 1, the gaps and the contacts | `six_components`, `isolated_contacts`, `tangent_le_ten`, `hypotheses_nonvacuous` | none |
| Lemma 2.1 | `lemma_2_1` | none |
| Proposition 2.2, its converse, and that the parameters are unique | `prop_2_2`, `prop_2_2_converse`, `cov_uniq` | none |
| Proposition 3.1 | `prop_3_1` | A.2 |
| Lemmas 3.2 and 3.3 | `lemma_3_2`, `lemma_3_3` | none |
| Proposition 4.1 | `prop_4_1` | none |
| Proposition 5.1 | `prop_5_1_given_band_check` | A.3 |
| Section 6, no constant larger than π/2 is possible | `no_uniform_surplus` | none |
| Appendix A.4 | `endpoint_check` | none |

The two checks are needed only for `1/10 < α < 7/20` with `t > 1/1600` (A.2), and for `α ≤ 1/10` with `13/25 < t < 63/64` (A.3).

The [map](CLAIM_MAP.tsv) lists 191 declarations with the printed claims that they cover: the 18 compared theorems, 111 further theorems (five of them with check A.2 or A.3 among their hypotheses), 59 definitions and the three computer checks. It also lists the sentences of the paper that have no Lean declaration.

## The files

- `FiveZones/Defs/All.lean` has every definition of the 18 statements. `RegistryChallenge.lean` repeats them word for word.
- `FiveZones/Paper/` has the statements: `Statements.lean`, `WithoutA4.lean` (the theorems that no longer need check A.4) and `Coverage.lean` (further sentences and proof steps).
- `FiveZones/` has the proofs. `FiveZones/Cert/` proves the check of Appendix A.4.
- `SphericalZones/` is the Lean library of the earlier paper by the same author on up to four zones, [tag v2.01 of its repository](https://github.com/david44hello/paper_spherical-zone-inradius/tree/v2.01/lean). Its statements and proofs are the same. Its definitions of zones, components and inradii now stand in `FiveZones/Defs/All.lean`.

The [proof guide](WHAT_TO_READ.md) explains the definitions and the proofs. The [audit notes](AUDIT_NOTES.md) describe how the statements model the paper, where a Lean proof takes another route than the printed one, and what is not formalized.

## How to verify

Install [Lean via elan](https://lean-lang.org/install/), Git, Bash, Python 3 and GNU coreutils. In this directory run

```sh
lake exe cache get
bash scripts/check.sh
```

The first command downloads the compiled Mathlib. The second one checks the statement hashes, builds both libraries and the two comparison files, and prints the axioms of each declaration in the map. With eight threads the build needs about 10 GB of memory. The 18 open proof warnings in `RegistryChallenge.lean` are deliberate. A successful run ends with

```text
Verified 191 mapped declarations, including all 18 compared theorems.
```

The list of axioms does not show the hypotheses of a theorem. The two computer checks stand in the statements and in the map.

To compare the library with the 18 statements, run in the same directory

```sh
export PATH="$(lean --print-prefix)/bin:$PATH"
lake comparator --config=comparator.json
```

It ends with `Your solution is okay!`. The `export` line puts `nanoda_bin` on the `PATH`. `lake comparator` also needs `bubblewrap`.

`bash scripts/kernel_replay.sh` replays both libraries with Lean's kernel and gives one export of them to six checkers. It is a longer, separate check.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](LICENSE).
