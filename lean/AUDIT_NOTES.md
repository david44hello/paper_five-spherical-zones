# Reading the claim map

The source is *The spherical zone–inradius conjecture holds for a four-parameter
family of five zones* (concept DOI 10.5281/zenodo.25127861; theorem numbers are
the same in version 1.00 and version 2). The first column of
[CLAIM_MAP.tsv](CLAIM_MAP.tsv) gives line ranges in the version 1.00 TeX source
`Goel_Five_Spherical_Zones.tex`. Each row points to a Lean module and a
declaration, or, for a text item, has `-` in both columns. The 18 rows marked `compared` come first. They are the
theorems of [RegistryChallenge.lean](RegistryChallenge.lean). The rows marked `row` are the paper's other claims,
one declaration each. Among them are the older forms of Theorem 1.1 with all three computer checks as hypotheses
(`main_theorem`, `main_theorem_components`). The rows marked `definition` are the definitions
the statements use.

## Hypotheses

- **The three computer checks.** Appendix A of the paper reports three interval
  computations. They enter the Lean statements as explicit hypotheses, never as
  axioms: `Checks.SliceCheck` (A.2), `Checks.BandCheck` (A.3) and
  `Checks.EndpointCheck` (A.4). Each is a pointwise statement about real
  parameters: at every point of its parameter box, a stated inequality holds.
  For checks A.2 and A.3, the finite box covers, the shared centres within a
  box and the numbers of accepted boxes belong to the public programs, not to
  Lean (for A.4, Lean constructs and checks the cover itself; see below). Lean proves that
  each pointwise statement, at the parameters of the actual family, gives
  (1.1) in its range. Rows that use a check say so in their role, e.g.
  `row, given check A.2` or `compared, given checks A.2 and A.3`.
- **Check A.4 is also proved in Lean.** `endpoint_check : Checks.EndpointCheck`
  takes no hypotheses. The modules `FiveZones.Cert` define an exact rational
  interval test for one rectangle and prove it sound. They then cover
  [1/8, 1] × [1/32, 1] by 2,988 rectangles, each accepted by the kernel
  (`decide +kernel`). The splits of the cover need no checks, so the kernel
  proves the whole closed rectangle covered. The module
  `FiveZones.Paper.WithoutA4` restates the five rows that took
  `Checks.EndpointCheck` without it. The older forms stay in the library. Checks A.2 and A.3 remain hypotheses.
- **The four-zone theorem [A, Theorem 1.1].** It is proved in Lean, not
  assumed. The library `SphericalZones` is the Lean library of the earlier paper
  by the same author, with the same statements and proofs. Its definitions of zones, components and inradii now stand in
  `FiveZones/Defs/All.lean`. Lemma 3.2 uses its four-zone bound through
  `SphericalZones.four_sign_bound` and `SphericalZones.two_pair_bound`.

## Coverage

Every claim of the text has a row in the map: a declaration, or a status.

- **Coverage statements.** The module `FiveZones.Paper.Coverage` states, one
  theorem `cov_*` each, the claims that the rows above do not state: claims
  in running text, captions, and the steps of a proof where the Lean proof of
  a row takes a different route. All 76 are proved.
- **Text items.** Rows whose declaration is `-` are lines of the text with no
  Lean declaration. Their status says why: NOT COUNTED (with the reason:
  definitions of notation, scope statements, attribution, counts reported by
  the programs, wording about the route) or not formalized. The status
  CHECKED BY COMPUTER is reserved for the three declarations of the checks,
  `Checks.SliceCheck`, `Checks.BandCheck` and `Checks.EndpointCheck`; the last
  is also proved in Lean (`endpoint_check`).
- **Not formalized (one line).** Section 1 says five labelled unit poles
  spanning four dimensions have nine degrees of freedom up to rotation. That is
  the dimension of a quotient by the rotation group. Mathlib's quotient-manifold
  instances cover free, properly discontinuous actions only, and it has no
  dimension theorem for this quotient.

Additional claims from the text are also stated and proved:
uniqueness of the parameters in Proposition 2.2 (`cov_uniq`); the examples in
every dimension (`cov_circ`); the limit along a sequence with t → 1
(`cov_seq`, `cov_seq_limit`, which need no computer check); where the infimum
of the horizontal sum is approached (`cov_inf`). That ten tangent pairs are
reached follows from `prop_2_2_converse`. `pairReps` takes the representative
of each antipodal sign pair whose first sign is positive; the text takes the
one with at most two minus signs. Counts and inradius sums agree.

## Route differences

- **Proposition 4.1.** Lean proves it by 74 subintervals in z and 30 polynomial
  certificates, not by the printed 24 and 32 endpoint comparisons. The printed
  comparisons are themselves statements (`cov_eq42_comparisons`,
  `cov_eq44_comparisons`), with their shared convexity step `cov_interp_norm`.
- **The surplus sequence of Section 6.** The text argues by compactness. Lean
  proves an exact bound for every t ≥ 63/64 and squeezes the limit.
- **Other steps.** Where a row's Lean proof differs from the printed argument,
  the printed step is a coverage statement; the map gives its lines.

`scripts/check.sh` prints the axioms of exactly the declarations in the map. The list of axioms does not show hypotheses. The map
and the statements do.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See [LICENSE](LICENSE).
