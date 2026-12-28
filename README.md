# The spherical zone–inradius conjecture holds for a four-parameter family of five zones

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-28)  
**Permanent record:** https://mathpreprints.org/VUBEM.OIWRN  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25702821  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25127861  
**Hexagon Math:** https://hexagonmath.org/2612.01411

## Abstract

The spherical zone–inradius conjecture asks whether the total angular width of equatorial bands plus the inradii of all uncovered components is at least a half-turn. We prove the bound for a four-parameter family of five zones leaving six gaps. The poles span four dimensions and every four are independent. Removing only the interiors of the zones leaves ten additional antipodal pairs of isolated points, the maximum possible in this setting. We classify these arrangements by two real parameters and the shape of an acute triangle, then prove the inequality using explicit inscribed balls and rigorous interval bounds.

## Lean 4 Verification

14 of 18 compared statements are proved unconditionally using only Lean's three standard axioms (Lemma 2.1, Proposition 2.2 in three parts, Lemmas 3.2 and 3.3, Proposition 4.1, the interval bound of Appendix A.4, the inequality of Theorem 1.1 for all parameters where neither of the two computer checks below is needed, four statements on the hypotheses, contacts, and components in Section 1, and the statement in Section 6 that no uniform positive surplus is possible), and 4 (Theorem 1.1 in two forms, Proposition 3.1, and Proposition 5.1) are proved from explicit computer checks, namely the interval bounds of Appendix A.2 (`Checks.SliceCheck`, for Theorem 1.1 and Proposition 3.1) and Appendix A.3 (`Checks.BandCheck`, for Theorem 1.1 and Proposition 5.1), passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Checked with `lake comparator` using `nanoda 0.4.32`. The general spherical zone–inradius conjecture remains open.

Theorem numbers as in version 3 of the paper.

Palomar entry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000329&version=1

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_five-spherical-zones/

## Contents

- `paper/Goel_Five_Spherical_Zones_v3.pdf`: the paper (v3, 24 pages).
- `paper/Goel_Five_Spherical_Zones_v3.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `certificate_sources/` and `FiveZones-intervals-v1.zip`: interval-arithmetic verification programs and checksum manifest (Appendix A).
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_five-spherical-zones/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_five-spherical-zones/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 12:42:20 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981434** (`2026-12-24 13:33:11 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_five-spherical-zones/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_five-spherical-zones/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-28 02:35:24 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981927** (`2026-12-28 02:48:31 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
