# The spherical zone–inradius conjecture holds for a four-parameter family of five zones

Dave Goel · [ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943)

[Read the paper](Goel_Five_Spherical_Zones.pdf) · [LaTeX source](Goel_Five_Spherical_Zones.tex) · [Verification supplement](FiveZones-intervals-v1.zip)

## Abstract

The spherical zone–inradius conjecture asks whether the total angular width of equatorial bands plus the inradii of all uncovered components is at least a half-turn. We prove the bound for a four-parameter family of five zones leaving six gaps. The poles span four dimensions and every four are independent. Removing only the interiors of the zones leaves ten additional antipodal pairs of isolated points, the maximum possible in this setting. We classify these arrangements by two real parameters and the shape of an acute triangle, then prove the inequality using explicit inscribed balls and rigorous interval bounds.

## Build the manuscript

Run `latexmk -pdf Goel_Five_Spherical_Zones.tex` with a TeX distribution that includes AMS-LaTeX, Latin Modern and TikZ. The source includes all four figures.

## Verify the interval bounds

The four programs check the three interval estimates in Sections 3.5, 5.1 and 5.5. Appendix A explains each check. The supplement contains the same [four Python programs and checksum file](certificate_sources/) as the directory in this repository. Use one copy with Python 3, assertions enabled, and the standard library. The upper-band and endpoint programs import the first band program by filename and verify its digest.

In the directory containing this README, run

```sh
cd certificate_sources &&
sha256sum -c SHA256SUMS &&
python3 -I verify_slice.py &&
python3 -I verify_piece2_interval_cert.py &&
python3 -I verify_piece2_high_t_cert.py &&
python3 -I verify_piece2_t1_2d_collar_cert.py
```

Expect four matching file digests, seven `[CERTIFIED]` summaries, no unresolved boxes and exit status zero. For a shorter check, from `certificate_sources` run only the checksum check and the final Python command. This verifies the two-angle comparison in Appendix A.4. The programs print elapsed times for their checks.

| Verification | Reference run |
| --- | --- |
| Two projection branches | 34,834 and 3,400 accepted boxes |
| Four closed bands | 12,187, 12,601, 9,801 and 43,305 accepted boxes |
| Two-angle comparison | 2,988 accepted rectangles |

These counts describe the reference subdivision. Trial centers and split choices can vary with floating-point arithmetic. Only the outward-rounded interval checks certify a box. The paper gives the 24 endpoint comparisons in Section 4.2 and the 32 in Section 4.4 separately. Use the bounds printed in those sections. At each shared node, check both adjacent intervals because the transverse estimate depends on the interval. The seven program summaries cover the interval calculations alone.

## Rights

All rights reserved.
