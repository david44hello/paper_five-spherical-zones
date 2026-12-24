/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import FiveZones.Paper.Coverage
public import FiveZones.Paper.Statements
public import FiveZones.Paper.WithoutA4

/-! # Proofs of the 18 compared theorems

`FiveZones.Paper.Statements`, `FiveZones.Paper.WithoutA4` and `FiveZones.Paper.Coverage` prove them. Theorem 1.1 has the computer checks of
Appendix A.2 and A.3 as hypotheses (`Checks.SliceCheck`, `Checks.BandCheck`). The check of Appendix A.4 is proved
(`endpoint_check`). -/
