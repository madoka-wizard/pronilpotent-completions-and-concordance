# Included adaptations

[LICENSE-Apache-2.0.txt](LICENSE-Apache-2.0.txt) contains the Apache License, version 2.0, applicable to the following source material.

* [Parafree/HahnGeometric.lean](Parafree/HahnGeometric.lean) adapts the geometric-series argument from `Mathlib/RingTheory/HahnSeries/Summable.lean` in mathlib v4.33.1 to allow a noncommutative division ring of coefficients. Copyright (c) 2021 Aaron Anderson.
* [Replay.lean](scripts/Replay.lean) and [GroupReplay.lean](scripts/grouped/GroupReplay.lean) adapt the method of reading Lean module parts from Lean 4.33.1's `LeanChecker.lean` to check a single batch of project declarations with external dependencies preloaded. Copyright (c) 2023 Kim Morrison. Upstream authors are Kim Morrison and Sebastian Ullrich.

The dependency sources and binary build caches are kept outside the distribution. The project manifest records the revisions used for verification.
