# Period intersections, Wan dimensions and modular period fields

This Lean 4.35.0 package accompanies Dave Goel’s [*Non-periods*](https://doi.org/10.5281/zenodo.25161265).
It proves four **conditional** results. The volume model uses Lebesgue measure and
rational polynomial inequalities. The paper supplies the geometric applications.

| Result | What the proof takes as input |
| --- | --- |
| Three intersections over a finite family of modular blocks, including the empty family | The volume set is an algebra containing the entries. Rational and regular lifts and weight data are given. |
| Exclusions for inverse and fractional powers of π, and minimum volume dimension n + 1 for πⁿ | Two lifts and weight data for Laurent sums over an algebraic subfield. The additional localized exclusion also requires the algebra property. |
| A coefficient formula for exact volume dimension and least polynomial cost | A weight representation for volumes and a realization bound for polynomials. |
| Algebraic independence and transcendence degree 1 + 3r for modular period fields | Determinant and change-of-basis equations, separated Lie projections, Tate and unipotent orbit data, and propagation of polynomial relations. |

The [guide](lean/WHAT_TO_READ.md) gives the hypotheses, proof steps and limits.
The [statements](lean/RegistryChallenge.lean) import only Mathlib.
The [proofs](lean/RegistrySolution.lean) use the supporting [library](lean/NonPeriods/).
The separate TauCeti library and manuscript are outside this code release.

## How to verify

With Lean installed through Elan and Mathlib v4.35.0 available, run

```bash
cd lean
bash scripts/check.sh
```

See the [Lean instructions](lean/README.md) for comparison against the four statements.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See [LICENSE](LICENSE).
