# Conditional period theorems in Lean 4.35.0

The paper’s link is on the [front page of this repository](https://github.com/david44hello/paper_non-periods).

The four compared theorems concern finite period intersections, powers of π,
exact Wan volume dimensions and the transcendence degree of modular period fields.
They assume the relevant orbit lifts, weight representations or volume realization,
and for the field calculation the comparison matrices and Lie and orbit hypotheses.
The paper gives their geometric interpretation. The [proof guide](WHAT_TO_READ.md)
specifies which inputs each theorem uses and explains the concrete volume convention.

## How to verify

Install Lean through Elan, with Bash, Python 3, ripgrep and GNU coreutils.
From this directory, fetch Mathlib’s cache with `lake exe cache get` on a fresh
installation. Then run

```bash
bash scripts/check.sh
```

The final line should be

```text
Verified 20 named axiom reports, including all 4 compared declarations.
```

The script checks the statement and configuration digests, builds the library
and both registry modules, and reports the dependencies of the four targets
and sixteen companion statements. Only `RegistryChallenge.lean` contains the four
deliberate statement placeholders. The solution and library contain none.
For the separate statement comparison on Linux with bubblewrap, run

```bash
lake comparator
lake comparator --paranoid
```

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See [LICENSE](../LICENSE).
