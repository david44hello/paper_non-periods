# `lean_tauceti/` — TauCeti Companion Formalization for *Non-periods*

Licensed under the Apache License 2.0 (see `LICENSE`).

This sibling package accompanies the pure-Mathlib formalization in `../lean/` (which builds against upstream Mathlib `v4.35.0` alone and is verified with `lake comparator` using `nanoda 0.4.32`). Keeping `lean_tauceti/` separate preserves zero-extra-dependency reproducibility for `../lean/` while formalizing deeper real-algebraic, Hodge-theoretic, Tannakian, class-field-theoretic, and modular-curve foundations on top of [`TauCeti`](https://github.com/TauCetiProject/TauCeti) (`v4.35.0+patch1`, Lean `v4.35.0`).

## Modules (`NonPeriodsDeep`)

| Module | Mathematical Content Formalized on `TauCeti` |
|---|---|
| `NonPeriodsDeep/TauCetiLemma32And62.lean` | Connected kernels from quotient and isogeny data, Hopf-ideal normality, and affine group-scheme recovery from block generation (`TauCeti.Algebra.AlgebraicGroup`) |
| `NonPeriodsDeep/TauCetiModularForms.lean` | Modular-form / newform Mellin normalizations and Petersson / `L`-value algebraic interfaces on `TauCeti` modular forms |
| `NonPeriodsDeep/TauCetiBettiOrbit.lean` | Rational Betti orbit descent, Lemma 6.1 filtration normality, and Theorem 6.2 rational ideal equality on `TauCeti` affine group schemes under explicit orbit, containment, block-generation, and Tate hypotheses |
| `NonPeriodsDeep/TauCetiMixedHodge.lean` | Proposition 2.2 Mixed Hodge strictness, Deligne bigrading & Hodge-number interval transfer, Theorem 6.5 boundary-weight strictness induction, and Hodge–Riemann polarization direct-sum splitting (`TauCeti.Geometry.Hodge`) |
| `NonPeriodsDeep/TauCetiSemialgebraicPeriods.lean` | Concrete `ℚ`-semialgebraic effective periods & single-volume `0 < d` Wan degree (`wanSemialgDeg 0 = 0`, `wanSemialgDeg 1 = 1`, `1 ≤ wanSemialgDeg (π^n) ≤ n + 1`), Viu-Sos `ℚ`-semialgebraic dyadic cube subtraction for bounded sets with null frontiers, Lemma 3.1 CAD projection, Tonelli, and single-coordinate fiber-length semialgebraicity for bounded sets over real parameters (`CAD.Existence` + `QuantifierElimination`), and Lemma 4.2 nearest-point projection semialgebraicity & tubular neighborhoods (`TubularNeighborhood.Euclidean`) |
| `NonPeriodsDeep/TauCetiTannakaMT.lean` | Concrete Tannakian Mumford–Tate group on `TauCeti` Hodge structures (`(1, v)` sub-Hodge line criterion + `Tannaka.Reconstruction`) composed with `TauCetiBettiOrbit` for ambient Lemma 6.1 and Theorem 6.2 under explicit orbit, containment, block-generation, and Tate hypotheses |
| `NonPeriodsDeep/TauCetiHodgeCocharacter.lean` | Explicit Hodge action constructed directly from the `TauCeti` Hodge direct-sum decomposition, removing the cocharacter input from `NonPeriodsDeep.MumfordTate.Family.thm_6_2` |
| `NonPeriodsDeep/TauCetiCFTAndModularCurve.lean` | Theorem 5.3 / Proposition 6.3 global class-field-theory ray-class finiteness (full ray subgroup with archimedean condition, local modulus construction, and Artin density transfer from an explicit `ClassFormation`) and concrete modular-curve level structures (`Y_1(N)`, `Γ_0(N)`, Scholl `U_1(N)` orbits, Weil-pairing component indexing) |

## Verification & Scope

- **Toolchain & Dependency:** Lean `v4.35.0` (`lean-toolchain`), `TauCeti` pinned to tag `v4.35.0+patch1` (`040e460d13a512f97280ca701265d75f71114490`).
- **Axioms & Kernel Replay:** All public declarations across all 8 modules compile in Lean `v4.35.0` `module` mode with zero errors, zero warnings, zero open proofs, and use at most Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), verified by `lake build NonPeriodsDeep` and `lake env leanchecker`.
- **Honest Boundary:** These modules are verified by the Lean 4 kernel (`lake build` + `lake env leanchecker` + axiom probes), not by `lake comparator` (which verifies the 16 locked pure-Mathlib declarations in `../lean/`). The formal declaration types are authoritative; paper-level geometric realizations, $p$-adic Hodge–Tate/Sen comparisons, cited external period-orbit/modular theorems, and additional geometric, analytic, and arithmetic inputs remain outside these modules or enter as explicit hypothesis interfaces.

## Building & Checking Locally

```bash
lake build NonPeriodsDeep
lake env leanchecker NonPeriodsDeep
```
