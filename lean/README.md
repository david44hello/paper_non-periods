# `NonPeriods` — Lean 4.35.0 Formalization (Phase 2)

Pure-Mathlib Lean `v4.35.0` (`module` mode) formalization of `16` Comparator target theorems (`c01`–`c16`) combining `15` unconditional pure-Mathlib deepening modules (`NonPeriods/Deep/D01`–`D11` and `PeterWeyl*`) with tightened Phase-2 interfaces (`NonPeriods/Defs/Phase2.lean`) that eliminate algebraic, analytic, Lie-theoretic, and representation-theoretic assumptions from Phase 1 while transparently retaining uninstantiated geometric, $p$-adic Hodge, and automorphic realization inputs. Zero custom `axiom` declarations appear anywhere in the repository.

## Phase-2 Tightening Highlights (`NonPeriods/Deep/` & `NonPeriods/Defs/Phase2.lean`)

- **Actual Mathlib `Δ` & `L(Δ, m) > 0` (`D01`, `c08`, `c10`):** Full infinite-product positivity of Mathlib's actual `ModularForm.discriminant` on `i ℝ_{>0}`, unconditional `ModularForm.L deltaWeightPos CuspForm.discriminant m > 0` and `≠ 0` for all `m ≥ 1` (removing `Lval_ne_zero` and `omega_plus_ne_zero` from `RamanujanDeltaDataP2`), and exact Mellin normalization on Mathlib's actual `ModularForm.L`.
- **Unconditional Lindemann `Transcendental Q̄ π` & Arbitrary-`k` Weight Removal (`D04`, `D08`, `c04`, `c16`):** Standalone Lindemann–Weierstrass proof of `Transcendental ℚ (Real.pi : ℂ)` and `Transcendental k (Real.pi : ℂ)` for every algebraic-over-`ℚ` subfield `k`, plus removal of `Transcendental k (Real.pi : ℂ)` in `c04` for arbitrary `k` with `i ∈ k` via `D08.pi_transcendental_of_weights`.
- **Concrete `CoordH` Peter–Weyl Support, Cost & `Sym²` Isolation (`D05`, `D06`, `PeterWeyl*`, `c02`, `c05`, `c11`):** Concrete coordinate ring `CoordH K d`, UFD localization cell, finite `Aut(ℂ/k)`-orbit scalar descent, geometric-integrality descent (`IsDomain (L ⊗_K AlgebraicClosure K)` replacing the Phase-1 relative-algebraic-closure tautology), concrete `Sym²` vs `detLine` splitting with exact `μ`-weights `{0, d_i, 2 d_i}`, and `ModularPeterWeylDataP2` defining `occurring` directly from the internal Peter–Weyl direct sum + generic evaluation injectivity (removing all 8 occurrence, polynomial-inclusion, and cost-attainment assumptions).
- **Lie-Algebraic `𝔰𝔩₂` Simplicity, Prop. 4.5 Obstruction & Ribet–Goursat (`D03`, `D11`, `c06`, `c09`, `c12`):** `LieAlgebra.IsSimple K (sl2 K)`, product ideal splitting, unconditional Prop. 4.5 endomorphism-embedding weight obstruction (removing `kernelCoversFactor` and `not_covers_imp_adj_subset` from `AdjointSeparationDataP2`), Theorem 6.2 Lie-ideal rigidity, and full Ribet–Goursat dichotomy for Lie subalgebras of `Fin r → sl2 K`.
- **Measure Theory, Čech Homotopy, Monodromy, Hodge Descent & Kuga–Sato Splittings (`D02`, `D07`, `D09`, `D10`, `D11`, `c01`, `c05`, `c09`, `c12`–`c15`):** Prop. 2.1 Steps 1–5 (`MvPolynomial` coordinate elimination `AlgEquiv`, idempotent functor `LinearEquiv`, insertion pairing & `PiTensorProduct` projector), Lemma 3.1 Tonelli fiber-length projection, Lemma 4.1 right-translation matrix-coefficient intertwiner & subquotient weight preservation, Lemma 4.2 Čech simplex cone homotopy + Fubini/padding/subgraph/disjoint-translation + `ℝ^D` Viu-Sos dyadic cube subtraction, Thm. 5.3(1) component twisting operator, Thm. 5.3 Steps A–B (moved-character index-2 & trace self-twist, Schur 1-dim `Hom` tensor equivalence), Lemma 6.1 Hodge `(0,0)` conjugation & `ℚ`-descent, Prop. 6.3 `3-4-1` endpoint nonvanishing `L₁ 1 ≠ 0` & CM Hodge-cocharacter torus rank `= 1 + |ℒ|`, generator-based `trdeg` upper bounds in `c13`–`c15`, folded `PeterssonPeriods.independent` in `c11`, and Thm. 6.5 boundary weight induction + full `IsCompl K (leftOrthogonal B K)` + Leray `2^q` `DirectSum.IsInternal`.

## How to Verify

Run from `lean/`:

```bash
bash scripts/check.sh
```

Expected success tail:
```text
Verified 16 named axiom reports, including all 16 compared declarations.
```

Solution modules (`NonPeriods`, `Solution`, `NonPeriods/Deep/*`, `NonPeriods/Defs/*`, and `NonPeriods/Proofs/*`) build with `0` warnings and `0` `sorry`s; `Challenge.lean` intentionally emits `16` `declaration uses sorry` warnings for Comparator and shares the local `NonPeriods.Deep.*` imports (all recorded in `FROZEN_STATEMENTS_SHA256SUMS`).

Full independent multi-checker kernel replay and offline Comparator checks:

```bash
bash scripts/kernel_replay.sh
lake comparator
lake comparator --paranoid
```
