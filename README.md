# Lean 4.35.0 Pure-Mathlib Formalization for *Non-periods* (`palomar/v2.01`)

Licensed under the Apache License 2.0 (see `LICENSE` and `NOTICE`).

This branch (`palomar/v2.01`) is a pure Apache-2.0, pure-Mathlib `v4.35.0` code release accompanying *Non-periods* (Dave Goel, Concept DOI [`10.5281/zenodo.25161265`](https://doi.org/10.5281/zenodo.25161265), `v1.04` paper tag [`v1.04`](https://github.com/david44hello/paper_non-periods/tree/v1.04)). Manuscript files and the separate `lean_tauceti/` companion on tag `v1.04` are omitted here so this snapshot builds standalone against upstream Mathlib `v4.35.0` alone under Apache-2.0.

## Compared Standalone Targets (`lean/RegistryChallenge.lean`)

`lean/RegistryChallenge.lean` imports only upstream Mathlib (`v4.35.0`, zero local imports) and specifies four unconditional analytic, measure-theoretic, and Lie-algebraic theorems matched by `lake comparator` against zero-placeholder proofs in `lean/RegistrySolution.lean` and `lean/NonPeriods/`:

1. **`NonPeriodsRegistry.delta_L_real_pos`** — strict real positivity and nonvanishing of Mathlib's `ModularForm.L` for Ramanujan's `CuspForm.discriminant` at every real `s > 0` (in particular every positive integer `m ≥ 1`).
2. **`NonPeriodsRegistry.viu_sos_cube_subtraction`** — `ℝ^D` Viu-Sos dyadic cube volume subtraction for bounded measurable sets `A, B ⊂ ℝ^D` with null frontiers and `volume B < volume A`, producing a bounded measurable remainder `C ⊆ A` with `volume C = volume A - volume B` (without asserting semialgebraicity).
3. **`NonPeriodsRegistry.ribet_goursat_sl2_dichotomy`** — characteristic-zero Lie-algebra Ribet–Goursat graph dichotomy for Lie subalgebras `𝔤 ≤ (Fin r → 𝔰𝔩₂(K))` surjecting onto each factor (without group or Galois descent).
4. **`NonPeriodsRegistry.prop_4_5_lie_weight_obstruction_of_end_embedding`** — Proposition 4.5 adjoint endomorphism-embedding weight obstruction: given surjective equivariant Lie homomorphisms `πH : 𝔤 →ₗ⁅K⁆ (Fin r → 𝔰𝔩₂(K))` and `π₀ : 𝔤 →ₗ⁅K⁆ 𝔤₀` (with `1 ≤ d_min ≤ d i` for all `i`) and an injective equivariant linear embedding `emb : 𝔤₀ →ₗ[K] ∀ α, Module.End K (U α)` where each finite-eigenbasis module `U α` has weight-interval width `hi α - lo α ≤ d_min - 1`, each coordinate `𝔰𝔩₂(K)` ideal lies in `LieIdeal.map πH π₀.ker` and `ker π₀` projects surjectively onto each `𝔰𝔩₂(K)` factor.

These four unconditional pure-Mathlib engines are distinct from the paper's period-classification, exact Wan-degree, and Mumford–Tate / Grothendieck Period Conjecture conclusions (which rely on geometric, $p$-adic Hodge–Tate/Sen, motivic realization, and cited external theorems). See `lean/README.md`, `lean/WHAT_TO_READ.md`, and `lean/formalization.yaml` for the full companion library inventory and exact trust boundary.

## Quick Verification

```bash
cd lean
bash scripts/check.sh
```
