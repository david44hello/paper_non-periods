# Non-periods

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-23)  
**Permanent record:** https://mathpreprints.org/WVEHI.TEPVH  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25581026  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25161265  
**Hexagon Math:** https://hexagonmath.org/2612.01765

## Abstract

We prove 1/π is not a Kontsevich–Zagier period (P not a field) and π^(u/v) ∉ Frac(P) (u/v ∈ Q \ Z), including √π = Γ(1/2). Via orbit descent, 2-adic Hodge–Tate positivity, and Čech–de Rham realization, we classify fractional, extended, and effective periods algebraic over the field generated over Q̄ by 2πi and period matrices of twist-inequivalent non-CM normalized cuspidal newforms (weight ≥ 2), with exact Wan degrees: deg_Wan(π^n) = n + 1 (n ≥ 0, Wan's Problem 1), L(Δ, m) ∈ P ⇔ m ≥ 11 (m ≥ 1), non-effectiveness of non-CM nonzero raw critical L-values (1 ≤ j ≤ κ - 2, κ ≥ 3) and real-coefficient Petersson norms. We prove full Mumford–Tate and numerical Grothendieck Period Conjectures for weight ≥ 2 newforms and full-level ≥ 3 Scholl Kuga–Sato varieties—alongside trdeg_Q̄ Q̄(π, L(Δ, 1), L(Δ, 2), η_Δ^+) = 4, independence across twist-inequivalent real-coefficient non-CM forms (Petersson, nonzero one-per-form critical Sym^2, and disjoint-pair Rankin–Selberg L-values), infinite transcendence growth, and non-CM weight ≥ 3 separation from abelian varieties and Baker logs.

## Contents

- `paper/Non_periods_v3.pdf`: the paper (v3, 35 pages).
- `paper/Non_periods_v3.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_non-periods/tree/v2.02/lean (checked with lake comparator using nanoda 0.4.32; registered on Palomar as PALOMAR-2026-12-16-000059 v1 at https://palomar-registry.org/entry?id=PALOMAR-2026-12-16-000059&version=1 ). All 4 compared statements in RegistryChallenge.lean are proved conditionally from explicit algebraic, descent, and weight-window hypotheses passed as theorem inputs (not formalized in Lean, and not custom Lean axioms): three_tier_classification (finite-family part of Theorems 1.1 and 4.3, assuming k-algebra membership, rational and regular lifts, coefficient expansion, and the weight window), pi_nonperiods_and_dimensions (Corollary 4.4, assuming the two lifts and Laurent-sum weight representation; only the upper volume bound deg_Wan(π^n) ≤ n + 1 is proved unconditionally), exact_wan_degree (coefficient and entry Wan-degree formula of Theorems 1.2 and 4.3, assuming the weight-window and polynomial-realization bounds of Lemmas 4.1 and 4.2), and modular_period_field (numerical transcendence degree 1 + 3r and chart independence in Theorem 5.4, assuming determinant and basis equations, separated Lie projections, orbit data, and relation propagation, without claiming Mumford–Tate equality). Sixteen uncompared companion statements appear in lean/NonPeriods/Paper/Statements.lean; the geometric constructions, descent lifts, motive instantiations, infinite-family extensions, and therefore Theorems 1.1–1.5 and Theorem 7.1 as stated for actual varieties, motives, and modular forms, are not formalized in Lean.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 21:43:43 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981353** (`2026-12-23 21:57:06 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
