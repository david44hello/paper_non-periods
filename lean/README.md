# `NonPeriods` — Lean 4.35.0 Pure-Mathlib Formalization (`palomar/v2.01`)

Pure-Mathlib Lean `v4.35.0` (`module` mode) code release pairing:
- **Standalone Palomar challenge & solution (`RegistryChallenge.lean` / `RegistrySolution.lean`):** `RegistryChallenge.lean` imports only upstream Mathlib (`v4.35.0`, zero local imports) and specifies four unconditional analytic, measure-theoretic, and Lie-algebraic theorems (`delta_L_real_pos`, `viu_sos_cube_subtraction`, `ribet_goursat_sl2_dichotomy`, `prop_4_5_lie_weight_obstruction_of_end_embedding`) matched by `lake comparator` against `RegistrySolution.lean` (which privately imports the proof modules from `NonPeriods/Deep/`) strictly on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Companion pure-Mathlib library (`NonPeriods/`):** 15 unconditional deepening modules (`NonPeriods/Deep/D01`–`D11` and `PeterWeyl*`, including standalone transcendence of `π` over algebraic subfields of `ℂ` in `Deep/D04_TranscendentalPi.lean`) plus 16 scoped proof files in `NonPeriods/Proofs/` (including exact compact volume `volume (piPowRegion n) = ENNReal.ofReal (Real.pi ^ n)` in `Proofs/C04_NonPeriodicityPiAndRoots.lean`) feeding `NonPeriods/Paper/Statements.lean` under explicit `Prop` interfaces (zero custom Lean axioms, zero open proofs in library or solution modules).

These verified engines are distinct from the paper's period-classification, exact Wan-degree, and Mumford–Tate / Grothendieck Period Conjecture conclusions, which combine these algebraic, analytic, and measure-theoretic cores with geometric, $p$-adic Hodge–Tate/Sen, and cited external theorems.

## How to Verify

Run from `lean/`:

```bash
bash scripts/check.sh
```

Expected success tail:
```text
Verified 20 named axiom reports, including all 4 compared declarations.
```

All proof library and solution modules (`NonPeriods.lean`, `NonPeriods/**`, `RegistrySolution.lean`, `PrintAxioms.lean`) build with `0` warnings and `0` open proofs; `RegistryChallenge.lean` intentionally holds `4` statement-side placeholders for `lake comparator` (checksum-pinned alongside `comparator.json` in `FROZEN_STATEMENTS_SHA256SUMS`).

Full independent multi-checker kernel replay and Comparator checks:

```bash
bash scripts/kernel_replay.sh
lake comparator
lake comparator --paranoid
```
