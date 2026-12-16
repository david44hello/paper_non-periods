# Non-periods

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1.09` (December 15, 2026) — 35 pages, standalone manuscript with Lean 4 formalization.  
**Zenodo Preprint (All versions):** [https://doi.org/10.5281/zenodo.25161265](https://doi.org/10.5281/zenodo.25161265) (`v1.04` deposit: [https://doi.org/10.5281/zenodo.25161266](https://doi.org/10.5281/zenodo.25161266))  
**Hexagon Preprint:** [https://hexagonmath.org/2612.01765](https://hexagonmath.org/2612.01765) (`hexagon:2612.01765`)

## Overview

This repository contains the manuscript *Non-periods* (`Non_periods_v1.09.pdf` and standalone LaTeX source `Non_periods_v1.09.tex`; prior `v1.04` preserved at tag `v1.04`) together with its Apache-2.0 Lean 4 (`v4.35.0`) formalization. Revision `v1.09` adds a contemporaneous-literature note (Page 5, Footnote 2) and bibliography entries `[Sta26]` and `[ZY26]` with no changes to any theorem, proof, or Lean 4 file.

### Main Results

- **Kontsevich–Zagier effective periods and roots of π:** $1/\pi \notin \mathcal{P}$ (so the effective period ring $\mathcal{P}$ is not a field), and $\pi^{u/v} \notin \operatorname{Frac}(\mathcal{P})$ for every non-integer rational $u/v \in \mathbb{Q} \setminus \mathbb{Z}$, including $\sqrt{\pi} = \Gamma(1/2)$.
- **Exact three-tier period classification & Wan volume degrees:** Exact classification of fractional, extended, and effective periods algebraic over the field generated over $\overline{\mathbb{Q}}$ by $2\pi i$ and period matrices of twist-inequivalent non-CM normalized cuspidal newforms of weight $\ge 2$, and exact Wan semialgebraic volume degrees $\deg_{\mathrm{Wan}}$—proving $\deg_{\mathrm{Wan}}(\pi^n) = n + 1$ for all $n \ge 0$ (Wan's Problem 1), $L(\Delta, m) \in \mathcal{P} \iff m \ge 11$ ($m \ge 1$) with $\deg_{\mathrm{Wan}}(L(\Delta, 11)) = 12$, and non-effectiveness of nonzero non-CM raw critical $L$-values ($1 \le j \le \kappa - 2$, $\kappa \ge 3$) and real-coefficient non-CM Petersson norms.
- **Full Mumford–Tate and numerical Grothendieck Period Conjectures:** Full Mumford–Tate Conjecture at every prime $\ell$ and Mumford–Tate numerical Grothendieck Period Conjecture for weight $\ge 2$ classical cuspidal newforms (CM and non-CM) and finite products of Scholl's canonical Kuga–Sato varieties at full levels $N \ge 3$, alongside $\operatorname{trdeg}_{\overline{\mathbb{Q}}}\overline{\mathbb{Q}}(\pi, L(\Delta, 1), L(\Delta, 2), \eta_\Delta^+) = 4$, algebraic independence over $\overline{\mathbb{Q}}(\pi)$ across twist-inequivalent real-coefficient non-CM forms within Petersson, nonzero one-per-form critical $\operatorname{Sym}^2$, and disjoint-pair Rankin–Selberg families, infinite transcendence growth $\operatorname{trdeg}(\mathcal{F}_m / \mathcal{F}_{m-1}) = \infty$ ($m \ge 2$), and uniform separation of non-CM weight $\ge 3$ periods from all abelian varieties, Baker logarithms, and lower-dimensional varieties.

## Lean 4 Formalization (`lean/` and `lean_tauceti/`)

Our proof is formalized in Lean 4 (`v4.35.0`) using Mathlib and TauCeti, leaving unformalized (a) cited theorems from external papers and (b) geometric and realization parts of our own proof where supporting libraries are not yet built in Mathlib or TauCeti.

- **`lean/` (Pure Mathlib `v4.35.0`):** Self-contained Apache-2.0 package verifying sixteen locked declarations (zero `sorry`s in solution modules, zero custom axioms), independently checked with `lake comparator` (standard, `--paranoid`, and `nanoda 0.4.32`). See `lean/README.md` and `lean/WHAT_TO_READ.md` for full reproduction commands and explicit hypothesis interfaces.
- **`lean_tauceti/` (Portable `TauCeti v4.35.0+patch1` Companion):** Sibling Apache-2.0 package adding eight verified TauCeti modules (semialgebraic periods, mixed Hodge and polarization splitting, Tannakian Mumford–Tate, Hodge cocharacter, global class field theory, group schemes, Betti orbit, and modular curves). See `lean_tauceti/README.md` for build and verification instructions.

## Acknowledgments

This work was done overwhelmingly by AI models, steered by the author, variously using Anthropic's Claude, OpenAI's ChatGPT and Google's Gemini. The author stands behind every result and claim in this paper and assumes full responsibility for its correctness.
