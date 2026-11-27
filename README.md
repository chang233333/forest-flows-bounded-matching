# Forest flow relaxations for capacitated perfect matching

A forest $T$-join in a unit packing yields a compact flow relaxation of the odd-cut dominant and a sharp feasible step toward any point of that relaxation. The manuscript develops this result into a candidate solution to the bounded fractional matching problem.

[Read the paper (PDF)](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Cite this work](CITATION.bib)

SMC · 2026 · Preprint

## Main results

- A forest of packing weight $\lambda$ allows a feasible mixing fraction $2\lambda/(1+2\lambda)$.
- The step bound is sharp on four vertices.
- The proposed exact optimization algorithm uses compact flow formulations and an extremal-prices theorem.

**Original problem:** [EGRES Open, *Maximum weight bounded fractional matching*, revision 1619](https://github.com/bespokelabsai/conjecture-bench/blob/main/problems/extended-catalog/egres-open/egres-0105.json).

Research preprint; not yet peer reviewed. The local forest-step theorem is the main standalone result. The full algorithm uses the [November 24, 2026 extremal-prices theorem](https://github.com/openai/math/tree/main/preprints/Strongly-polynomial-linear-programming-November-24-2026); its dependency and the combinatorial strongly polynomial interpretation are pending further review. This repository does not assert that the EGRES question has been unconditionally settled.

## Lean supplement

[LocalFlow.lean](lean/Proofs/LocalFlow.lean) covers the safe mixing step and objective contraction. [CertificateTransfer.lean](lean/Proofs/CertificateTransfer.lean) covers active-basis optimality, certificates and the lexicographic objective bound. [PriceFlow.lean](lean/Proofs/PriceFlow.lean) contains symmetrization, visibility and projection-update inequalities for the compact LP routine. The manuscript supplies the graph constructions, convergence and bit analysis.

The project uses Lean 4.29.0 and pins mathlib to commit `8a178386ffc0f5fef0b77738bb5449d50efeea95`. With [Elan](https://github.com/leanprover/elan) installed, run from the repository root:

```sh
cd lean
lake exe cache get
lake build
```

## Reproduce the example

[sharp_step.py](examples/sharp_step.py) computes all odd-cut capacities in the four-vertex example by exact rational arithmetic. At the center, the capacity is (3/2)(1−θ), so the largest feasible step is 1/3.

From the repository root, using Python 3.10 or later:

```sh
python examples/sharp_step.py
```

## Build the paper

The vector figure is included. Its Matplotlib source is [draw_forest.py](figures/draw_forest.py). Running `python figures/draw_forest.py` from the repository root regenerates it.

Build the PDF with [Tectonic](https://tectonic-typesetting.github.io/) from the repository root:

```sh
cd paper
tectonic main.tex
```

## Citation and contact

SMC. (2026). *Forest flow relaxations for capacitated perfect matching*. Preprint.

Citation metadata: [BibTeX](CITATION.bib) · [CFF](CITATION.cff).
If you build on this work, please cite the preprint. Questions, corrections and related results are welcome via GitHub Issues. If you find it useful, please star the repository.

This research was developed with AI assistance. The manuscript and supporting materials are provided for independent review.
