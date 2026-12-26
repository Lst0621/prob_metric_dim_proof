# Probabilistic Metric Dimension of Graphs in Lean 4

[![Build Lean proof](https://github.com/Lst0621/prob_metric_dim_proof/actions/workflows/build-lean.yml/badge.svg?branch=main)](https://github.com/Lst0621/prob_metric_dim_proof/actions/workflows/build-lean.yml)

## About

This repository contains a Lean 4 formalization of results from [*Probabilistic Metric Dimension of Graphs*](https://arxiv.org/abs/2612.35538)
by Jesse Geneson, Haojun Lu, and Kyle Worley.
On Haojun Lu’s site: [PDF reader](https://www.haojunlu.com/paper/?id=2612.35538&title=Probabilistic+Metric+Dimension+of+Graphs) · [HTML reader](https://www.haojunlu.com/paper/?id=2612.35538&format=html).

It covers expected
stopping times, exact formulas for graph families, disjoint unions, extremal
results, and counting complexity for standard, edge, and mixed resolution.
Some results have multiple Lean proofs.

For each notion, Theorem 7.1(i)–(iii) gives **#P-completeness under
polynomial-time Turing reductions** for the factorial-scaled expectation,
the number of resolving sets of a given size, and the total number of resolving
sets. The formalization also proves **#P-hardness** for counting bases on
connected graphs and certifies the minimum size supplied to the coefficient
oracle. [Minimum-size reduction](ProbMetricDimProof/Complexity/ManuscriptMinimum.lean)

The single-choice reductions follow Sections 7.3–7.5 of the paper. The
paired-choice reductions establish the same completeness results by another
route. [Counting proofs](COUNTING.md#proved-results)

## Build

With Elan, Bash, and GNU coreutils installed, run from the repository root.

```sh
export LAKE_CACHE_DIR="$PWD/.lake/cache"
bash scripts/fetch_dependencies.sh
lake build
```

The formalization uses Lean 4 and [Mathlib](https://github.com/leanprover-community/mathlib4).
The counting proofs use [CSLib Frontier](https://github.com/cslib-community/cslib-frontier).
[lean-toolchain](lean-toolchain) and
[lake-manifest.json](lake-manifest.json) record the pinned versions.

## Details

- [Proof coverage and validation](STATUS.md) maps manuscript results to Lean
  modules and lists the audit scripts.
- [Counting complexity](COUNTING.md) describes the #P proofs, dependency setup,
  and counting audits.
