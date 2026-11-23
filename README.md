# Probabilistic Metric Dimension in Lean

[![Build Lean proof](https://github.com/Lst0621/prob_metric_dim_proof/actions/workflows/build-lean.yml/badge.svg?branch=main)](https://github.com/Lst0621/prob_metric_dim_proof/actions/workflows/build-lean.yml)

Lean formalization of *Probabilistic metric dimension of graphs* by Jesse
Geneson, Haojun Lu, and Kyle Worley. It covers the general expected stopping-time
formula, exact formulas for graph families, disjoint unions, and extremal results
for standard, edge, and mixed resolution.

Beyond the paper, Lean proves that $\operatorname{pdim}_\star(G)\cdot(n(G)-1)!$
is **#P-complete under polynomial-time Turing reductions** for all three notions
on nonempty adjacency-matrix inputs, including disconnected graphs with infinite
distances between components. Here $n(G)$ is the number of vertices. The
coefficients of the resolving polynomial and the number of resolving sets are
#P-complete in the same sense.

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
