# Probabilistic Metric Dimension in Lean

[![Build Lean proof](https://github.com/Lst0621/prob_metric_dim_proof/actions/workflows/build-lean.yml/badge.svg?branch=main)](https://github.com/Lst0621/prob_metric_dim_proof/actions/workflows/build-lean.yml)

Lean formalization of *Probabilistic metric dimension of graphs* by Jesse
Geneson, Haojun Lu, and Kyle Worley. It covers the general expected stopping-time
formula, exact formulas for graph families, disjoint unions, extremal results,
and counting complexity, for standard, edge, and mixed resolution.

For each notion, [the shared-gadget reductions](ProbMetricDimProof/Complexity/UnifiedReduction.lean)
prove the three general-input claims of Theorem 7.1(i)–(iii). The scaled
expectation $\mathrm{pdim}_\star(G)\cdot(n(G)-1)!$, the size-specific resolving-set
count, and the total resolving-set count are **#P-complete under polynomial-time
Turing reductions**. Here $n(G)$ is the number of vertices. Lean accepts Boolean
tables, including the empty table, and uses infinite distances across components.

[The minimum-size reduction](ProbMetricDimProof/Complexity/MinimumReduction.lean)
proves **#P-hardness** for counting vertex, edge, and mixed bases on connected
graphs. It uses one query and certifies that the size supplied to the
coefficient oracle is the graph's true minimum.

[Proof coverage](STATUS.md#counting-complexity-section-7) maps the results to
the manuscript, including the shared-gadget characterization in Proposition 7.4.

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
