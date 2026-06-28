# Probabilistic Metric Dimension Proofs

Lean formalization workspace for probabilistic metric dimension.

Completed Lean components:

- General Boolean-lattice recurrence theorem for any upward-closed resolving
  family.
- Mixed resolving criterion for cycles `C_n`, including the odd block
  characterization and the even block-or-small-set characterization.
- Closed formulas for the mixed probabilistic metric dimension recurrence value
  of cycles:
  - `mixedPDim_odd_cycle`
  - `mixedPDim_even_cycle`
- Reusable cyclic block-counting lemmas factored into `Cycle.ShapeCounts`.
- Resolving polynomial infrastructure, including relabeling invariance.
- Standard tree resolving-polynomial product proof in the abstract
  terminal-branch model.

## Recurrence vs Probability

The file `ProbMetricDimProof.PDim.GeneralClosedFormula` deliberately proves the
algebraic recurrence side, not a measure-theoretic probability space.  Its input
is a function `expectedFrom` satisfying the one-step absorbing-chain recurrence
on the Boolean lattice; its output is the coupon-collector closed form
`pdimClosedForm`.

Thus the probabilistic formalization splits into two layers:

1. Probability layer: define the random drawing process and prove that its
   expected hitting time satisfies the Boolean-lattice recurrence.
2. Recurrence layer: already proved here; converts that recurrence into
   `pdimClosedForm`.

The completed cycle work lives on the recurrence/combinatorics side of this
split.  The cycle files prove the finite geometry and counting needed to
evaluate `pdimClosedForm` for `C_n`; a future probability-layer bridge can then
identify this recurrence value with the expectation of a concrete random
sampling model.

In particular, the Lean name `mixedPDim` denotes this closed-form recurrence
value for the mixed resolving family.  It should not be read as a direct
definition of an expected value in a formal probability space.

## Tree Status

The abstract standard tree resolving-polynomial formula is proved as an
all-but-one terminal-branch product indexed by exterior major vertices.  A
branch is marked when the resolving set contains some vertex on that terminal
branch, not necessarily the leaf.  The graph-facing API packages the
Slater/Chartrand-style tree characterization as an explicit
`TerminalBranchModel` field, with a separate all-major formulation available
for the common stronger statement.  The remaining graph-theoretic task is to
derive that model from `SimpleGraph.IsTree` rather than assuming it as input.
