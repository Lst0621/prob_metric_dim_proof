# Probabilistic Metric Dimension Proofs

Lean formalization workspace for probabilistic metric dimension.

Completed Lean components:

- General Boolean-lattice closed formula, a constructed rational recurrence
  solution, uniqueness, and the already-absorbing empty-set case.
- Uniform finite draw strings, their capped resolution times, and actual
  probability-space integrals. These expectations increase to the rational
  recurrence value; the expectation recurrence is derived rather than assumed.
- Positive profile comparisons, strict comparisons, equality under a profile
  comparison, and mixed dominance (paper Proposition 3.2 and Lemma 6.1, on the
  closed-form side).
- Resolving/non-resolving polynomial decomposition and the harmonic-minus-
  coefficient-functional identity from Section 3.2.
- The prescribed-coupon formula `n * harmonic |L|` and the polynomial
  `X^|L| * (1 + X)^(n - |L|)` for all supersets of a fixed set `L`.
- Mixed resolving criterion for cycles `C_n`, including the odd block
  characterization and the even block-or-small-set characterization.
- Closed formulas for the mixed probabilistic metric dimension recurrence value
  of cycles:
  - `mixedPDim_odd_cycle`
  - `mixedPDim_even_cycle`
- The mixed-cycle limit `5` as the order tends to infinity.
- Reusable cyclic block-counting lemmas factored into `Cycle.ShapeCounts`.
- Resolving polynomial infrastructure, including relabeling invariance.
- Standard tree resolving-polynomial product proof in the abstract
  terminal-branch model, and its closed-form coefficient-functional consequence.
- A shared graph API for vertex, unordered-edge, and mixed distance systems.
- The graph-facing mixed-tree characterization: a set is mixed resolving if
  and only if it contains all leaves (Lemma 4.14), proved from `SimpleGraph.IsTree`.
- The mixed-tree recurrence formula `n * harmonic ℓ` (Theorem 4.15), its resolving
  polynomial, and convergence of capped probability-space expectations to that
  formula. No terminal-branch model is assumed for these mixed results.
- Co-singleton standard and edge resolution, and the maximal-neighbor criterion
  for mixed resolution (Lemma 2.3).
- The mixed upper bound `n * harmonic n` with its maximal-neighbor equality
  characterization (Proposition 6.4), including the mixed complete-graph formula.

## Recurrence vs Probability

`PDim.GeneralClosedFormula` proves the algebraic recurrence-to-closed-form
theorem. `PDim.RecurrenceSolution` now constructs that rational recurrence
solution and proves uniqueness. It also proves the original uniform one-step
equation before repeated draws are rearranged.

`PDim.FiniteSampling` defines the marking algorithm on a finite draw string.
It proves that its average over all strings is the finite-horizon dynamic
recurrence, that these averages increase and are bounded, and that their limit
is the unique rational recurrence value.

`PDim.SamplingProbability` constructs the uniform PMF on draw strings and
identifies the finite means with Bochner integrals of their capped resolution
times. Its theorem `tendsto_integral_truncatedTime_pdimClosedForm` shows that
these actual probability-space expectations converge to `pdimClosedForm` for
every upward-closed family containing the full vertex set.

The remaining probability-layer task is to construct one infinite i.i.d.
sample space, define the unbounded hitting time there, and identify its
integral with the limit of the capped integrals by monotone convergence.
The present results use finite sample spaces for each horizon; they do not
yet claim this final infinite-product-space theorem.

In particular, the Lean name `mixedPDim` denotes this closed-form recurrence
value for the mixed resolving family.  It should not be read as a direct
definition of an expected value in a formal probability space.

## Standard Tree Status

The abstract standard tree resolving-polynomial formula is proved as an
all-but-one terminal-branch product indexed by exterior major vertices.  A
branch is marked when the resolving set contains some vertex on that terminal
branch, not necessarily the leaf.  The graph-facing API packages the
Slater/Chartrand-style tree characterization as an explicit
`TerminalBranchModel` field, with a separate all-major formulation available
for the common stronger statement.  The remaining graph-theoretic task is to
derive that model from `SimpleGraph.IsTree` rather than assuming it as input.
The mixed-tree characterization and formula are complete independently of that
remaining standard-tree task.

## Dependency Order for Remaining Work

1. Complete the infinite-sampling-space bridge described above. The finite
   probability expectations, their limits, and the general closed formula are
   already available.
2. Complete the standard tree characterization for arbitrary pairs, and build
   `TerminalBranchModel` from a non-path tree. The forward implication,
   substantial separation lemmas, and all abstract polynomial counting are
   proved. `Tree.LeafGeometry` supplies additional geodesic-extension lemmas.
3. Establish equality of the standard and edge resolving families of a tree
   (Proposition 4.12), then transfer the standard tree product and formula.
4. Add the remaining path, complete, standard/edge cycle, and multipartite
   profiles. Reuse the general profile and polynomial functionals.
5. Prove the remaining extremal bounds and equality cases. The strict profile
   comparison and the mixed maximum are already available.
6. Add disjoint unions (including infinity-valued distances and the trivial-
   component qualification), without-replacement sampling, and variance.

Conjecture 7.1 is still open in the manuscript: it asserts that cycles uniquely
minimize the mixed expectation among connected graphs of fixed order at least
four. The paper reports finite exhaustive checks, not a proof for every order.
Proposition 7.2, the hypercube profile comparison, does have a proof and is a
separate possible formalization target.

## Verification

Run `lake build` from this directory. The root `ProbMetricDimProof.lean`
imports every project proof module. Main result dependencies can be inspected
with `#print axioms`; the formalization uses standard Lean axioms and no
`sorry`, `admit`, or custom axioms.
