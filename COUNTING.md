# Machine-based counting complexity

The project uses the existing class `Cslib.Complexity.SharpP` from
[CSLib Frontier](https://github.com/cslib-community/cslib-frontier), built on
[CSLib](https://github.com/leanprover/cslib). Its polynomial-time certificates
contain implementations on multitape Turing machines. The project does not
replace #P by an informal or locally weakened definition.

The dependency is pinned to
`eaa6d6a9af92ed5fce711f9d43356f9157351cc7`. The whole project uses stable Lean
`v4.36.0` and Mathlib `v4.36.0`; exact revisions are recorded in
`lake-manifest.json`. The pinned CSLib source still uses one rc2-era Mathlib
signature, so `patches/cslib-frontier-lean436.patch` supplies a one-line
compatibility change. It preserves the theorem statement and is checked by
Lean with the rest of the dependency. `scripts/patch_dependencies.sh` applies
it idempotently during dependency updates and cache setup.

The project retains Lean's pre-4.36 elaborator unfolding behavior for the
existing proofs through `backward.isDefEq.respectTransparency = false`.
Kernel checking and the mathematical statements are unchanged.

## Proved results

`ProbMetricDimProof.Counting.scaledAdjacencyPdim_mem_SharpP` states

```lean
scaledAdjacencyPdim ∈ Cslib.Complexity.SharpP adjacencyEncoding
```

An adjacency input is a framed list of Boolean rows. Vertices are row indices;
diagonal entries are ignored and either orientation supplies an undirected
edge. On connected input, `factorial_mul_pdimClosedForm_adjacency` proves the
output is exactly `(n - 1)! * pdimClosedForm` of this actual graph. Disconnected
and empty inputs return zero, so the counting function is total.

The proof guesses an `n³`-bit distance certificate. Each entry uses `n` unary
bits in a canonical order. Zero entries, a decreasing adjacent predecessor,
and an edge-Lipschitz check certify the actual shortest distances. The
existence and uniqueness theorems ensure exactly one distance certificate is
accepted for a connected graph. The count then includes only the intended
subset and factorial witnesses; guessing distances adds no multiplicity.

`ProbMetricDimProof.Counting.scaledTablePdim_mem_SharpP` states

```lean
scaledTablePdim ∈ Cslib.Complexity.SharpP tableEncoding
```

The input is a list of natural-number rows, encoded using framed lists and
unary entries. The number of objects and available observations is the number
of rows. Missing entries are interpreted as zero, making the function total
on malformed tables too. The theorem quantifies over all table sizes.

`scaledTablePdim` is the natural value of
`(n - 1)! * pdimClosedForm` for the represented observation system. The shared
theorem `factorial_mul_pdimClosedForm_observationSystem` proves it equals the
executable `tableCount`. Taking the rational numerator therefore loses no
value. `factorial_mul_graph_pdim_of_table` identifies this same count with the
graph expression when the table entries are actual graph distances.

The proof checks nonresolution deterministically, computes the factorial
weights in binary in polynomial time, and sums the resulting counting function
over Boolean subset masks using the library's #P closure theorem. Masks encode
each subset once. The counting closure supplies exact witness padding, so
unused bits do not introduce extra accepted witnesses.

## Build and audit

With `elan`, `lake`, Bash, and GNU coreutils installed, run from the repository root:

```sh
export LAKE_CACHE_DIR="$PWD/.lake/cache"
bash scripts/fetch_dependencies.sh
lake build
lake env lean scripts/check_counting.lean
lake env lean scripts/check_membership.lean
lake env lean scripts/check_hardness.lean
```

Elan selects the pinned toolchain automatically. The downloader materializes
the locked packages and fetches Mathlib's precompiled proofs. It also tries
the CSLib MIT and GCS caches, with finite timeouts and only for the exact Lean
toolchain. Missing optional CSLib caches fall back to a source build. All
downloaded packages, build outputs, and download logs are below ignored
`.lake/` folders. GitHub Actions runs this same download, build, and audit sequence.

The axiom audit
for membership, its polynomial-time certificates, and the graph-table bridge
reports only `propext`, `Classical.choice`, and `Quot.sound`.

The membership audit also checks empty, singleton, connected two-vertex, and
disconnected two-vertex counts by kernel computation. It rejects incorrect
distance tables and noncanonical distance words, and accepts the explicit
path-three distance certificate.

## Remaining work

The vertex-cover reduction now has concrete query and decoding algorithms.
`Hardness.coverReduction_correct` states

```lean
coverDecode s ((coverQueries s).map (List.map scaledAdjacencyPdim)) = coverCount s
```

`CoverInput.enc` writes the declared vertex and edge counts and endpoint
indices in unary. Missing array entries default to zero and surplus entries
are ignored. Inputs whose interpreted endpoints are out of bounds or form a
loop return zero and issue no queries. Parallel edges are allowed.
`polyTime_coverQueries` certifies construction of the complete dense Boolean
tables. Explicit codes `{0, index + 1}` avoid a search for landmark codes.
`gadgetQueryIso` proves these tables represent the connected abstract gadgets.

`polyTime_coverDecode` certifies decoding of binary natural oracle answers.
The decoder removes the factorial and affine scaling, uses CSLib's verified
polynomial-time Bareiss solver to recover the profiles, and applies an explicit
Lagrange formula. Binary integer sums and products implement common-denominator
rational arithmetic. The time certificates include intermediate bit costs.
`polyTime_coverCount_of_scaledAdjacencyPdim` derives an efficient vertex-cover
counter from any efficient scaled graph-pdim algorithm in the same machine
model.

`scripts/check_hardness.lean` audits these theorems and checks empty profiles,
signed arithmetic, a nontrivial solve, interpolation, source conventions, and
the complete seven-answer decoder for a single edge by kernel computation.

Still unproved: the source vertex-cover counter's #P-hardness and composition
of the verified query/decoder components into CSLib's bit-oracle machine
model. CSLib supplies machine-based #SAT and 0/1-permanent completeness; a
source-to-vertex-cover reduction is still needed. The project currently has
no #P-completeness theorem for graph pdim.
