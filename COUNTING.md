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

`ProbMetricDimProof.Hardness.scaledAdjacencyPdim_sharpPComplete` proves both
membership in CSLib's #P and that every #P function, under every input encoding,
is computable in polynomial time with the bit graph of `scaledAdjacencyPdim`
as oracle. It uses CSLib's strict multi-tape oracle-machine certificates.
This is #P-completeness under polynomial-time Turing reductions; CSLib's
parsimonious `SharpPHard` and single-query `SharpPMetricHard` are stronger
notions and are not asserted for graph pdim.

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

The same adjacency encoding now has two additional membership theorems:

```lean
scaledAdjacencyEdgePdim ∈ Cslib.Complexity.SharpP adjacencyEncoding
scaledAdjacencyMixedPdim ∈ Cslib.Complexity.SharpP adjacencyEncoding
```

Both functions return `(n - 1)!` times the corresponding expectation on connected
input and zero on empty/disconnected input. The sampled set still consists of
vertices. Edge observations are minimum endpoint distances; mixed observations
contain vertex and edge rows. `RectangularMembership` keeps the vertex count
separate from the row count. `EdgeEnumeration` proves that every unordered edge
occurs exactly once, and the certified matrix equivalences identify these rows
with actual graph objects.

`Hardness.scaledAdjacencyEdgePdim_sharpPComplete` and
`Hardness.scaledAdjacencyMixedPdim_sharpPComplete` also prove hardness under
polynomial-time Turing reductions. A connected fork gadget has two pendant
leaves per landmark coordinate and a pair of critical edges per source edge.
The full resolving-family theorems prove that these critical edges impose
exactly the cover constraint. Edge resolution requires each leaf pair to be
hit; mixed resolution requires every leaf. Required-coupon interpolation
recovers the free profile in both cases, using distinct required-block sizes.
For mixed queries, an invertible triangular system undoes the substitution
`X ↦ 2X + X²` caused by the paired choices. Repeated source edges and the
existing interpolation then recover the vertex-cover count.

`forkQueryIso` identifies the explicit adjacency input with the abstract graph.
`forkCoverReduction_correct` proves exact recovery from actual natural oracle
answers; both query generation and decoding have machine-based polynomial-time
certificates. `ForkOracleReduction` supplies the strict bit-oracle program,
and `EdgeMixedCompleteness` composes it with the verified permanent-to-cover
source reduction. Every query graph is connected. The hardness theorem also
allows arbitrary oracle answers on disconnected inputs.

The separate infinity-aware extension computes genuine values on disconnected
graphs. Its public functions are `scaledInfinityVertexPdim`,
`scaledInfinityEdgePdim`, and `scaledInfinityMixedPdim`. They have the same
adjacency-matrix input and factorial scaling. `Graph.infinityDist` represents
infinity by `n`, while every finite shortest distance is less than `n`.
`decode_infinityDist` and `decode_infinityEdgeDist` prove agreement with actual
extended distances; `infinityResolving_iff_extended` proves the exact resolving
semantics. Full vertex selection resolves all objects for every graph.

`verifyInfinityDistances` checks bounded entries, zeros, decreasing predecessors
for finite positive entries, closure of infinity across adjacent vertices, and
the finite-distance Lipschitz inequalities. The shared certificate theorem proves
that an entry is finite exactly when its endpoints are reachable, and proves
the exact shortest distance. Its canonical unary encoding has exactly one
accepted certificate on every input, including disconnected and empty graphs.
Thus the same weighted-subset witnesses establish #P membership for all three
functions without a connectivity promise.

`scaledInfinityAdjacencyPdim_eq_connected` proves agreement with the existing
connected functions. The connected-query hardness programs therefore transfer
to the new functions, yielding `scaledInfinityAdjacencyPdim_sharpPComplete` for
all three notions. `scripts/check_disconnected.lean` audits the complete chain
and checks exact scaled values on disconnected graphs by kernel computation.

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
lake env lean scripts/check_edge_mixed.lean
lake env lean scripts/check_hardness.lean
lake env lean scripts/check_completeness.lean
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

## Hardness reduction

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

The source-hardness bridge is `metricReducible_permanent_coverCount`. The
vertices are true cells of the Boolean table, with cells in the same row or
column in conflict. Independent subsets are partial matchings of size at most
`n`; size-`n` subsets correspond bijectively to the supported permutations
counted by the permanent. With `v` true cells, replacing each vertex by `v+2`
independent copies gives weight `B = 2^(v+2)-1` per active cell. The total cover
count equals the matching polynomial at `B`; division by `B^n` extracts its
top coefficient because `B > 2^v`. Both the graph construction and binary
postprocessing have polynomial-time machine certificates. This transfers
CSLib's verified Valiant theorem to the source vertex-cover counter.

`batch_polyTimeOracleProgram` packs a batch into a padded square array of
fixed-width binary answers. Its one bit-reading program has a polynomial
clock against arbitrary replies. The #P output bound supplies enough bits for
each actual answer, and the decoder discards padding. The same program is
correct against every language answering the oracle's encoded bits.
`coverCount_polyTimeOracleProgram` applies it to the graph query family.
`scaledAdjacencyPdim_sharpPHard` then reduces every #P function through the
permanent and vertex-cover counter to that graph oracle.
`coverQueries_connected` proves every actual query graph is connected.
`scaledAdjacencyPdim_sharpPHard_connected` supplies one uniform program for
every oracle that answers correctly on connected graph inputs, allowing
arbitrary answers on disconnected inputs. Thus hardness already holds for
the connected-graph problem.

`scripts/check_completeness.lean` audits this full chain, including the upstream
Valiant theorem, and checks batch decoding, bit reads, coefficient extraction,
source enumeration, and empty, zero, ragged, and small matrix cases by kernel
proofs. The complete theorem depends only on `propext`, `Classical.choice`,
and `Quot.sound`.

The formal target is the natural-valued scaled graph function. This work does
not claim parsimonious/single-query graph hardness or complexity theorems for
without-replacement, PP, or approximation variants.
