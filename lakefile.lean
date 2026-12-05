import Lake
open Lake DSL

package prob_metric_dim_proof where
  enableArtifactCache := true
  restoreAllArtifacts := true
  -- Preserve the elaborator's pre-4.36 unfolding behavior for the existing proofs.
  leanOptions := #[⟨`backward.isDefEq.respectTransparency, .ofBool false⟩]

require «cslib-frontier» from git
  "https://github.com/cslib-community/cslib-frontier.git" @
    "187d0df4462d002abd2e3c309ecaad7897fb2229"
require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @
    "31ce06eaadf4a200c0e1407c5f10953cf606b8f8"

@[default_target]
lean_lib ProbMetricDimProof where
  allowNonModules := true
