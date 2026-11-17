import Lake
open Lake DSL

package prob_metric_dim_proof where
  enableArtifactCache := true
  restoreAllArtifacts := true
  -- Preserve the elaborator's pre-4.36 unfolding behavior for the existing proofs.
  leanOptions := #[⟨`backward.isDefEq.respectTransparency, .ofBool false⟩]

require «cslib-frontier» from git
  "https://github.com/cslib-community/cslib-frontier.git" @
    "eaa6d6a9af92ed5fce711f9d43356f9157351cc7"
require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @
    "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"

@[default_target]
lean_lib ProbMetricDimProof where
  allowNonModules := true

post_update pkg do
  let proc ← IO.Process.spawn {
    cmd := "bash"
    args := #[(pkg.dir / "scripts" / "patch_dependencies.sh").toString]
    cwd := some pkg.dir
  }
  if (← proc.wait) != 0 then
    error "Could not apply the tracked CSLib compatibility patch"
