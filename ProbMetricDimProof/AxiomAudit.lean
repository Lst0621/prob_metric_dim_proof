import Lean

/-!
# Axiom audit command

`#assert_standard_axioms c` prints the axioms that `c` depends on, as `#print axioms c` does, and
fails unless they are among `propext`, `Classical.choice`, and `Quot.sound`. The audit scripts use
it, so CI fails on a `sorry` (`sorryAx`) or on any new axiom, instead of only printing it.
-/

namespace ProbMetricDimProof.AxiomAudit

open Lean Elab Command

/-- The axioms the audits accept. -/
def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Print the axioms of a constant and fail unless all of them are standard. -/
elab "#assert_standard_axioms " id:ident : command => do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let axioms ← liftCoreM <| collectAxioms name
  let bad := axioms.toList.filter (· ∉ standardAxioms)
  if bad.isEmpty then
    logInfo m!"'{name}' depends on axioms: {axioms.toList}"
  else
    throwError "'{name}' depends on nonstandard axioms: {bad}"

end ProbMetricDimProof.AxiomAudit
