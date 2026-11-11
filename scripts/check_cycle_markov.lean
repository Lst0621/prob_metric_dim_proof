import ProbMetricDimProof.Cycle.MarkovProof
import ProbMetricDimProof.Cycle.MarkovLumping
import Lean.Util.FoldConsts

/-!
Audit the two cycle proofs and the span-chain probability bridge.
Run with `lake env lean scripts/check_cycle_markov.lean`.
-/

#print axioms ProbMetricDimProof.Cycle.mixedPDim_odd_cycle
#print axioms ProbMetricDimProof.Cycle.mixedPDim_even_cycle
#print axioms ProbMetricDimProof.Cycle.mixedPDim_odd_cycle_markov
#print axioms ProbMetricDimProof.Cycle.mixedPDim_even_cycle_markov
#print axioms ProbMetricDimProof.Cycle.expected_cycleGraph_mixed_odd_markov
#print axioms ProbMetricDimProof.Cycle.expected_cycleGraph_mixed_even_markov
#print axioms ProbMetricDimProof.Cycle.odd_span_transition_count
#print axioms ProbMetricDimProof.Cycle.even_span_transition_count
#print axioms ProbMetricDimProof.Cycle.even_opposite_transition_count
#print axioms ProbMetricDimProof.Cycle.oddSpanMatrix_rowStochastic
#print axioms ProbMetricDimProof.Cycle.evenSpanMatrix_rowStochastic
#print axioms ProbMetricDimProof.Cycle.odd_markingMatrix_pow_spanClass
#print axioms ProbMetricDimProof.Cycle.even_markingMatrix_pow_spanClass
#print axioms ProbMetricDimProof.Cycle.odd_iidDrawMeasure_real_spanClass
#print axioms ProbMetricDimProof.Cycle.even_iidDrawMeasure_real_spanClass

open Lean Elab Command

set_option maxRecDepth 100000
set_option maxHeartbeats 0

-- Check transitive proof dependencies, including theorem bodies, rather than
-- just searching the source text for uses of the old cycle formulas.
run_cmd do
  let env ← getEnv
  let roots := #[``ProbMetricDimProof.Cycle.mixedPDim_odd_cycle_markov,
    ``ProbMetricDimProof.Cycle.mixedPDim_even_cycle_markov,
    ``ProbMetricDimProof.Cycle.expected_cycleGraph_mixed_odd_markov,
    ``ProbMetricDimProof.Cycle.expected_cycleGraph_mixed_even_markov]
  let forbidden := #[``ProbMetricDimProof.Cycle.mixedPDim_odd_cycle,
    ``ProbMetricDimProof.Cycle.mixedPDim_even_cycle,
    ``ProbMetricDimProof.Cycle.odd_shape_chain_closed_form,
    ``ProbMetricDimProof.Cycle.even_shape_chain_closed_form,
    ``ProbMetricDimProof.Cycle.mixedPDim_odd_shape_bridge,
    ``ProbMetricDimProof.Cycle.mixedPDim_even_shape_bridge,
    ``ProbMetricDimProof.Cycle.odd_shape_pdimClosedForm_eq_spanExpectation,
    ``ProbMetricDimProof.Cycle.even_shape_pdimClosedForm_eq_singletonExpectation]
  for root in roots do
    let mut todo := #[root]
    let mut seen : NameSet := {}
    while !todo.isEmpty do
      let n := todo.back!
      todo := todo.pop
      unless seen.contains n do
        seen := seen.insert n
        if let some ci := env.find? n then
          for d in ci.getUsedConstantsAsSet.toList do
            unless seen.contains d do
              todo := todo.push d
    for f in forbidden do
      if seen.contains f then
        throwError "Old cycle proof dependency found: {root} uses {f}"
    logInfo m!"Independent of the old cycle expectation proofs: {root}"
