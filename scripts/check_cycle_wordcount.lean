import ProbMetricDimProof.Cycle.WordCount
import ProbMetricDimProof.Cycle.Expectations
import Lean.Util.FoldConsts
import ProbMetricDimProof.AxiomAudit

/-!
Audit the word-counting proof of the mixed-cycle formula.
Run with `lake env lean scripts/check_cycle_wordcount.lean`.
-/

#print axioms ProbMetricDimProof.Cycle.mixedPDimClosedForm_cycleGraph_wordCount
#print axioms ProbMetricDimProof.Cycle.mixedPDimClosedForm_odd_cycle_wordCount
#print axioms ProbMetricDimProof.Cycle.mixedPDimClosedForm_even_cycle_wordCount

#assert_standard_axioms ProbMetricDimProof.hasSum_nonAbsorbedWordCount
#assert_standard_axioms ProbMetricDimProof.hasSum_prob_not_absorbed
#assert_standard_axioms ProbMetricDimProof.Cycle.blockWords_card
#assert_standard_axioms ProbMetricDimProof.Cycle.largeGapWords_card
#assert_standard_axioms ProbMetricDimProof.Cycle.antipodalWords_card
#assert_standard_axioms ProbMetricDimProof.Cycle.cycleWordCount_of_pos
#assert_standard_axioms ProbMetricDimProof.Cycle.hasSum_cycleWordCount_closedForm
#assert_standard_axioms ProbMetricDimProof.Cycle.hasSum_cycleWordCount_pdim
#assert_standard_axioms ProbMetricDimProof.Cycle.mixedPDimClosedForm_cycleGraph_wordCount
#assert_standard_axioms ProbMetricDimProof.Cycle.mixedPDimClosedForm_odd_cycle_wordCount
#assert_standard_axioms ProbMetricDimProof.Cycle.mixedPDimClosedForm_even_cycle_wordCount
#assert_standard_axioms ProbMetricDimProof.Cycle.expected_cycleGraph_mixed_wordCount
#assert_standard_axioms ProbMetricDimProof.Cycle.hasSum_prob_cycleGraph_not_mixedResolving
#assert_standard_axioms ProbMetricDimProof.Cycle.cycleWordClosedForm_odd_eq_markov
#assert_standard_axioms ProbMetricDimProof.Cycle.cycleWordClosedForm_even_eq_markov
#assert_standard_axioms ProbMetricDimProof.Cycle.earlier_odd_formulas_eq_cycleWordClosedForm
#assert_standard_axioms ProbMetricDimProof.Cycle.earlier_even_formulas_eq_cycleWordClosedForm
#assert_standard_axioms ProbMetricDimProof.Cycle.cycleWordClosedForm_small

open Lean Elab Command

set_option maxRecDepth 100000
set_option maxHeartbeats 0

-- The word-count proof must not use either earlier proof of the cycle formula: neither the
-- profile counts and telescoping of `Cycle.MixedPDim` nor the span-state Markov chain.
run_cmd do
  let env ← getEnv
  let roots := #[``ProbMetricDimProof.Cycle.mixedPDimClosedForm_cycleGraph_wordCount,
    ``ProbMetricDimProof.Cycle.mixedPDimClosedForm_odd_cycle_wordCount,
    ``ProbMetricDimProof.Cycle.mixedPDimClosedForm_even_cycle_wordCount,
    ``ProbMetricDimProof.Cycle.expected_cycleGraph_mixed_wordCount,
    ``ProbMetricDimProof.Cycle.hasSum_prob_cycleGraph_not_mixedResolving]
  let forbidden := #[``ProbMetricDimProof.Cycle.mixedPDimClosedForm_odd_cycle,
    ``ProbMetricDimProof.Cycle.mixedPDimClosedForm_even_cycle,
    ``ProbMetricDimProof.Cycle.expected_cycleGraph_mixed_odd,
    ``ProbMetricDimProof.Cycle.expected_cycleGraph_mixed_even,
    ``ProbMetricDimProof.Cycle.mixed_family_cycleGraph_odd,
    ``ProbMetricDimProof.Cycle.mixed_family_cycleGraph_even,
    ``ProbMetricDimProof.Cycle.odd_mixed_nonResolvingCount,
    ``ProbMetricDimProof.Cycle.even_mixed_nonResolvingCount_of_le_two,
    ``ProbMetricDimProof.Cycle.even_mixed_nonResolvingCount_of_three_le,
    ``ProbMetricDimProof.Cycle.mixedPDimClosedForm_odd_shape_bridge,
    ``ProbMetricDimProof.Cycle.mixedPDimClosedForm_even_shape_bridge,
    ``ProbMetricDimProof.Cycle.odd_shape_pdimClosedForm_eq_spanExpectation,
    ``ProbMetricDimProof.Cycle.even_shape_pdimClosedForm_eq_singletonExpectation,
    ``ProbMetricDimProof.Cycle.oddSpanExpectation_start_closed_nat,
    ``ProbMetricDimProof.Cycle.evenSingletonExpectation_closed_nat,
    ``ProbMetricDimProof.Cycle.mixedPDimClosedForm_odd_cycle_markov,
    ``ProbMetricDimProof.Cycle.mixedPDimClosedForm_even_cycle_markov,
    ``ProbMetricDimProof.Cycle.expected_cycleGraph_mixed_odd_markov,
    ``ProbMetricDimProof.Cycle.expected_cycleGraph_mixed_even_markov,
    ``ProbMetricDimProof.Cycle.odd_recurrenceValue_eq_markovPotential,
    ``ProbMetricDimProof.Cycle.even_recurrenceValue_eq_markovPotential,
    ``ProbMetricDimProof.Cycle.oddMarkovPotential,
    ``ProbMetricDimProof.Cycle.evenMarkovPotential,
    ``ProbMetricDimProof.Cycle.spanState]
  for f in forbidden do
    unless env.contains f do
      throwError "Unknown forbidden constant {f}"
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
        throwError "Earlier cycle proof dependency found: {root} uses {f}"
    logInfo m!"Independent of both earlier cycle proofs: {root}"
