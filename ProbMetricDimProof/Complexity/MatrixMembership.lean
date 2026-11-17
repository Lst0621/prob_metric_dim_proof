import CslibFrontier.Computability.Complexity.Classes.SharpP.Aggregation
import CslibFrontier.Computability.Complexity.Classes.SharpP.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Factorial
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Tactic.PolyTime
import ProbMetricDimProof.Complexity.ObservationTable

/-!
# Counting probabilistic dimension from observation tables

This module uses CSLib Frontier's machine-based `Cslib.Complexity.SharpP`.
Observation tables are lists of rows with unary natural entries. The number of
objects and observations is the number of rows; missing entries default to zero.
This interpretation makes the counting function total, including malformed tables.

The graph problem under adjacency encoding additionally needs a verified encoding
bridge. No graph-encoding or hardness conclusion is assumed here.
-/

namespace ProbMetricDimProof.Counting

open Turing.MultiTapeTM Cslib.Complexity

/-- A row-major table, with each row framed and every entry written in unary. -/
abbrev tableEncoding : List (List Nat) ↪ List Bool := encList (encList encUnary)

@[fun_prop]
theorem polyTime_nonresolving :
    ComputableInPolyTime (fun p : List (List Nat) × List Bool => nonresolving p.1 p.2)
      (encPair tableEncoding encBits) encBool := by
  unfold nonresolving entry tableEncoding
  fun_prop

@[fun_prop]
theorem polyTime_subsetWeight :
    ComputableInPolyTime (fun p : List (List Nat) × List Bool => subsetWeight p.1 p.2)
      (encPair tableEncoding encBits) encNat := by
  unfold subsetWeight
  have hnonresolving := polyTime_nonresolving
  fun_prop

/-- The weighted subset count belongs to the machine-based counting class #P. -/
theorem tableCount_mem_SharpP : tableCount ∈ SharpP tableEncoding := by
  exact SharpP.sum_bits_mem (mem_SharpP_of_polyTime polyTime_subsetWeight)
    (ComputableInPolyTime.length_list (encList encUnary))

/-- The scaled pdim closed form is in #P for the explicit unary observation-table encoding.
The quantification is over all table sizes, not over a fixed finite graph family. -/
theorem scaledTablePdim_mem_SharpP : scaledTablePdim ∈ SharpP tableEncoding := by
  have h : scaledTablePdim = tableCount := funext scaledTablePdim_eq_tableCount
  rw [h]
  exact tableCount_mem_SharpP

end ProbMetricDimProof.Counting
