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

abbrev rectangularTableEncoding := encPair encUnary tableEncoding

@[fun_prop]
theorem polyTime_rectangularNonresolving :
    ComputableInPolyTime
      (fun p : (Nat × List (List Nat)) × List Bool =>
        rectangularNonresolving p.1.1 p.1.2 p.2)
      (encPair rectangularTableEncoding encBits) encBool := by
  unfold rectangularNonresolving entry rectangularTableEncoding tableEncoding
  fun_prop

@[fun_prop]
theorem polyTime_rectangularSubsetWeight :
    ComputableInPolyTime
      (fun p : (Nat × List (List Nat)) × List Bool =>
        rectangularSubsetWeight p.1.1 p.1.2 p.2)
      (encPair rectangularTableEncoding encBits) encNat := by
  have hn : ComputableInPolyTime
      (fun p : (Nat × List (List Nat)) × List Bool => p.1.1)
      (encPair rectangularTableEncoding encBits) encUnary := by
    unfold rectangularTableEncoding
    fun_prop
  have hk : ComputableInPolyTime
      (fun p : (Nat × List (List Nat)) × List Bool => (p.2.take p.1.1).countP id)
      (encPair rectangularTableEncoding encBits) encUnary := by
    fun_prop
  have hremaining : ComputableInPolyTime
      (fun p : (Nat × List (List Nat)) × List Bool => p.1.1 - 1 - (p.2.take p.1.1).countP id)
      (encPair rectangularTableEncoding encBits) encUnary := by
    fun_prop
  have hf := ComputableInPolyTime.binary_factorial.comp hk
  have hg := ComputableInPolyTime.binary_factorial.comp hremaining
  have hnon := polyTime_rectangularNonresolving
  have hc : ComputableInPolyTime
      (fun p : (Nat × List (List Nat)) × List Bool =>
        decide ((p.2.take p.1.1).countP id < p.1.1) &&
          rectangularNonresolving p.1.1 p.1.2 p.2)
      (encPair rectangularTableEncoding encBits) encBool := by fun_prop
  have hm : ComputableInPolyTime
      (fun p : (Nat × List (List Nat)) × List Bool =>
        ((p.2.take p.1.1).countP id).factorial *
          (p.1.1 - 1 - (p.2.take p.1.1).countP id).factorial)
      (encPair rectangularTableEncoding encBits) encNat := by fun_prop
  simpa only [rectangularSubsetWeight, Bool.and_eq_true, decide_eq_true_eq] using
    hc.ite' hm (ComputableInPolyTime.const 0)

theorem rectangularTableCount_mem_SharpP :
    (fun p : Nat × List (List Nat) => rectangularTableCount p.1 p.2) ∈
      SharpP rectangularTableEncoding := by
  exact SharpP.sum_bits_mem (mem_SharpP_of_polyTime polyTime_rectangularSubsetWeight) (by
    unfold rectangularTableEncoding
    fun_prop)

private theorem polyTime_squareMaskInput :
    ComputableInPolyTime (fun p : List (List Nat) × List Bool => ((p.1.length, p.1), p.2))
      (encPair tableEncoding encBits) (encPair rectangularTableEncoding encBits) := by
  unfold rectangularTableEncoding tableEncoding
  fun_prop

@[fun_prop]
theorem polyTime_nonresolving :
    ComputableInPolyTime (fun p : List (List Nat) × List Bool => nonresolving p.1 p.2)
      (encPair tableEncoding encBits) encBool :=
  polyTime_rectangularNonresolving.comp polyTime_squareMaskInput

@[fun_prop]
theorem polyTime_subsetWeight :
    ComputableInPolyTime (fun p : List (List Nat) × List Bool => subsetWeight p.1 p.2)
      (encPair tableEncoding encBits) encNat :=
  polyTime_rectangularSubsetWeight.comp polyTime_squareMaskInput

/-- The weighted subset count belongs to the machine-based counting class #P. -/
theorem tableCount_mem_SharpP : tableCount ∈ SharpP tableEncoding :=
  SharpP.comp_mem rectangularTableCount_mem_SharpP (g := fun D => (D.length, D))
    ((ComputableInPolyTime.length_list (encList encUnary)).prod ComputableInPolyTime.id')

/-- The scaled pdim closed form is in #P for the explicit unary observation-table encoding.
The quantification is over all table sizes, not over a fixed finite graph family. -/
theorem scaledTablePdim_mem_SharpP : scaledTablePdim ∈ SharpP tableEncoding := by
  have h : scaledTablePdim = tableCount := funext scaledTablePdim_eq_tableCount
  rw [h]
  exact tableCount_mem_SharpP

end ProbMetricDimProof.Counting
