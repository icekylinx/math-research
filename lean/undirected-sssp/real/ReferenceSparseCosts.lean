import ReferenceDictionaryCost
import ReferenceFineSelection
import ReferenceFineArms

/-! Size accounting on the actual §7 auxiliary storage and fine postorder
marks. Fine lift storage and work are charged to its genuine represented
mark slots once the quotient carries that numbering. -/

noncomputable section

namespace UndirectedSSSP.ReferenceSparseCosts

open scoped NNReal BigOperators

variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
  {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
  {included : ∀ x, OriginalMarks.selected p x=true → g.stage.hard.get x=true}

local notation "Result" => ReferencePivots.Result g included

/-- Count only the radial representatives that pass their own tests and the
actual retained owner-arm IDs in the graph's second block. -/
theorem auxiliary_rows (out : Result) (eta : ℝ≥0) (d : ReferenceRadialAuxiliary.Detours out) :
    (ReferenceRadialAuxiliary.select out eta d).count+(ReferenceOwners.uncut out).length≤
      out.reference.rows.length+out.reference.index.size :=
  Nat.add_le_add (ReferenceRadialAuxiliary.selected_count_le out eta d)
    (ReferenceOwners.uncut_length_le out)

theorem auxiliary_rows_original (out : Result) (factor : ℝ≥0)
    (literal : out.reference=HostReference.compile g factor included)
    (eta : ℝ≥0) (d : ReferenceRadialAuxiliary.Detours out) :
    (ReferenceRadialAuxiliary.select out eta d).count+(ReferenceOwners.uncut out).length≤64*m+2*n := by
  exact (auxiliary_rows out eta d).trans
    ((Nat.add_le_add (ReferenceDictionaryCost.full_rows_bound out factor literal)
      out.reference.index.size_le).trans_eq (by omega))

/-- One pass over the compiled auxiliary rows has exactly two directed
read slots per inserted edge, including rows incident to the identified
root. -/
theorem auxiliary_darts_original (out : Result) (factor : ℝ≥0)
    (literal : out.reference=HostReference.compile g factor included)
    (eta : ℝ≥0) (d : ReferenceRadialAuxiliary.Detours out) :
    let aux := ReferenceRadialAuxiliary.auxiliary out eta d
    (∑ x : Fin (out.reference.index.size+1), ((OriginalRows.build aux).get x).length)≤128*m+4*n := by
  intro aux
  rw [OriginalRows.row_mass]
  exact (Nat.mul_le_mul_left 2 (auxiliary_rows_original out factor literal eta d)).trans_eq (by omega)

def fineMarks (out : Result) (eta : ℝ≥0) (positive : ∀ i,0<(es i).cost) (limit : Nat) (nonzero : 0<limit) :
    Finset (Fin (out.reference.index.size+1)) :=
  Finset.univ.filter (fun v => (ReferenceFineSelection.select out eta positive limit nonzero).bits[v.val]'v.isLt=true)

theorem fine_marks_original (out : Result) (eta : ℝ≥0) (positive : ∀ i,0<(es i).cost)
    (limit : Nat) (nonzero : 0<limit) :
    (fineMarks out eta positive limit nonzero).card≤1+(n+1)/limit :=
  (ReferenceFineSelection.marks_count_ambient out eta positive limit nonzero).trans
    (Nat.add_le_add_left (Nat.div_le_div_right (Nat.add_le_add_right out.reference.index.size_le 1)) 1)

section Fine

variable {N M q limit : Nat} {edges : OriginalSSSP.Edges N M} {source : Fin N}
  (fine : ReferenceFineArms.Fine edges source q limit)

/-- Storage for the lifted root-arm prices pays one cell per numbered
fine mark. This explicit interface uses the selected mark cardinality
and does not assume a completed conversion into the fine quotient. -/
theorem lifted_slots (out : Result) (eta : ℝ≥0) (positive : ∀ i,0<(es i).cost)
    (nonzero : 0<limit) (numbered : q=(fineMarks out eta positive limit nonzero).card) :
    fine.lifted.toList.length≤1+(n+1)/limit := by
  rw [Vector.length_toList,numbered]
  exact fine_marks_original out eta positive limit nonzero

end Fine

/-- Cap the actual reference rows, auxiliary adjacency representation,
and fine lift storage by the same original input. The fine compiler must
identify its dense slots with the selected fine marks. -/
theorem initialized_volume (out : Result) (factor : ℝ≥0)
    (literal : out.reference=HostReference.compile g factor included)
    (positive : ∀ i,0<(es i).cost) (eta : ℝ≥0) (d : ReferenceRadialAuxiliary.Detours out)
    (limit : Nat) (nonzero : 0<limit) :
    let aux := ReferenceRadialAuxiliary.auxiliary out eta d
    (ReferenceOwners.compileDetours out positive).count+
      (∑ x : Fin (out.reference.index.size+1), ((OriginalRows.build aux).get x).length)+
      (fineMarks out eta positive limit nonzero).card ≤192*m+5*n+1+(n+1)/limit := by
  have jobs := ReferenceDictionaryCost.jobs_le_original out factor literal positive
  have darts := auxiliary_darts_original out factor literal eta d
  have marks := fine_marks_original out eta positive limit nonzero
  intro aux
  change (∑ x : Fin (out.reference.index.size+1), ((OriginalRows.build aux).get x).length)≤128*m+4*n at darts
  omega

end UndirectedSSSP.ReferenceSparseCosts
