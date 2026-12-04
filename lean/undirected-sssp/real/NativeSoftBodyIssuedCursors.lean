import NativeSoftBodyHookDepths

/-! Specialize the chronological cursor law to generated sparse hooks
and actual capped callbacks. Empty lookups issue zero commands. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyIssuedCursors
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters)
open NativeMemoryJobs (Forest Handle capacity)
open NativeSoftBodyEntries (Entry)
open NativeSoftBodyPathCursors (Command Event)
open NativeMemorySparseBody (Body)
open NativeSoftBodyCompiledHooks (count build commands)
open NativePhysicalCalendar (Sample)
variable {n m : Nat} {source : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es source}
variable (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (δ ε : ℝ) (slot : Fin (capacity q D))
variable {g : MarkTree.Tree ℝ} (body : Body g)

def issued (row : A → Option (Fin (count body))) (a : A) :=
  (row a).elim [] (commands (build body))

private theorem fits (row : A→Option (Fin (count body))) (a : A) (cmd : Command (count body))
    (mem : cmd∈issued body row a) : cmd.2<(build body).widths.get cmd.1 := by
  cases hit : row a with
  | none => simp [issued,hit] at mem
  | some i => exact NativeSoftBodyHookDepths.bounded body i cmd (by simpa [issued,hit] using mem)

theorem work (row : A→Option (Fin (count body))) (a : A) :
    (issued body row a).length≤1+(2*body.bases.length).log2 := by
  cases hit : row a with
  | none => simp [issued,hit]
  | some i => simpa [issued,hit] using NativeSoftBodyCompiledHooks.visits_size body i

theorem actual (e : Entry q p D δ ε slot) (row : Handle q D→Option (Fin (count body))) (j : Fin (count body)) :
    let staticRows := NativeSoftBodyVisitCursor.roster (NativeColdMount.slots q p D δ ε slot e.job e.listed)
    let dynamicRows := (e.samples.map Sample.handle).reverse
    let staticCommands := staticRows.flatMap (issued body row)
    let dynamicCommands := dynamicRows.flatMap (issued body row)
    let cursors := NativeSoftBodyPathCursors.prepare (build body).widths staticCommands
    NativeSoftBodyPathCursors.select (NativeSoftBodyPathCursors.run dynamicCommands cursors).visits j=
      (WarmDepths.run (NativeSoftBodyPathCursors.select dynamicCommands j)).visits := by
  intro staticRows dynamicRows staticCommands dynamicCommands cursors
  apply NativeSoftBodyPathCursors.actual
  · exact List.Perm.flatMap_right _ (NativeSoftBodyVisitCursor.permutation q p D δ ε slot e)
  · intro cmd mem
    obtain ⟨a,_,sent⟩ := List.mem_flatMap.mp mem
    exact (fits body row a cmd sent).le

end UndirectedSSSP.NativeSoftBodyIssuedCursors
