import NativePreparedQuotedLayout
import NativeMemoryPassiveSelection

/-! The physical passive closure uses every tight registered internal row of
the selected forward memory. Its leg predicate depends on the row book, logical
bands and shortest distances, while its predecessor theorem derives the cut
implication for every archived sample of every actual job. -/
noncomputable section
set_option maxHeartbeats 2300000
set_option quotPrecheck false
set_option Elab.async false
namespace UndirectedSSSP.NativePreparedQuotedSelection
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest Handle capacity)
open NativePreparedQuotedLayout (raw)
open NativeMemoryOperating (currentRow)
open NativeMemoryCopies (read tracks)
open NativeCopiedBoundary (label metric)
open NativeCopiedReceipts (compiled)
open NativePhysicalCalendar (Sample)
open NativeRootForest (Executed)
open NativePassiveReceipts (Program admits)
open RawRetirement (Protected)
open OrderedCuts (Hierarchy)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (cfg : NativePreparedQuotedLayout.Configuration q p D)
local notation "L" => raw q p D cfg
local notation "G" => geometry q p
local notation "T" => NativeRoles.table G
local notation "M" => NativeBodyMemory.fromGeometry G
local notation "E" => HardeningPipeline.edges q.numerical
local notation "registered" => NativeCopiedRows.register (NativeRoles.operations E T p.guard) (L).placement (L).permits

structure Enabled (r : currentRow q D) : Prop where
  stored : r∈registered
  passive : r.op.passive=true
  virtualTail : r.tail.role.role.real=false
  virtualHead : r.head.role.role.real=false
  body : ∃j : Fin (G).bodyCount, (G).owner.get r.tail.site=some j ∧ (G).owner.get r.head.site=some j
  selected : ∃v∈NativeBodyMemory.operationVariants G M r.op, v.band.direction=.passive ∧
    read M r.tail=some v.band.tail ∧ read M r.head=some v.band.head
  tight : label q r.tail.site+((E).get r.op.id).weight=label q r.head.site

inductive Step : Handle q D → ℝ≥0 → Handle q D → Prop where
  | edge (r : currentRow q D) (enabled : Enabled q p D cfg r) :
      Step r.tail ((E).get r.op.id).weight r.head

theorem listed (r : currentRow q D) (kept : r∈registered) : r.head∈(compiled L).tickets := by
  obtain ⟨id,_,on,_,_⟩ := (NativeCopiedRows.register_exact ..).mp kept
  have roles := (NativeRoles.operations_roles T p.guard (List.fst_mem_of_mem_zipIdx id)).2.1
  change r.head∈NativeCopiedRows.roster T (L).placement
  exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨r.head.role,roles,List.mem_map.mpr ⟨r.head.slot,List.mem_finRange _,rfl⟩⟩,on⟩

def closure (entry : Handle q D) (declared : entry∈(compiled L).tickets) : Program (compiled L) q.source where
  seed a := a=entry
  leg := Step q p D cfg
  truth a := label q a.site
  metric a := metric q a.site
  covered := by
    intro a chain
    cases chain with
    | entry h => exact h ▸ declared
    | step _ edge =>
      cases edge with
      | edge r enabled => exact listed q p D cfg r enabled.stored
  installed := by
    intro x y w edge
    cases edge with
    | edge r enabled => exact (NativeCopiedRows.raw_exact ..).mpr ⟨r,enabled.stored,enabled.passive,rfl,rfl,rfl⟩
  tight := by intro a b w edge; cases edge with | edge r enabled => exact enabled.tight

end UndirectedSSSP.NativePreparedQuotedSelection
