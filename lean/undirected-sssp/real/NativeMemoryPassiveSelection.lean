import NativeMemorySamplePayments
import NativeMemoryActualCuts

/-! The physical passive closure uses every tight registered internal row of
the selected forward memory. Its leg predicate depends on the row book, logical
bands and shortest distances, while its predecessor theorem derives the cut
implication for every archived sample of every actual job. -/
noncomputable section
set_option maxHeartbeats 2300000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeMemoryPassiveSelection
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest Handle capacity)
open NativeMemoryProgram (program)
open NativeMemoryOperating (currentRow)
open NativeMemoryRegistration (raw)
open NativeMemoryCopies (read tracks)
open NativeCopiedBoundary (label metric)
open NativeCopiedAdmission (Seen jobs native)
open NativeCopiedReceipts (compiled)
open NativePhysicalCalendar (Sample)
open NativeRootForest (Executed)
open NativePassiveReceipts (Program admits)
open RawRetirement (Protected)
open OrderedCuts (Hierarchy)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (δ ε : ℝ) (slot : Fin (capacity q D))
local notation "L" => program q p D δ ε slot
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
  | edge (r : currentRow q D) (enabled : Enabled q p D δ ε slot r) :
      Step r.tail ((E).get r.op.id).weight r.head

theorem listed (r : currentRow q D) (kept : r∈registered) : r.head∈(compiled L).tickets := by
  obtain ⟨id,_,on,_,_⟩ := (NativeCopiedRows.register_exact ..).mp kept
  have roles := (NativeRoles.operations_roles T p.guard (List.fst_mem_of_mem_zipIdx id)).2.1
  change r.head∈NativeCopiedRows.roster T (L).placement
  exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨r.head.role,roles,List.mem_map.mpr ⟨r.head.slot,List.mem_finRange _,rfl⟩⟩,on⟩

def closure (entry : Handle q D) (declared : entry∈(compiled L).tickets) : Program (compiled L) q.source where
  seed a := a=entry
  leg := Step q p D δ ε slot
  truth a := label q a.site
  metric a := metric q a.site
  covered := by
    intro a chain
    cases chain with
    | entry h => exact h ▸ declared
    | step _ edge =>
      cases edge with
      | edge r enabled => exact listed q p D δ ε slot r enabled.stored
  installed := by
    intro x y w edge
    cases edge with
    | edge r enabled => exact (NativeCopiedRows.raw_exact ..).mpr ⟨r,enabled.stored,enabled.passive,rfl,rfl,rfl⟩
  tight := by intro a b w edge; cases edge with | edge r enabled => exact enabled.tight

theorem predecessor (dp : 0≤δ) (dc : δ≤1/786432) (ec : ε≤1/65536) (gap : 12*δ≤ε)
    (guard : 1≤p.guard) (shape : ∀i,Hierarchy (D.trees i))
    (run : Executed (Handle q D) (Handle q D)) (opened : run∈(native L).opened)
    (o : Sample (Handle q D) (Handle q D) run.job.tree) (archived : o∈run.samples)
    {x y : Handle q D} {w : ℝ≥0} (step : Step q p D δ ε slot x w y) :
    admits run.job.location o y (label q y.site) → admits run.job.location o x (label q x.site) := by
  cases step with
  | edge r enabled =>
    obtain ⟨j,oa,ob⟩ := enabled.body
    obtain ⟨v,gen,pass,tail,head⟩ := enabled.selected
    have pay := NativeMemoryPassiveVariants.actual q p D δ ε dp dc ec gap guard shape slot r enabled.stored
      j oa ob enabled.virtualTail enabled.virtualHead v gen pass (fun _ => tail) (fun _ => head)
    have job := (NativeRootForest.entered (compiled L) (L).seeds (jobs L) (GraphForest.initial (L).source) run opened).1
    have geom := NativeMemorySamplePayments.predecessor q p D δ ε slot run.job job r pay (label q r.tail.site)
    rw [enabled.tight] at geom
    exact NativePhysicalCalendar.gate_predecessor run.job.location ((NativeMemoryProgram.routing q p D δ ε slot).nonnegative _ job)
      (NativeMemoryActualCuts.positioned q p D δ ε slot run opened o archived) geom

end UndirectedSSSP.NativeMemoryPassiveSelection
