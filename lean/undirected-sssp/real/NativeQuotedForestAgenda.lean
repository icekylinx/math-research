import NativeQuotedRouting
import NativeQuotedForestEntries
import NativeSoftBodyIndexedRoots

/-! Root-owned certified itinerary quotes.

 Persistent root activation and quote lookup for the normalized
observer-scoped programs. The common writer directory and calibrated
force table are prepared once for the entire root list. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1900000
namespace UndirectedSSSP.NativeQuotedForestAgenda
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest Handle capacity)
open NativeQuotedForestEntries (Entry)
open NativeCopiedRows (Copy)
open ClosedPhysicalRoot (Book)
open NativeSoftBodyMemory (owner bank)
variable {n m : Nat} {source : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es source}
variable (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (δ ε : ℝ) (slot : Fin (capacity q D))
variable (routing : NativeQuotedRouting.Family q p D δ ε slot)
local notation "G" => OriginalRows.graph (HardeningPipeline.edges q.numerical)
local notation "T" => NativeRoles.table (geometry q p)
local notation "H" => Handle q D
local notation "L" => NativeMemoryRegistration.raw q p D δ ε slot
local notation "R" => NativeCopiedReceipts.compiled (L)
local notation "J" => NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count
local notation "E" => Entry q p D δ ε slot routing
local notation "roots" => NativeCopiedForest.rootTable (L).source (L).placement
local notation "extent" => 8*q.addresses.size*(2*capacity q D)
local notation "force_" => fun (a : H) => NativeCalibratedWindows.roleForce (geometry q p) (NativeCopiedCalibration.upper (NativeGroupedSolve.prepared q p)) a.role
local notation "compile" => fun j listed => NativeQuotedMemoryService.compile q p D δ ε slot (routing j listed) j listed

structure Prepared where
  job : J
  listed : job∈(L).jobs
  code : NativeColdBuild.Prepared G (NativeCappedMemory.anchors q p D) (NativeColdLeaves.width job.original.tree)
    (NativeQuotedMemoryService.tree q p D δ ε slot (routing job listed) job listed)
  code_eq : code=(compile) job listed
  force : H→ℝ
  force_eq : force=(force_)
  writer : IndexedNativeCalendar.Dispatch job.original.location.ports (R) (extent) (R).batches.length

local notation "Pr" => Prepared q p D δ ε slot routing

def jobs : List (Pr) :=
  let shared := NativeCopiedForest.prepare (L).source (T) (L).placement (R)
  let geometry := geometry q p
  let upper := NativeCopiedCalibration.upper (NativeGroupedSolve.prepared q p)
  let force := fun (a : H) => NativeCalibratedWindows.roleForce geometry upper a.role
  (L).jobs.attach.map fun j => ⟨j.1,j.2,(compile) j.1 j.2,rfl,force,rfl,NativeCopiedForest.writer shared j.1.original.location.ports ((L).templates j.1 j.2)⟩

theorem jobs_exact : (jobs q p D δ ε slot routing).map (·.job)=(L).jobs := by
  unfold jobs
  simp only [List.map_map]
  exact List.attach_map_subtype_val _

def spec : NativeCappedRootAgenda.Spec H H (Pr) (J) (E) D.count :=
  ⟨(·.job),(·.root),(·.job),(·.before),(·.after),fun book => PhysicalBusiness.Sound G q.source Copy.site book.physical ∧ DirectReceipts.History (R) book⟩

def openRoot (compare : DecidableLE ℝ) (index : NativeSoftBodyBusiness.Index (R) (owner (T))) (bankEq : index=bank q p D δ ε slot) :
    NativeCappedObserverAgenda.Open (spec q p D δ ε slot routing) (L).seeds (fun (_ : Unit) _ => True) (roots) := by
  intro pr book idx _ valid _ enabled good
  let j := pr.job
  let loc := NativeQuotedMemoryService.location q p D δ ε slot (routing j pr.listed) j pr.listed
  let τ := NativeQuotedMemoryService.tree q p D δ ε slot (routing j pr.listed) j pr.listed
  let family := NativeSoftBodyBusiness.atSite loc (R) index (owner (T))
  let slots := NativeColdMount.slots q p D δ ε slot j pr.listed
  let vis : NativeCappedKernel.Visitor H H τ _ := fun x =>
    NativeCappedIndexedJob.visitor slots loc (NativeSoftBodyIndexedRoots.writer (rows:=(R)) (family:=family x) rfl pr.writer) x
  let cached := {j.original with force:=fun _ => pr.force}
  let key := IndexedRootForest.quoted compare (roots) idx cached book
  let win := ArchiveRoot.extrema cached.handles key
  let start := NativeColdPhysical.mount slots (NativePhysicalCalendar.initial (tree:=τ) book key win.1)
  let out := NativeCappedKernel.begin slots pr.code.leaders vis pr.code.program win.1 ⟨win.2,true⟩ start
  let fit := NativeQuotedMemoryService.payment q p D δ ε slot (routing j pr.listed) j pr.listed
  let state := NativeRetimeProjection.state fit out.1
  have changed : vis=NativeQuotedMemoryService.visitor q p D δ ε slot (routing j pr.listed) j pr.listed := by
    subst index
    funext x
    exact congrFun (NativeCappedIndexedJob.visitor_exact slots loc (NativeSoftBodyIndexedRoots.writer (rows:=(R)) (family:=family x) rfl pr.writer)) x
  let rad := NativePhysicalReserveTable.reserve (fun a b => (routing j pr.listed a b).leg) j.original.tree j.original.location.handle
  let task := NativeCappedMemoryForest.task q p D δ ε slot j pr.listed rad
  have prices : key=task.quote book := by
    rw [show key=cached.quote book from IndexedRootForest.quoted_exact compare (roots) idx cached book valid]
    change ArchiveRoot.key j.original.location.ports (fun _ => pr.force) book=_
    rw [pr.force_eq]
    rfl
  have result : state=NativeQuotedRootRecords.run q p D δ ε slot (routing j pr.listed) j pr.listed book := by
    dsimp only [state,out,start,win]
    rw [changed,prices,pr.code_eq]
    rfl
  let e : E := ⟨j,pr.listed,book,state,result,j.named ▸ enabled,good.1,good.2⟩
  exact ⟨e,(),rfl,rfl,e.segment.1,trivial,e.records.1.sound,e.effects.reads.1⟩

def run (compare : DecidableLE ℝ) :
    NativeCappedRootAgenda.Result (spec q p D δ ε slot routing) (L).seeds (L).jobs (GraphForest.initial (A:=H) (L).source) := by
  let start := GraphForest.initial (A:=H) (L).source
  let index := NativeArchiveIndex.empty D.count (extent)
  let bodies := bank q p D δ ε slot
  let out := NativeCappedObserverAgenda.run (spec q p D δ ε slot routing) (L).seeds (fun (_ : Unit) _ => True) (roots) compare
    (openRoot q p D δ ε slot routing compare bodies rfl) (jobs q p D δ ε slot routing) start index ()
    ⟨NativeArchiveIndex.empty_agrees _,fun _ h => by cases h⟩ trivial (fun _ h => by cases h)
    ⟨PhysicalBusiness.initial_sound _ _ _ (L).source rfl,(fun _ h => by cases h),(fun _ h => by cases h),(fun _ h => by cases h)⟩
  exact jobs_exact q p D δ ε slot routing ▸ out

end UndirectedSSSP.NativeQuotedForestAgenda
