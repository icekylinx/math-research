import NativeSoftBodyEntries
import NativeCappedObserverAgenda

/-! The concrete root pass uses the shared activation/quote tables and
the shared directed writer index. Passive closure selects the observer's
own physical roster. The semantic entry retains the exact native state. -/
noncomputable section
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1800000
namespace UndirectedSSSP.NativeSoftBodyIndexedRoots
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest Handle capacity)
open NativePhysicalCalendar (Sample)
open NativeCappedShape (Own)
open NativeCopiedRows (Copy)
open ClosedPhysicalRoot (Book)
open NativeSoftBodyMemory (owner bank begin)
open NativeSoftBodyEntries (Entry)
open PhysicalBusiness (GraphRows)
open OriginalOutput (Graph)
variable {A T V I : Type} {g : Graph V ℝ≥0 I} {point : T → V}
variable {ports : ClosedPhysicalRoot.Ports A T}
def writer {rows family : GraphRows g point} (same : family.batches=rows.batches)
    (w : IndexedNativeCalendar.Dispatch ports rows a b) : IndexedNativeCalendar.Dispatch ports family a b :=
  {w with coverage:=same.symm ▸ w.coverage,registered:=same.symm ▸ w.registered}

variable {n m : Nat} {source : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es source}
variable (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (δ ε : ℝ) (slot : Fin (capacity q D))
local notation "G" => OriginalRows.graph (HardeningPipeline.edges q.numerical)
local notation "T" => NativeRoles.table (geometry q p)
local notation "H" => Handle q D
local notation "L" => NativeMemoryRegistration.raw q p D δ ε slot
local notation "R" => NativeCopiedReceipts.compiled (L)
local notation "J" => NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count
local notation "Pr" => NativeCappedMemoryForest.Prepared q p D δ ε slot
local notation "E" => Entry q p D δ ε slot
local notation "roots" => NativeCopiedForest.rootTable (L).source (L).placement
local notation "extent" => 8*q.addresses.size*(2*capacity q D)
local notation "task" => NativeCappedMemoryForest.task q p D δ ε slot
local notation "program" => NativeMemoryPhysicalProgram.compile q p D δ ε slot

def spec : NativeCappedRootAgenda.Spec H H (Pr) (J) (E) D.count :=
  ⟨(·.job),(·.root),(·.job),(·.before),(·.after),fun book => PhysicalBusiness.Sound G q.source Copy.site book.physical ∧ DirectReceipts.History (R) book⟩

def openRoot (compare : DecidableLE ℝ) (index : NativeSoftBodyBusiness.Index (R) (owner (T))) (bankEq : index=bank q p D δ ε slot) :
    NativeCappedObserverAgenda.Open (spec q p D δ ε slot) (L).seeds (fun (_ : Unit) _ => True) (roots) := by
  intro pr book idx _ valid _ enabled good
  let j := pr.job
  let home := j.original.location
  let family := NativeSoftBodyBusiness.atSite home (R) index (owner (T))
  let job := task j pr.listed pr.code.geometry.reserve
  let cached := {j.original with force:=fun _ => pr.force}
  have same : cached=job := by
    have eq : pr.force=fun a => NativeCalibratedWindows.roleForce (geometry q p)
        (NativeCopiedCalibration.upper (NativeGroupedSolve.prepared q p)) a.role := funext pr.force_eq
    simp only [cached,eq,job,NativeCappedMemoryForest.task,NativeClockMemory.attach]
  let slots := NativeColdMount.slots q p D δ ε slot j pr.listed
  let vis : NativeCappedKernel.Visitor H H j.original.tree _ := fun x =>
    NativeCappedIndexedJob.visitor slots home (writer (rows:=(R)) (family:=family x) rfl pr.writer) x
  let key := IndexedRootForest.quoted compare (roots) idx cached book
  let win := ArchiveRoot.extrema cached.handles key
  let s := NativeColdPhysical.mount slots (NativePhysicalCalendar.initial (tree:=j.original.tree) book key win.1)
  let out := NativeCappedKernel.begin slots pr.code.code.leaders vis pr.code.code.program win.1 ⟨win.2,true⟩ s
  have changed : vis=NativeSoftBodyMemory.visitor q p D δ ε slot j pr.listed := by
    subst index
    funext x
    exact congrFun (NativeCappedIndexedJob.visitor_exact slots home (writer (rows:=(R)) (family:=family x) rfl pr.writer)) x
  have prices : key=cached.quote book := IndexedRootForest.quoted_exact compare (roots) idx cached book valid
  have cfg : cached.initial book=job.initial book := by
    unfold NativeRootForest.Job.initial
    rw [show cached.quote book=job.quote book from congrArg (·.quote book) same,
      show cached.opening book=job.opening book from congrArg (·.opening book) same]
    rfl
  have result : out.1=(begin q p D δ ε slot j pr.listed book).1 := by
    dsimp only [out,s,win]
    rw [changed,prices]
    change (NativeCappedKernel.begin _ _ _ _ (cached.opening book) (cached.cap book) (NativeColdPhysical.mount slots (cached.initial book))).1=_
    rw [cfg,show cached.opening book=job.opening book from congrArg (·.opening book) same,
      show cached.cap book=job.cap book from congrArg (·.cap book) same]
    let execute (code : NativeMemoryPhysicalProgram.Program G (NativeCappedMemory.anchors q p D) j.original.tree) :=
      let attached := task j pr.listed code.geometry.reserve
      (NativeCappedKernel.begin slots code.code.leaders (NativeSoftBodyMemory.visitor q p D δ ε slot j pr.listed)
        code.code.program (attached.opening book) (attached.cap book) (NativeColdPhysical.mount slots (attached.initial book))).1
    exact congrArg execute pr.code_eq
  let e : E := ⟨j,pr.listed,book,out.1,result,j.named ▸ enabled,good.1,good.2⟩
  exact ⟨e,(),rfl,rfl,e.segment.1,trivial,e.records.1.sound,e.effects.reads.1⟩

def run (compare : DecidableLE ℝ) :
    NativeCappedRootAgenda.Result (spec q p D δ ε slot) (L).seeds (L).jobs (GraphForest.initial (A:=H) (L).source) := by
  let book := GraphForest.initial (A:=H) (L).source
  let prepared := NativeCappedMemoryForest.jobs q p D δ ε slot
  let index := NativeArchiveIndex.empty D.count (extent)
  let bodies := bank q p D δ ε slot
  let out := NativeCappedObserverAgenda.run (spec q p D δ ε slot) (L).seeds (fun (_ : Unit) _ => True) (roots) compare
    (openRoot q p D δ ε slot compare bodies rfl) prepared book index ()
    ⟨NativeArchiveIndex.empty_agrees _,fun _ no => by cases no⟩ trivial (fun _ no => by cases no)
    ⟨PhysicalBusiness.initial_sound _ _ _ (L).source rfl,(fun _ no => by cases no),(fun _ no => by cases no),(fun _ no => by cases no)⟩
  exact NativeCappedMemoryForest.jobs_exact q p D δ ε slot ▸ out

end UndirectedSSSP.NativeSoftBodyIndexedRoots
