import NativeCappedRootAgenda
import NativeCappedMemoryEntry
import NativeCappedMemoryChronology

/-! Link the numbered memory roots to the online capped priority
interpreter. Every returned entry keeps its literal physical state,
and its separate retained storage is ready for the next root. -/
noncomputable section
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 3000000
namespace UndirectedSSSP.NativeCappedPriorityEntry
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters)
open NativeMemoryJobs (Forest Handle capacity)
open NativeCopiedRows (Copy)
open NativeCappedMemoryForest (Entry Prepared task)
open IndexedPassiveRetirement (Storage TicketOrder)
open ClosedPhysicalRoot (Book)
variable {n m : Nat} {source : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es source}
variable (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (δ ε : ℝ) (slot : Fin (capacity q D))
local notation "H" => Handle q D
local notation "L" => NativeMemoryRegistration.raw q p D δ ε slot
local notation "R" => NativeCopiedReceipts.compiled L
local notation "G" => OriginalRows.graph (HardeningPipeline.edges q.numerical)
local notation "extent" => 8*q.addresses.size*(2*capacity q D)
local notation "roots" => NativeCopiedForest.rootTable (L).source (L).placement
local notation "addr" => NativeCopiedForest.addressing (L).source
local notation "E" => Entry q p D δ ε slot
local notation "Pr" => Prepared q p D δ ε slot
local notation "program" => NativeMemoryPhysicalProgram.compile q p D δ ε slot

def spec : NativeCappedRootAgenda.Spec H H (Pr) (NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count) (E) D.count :=
  ⟨(·.job),(·.root),(·.job),(·.before),(·.after),fun book => PhysicalBusiness.Sound G q.source Copy.site book.physical ∧ DirectReceipts.History R book⟩

structure Shared where
  raw : TicketOrder H
  raw_eq : raw.entries.toList=(R).tickets

def shared : Shared q p D δ ε slot :=
  ⟨IndexedPassiveRetirement.ticketOrder addr (R).tickets,List.toList_toArray⟩

def setup (table : Shared q p D δ ε slot) (j : Pr) :
    NativePatchedCallback.Setup j.job.original.location R (extent) :=
  let base := NativePatchedCallback.setup j.job.original.location R (addr)
  {base with raw:=table.raw,raw_exact:=table.raw_eq}

theorem span (j : Pr) (book : Book H H) :
    let job := task q p D δ ε slot j.job j.listed j.code.geometry.reserve
    NativeCappedCutSpans.Span (NativeCappedCutSpans.Window ⟨id,id⟩ (job.opening book) (job.cap book)) []
      (NativeCappedProgram.begin (NativeColdMount.slots q p D δ ε slot j.job j.listed) j.code.code.leaders job.location R
        j.code.code.program (job.opening book) (job.cap book) (NativeColdPhysical.mount (NativeColdMount.slots q p D δ ε slot j.job j.listed) (job.initial book))).1.samples := by
  dsimp only
  rw [j.code_eq]
  exact NativeCappedMemoryChronology.spans q p D δ ε slot j.job j.listed book

def openRoot (compare : DecidableLE ℝ) (table : Shared q p D δ ε slot) :
    NativeCappedRootAgenda.Open (spec q p D δ ε slot) (L).seeds (roots) (addr) := by
  intro j book index store valid bank active good
  let slots := NativeColdMount.slots q p D δ ε slot j.job j.listed
  let attached := task q p D δ ε slot j.job j.listed j.code.geometry.reserve
  let cached := {j.job.original with force:=fun _ => j.force}
  let cfg := setup q p D δ ε slot table j
  let actual := NativeCappedPriorityJob.indexed slots j.code.code.leaders compare cached cfg j.writer (roots) j.code.code.program book store index
  have prices : cached=attached := by
    have eq : j.force=fun a => NativeCalibratedWindows.roleForce (NativeGroupedSolve.geometry q p) (NativeCopiedCalibration.upper (NativeGroupedSolve.prepared q p)) a.role := funext j.force_eq
    simp only [cached,eq,attached,task,NativeClockMemory.attach]
  have opening := congrArg (fun x => x.opening book) prices
  have cap := congrArg (fun x => x.cap book) prices
  have initial : cached.initial book=attached.initial book := by
    unfold NativeRootForest.Job.initial
    rw [show cached.quote book=attached.quote book from congrArg (·.quote book) prices,opening]
    rfl
  have ord := span q p D δ ε slot j book
  have ordered : NativeCappedCutSpans.Span (NativeCappedCutSpans.Window ⟨id,id⟩ (cached.opening book) (cached.cap book)) []
      (NativeCappedProgram.begin slots j.code.code.leaders cached.location R j.code.code.program (cached.opening book)
        (cached.cap book) (NativeColdPhysical.mount slots (cached.initial book))).1.samples := by
    rw [opening,cap,initial];exact ord
  have corr := NativeCappedPriorityJob.indexed_exact slots j.code.code.leaders compare cached cfg j.writer (roots)
    j.code.code.program book store index valid bank ordered
  have equal := congrArg Prod.fst corr.1
  change actual.1.1=(NativeCappedProgram.begin slots j.code.code.leaders cached.location R j.code.code.program (cached.opening book)
    (cached.cap book) (NativeColdPhysical.mount slots (cached.initial book))).1 at equal
  rw [opening,cap,initial] at equal
  change actual.1.1=(NativeMemoryPhysicalProgram.execute q p D δ ε slot j.job j.listed j.code book).1 at equal
  let e : E := ⟨j.job,j.listed,book,actual.1.1,equal.trans (congrArg (fun code =>
    (NativeMemoryPhysicalProgram.execute q p D δ ε slot j.job j.listed code book).1) j.code_eq),
    j.job.named ▸ active,good.1,good.2⟩
  exact ⟨e,actual.2,rfl,rfl,e.segment.1,corr.2,e.archive.1.sound,e.history⟩

end UndirectedSSSP.NativeCappedPriorityEntry
