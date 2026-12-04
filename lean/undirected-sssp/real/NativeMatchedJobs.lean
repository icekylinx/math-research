import NativeMatchedCallbacks
import NativeRootForest

/-! The matched-group runner attached to each real Section 9 job starts with
that job's actual physical bank. Its frame schedule is the one selected by
its entry book. Activation and successful callback counts are read from the
same forest that performs graph business. -/

noncomputable section
namespace UndirectedSSSP.NativeMatchedJobs

open scoped NNReal
open NativeRootForest (Job Executed)
open IndexedPassiveRetirement (Addressing)
open ClosedPhysicalRoot (Book)
open PhysicalBusiness (GraphRows)
open OriginalOutput (Graph)
open HandledHeap (Site)
open NativeMatchedCallbacks (State)
open NativeCutTable (Face)
open NativeClockLCA (size)

local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

variable {A T V Id : Type*} {n : Nat} [DecidableEq A] [DecidableEq T]
variable {g : Graph V ℝ≥0 Id} {point : T → V}

def target (job : Job A T) (addr : Addressing T n) (i : Site n) : MarkTree.Site job.tree :=
  job.location.address (job.location.ports.ticket (addr.decode i))

/-- A padded direct-address array may decode unused slots to a real ticket.
Only that ticket's own slot can perform its initial registration. -/
def price (compare : DecidableLE ℝ) (job : Job A T) (addr : Addressing T n) (book : Book A T)
    (i : Site n) : Option ℝ :=
  let x := addr.decode i
  if addr.slot x=i then
    (NativePassiveDeltas.pendingEntry compare job.location.ports book.physical.bank (fun _ => (0 : Fin 1))
      (fun _ => NativeSchedule.lowerCut (job.opening book)) x).map Prod.snd
  else none

omit [DecidableEq A] [DecidableEq T] in
theorem price_slot (compare : DecidableLE ℝ) (job : Job A T) (addr : Addressing T n) (book : Book A T) (x : T) :
    price compare job addr book (addr.slot x) =
      (NativePassiveDeltas.pendingEntry compare job.location.ports book.physical.bank (fun _ => (0 : Fin 1))
        (fun _ => NativeSchedule.lowerCut (job.opening book)) x).map Prod.snd := by simp [price,addr.decode_slot]

def frameBuffer (job : Job A T) (book : Book A T) : Array Face :=
  Array.replicate (size job.tree) ⟨job.cap book,NativeSchedule.lowerCut (job.opening book),job.opening book⟩

def run (compare : DecidableLE ℝ) (rows : GraphRows g point) (addr : Addressing T n) (job : Job A T)
    (book : Book A T) : NativeFrameFold.Result (NativePhysicalCalendar.State A T job.tree) (State n (size job.tree)) :=
  let idx := NativeCutPatches.index job.tree
  let c := NativeMatchedCallbacks.prepare compare idx (target job addr)
  let initial := NativeMatchedCallbacks.start idx (target job addr) c (size job.tree)
  let plan := NativePhysicalCalendar.compile job.location rows (job.layout book) (job.opening book) (job.cap book)
    (job.window_bounds book)
  NativeMatchedCallbacks.evaluate c plan idx (frameBuffer job book) book.next (job.initial book)
    (NativeMatchedCallbacks.seed initial (price compare job addr book))

/-- The registered runner executes the original job's business, including its
book-dependent choices. Its light group probes are generated internally. -/
theorem exact (compare : DecidableLE ℝ) (rows : GraphRows g point) (addr : Addressing T n) (job : Job A T)
    (book : Book A T) :
    let done_ := run compare rows addr job book
    let physical := job.run rows book
    done_.state=physical.result.1 ∧ done_.count=physical.readings.length ∧
      done_.acc.probes≤physical.readings.length*(NativePassiveDeltas.leaves job.tree).log2 := by
  let idx := NativeCutPatches.index job.tree
  let c := NativeMatchedCallbacks.prepare compare idx (target job addr)
  let base := NativeMatchedCallbacks.start idx (target job addr) c (size job.tree)
  let initial := NativeMatchedCallbacks.seed base (price compare job addr book)
  let plan := NativePhysicalCalendar.compile job.location rows (job.layout book) (job.opening book) (job.cap book)
    (job.window_bounds book)
  let native := NativeCutPatches.run plan idx book.next (job.initial book)
  have aligned := NativeCutPatches.run_exact plan idx book.next (job.initial book)
  change (native.1,native.2.map NativeCutPatches.Visit.reading)=(job.run rows book).result at aligned
  have state := congrArg Prod.fst aligned
  have count := congrArg (fun z => List.length z.2) aligned
  change (native.2.map NativeCutPatches.Visit.reading).length=(job.run rows book).readings.length at count
  rw [List.length_map] at count
  have h := NativeMatchedCallbacks.probes compare idx (target job addr) plan (frameBuffer job book)
    (by simp [frameBuffer]) book.next (job.initial book) initial
  change (run compare rows addr job book).state=native.1 ∧ (run compare rows addr job book).count=native.2.length ∧
    (run compare rows addr job book).acc.probes≤initial.probes+native.2.length*(NativePassiveDeltas.leaves job.tree).log2 at h
  have empty : initial.probes=0 := NativeMatchedCallbacks.seed_probes ..
  rw [empty,Nat.zero_add,count] at h
  exact ⟨h.1.trans state,h.2⟩

end UndirectedSSSP.NativeMatchedJobs
