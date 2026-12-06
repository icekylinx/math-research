import NativeCappedBookExecution

/-! Boot each capped root using its direct-address minimum table.
Execute the numbered physical writer buckets inside each real
callback. The split bank receives the same list of local decreases,
and the resulting full state equals the literal capped interpreter. -/

noncomputable section
namespace UndirectedSSSP.NativeCappedIndexedJob
open scoped NNReal
open MarkTree (Site)
open NativeCuts (Cut)
open NativeColdProgram (Program)
open NativeColdPhysical (State)
open NativeColdOffers (Handles)
open NativeSplitBlocks (Index)
open NativePhysicalCalendar (Addressing)
open NativeClockMachine (Parent)
open NativeClockGaps (Anchors)
open ClosedPhysicalRoot (Book)
open OriginalOutput (Graph)
variable {A T V I : Type} [DecidableEq A] [DecidableEq T] {G : Graph V ℝ≥0 I} {pts : Anchors A V} {point : T → V}
variable (slots : Handles A h) (loc : Addressing A T full) {rows : PhysicalBusiness.GraphRows G point}
variable (dispatch : IndexedNativeCalendar.Dispatch loc.ports rows a r)

def commit (x : Site full) (a : A) (cuts : Site full → Cut ℝ) (z : ℝ) (s : State A T full h) : State A T full h :=
  let transaction := IndexedNativeCalendar.work dispatch (NativePhysicalCalendar.cutsFor loc cuts) a z s.store.machine.body
  let sample := transaction.1.samples.head (by simp [transaction,IndexedNativeCalendar.work])
  let warm := {s.store with machine:={s.store.machine with body:=transaction.1,finished:=fun b => b==a || s.store.machine.finished b}}
  ⟨transaction.2.foldl (NativeColdOffers.deliver slots) warm,⟨a,⟨sample.1,x,cuts⟩,s.store.machine.body.physical,sample.2⟩::s.samples⟩

theorem commit_exact (x : Site full) (a : A) (cuts : Site full → Cut ℝ) (z : ℝ) (s : State A T full h) :
    commit slots loc dispatch x a cuts z s=NativeColdPhysical.callback slots loc rows x a cuts
      (ClosedPhysicalRoot.event loc.ports a z s.store.machine.body.next) s := by
  simp only [commit,IndexedNativeCalendar.work_same,NativeColdPhysical.callback,ClosedPhysicalRoot.event]

def visitor : NativeCappedKernel.Visitor A T full h := fun x _ p cuts s =>
  match loc.handle x with
  | none => (s,none)
  | some handle =>
    if s.store.machine.finished handle then (s,none) else
      match NativeColdObservation.selected p (s.store.machine.key handle) with
      | none => (s,some ())
      | some z => (commit slots loc dispatch x handle cuts z s,none)

theorem visitor_exact : visitor slots loc dispatch=NativeCappedKernel.callback slots loc rows := by
  funext x tag p cuts s
  unfold visitor NativeCappedKernel.callback NativeColdObservation.visit
  cases loc.handle x with
  | none => rfl
  | some a =>
    dsimp only;split
    · rfl
    · cases NativeColdObservation.selected p (s.store.machine.key a) with
      | none => rfl
      | some z => exact congrArg (fun v => (v,none)) (commit_exact ..)

variable (leaders : Array (Index h)) (compare : DecidableLE ℝ) (roots : Vector Nat d)
variable (j : NativeRootForest.Job A T)
variable (writer : IndexedNativeCalendar.Dispatch j.location.ports rows a r)

def run (p : Program G pts h k j.tree) (book : Book A T) (tables : NativeArchiveIndex.Tables rootsCount d) :=
  let key := IndexedRootForest.quoted compare roots tables j book
  let window := ArchiveRoot.extrema j.handles key
  let start := NativeColdPhysical.mount slots (NativePhysicalCalendar.initial (tree:=j.tree) book key window.1)
  NativeCappedKernel.begin slots leaders (visitor slots j.location writer) p window.1 ⟨window.2,true⟩ start

theorem run_exact (p : Program G pts h k j.tree) (book : Book A T) (tables : NativeArchiveIndex.Tables rootsCount d)
    (valid : IndexedRootForest.Valid roots book tables) :
    run slots leaders compare roots j writer p book tables=NativeCappedProgram.begin slots leaders j.location rows p
      (j.opening book) (j.cap book) (NativeColdPhysical.mount slots (j.initial book)) := by
  simp only [run,visitor_exact,IndexedRootForest.quoted_exact compare roots tables j book valid]
  exact NativeCappedKernel.root ..

end UndirectedSSSP.NativeCappedIndexedJob
