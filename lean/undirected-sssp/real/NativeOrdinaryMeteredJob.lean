import NativeOrdinaryExecutionLedger
import NativeCappedAuxProgram

/-! Thread the two ordinary business counters through the recursive
capped sweep. At a committed leaf the measured row loop supplies the
physical writes and scalar deliveries themselves. The archived samples
characterize the counters in a proof and are never counted by the run. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryMeteredJob
open scoped NNReal
open NativePhysicalCalendar (Addressing Sample)
open NativeColdPhysical (State)
open NativeColdOffers (Handles)
open NativeCappedAuxSweep (Action Context Log issued log)
open OriginalOutput (Graph)
open NativeSubatomBusinessRows (Wire)
open NativeOrdinaryWriters (graph writers ports dispatch)
open NativeOrdinaryExecutionLedger (charge deliver)
open NativeClockGaps (Anchors)
open NativeColdProgram (Program Window Saved)
open NativeCuts (Cut)
open MarkTree (Site)
set_option quotPrecheck false
set_option maxHeartbeats 150000
variable {V I : Type} {k w m h : Nat} {g : MarkTree.Tree ℝ} (G : Graph V ℝ≥0 I)
  (sites : Fin k → V) (rows : Vector (Wire (Fin k) m) w) (root : Fin k → Nat) (active : Nat) (fallback : Fin k)
  (name : Site g → Option (Fin k)) (address : Fin k → Site g)

local notation "port" => ports root active fallback
local notation "loc" => (⟨port,name,address⟩ : Addressing (Fin k) (Fin k) g)
local notation "writer" => dispatch G sites rows root active fallback
local notation "bank" => writers G sites rows root
local notation "measure" => charge G sites rows root active fallback address

structure Counts where
  tests : Nat
  rows : Nat

def Balance (xs : List (Sample (Fin k) (Fin k) g)) (t : Counts) : Prop :=
  t.tests=(xs.map (fun s => (measure s).tests)).sum ∧ t.rows=(xs.map (fun s => (measure s).rows)).sum

def context : Context (Log (Fin k) (Fin k) g) Counts :=
  ⟨fun _ => True,fun st t => Balance G sites rows root active fallback address st.1 t⟩

local notation "ctx" => context G sites rows root active fallback address
variable (slots : Handles (Fin k) h)

/-- The original numbered row list is bucketed once. Each subsequent
leaf reads its vector slot and examines the rows stored at that slot. -/
structure Directory where
  buckets : Vector (List (BusinessIndex.Entry (graph G sites rows) sites)) k
  reads : ∀x,buckets.get x=NativeOrdinaryWriterScans.picked G sites rows root active fallback x

def prepare : Directory G sites rows root active fallback :=
  ⟨(writer).table.physical,fun x => (NativeOrdinaryWriterScans.bucket G sites rows root active fallback x).symm⟩

variable (directory : Directory G sites rows root active fallback)

def deliverAt (a : Fin k) (f : ProxyCalendar.Fire) (old : PhysicalBusiness.Body (Fin k))
    (front : ProxyCalendar.Fire→Cut ℝ) :=
  (directory.buckets.get a).foldl (NativeOrdinaryExecutionLedger.test f old front) ⟨(old,[]),0,0⟩

theorem deliveryAt (a : Fin k) (f : ProxyCalendar.Fire) (old : PhysicalBusiness.Body (Fin k))
    (front : ProxyCalendar.Fire→Cut ℝ) :
    deliverAt G sites rows root active fallback directory a f old front=deliver G sites rows root active fallback a f old front := by
  unfold deliverAt deliver
  rw [directory.reads]

/-- Install the returned direct register and deliver the very same list
of local offers as the indexed callback. The sender has no passive rows. -/
def commit (x : Site g) (a : Fin k) (cuts : Site g → Cut ℝ) (z : ℝ) (s : State (Fin k) (Fin k) g h) (counters : Counts) :=
  let book := s.store.machine.body
  let c := ClosedPhysicalRoot.event port a z book.next
  let snap := book.physical
  let out := deliverAt G sites rows root active fallback directory a c snap (fun f => cuts (address ((port).destination f)))
  let written := out.result.2.map (ScalarExecution.Proposal.written c)
  let localRows := out.result.2.filter (fun e => e.target.root==active)
  let offers := localRows.map (fun e => (⟨(port).destination e.target,e.scalar,e.frontier.endpoint⟩ : WindowExhaustion.Offer (Fin k)))
  let next : ClosedPhysicalRoot.Book (Fin k) (Fin k) :=
    ⟨out.result.1,book.next+1,(a,c)::book.events,written++book.offers,(c,snap)::book.samples⟩
  let warm := {s.store with machine := {s.store.machine with body := next,finished := fun b => b==a || s.store.machine.finished b}}
  let t : State (Fin k) (Fin k) g h :=
    ⟨offers.foldl (NativeColdOffers.deliver slots) warm,⟨a,⟨c,x,cuts⟩,snap,snap⟩::s.samples⟩
  (t,(⟨counters.tests+out.tests,counters.rows+out.rows⟩ : Counts))

theorem exact_commit (x : Site g) (a : Fin k) (cuts : Site g → Cut ℝ) (z : ℝ) (s : State (Fin k) (Fin k) g h) (counters : Counts) :
    (commit G sites rows root active fallback address slots directory x a cuts z s counters).1=
      NativeCappedIndexedJob.commit slots loc writer x a cuts z s := by
  let c := ClosedPhysicalRoot.event port a z s.store.machine.body.next
  have paid := (NativeOrdinaryExecutionLedger.delivery G sites rows root active fallback a c s.store.machine.body.physical
    (fun f => cuts (address ((port).destination f)))).1
  unfold commit
  dsimp only
  rw [deliveryAt,paid]
  rfl

def leafCommit (x : Site g) (a : Fin k) (cuts : Site g → Cut ℝ) (z : ℝ) (s : State (Fin k) (Fin k) g h) :
    Action ctx (log s) log
      (NativeColdPhysical.callback slots loc bank x a cuts (ClosedPhysicalRoot.event port a z s.store.machine.body.next) s) := by
  let f := ClosedPhysicalRoot.event port a z s.store.machine.body.next
  let ref := NativeColdPhysical.callback slots loc bank x a cuts f s
  let entry : Sample (Fin k) (Fin k) g := ⟨a,⟨f,x,cuts⟩,s.store.machine.body.physical,s.store.machine.body.physical⟩
  have entries : ref.samples=entry::s.samples := rfl
  refine ⟨commit G sites rows root active fallback address slots directory x a cuts z s,fun _ => trivial,?_⟩
  intro c prior _
  constructor
  · exact (exact_commit G sites rows root active fallback name address slots directory x a cuts z s c).trans (NativeCappedIndexedJob.commit_exact ..)
  · change Balance G sites rows root active fallback address ref.samples _
    rw [entries]
    change Balance G sites rows root active fallback address s.samples c at prior
    obtain ⟨tests,fee⟩ := prior
    unfold Balance
    dsimp only [commit]
    rw [deliveryAt]
    simp only [List.map_cons,List.sum_cons]
    exact ⟨(Nat.add_comm _ _).trans (congrArg (_+·) tests),(Nat.add_comm _ _).trans (congrArg (_+·) fee)⟩

def leaf : NativeCappedAuxProgram.Leaf slots loc bank ctx := by
  intro b win pos s
  let x := pos.native.embed (.vertex b)
  let cuts := pos.native.lift (fun _ => win.2.hi)
  let body := NativeColdProgram.fee s 1
  change Action ctx (log s) issued (NativeColdObservation.visit slots loc bank x win.2 cuts body)
  unfold NativeColdObservation.visit
  cases (loc).handle x with
  | none => exact NativeCappedAuxSweep.pure issued (body,none)
  | some a =>
    dsimp only
    split
    · exact NativeCappedAuxSweep.pure issued (body,none)
    · cases NativeColdObservation.selected win.2 (body.store.machine.key a) with
      | none => exact NativeCappedAuxSweep.pure issued (body,some ())
      | some z =>
        exact NativeCappedAuxSweep.map (leafCommit G sites rows root active fallback name address slots directory x a cuts z body)
          issued (fun t => (t,none)) (fun _ => rfl)

variable (leaders : Array (NativeSplitBlocks.Index h))
  {pts : Anchors (Fin k) V} (p : Program (graph G sites rows) pts h depth g)

def action (win : Window) (cache : Saved depth p) (s : State (Fin k) (Fin k) g h) :=
  NativeCappedAuxProgram.run slots leaders loc bank (leaf G sites rows root active fallback name address slots directory)
    depth p win (NativeCappedPatchedPaths.origin g) cache s

theorem actual (win : Window) (cache : Saved depth p) (s : State (Fin k) (Fin k) g h) (c : Counts)
    (ready : Balance G sites rows root active fallback address s.samples c) :
    let out := (action G sites rows root active fallback name address slots directory leaders p win cache s).eval c
    out.1=NativeCappedKernel.run slots leaders (NativeCappedIndexedJob.visitor slots loc writer)
      depth p win ⟨id,id⟩ cache s ∧ Balance G sites rows root active fallback address out.1.1.samples out.2 := by
  let job := action G sites rows root active fallback name address slots directory leaders p win cache s
  have good := job.correct c ready trivial
  have actual : (job.eval c).1=NativeCappedProgram.run slots leaders loc bank depth p win ⟨id,id⟩ cache s := good.1
  refine ⟨?_,?_⟩
  · rw [NativeCappedIndexedJob.visitor_exact,NativeCappedKernel.physical]
    exact actual
  · change Balance G sites rows root active fallback address (job.eval c).1.1.samples (job.eval c).2
    rw [actual]
    exact good.2

end UndirectedSSSP.NativeOrdinaryMeteredJob
