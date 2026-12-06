import NativePreparedQuotedRouting
import NativeSoftBodyClosure
import NativePreparedQuotedCalendar
import NativePreparedQuotedObservations
import NativePreparedQuotedSelection

/-! Correctness with independently prepared certified root itineraries.

 Protected scalar-free paths are discharged on the real body-aware
forest. Payments and completion are required precisely at observations
of the same soft body as the path seed. -/
noncomputable section
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 2100000
namespace UndirectedSSSP.NativePreparedQuotedPassiveRun
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest Handle capacity)
open NativePhysicalCalendar (Sample)
open NativeCappedShape (Own)
open NativeCopiedRows (Copy)
open ClosedPhysicalRoot (Book)
open NativeSoftBodyMemory (owner bank visitor begin)
variable {n m : Nat} {source : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es source}
variable (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (cfg : NativePreparedQuotedLayout.Configuration q p D)
variable (routing : NativePreparedQuotedRouting.Family q p D cfg)
local notation "G" => OriginalRows.graph (HardeningPipeline.edges q.numerical)
local notation "T" => NativeRoles.table (geometry q p)
local notation "H" => Handle q D
local notation "L" => NativePreparedQuotedLayout.raw q p D cfg
local notation "rows" => NativeCopiedReceipts.compiled (L)
local notation "J" => NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count


local notation "roots" => NativeCopiedForest.rootTable (L).source (L).placement

open NativePreparedQuotedEntries (Entry)
open NativePreparedQuotedAgenda (run spec)
local notation "E" => Entry q p D cfg routing


open NativePassiveReceipts (Program)
open RawRetirement (Protected)
variable {q p D cfg routing}

def Observes (body : Fin (geometry q p).bodyCount) {t} (x : Sample H H t) :=
  (geometry q p).owner.get x.handle.site=some body

variable (selected : Program (NativeCopiedReceipts.compiled (NativePreparedQuotedLayout.raw q p D cfg)) q.source)
variable (body : Fin (geometry q p).bodyCount)
variable (locality : NativeSoftBodyClosure.Local (owner:=NativeSoftBodyMemory.owner (NativeRoles.table (geometry q p))) selected body)

include locality in
theorem entry (e : E) (before : selected.Good e.before.physical)
    (paid : ∀x∈e.samples,Observes (q:=q) (p:=p) body x → selected.Paid e.job.original.location x) :
    selected.Good e.after.physical ∧ ∀x∈e.samples,Observes (q:=q) (p:=p) body x → selected.Complete e.job.original.location x := by
  let j := e.job
  let loc := NativePreparedQuotedService.location q p D cfg (routing j e.listed) j e.listed
  let family := NativeSoftBodyBusiness.atSite loc (rows) (NativePreparedQuotedLayout.bank q p D cfg) (owner (T))
  let slots := NativePreparedQuotedLayout.slots q p D cfg j e.listed
  let code := NativePreparedQuotedService.compile q p D cfg (routing j e.listed) j e.listed
  let job := NativePreparedQuotedCalendar.job q p D cfg (routing j e.listed) j e.listed
  let start := NativeColdPhysical.mount slots (job.initial e.before)
  let P_ := fun (b : Book H H) (xs : List (Sample H H job.tree)) (_ : H→Bool) =>
    (∀x∈xs,Observes (q:=q) (p:=p) body x → selected.Paid loc x) →
      selected.Good b.physical ∧ ∀x∈xs,Observes (q:=q) (p:=p) body x → selected.Complete loc x
  have adjust : ∀a,Monotone (loc.ports.adjust a) := by
    have listed : j∈(L).jobs := e.listed
    obtain ⟨i,_,found⟩ := List.mem_filterMap.mp listed
    obtain ⟨sites,has,eq⟩ := (NativeFiberJobs.shape ..).mp found
    change ∀a,Monotone (j.original.location.ports.adjust a)
    rw [eq];exact fun a => NativeCopiedRows.adjust_order _ _ a
  have commits : NativeCappedObservedTransactions.Commits loc family P_ := by
    intro site a named cuts z st _ old fire out charged
    let f := fire
    let obs := NativePassiveReceipts.snapshot loc (family site) site a cuts f st
    have tape : out.samples=obs::st.samples := rfl
    rw [tape] at charged
    have prior := old (fun x mem => charged x (List.mem_cons_of_mem _ mem))
    have same : (owner (T)) a=some body ↔ Observes (q:=q) (p:=p) body obs := by
      simp only [NativeSoftBodyMemory.owner,NativeRoles.table_read,Observes,obs,NativePassiveReceipts.snapshot]
    have done_ := NativeSoftBodyClosure.callback (NativePreparedQuotedLayout.bank q p D cfg) selected body locality loc (owner (T)) adjust
      site a named cuts f st prior.1 (fun own => charged obs List.mem_cons_self (same.mp own))
    refine ⟨done_.1,?_⟩
    intro x mem owned
    rw [tape] at mem
    rcases List.mem_cons.mp mem with rfl|previous
    · exact done_.2 (same.mpr owned)
    · exact prior.2 _ previous owned
  have init : NativeCappedObservedTransactions.holds P_ start := fun _ => ⟨before,fun _ h => by cases h⟩
  have ran := NativeCappedObservedTransactions.run slots code.leaders loc family P_ commits _ code.program
    ⟨none,.root (job.opening e.before) (job.cap e.before)⟩ ⟨id,id⟩ (NativeColdProgram.fresh code.depth code.program (job.opening e.before)) start init
  let fit := NativePreparedQuotedService.payment q p D cfg (routing j e.listed) j e.listed
  let out := (NativePreparedQuotedService.execute q p D cfg (routing j e.listed) j e.listed e.before).1
  have charged : ∀x∈out.samples,Observes (q:=q) (p:=p) body x → selected.Paid loc x := by
    intro x hx owned
    have mem : NativeRetimeProjection.sample fit x∈e.samples := by
      change _∈e.state.samples
      rw [e.executed]
      exact (NativeRetimeProjection.member fit out _).mpr ⟨x,hx,rfl⟩
    have old := paid _ mem owned
    exact ⟨old.entry,old.predecessors⟩
  have good := ran charged
  constructor
  · change selected.Good e.state.store.machine.body.physical
    rw [e.executed]
    exact good.1
  · intro x hx owned
    change x∈e.state.samples at hx
    rw [e.executed] at hx
    obtain ⟨y,hy,rfl⟩ := (NativeRetimeProjection.member fit out x).mp hx
    exact good.2 y hy owned

include locality in
theorem forest {js : List (J)} {start last : Book H H} {log : List (E)}
    (tr : NativeCappedRootAgenda.Trace (spec q p D cfg routing) (L).seeds js start log last) (before : selected.Good start.physical)
    (paid : ∀e∈log,∀x∈e.samples,Observes (q:=q) (p:=p) body x → selected.Paid e.job.original.location x) :
    selected.Good last.physical ∧ ∀e∈log,∀x∈e.samples,Observes (q:=q) (p:=p) body x → selected.Complete e.job.original.location x := by
  induction tr with
  | nil => exact ⟨before,fun _ h => by cases h⟩
  | skip _ _ _ ih => exact ih before paid
  | step e next ih =>
    have first := entry selected body locality e before (paid _ List.mem_cons_self)
    have tail := ih first.1 (fun x hx => paid x (List.mem_cons_of_mem _ hx))
    exact ⟨tail.1,fun x hx => (List.mem_cons.mp hx).elim (fun same => same ▸ first.2) (tail.2 _)⟩

theorem local_seed (t : H) (declared : t∈(rows).tickets) (body : Fin (geometry q p).bodyCount)
    (belongs : (geometry q p).owner.get t.site=some body) :
    NativeSoftBodyClosure.Local (owner:=owner (T)) (NativePreparedQuotedSelection.closure q p D cfg t declared) body := by
  intro x chain
  induction chain with
  | entry same => change _=t at same;rw [same];simpa only [NativeSoftBodyMemory.owner,NativeRoles.table_read] using belongs
  | step path edge ih =>
    cases edge with
    | edge row ok =>
      obtain ⟨j,tail,head⟩ := ok.body
      change (owner (T)) row.tail=some body at ih
      simp only [NativeSoftBodyMemory.owner,NativeRoles.table_read] at ih ⊢
      rw [ih] at tail
      exact head.trans tail.symm

end UndirectedSSSP.NativePreparedQuotedPassiveRun
