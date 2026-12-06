import NativeCappedMemoryEffects
import NativePatchedForestCost

/-! Lift a physical book transaction invariant through the actual capped
kernel. Each root grows a serial-delimited, correctly routed offer
prefix and extends all three historical ledgers from its entry state. -/

noncomputable section
namespace UndirectedSSSP.NativeCappedBookExecution

open scoped NNReal
open NativeColdPhysical (State)
open NativeColdProgram (Program Window Saved Terminal Loop)
open NativeColdOffers (Handles)
open NativeClockPhysical (Path)
open NativeColdOrder (Service)
open NativeClockMachine (Frame)
open NativeColdPivot (Directory)
open NativeGapRelease (Children)
open NativeClockGaps (Anchors)
open NativeSplitBlocks (Index)
open NativePhysicalCalendar (Addressing)
open ClosedPhysicalRoot (Book)
open OriginalOutput (Graph)
variable {A T V I M : Type} [DecidableEq A] [DecidableEq T] {G : Graph V ℝ≥0 I} {pts : Anchors A V} {point : T → V}
variable (slots : Handles A h) (leaders : Array (Index h)) (loc : Addressing A T full) (rows : PhysicalBusiness.GraphRows G point)
variable (P : Book A T → Prop) (commit : ∀cuts a z book,P book → P (ClosedPhysicalRoot.work loc.ports rows cuts a z book).1)
include commit in
theorem leaf (x : MarkTree.Site full) (p : NativeClockMachine.Parent tag) (cuts : MarkTree.Site full → NativeCuts.Cut ℝ) (s : State A T full h)
    (old : P s.store.machine.body) : P (NativeColdObservation.visit slots loc rows x p cuts s).1.store.machine.body := by
  unfold NativeColdObservation.visit
  cases loc.handle x with
  | none => exact old
  | some a =>
    dsimp only;split
    · exact old
    · cases NativeColdObservation.selected p (s.store.machine.key a) with
      | none => exact old
      | some z =>
        let f := ClosedPhysicalRoot.event loc.ports a z s.store.machine.body.next
        change P (NativeColdPhysical.physical (NativeColdPhysical.callback slots loc rows x a cuts f s)).book
        rw [NativeCappedKeyDrops.callback,NativePhysicalCalendar.act_book];exact commit _ _ _ _ old

omit [DecidableEq T] in
theorem frames (gaps : Children G pts m) (d : Directory h m) (services : (f : Frame w) → Service A T full h m M)
    (visits : ∀f,NativeColdPreserve.Visits (fun s => P s.store.machine.body) (services f)) (fs : List (Frame w))
    (s : Loop A T full h m M) (old : P s.physical.store.machine.body) :
    P (NativeCappedProgram.frames slots leaders gaps d services fs s).physical.store.machine.body := by
  induction fs generalizing s with
  | nil => exact old
  | cons f fs ih =>
    apply ih
    exact NativeCappedSweep.preserved (NativeColdForce.step slots leaders gaps d f) d (services f) (fun s => P s.store.machine.body)
      (fun r tags s prior => (NativeCappedKeyDrops.step slots gaps d f leaders r tags s).book ▸ prior)
      (visits f) s.items ⟨s.physical,s.opened,[],0,0,0,0⟩ old

include commit in
theorem run (k : Nat) {t} (p : Program G pts h k t) (win : Window) (path : Path full t) (mem : Saved k p)
    (s : State A T full h) (old : P s.store.machine.body) :
    P (NativeCappedProgram.run slots leaders loc rows k p win path mem s).1.store.machine.body := by
  have term {t} (p : Terminal t) (win : Window) (path : Path full t) (s : State A T full h) (old : P s.store.machine.body) :
      P (NativeCappedProgram.terminal slots loc rows p win path s).1.store.machine.body := by
    cases p with
    | quiet => exact old
    | leaf => exact leaf slots loc rows P commit _ _ _ _ old
  induction k generalizing t win s with
  | zero => exact term p win path s old
  | succ k ih =>
    cases p with
    | inl p => exact term p win path s old
    | inr g =>
      rw [NativeCappedProgram.run]
      exact frames slots leaders P g.gaps g.directory _ (fun _ _ mem live prior => ih _ _ _ mem.2 live prior) _ _ old

open NativePatchedForest (Segment)
open IndexedRootForest (RegisteredRows Routes)
variable (addressRoot : Vector Nat d) (reg : RegisteredRows addressRoot rows)
include reg in
omit [DecidableEq A] in
theorem transaction (entry before : Book A T) (prior : Segment addressRoot entry before ∧ GraphActivation.RootOrigin loc.ports.root entry before)
    (cuts : A → NativeCuts.Cut ℝ) (a : A) (z : ℝ) :
    let out := (ClosedPhysicalRoot.work loc.ports rows cuts a z before).1
    Segment addressRoot entry out ∧ GraphActivation.RootOrigin loc.ports.root entry out := by
  refine ⟨?_,GraphActivation.commit loc.ports rows cuts a z entry before prior.2⟩
  let fire := ClosedPhysicalRoot.event loc.ports a z before.next
  let snapshot := rows.passive (ClosedPhysicalRoot.gate loc.ports cuts) fire before.physical
  let front := fun y => cuts (loc.ports.destination y)
  let written := (rows.deliver fire front snapshot).2.map (ScalarExecution.Proposal.written fire)
  obtain ⟨list,stored,ordered⟩ := prior.1.appended
  refine ⟨prior.1.monotone.trans (Nat.le_succ _),written++list,?_,?_⟩
  · change written++before.offers=(written++list)++entry.offers
    rw [stored,List.append_assoc]
  · intro o seen
    rcases List.mem_append.mp seen with issued|existing
    · obtain ⟨q,has,rfl⟩ := List.mem_map.mp issued
      exact ⟨prior.1.monotone,Nat.lt_succ_self _,NativePrices.delivery_targets rows fire snapshot front
        (fun target => Routes addressRoot target.address target.root) reg q has⟩
    · obtain ⟨early,late,routed⟩ := ordered o existing
      exact ⟨early,late.trans (Nat.lt_succ_self _),routed⟩

include reg in
theorem begun (j : NativeRootForest.Job A T) (p : Program G pts h k j.tree) (book : Book A T) :
    let s := NativeColdPhysical.mount slots (j.initial book)
    let out := (NativeCappedProgram.begin slots leaders j.location rows p (j.opening book) (j.cap book) s).1.store.machine.body
    Segment addressRoot book out ∧ GraphActivation.RootOrigin j.id book out :=
  run slots leaders j.location rows (fun out => Segment addressRoot book out ∧ GraphActivation.RootOrigin j.id book out)
    (fun cuts a z before prior => transaction j.location rows addressRoot reg book before prior cuts a z)
    _ p _ _ _ _ ⟨Segment.start ..,GraphActivation.Extension.refl _,fun _ old => .inl old⟩

end UndirectedSSSP.NativeCappedBookExecution
