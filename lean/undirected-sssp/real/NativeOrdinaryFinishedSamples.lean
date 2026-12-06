import NativeOrdinaryService
import NativeCappedExhaustion

/-! Every actual finished flag names an archived callback, including after
external deposits and across late resumes of the physical program. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryFinishedSamples
open scoped NNReal
open NativeColdPhysical (State)
open NativeColdProgram (Program Terminal Saved Window Loop fee)
open NativeColdOffers (Handles)
open NativeClockMachine (Parent Frame)
open NativeClockPhysical (Path)
open NativeClockGaps (Anchors)
open NativePhysicalCalendar (Addressing Sample)
open NativeColdOrder (Service)
open NativeSplitBlocks (Index)
open OriginalOutput (Graph)
variable {A T V I M : Type} [DecidableEq A] [DecidableEq T] {G : Graph V ℝ≥0 I} {pts : Anchors A V} {point : T→V}
variable (slots : Handles A h) (leaders : Array (Index h)) (loc : Addressing A T g) (rows : PhysicalBusiness.GraphRows G point)
def history (s : State A T g h) := s.samples.map Sample.handle
def Marked (s : State A T g h) := ∀a,s.store.machine.finished a=true → a∈history s

omit [DecidableEq A] [DecidableEq T] in
theorem admin (s t : State A T g h) (samples : t.samples=s.samples) (flags : t.store.machine.finished=s.store.machine.finished) (old : Marked s) : Marked t := by
  simpa only [Marked,history,samples,flags] using old

theorem leaf (x : MarkTree.Site g) (p : Parent tag) (cuts : MarkTree.Site g→NativeCuts.Cut ℝ) (s : State A T g h) (old : Marked s) :
    Marked (NativeColdObservation.visit slots loc rows x p cuts s).1 := by
  unfold NativeColdObservation.visit
  cases loc.handle x with
  | none => exact old
  | some a =>
    dsimp only
    split
    · exact old
    · rename_i fresh
      cases chosen : NativeColdObservation.selected p (s.store.machine.key a) with
      | none => exact old
      | some z =>
        let fire := ClosedPhysicalRoot.event loc.ports a z s.store.machine.body.next
        let out := NativeColdPhysical.callback slots loc rows x a cuts fire s
        have changes := NativeCappedLeafEffects.callback slots loc rows x a cuts fire s
        change out.store.machine.finished=_ at changes
        have next : history out=a::history s := rfl
        change Marked out
        intro b flag
        rw [changes] at flag
        rw [next,List.mem_cons]
        by_cases eq : b=a
        · exact .inl eq
        · exact .inr (old b (by simpa [beq_false_of_ne eq] using flag))

omit [DecidableEq T] in
theorem sweep (gaps : NativeGapRelease.Children G pts m) (d : NativeColdPivot.Directory h m) (services : (f : Frame w) → Service A T g h m M)
    (visits : ∀f, NativeColdPreserve.Visits Marked (services f)) (fs : List (Frame w)) (s : Loop A T g h m M) (old : Marked s.physical) :
    Marked (NativeCappedProgram.frames slots leaders gaps d services fs s).physical := by
  induction fs generalizing s with
  | nil => exact old
  | cons f fs ih =>
    apply ih
    apply NativeCappedSweep.preserved (NativeColdForce.step slots leaders gaps d f) d (services f) Marked _ (visits f) s.items ⟨s.physical,s.opened,[],0,0,0,0⟩ old
    intro r tags live prior
    exact admin _ _ (NativeCappedKeyDrops.step slots gaps d f leaders r tags live).samples (NativeCappedMarks.actual slots gaps d f leaders r tags live).1 prior

theorem run (k : Nat) {t} (p : Program G pts h k t) (win : Window) (path : Path g t) (mem : Saved k p) (s : State A T g h) (old : Marked s) :
    Marked (NativeCappedProgram.run slots leaders loc rows k p win path mem s).1 := by
  have term {u} (a : Terminal u) (win : Window) (path : Path g u) (s : State A T g h) (prior : Marked s) :
      Marked (NativeCappedProgram.terminal slots loc rows a win path s).1 := by
    cases a with
    | quiet => exact prior
    | leaf => exact leaf slots loc rows _ _ _ _ prior
  induction k generalizing t win s with
  | zero => exact term p win path s old
  | succ k ih =>
    cases p with
    | inl a => exact term a win path s old
    | inr g =>
      rw [NativeCappedProgram.run]
      exact sweep slots leaders g.gaps g.directory _ (fun _ _ mem state prior => ih _ _ _ mem.2 state prior) _ _ old

end UndirectedSSSP.NativeOrdinaryFinishedSamples

namespace UndirectedSSSP.NativeOrdinaryFinishedSamples
open scoped NNReal
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeOrdinaryAddresses (mark)
open NativeOrdinaryService (Seed Ready Session offer)
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option pp.maxSteps 2400
variable {n m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es))
  (s : Fin n) (j C : Nat) (pos : 0<C) (q : ℝ≥0) (qp : 0<q)
  (light : NativeOrdinarySpanningHeader.Spans es q)

local notation "K" => (NativeBareComponents.partition (NativeSubatomZeroNames.graph es conn s j) (NativeSubatomZeroNames.zero es conn s j)).1
local notation "pts" => NativeSubatomPositiveRoutes.anchors es conn s j
local notation "wires" => NativeSubatomBusinessRows.wires es conn s j
local notation "graph" => OriginalSSSP.Graph es
local notation "tree" => NativeClippedDiscovery.tree es q conn s j C pos qp
local notation "all" => NativeClippedDiscovery.complete es q conn s j C pos qp
local notation "clock" => (tree).erase mark
local notation "names" => some ∘ (tree).name mark
local notation "slots" => NativeOrdinaryAddresses.slots tree all
local notation "size" => NativeOrdinaryAddresses.h K
local notation "address" => NativeOrdinaryAddresses.address tree all
local notation "start" => NativeSubatomBusinessRows.handle es conn s j (LocalCopies.native s .inward)
local notation "root" => fun _ : Fin K => (0:Nat)
local notation "port" => NativeOrdinaryWriters.ports root 0 start
local notation "location" => (⟨port,names,address⟩ : NativePhysicalCalendar.Addressing (Fin K) (Fin K) clock)


local notation "code" => NativeOrdinaryService.compile es conn s j C pos q qp light
local notation "session" => Session es conn s j C pos q qp light
local notation "concrete" => NativeOrdinaryWriters.writers graph (pts).site wires root
local notation "origin" => (⟨id,id⟩ : NativeClockPhysical.Path clock clock)

variable {k h : Nat} {tree_ : MarkTree.Tree ℝ}

theorem offered (tape : NativeColdOffers.Handles (Fin k) h) (s : NativeColdPhysical.State (Fin k) (Fin k) tree_ h) (z : Seed k) :
    (offer tape s z).store.machine.finished=s.store.machine.finished := by
  simp only [offer,NativeColdOffers.machine,WindowExhaustion.update]

theorem fed (tape : NativeColdOffers.Handles (Fin k) h) (s : NativeColdPhysical.State (Fin k) (Fin k) tree_ h) (zs : List (Seed k)) :
    let out := zs.foldl (offer tape) s
    out.samples=s.samples ∧ out.store.machine.finished=s.store.machine.finished := by
  induction zs generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons z zs ih =>
    have yes := ih (offer tape s z)
    exact ⟨yes.1,yes.2.trans (offered tape s z)⟩

theorem step (st : session) (f : NativeClockMachine.Frame (q:ℝ)) (xs : List (Seed K))
    (ready : Ready es conn s j C pos q qp light st) (old : Marked st.state) :
    Marked (NativeOrdinaryService.step es conn s j C pos q qp light st f xs).state := by
  let live := xs.foldl (offer slots) st.state
  have ⟨same,flags⟩ := fed slots st.state xs
  have on := admin st.state live same flags old
  have pay := ready.2
  rw [←same] at pay
  unfold NativeOrdinaryService.step NativeOrdinaryService.advance
  split
  · exact on
  next cache _ =>
    let win : NativeColdProgram.Window := ⟨some (q:ℝ),.localCell f⟩
    let job := NativeOrdinaryMeteredJob.action graph (pts).site wires root 0 start names address slots
      (NativeOrdinaryMeteredJob.prepare graph (pts).site wires root 0 start) (code).leaders (code).program win cache live
    change Marked (job.eval st.counts).1.1
    rw [(job.correct st.counts pay trivial).1]
    exact run slots (code).leaders location concrete _ _ _ origin cache live on

theorem historyRows (lo upper : ℝ) (rows : List (NativeClockMachine.Frame (q:ℝ) × List (Seed K))) :
    Marked (NativeOrdinaryService.runRows es conn s j C pos q qp light lo upper rows).state := by
  let tick := fun (st : session) (x : NativeClockMachine.Frame (q:ℝ) × List (Seed K)) =>
    NativeOrdinaryService.step es conn s j C pos q qp light st x.1 x.2
  have loop (st : session) (ok : Ready es conn s j C pos q qp light st) (old : Marked st.state) :
      Marked (rows.foldl tick st).state := by
    induction rows generalizing st with
    | nil => exact old
    | cons row rest ih =>
      exact ih _ (NativeOrdinaryService.step_valid es conn s j C pos q qp light st row.1 row.2 ok)
        (step es conn s j C pos q qp light st row.1 row.2 ok old)
  exact loop _ ⟨⟨List.nodup_nil,fun _ h => by cases h⟩,rfl,rfl⟩ (fun _ h => by cases h)

end UndirectedSSSP.NativeOrdinaryFinishedSamples
