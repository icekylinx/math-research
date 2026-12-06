import NativeCappedWaitingFrame

/-! Telescope the actual failed-probe counter over one physical
invocation. A saved interval uses its permanent local cap at both
ends. The arithmetic pays only actual roots, residuals and visited
frames. A later unaligned resumption may start at the last nominal
coordinate and is intentionally represented by a distinct interval. -/

noncomputable section
set_option maxHeartbeats 2600000
namespace UndirectedSSSP.NativeCappedWaitingLedger

open scoped NNReal
open NativeColdIntervals (Range)
open NativeColdOrder (Acc Item Service)
open NativeColdPhysical (State)
open NativeColdOffers (Handles)
open NativeColdPivot (Directory)
open NativeClockMachine (Frame)
open NativeGapRelease (Children bank)
open NativeClockGaps (Anchors)
open NativeCappedWaitingPotential (atCap total)
open NativeCappedWaitingScan (Drop)
open NativeCappedFenceSweep (Bank Needs)
open NativeCappedSpatial (MemoOK)
open NativeCappedContacts (Chain)
open NativeCappedProbeLedger (Observation advance ledger)
open NativeColdProgram (Loop fee)
open NativeSplitBlocks (Index)
open OriginalOutput (Graph)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
variable {A T V I M : Type} [DecidableEq A] {G : Graph V ℝ≥0 I} {pts : Anchors A V} {zone : Range h}
variable (bands : NativeColdBands.Children zone m) (c : Children G pts m) (w : ℝ)
variable (slots : Handles A h) (leaders : Array (Index h)) (d : Directory h m)
variable (owns : Fin (m+1) → A → Prop) (named : ∀i,owns i (c.anchor.get i))
variable (need : Needs h m M) (valid : ℝ → MemoOK A M m) (visits : (f : Frame w) → Service A T full h m M)
variable (P : State A T full h → Prop) (free : ∀s n,P s → P (fee s n))
variable (drops : ∀f i memo s,Drop s ((visits f).visit i memo s).1)

def rent (cap t : ℝ) (s : Loop A T full h m M) :=
  total bands c (fun a => min (s.physical.store.machine.key a) cap) w t s.items+bank c w s.opened

omit [DecidableEq A] in
theorem later (cap t u : ℝ) (le : t≤u) (s : Loop A T full h m M) : rent bands c w cap u s≤rent bands c w cap t s :=
  add_le_add_left (NativeCappedWaitingPotential.mono bands c (fun _ => le_rfl) le s.items) _

include free drops named in
theorem ledger_bound (fs : List (Frame w)) (lo hi : ℝ) (chain : Chain lo hi (fs.map Frame.slice))
    (laws : ∀f∈fs,NativeCappedFrontierFrame.Laws bands slots leaders c d f owns need (valid f.slice.lower)
      (valid f.slice.rightCut.endpoint) (visits f) P)
    (cap origin stop : ℝ) (past : origin≤stop) (fixed : ∀f∈fs,f.cap=cap) (start : ∀f∈fs,origin≤f.nominal)
    (finish : ∀f∈fs,f.nominal+w≤stop) (order : fs.Pairwise (fun a b => a.nominal+w≤b.nominal))
    (s : Observation A T M full h m) (mask : Index h → Prop) (bank_ : Bank slots s.current.physical mask)
    (fences : NativeCappedFenceFrames.Ready d need zone s.current.items mask)
    (stock : NativeCappedCheckpoint.Stored bands owns (valid lo) s.current.opened s.current.items s.current.physical.store.machine.finished)
    (clock : NativeCappedFrontierFrames.All owns lo s.current.physical) (old : P s.current.physical)
    (opened : ∀a,s.current.physical.store.machine.reached a≤lo) :
    let out := ledger slots leaders c d visits fs s
    (out.counts.surviving:ℝ)*w+rent bands c w cap stop out.current≤
      (s.counts.surviving:ℝ)*w+rent bands c w cap origin s.current := by
  induction fs generalizing lo origin s mask with
  | nil => exact add_le_add_right (later bands c w cap origin stop past s.current) _
  | cons f fs ih =>
    cases chain with
    | cons _ tail =>
      let next := advance slots leaders c d visits s f
      let o := NativeCappedSweep.frame (NativeColdForce.step slots leaders c d f) d (visits f) s.current.items s.current.opened s.current.physical
      have law := laws f List.mem_cons_self
      have base : f.slice.lower≤f.nominal+w := by
        have h := NativeCappedBandFrontier.payment f law.scan.inside 0 (0 : Fin (m+1))
        simpa only [NativeCappedBandFrontier.boundary,Nat.not_lt_zero,ite_false] using h
      have charge := NativeCappedWaitingFrame.frame bands c f slots leaders d (visits f) (drops f) owns named need _ _ P law
        s.current mask bank_ fences stock clock old (fun x => (opened _).trans base)
      have identity : f.cap=cap := fixed f List.mem_cons_self
      have one : (NativeCappedProbeCounts.cold o.2:ℝ)*w+rent bands c w cap (f.nominal+w) next.current≤rent bands c w cap f.nominal s.current := by
        rw [←identity]
        change _+(total bands c (atCap f o.1.state) w (f.nominal+w) o.2+bank c w o.1.opened)≤_
        rw [←add_assoc];exact charge
      have clocked := NativeCappedFrontierFrames.frames bands slots leaders c d owns need valid visits P free [f] _ _
        (NativeCappedContacts.Chain.cons f.slice (.nil _)) (fun u seen => by obtain rfl := List.mem_singleton.mp seen;exact law)
        s.current mask bank_ fences stock clock old
      obtain ⟨mask',bank',_,fences'⟩ := NativeCappedFenceFrames.frames slots leaders c d need zone visits [f]
        (fun u seen => by obtain rfl := List.mem_singleton.mp seen;exact ⟨law.scan.fences,law.fence⟩) s.current mask bank_ fences
      have stock' : NativeCappedCheckpoint.Stored bands owns (valid f.slice.rightCut.endpoint) next.current.opened next.current.items next.current.physical.store.machine.finished := by
        obtain ⟨xs,raw,stored⟩ := stock
        let a : Acc A T full h m M := ⟨s.current.physical,s.current.opened,[],0,0,0,0⟩
        obtain ⟨ys,rows,ok⟩ := NativeCappedFrameState.frame bands slots leaders c d law.scan.indexed f owns _ _
          law.local_ law.scan.local_ (visits f) law.scan.returned law.resume_ xs s.current.opened s.current.physical
          (fun i => (NativeCappedCheckpoint.same owns _ i _ a).mp (stored i))
        rw [←raw] at rows ok
        exact ⟨ys,rows,fun i => (NativeCappedCheckpoint.same owns _ i _ o.1).mpr (ok i)⟩
      have opened' (a : A) : next.current.physical.store.machine.reached a≤f.slice.rightCut.endpoint := by
        apply LE.le.trans _ law.scan.inside
        apply NativeCappedSweep.preserved (NativeColdForce.step slots leaders c d f) d (visits f)
          (fun s => s.store.machine.reached a≤f.slice.lower)
          (fun r bits s h => (congrFun (NativeCappedKeyDrops.step slots c d f leaders r bits s).reached a).le.trans h)
          (fun i memo s h => (congrFun (drops f i memo s).reached a).le.trans h)
          s.current.items (⟨s.current.physical,s.current.opened,[],0,0,0,0⟩ : Acc A T full h m M) (opened a)
      obtain ⟨separate,sorted⟩ := List.pairwise_cons.mp order
      have later_ := ih _ tail (fun g mem => laws g (List.mem_cons_of_mem _ mem)) (f.nominal+w) (finish f List.mem_cons_self)
        (fun g mem => fixed g (List.mem_cons_of_mem _ mem)) separate (fun g mem => finish g (List.mem_cons_of_mem _ mem))
        sorted next mask' bank' fences' stock' clocked.1 clocked.2 opened'
      have counts : next.counts.surviving=s.counts.surviving+NativeCappedProbeCounts.cold o.2 := rfl
      rw [counts,Nat.cast_add,add_mul] at later_
      have init := later bands c w cap origin f.nominal (start f List.mem_cons_self) s.current
      change ((ledger slots leaders c d visits fs next).counts.surviving:ℝ)*w+rent bands c w cap stop (ledger slots leaders c d visits fs next).current≤_
      linarith

end UndirectedSSSP.NativeCappedWaitingLedger
