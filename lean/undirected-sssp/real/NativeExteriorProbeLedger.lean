import NativeExteriorCoordinates
import NativeExteriorProbeRent

/-! Telescope the exact cold-range counters along the frames of an
outer-clipped invocation. Each unopened child supplies one width of
reserve to pay for changing the number of cold intervals. -/
noncomputable section
set_option maxHeartbeats 2600000
namespace UndirectedSSSP.NativeExteriorProbeLedger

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


open NativeCappedWaitingLedger (rent)
open NativeExteriorCoordinates (phase finish)

def balance (cap t : ℝ) (s : Loop A T full h m M) :=
  rent bands c w cap t s+(NativeSplitService.free s.opened:ℝ)*w

omit [DecidableEq A] in
theorem later (cap a b : ℝ) (le : a≤b) (s : Loop A T full h m M) :
    balance bands c w cap b s≤balance bands c w cap a s :=
  add_le_add_left (NativeCappedWaitingLedger.later bands c w cap a b le s) _

include free drops named in
theorem actual (outer q : ℝ) (wide : w≤q) (fs : List (Frame w)) (lo hi : ℝ) (chain : Chain lo hi (fs.map Frame.slice))
    (laws : ∀f∈fs,NativeCappedFrontierFrame.Laws bands slots leaders c d f owns need (valid f.slice.lower)
      (valid f.slice.rightCut.endpoint) (visits f) P)
    (cap origin stop : ℝ) (past : origin≤stop) (fixed : ∀f∈fs,f.cap=cap)
    (admitted : ∀f∈fs,f.hi.Admits (max f.nominal f.lo))
    (start : ∀f∈fs,origin≤phase w outer q f.lo f.nominal)
    (end_ : ∀f∈fs,finish outer q f≤stop) (order : fs.Pairwise (fun a b => a.nominal+w≤b.nominal))
    (s : Observation A T M full h m) (mask : Index h → Prop) (bank_ : Bank slots s.current.physical mask)
    (fences : NativeCappedFenceFrames.Ready d need zone s.current.items mask)
    (stock : NativeCappedCheckpoint.Stored bands owns (valid lo) s.current.opened s.current.items s.current.physical.store.machine.finished)
    (clock : NativeCappedFrontierFrames.All owns lo s.current.physical) (old : P s.current.physical)
    (opened : ∀a,s.current.physical.store.machine.reached a≤lo) :
    let out := ledger slots leaders c d visits fs s
    (out.counts.surviving:ℝ)*(w/2)+balance bands c w cap stop out.current≤
      (s.counts.surviving:ℝ)*(w/2)+balance bands c w cap origin s.current := by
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

      have limits := NativeExteriorCoordinates.window outer q f wide (admitted f List.mem_cons_self)
      have charge := NativeExteriorProbeRent.actual bands c f slots leaders d (visits f) (drops f) owns named need _ _ P law
        s.current mask bank_ fences stock clock old (fun x => (opened _).trans base) _ _ limits.1 limits.2.1 limits.2.2
      have paid := (NativeCappedProbeCounts.actual d (visits f) slots leaders c f s.current.items s.current.opened s.current.physical).2
      change o.1.starts+NativeSplitService.free o.1.opened=NativeSplitService.free s.current.opened at paid
      have relation : (o.1.starts:ℝ)+(NativeSplitService.free o.1.opened:ℝ)=(NativeSplitService.free s.current.opened:ℝ) := by exact_mod_cast paid
      have one : (NativeCappedProbeCounts.cold o.2:ℝ)*(w/2)+balance bands c w cap (finish outer q f) next.current ≤
          balance bands c w cap (phase w outer q f.lo f.nominal) s.current := by
        rw [←fixed f List.mem_cons_self]
        change (NativeCappedProbeCounts.cold o.2:ℝ)*(w/2)+(rent bands c w f.cap (finish outer q f) next.current+
          (NativeSplitService.free o.1.opened:ℝ)*w)≤rent bands c w f.cap (phase w outer q f.lo f.nominal) s.current+_
        change (NativeCappedProbeCounts.cold o.2:ℝ)*(w/2)+rent bands c w f.cap (finish outer q f) next.current≤
          rent bands c w f.cap (phase w outer q f.lo f.nominal) s.current+(o.1.starts:ℝ)*w at charge
        linarith [congrArg (fun x : ℝ => x*w) relation]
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

      have rest (u) (mem : u∈fs) : u∈f::fs := List.mem_cons_of_mem _ mem
      have after_ := ih _ tail (fun u mem => laws u (rest u mem)) (finish outer q f) (end_ f List.mem_cons_self)
        (fun u mem => fixed u (rest u mem)) (fun u mem => admitted u (rest u mem))
        (fun u mem => NativeExteriorCoordinates.successive (separate u mem))
        (fun u mem => end_ u (rest u mem)) sorted next mask' bank' fences' stock' clocked.1 clocked.2 opened'
      have counts : next.counts.surviving=s.counts.surviving+NativeCappedProbeCounts.cold o.2 := rfl
      rw [counts,Nat.cast_add,add_mul] at after_
      have init := later bands c w cap origin _ (start f List.mem_cons_self) s.current
      change ((ledger slots leaders c d visits fs next).counts.surviving:ℝ)*(w/2)+balance bands c w cap stop (ledger slots leaders c d visits fs next).current≤_
      linarith

end UndirectedSSSP.NativeExteriorProbeLedger
