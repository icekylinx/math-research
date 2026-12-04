import NativeCappedKeyDrops
import NativeCalendarCoverage
import NativeCappedKernel

/-! Per-handle pending lower bounds for actual scalar callbacks and for the
ordinary and forced adjacent-range offers. An administrative offer can only
touch a child anchor, and has the nominal right endpoint as its floor. -/

noncomputable section
namespace UndirectedSSSP.NativeCappedFrontierFloor

open scoped NNReal
open NativeColdPhysical (State physical)
open NativeColdOffers (Handles Store)
open NativeColdPivot (Directory Pivot)
open NativeClockMachine (Frame Parent)
open NativeGapRelease (Children)
open NativeClockGaps (Anchors)
open NativeColdIntervals (Range)
open NativeSplitBlocks (Index)
open NativePhysicalCalendar (Addressing)
open NativeCuts (Cut)
open MarkTree (Site)
open OriginalOutput (Graph)
variable {A T V I : Type} {G : Graph V ℝ≥0 I} {pts : Anchors A V}

def Above (a : A) (z : ℝ) (s : State A T g h) : Prop :=
  s.store.machine.finished a=false → z≤s.store.machine.key a

theorem delivered [DecidableEq A] (a : A) (z : ℝ) (os : List (WindowExhaustion.Offer A)) (m : WindowExhaustion.Machine A B)
    (old : z≤m.key a) (paid : ∀o∈os,o.destination=a → z≤o.nativeFloor) :
    z≤(os.foldl WindowExhaustion.update m).key a := by
  induction os generalizing m with
  | nil => exact old
  | cons o os ih =>
    apply ih _ _ (fun p found => paid p (List.mem_cons_of_mem _ found))
    by_cases hit : a=o.destination
    · simp only [WindowExhaustion.update,hit,ite_true]
      exact le_min (hit ▸ old) ((paid o List.mem_cons_self hit.symm).trans ((le_max_left ..).trans (le_max_right ..)))
    · simpa [WindowExhaustion.update,hit] using old

variable [DecidableEq A] (slots : Handles A h)

theorem callback [DecidableEq T] {point : T → V} (loc : Addressing A T g) (rows : PhysicalBusiness.GraphRows G point)
    (a : A) (z : ℝ) (x : Site g) (b : A) (cuts : Site g → Cut ℝ) (fire : ProxyCalendar.Fire) (s : State A T g h)
    (old : Above a z s) (bound : z≤(cuts (loc.address a)).endpoint) :
    Above a z (NativeColdPhysical.callback slots loc rows x b cuts fire s) := by
  let res := ClosedPhysicalRoot.work loc.ports rows (NativePhysicalCalendar.cutsFor loc cuts) b fire.key s.store.machine.body
  let warm := {s.store.machine with body:=res.1,finished:=fun u => u==b || s.store.machine.finished u}
  have eq := congrArg NativePhysicalCalendar.State.machine (NativeCappedKeyDrops.callback slots loc rows x b cuts fire s)
  change (NativeColdPhysical.callback slots loc rows x b cuts fire s).store.machine=res.2.foldl WindowExhaustion.update warm at eq
  unfold Above
  rw [eq,(ClosedPhysicalRoot.delivered res.2 warm).2]
  intro live
  apply delivered a z _ _
  · exact old (Bool.or_eq_false_iff.mp live).2
  · intro o present target
    rw [NativeCalendarCoverage.committed_floors loc rows b fire.key cuts _ o present,target]
    exact bound

def Respects (address : A → Site g) (visit : NativeCappedKernel.Visitor A T g h) : Prop :=
  ∀a z x {tag} (p : Parent tag) cuts s,Above a z s → z≤(cuts (address a)).endpoint → Above a z (visit x p cuts s).1

theorem physical [DecidableEq T] {point : T → V} (loc : Addressing A T g) (rows : PhysicalBusiness.GraphRows G point) :
    Respects loc.address (NativeCappedKernel.callback slots loc rows) := by
  intro a z x tag p cuts s old bound
  unfold NativeCappedKernel.callback NativeColdObservation.visit
  cases named : loc.handle x with
  | none => exact old
  | some b =>
    dsimp only
    split
    · exact old
    · cases NativeColdObservation.selected p (s.store.machine.key b) with
      | none => exact old
      | some key => exact callback slots loc rows a z x b cuts _ s old bound

variable (c : Children G pts m) (d : Directory h m) (f : Frame w) (a : A) (z : ℝ)

def Paid : Prop := ∀i,c.anchor.get i=a → z≤f.nominal+w

theorem opened (tags : Vector Bool (m+1)) (s : State A T g h) (p : Pivot A h m) (old : Above a z s) (paid : Paid c f a z) :
    Above a z (NativeColdPivot.openChild slots c d f tags s p).physical := by
  let part := NativeColdIntervals.isolate s.store (d.bounds.get p.index)
  let os := NativeColdPhysical.messages c f tags p.index p.key
  have isolated (r : Range h) : (NativeColdIntervals.isolate s.store r).machine=s.store.machine := by
    cases next : NativeSplitBlocks.next r.last <;> simp [NativeColdIntervals.isolate,next,NativeColdOffers.partition]
  have eq := (NativeCappedKeyDrops.applyOffers slots part os).trans (congrArg (os.foldl WindowExhaustion.update) (isolated _))
  unfold Above
  change (os.foldl (NativeColdOffers.deliver slots) part).machine.finished a=false →
    z≤(os.foldl (NativeColdOffers.deliver slots) part).machine.key a
  rw [eq,(ClosedPhysicalRoot.delivered os s.store.machine).2]
  intro live
  apply delivered a z os s.store.machine (old live)
  intro o present target
  obtain ⟨req,_,rfl⟩ := List.mem_map.mp present
  exact paid req.target target

theorem normal (r : Range h) (tags : Vector Bool (m+1)) (s : State A T g h) (old : Above a z s) (paid : Paid c f a z) :
    Above a z (NativeColdPivot.step slots c d f r tags s).physical := by
  let got := NativeSplitBank.query 3 h s.store.bank r.first r.last
  cases choice : NativeColdPivot.pick slots d f r tags s got.state with
  | none =>
    simp only [NativeColdPivot.step,show NativeColdPivot.pick slots d f r tags s (NativeSplitBank.query 3 h s.store.bank r.first r.last).state=none from choice]
    exact old
  | some p =>
    simp only [NativeColdPivot.step,show NativeColdPivot.pick slots d f r tags s (NativeSplitBank.query 3 h s.store.bank r.first r.last).state=some p from choice]
    exact opened slots c d f a z tags _ _ old paid

theorem step (leaders : Array (Index h)) (r : Range h) (tags : Vector Bool (m+1)) (s : State A T g h) (old : Above a z s) (paid : Paid c f a z) :
    Above a z (NativeColdForce.step slots leaders c d f r tags s).physical := by
  have first := normal slots c d f a z r tags s old paid
  cases selected : (NativeColdPivot.step slots c d f r tags s).pivot with
  | some p =>
    simp only [NativeColdForce.step,selected];exact first
  | none =>
    simp only [NativeColdForce.step,selected]
    split
    · cases NativeColdForce.next slots leaders d f r tags s with
      | none => exact first
      | some p => exact opened slots c d f a z tags _ _ first paid
    · exact first

end UndirectedSSSP.NativeCappedFrontierFloor
