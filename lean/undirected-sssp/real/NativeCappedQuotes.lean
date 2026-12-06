import NativeCappedReach
import NativeColdReadback

/-! A split's actual administrative messages remain genuine scalar
upper bounds. The proof follows the source child's physical access
route and the precise consecutive gap named in that emitted request.
It preserves the original typed price book and all handle key bounds. -/

noncomputable section
namespace UndirectedSSSP.NativeCappedQuotes

open scoped NNReal
open NativeClockGaps (Anchors Leg)
open NativeGapRelease (Children)
open NativeColdOffers (Handles Store Synced)
open NativeColdPhysical (State physical)
open NativeColdIntervals (Range Includes)
open NativeColdPivot (Directory Pivot)
open NativeClockMachine (Frame)
open NativeSplitBlocks (Index)
open NativeSplitScopes (Span)
open NativeSplitInvariant (Correct)
open NativePhysicalCalendar (Addressing)
open OriginalOutput (Graph IsDistance)
open RoleBaselines (Model)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

variable {A T V I : Type} [DecidableEq A] [DecidableEq T] {G : Graph V ℝ≥0 I} {pts : Anchors A V}
variable (slots : Handles A h) (c : Children G pts m) (d : Directory h m)

structure Access : Prop where
  routes : ∀x a i,slots.names.get x=some a → NativeColdPivot.child d x=some i →
    ∃road : Leg G pts a (c.anchor.get i),road.cost≤c.reserve.get i
  bounds : ∀x a i,slots.names.get x=some a → NativeColdPivot.child d x=some i → Includes (d.bounds.get i) x

omit [DecidableEq A] [DecidableEq T] in
theorem baseline (src : V) (dist : V → ℝ≥0) (metric : ∀v,IsDistance G src v (dist v))
    (access : Access slots c d) (p : Pivot A h m) (named : slots.names.get p.leaf=some p.handle)
    (located : NativeColdPivot.child d p.leaf=some p.index) (prior : pts.time dist p.handle≤p.key)
    (q : NativeGapRelease.Send c p.index) : pts.time dist (c.anchor.get q.target)≤p.key+c.reserve.get p.index+q.gap.cost := by
  obtain ⟨road,cheap⟩ := access.routes p.leaf p.handle p.index named located
  exact (q.gap.transport src dist metric).trans (add_le_add
    ((road.transport src dist metric).trans (add_le_add prior cheap)) le_rfl)

omit [DecidableEq A] [DecidableEq T] in
theorem messages (src : V) (dist : V → ℝ≥0) (metric : ∀v,IsDistance G src v (dist v))
    (access : Access slots c d) (p : Pivot A h m) (named : slots.names.get p.leaf=some p.handle)
    (located : NativeColdPivot.child d p.leaf=some p.index) (prior : pts.time dist p.handle≤p.key)
    {w : ℝ} (f : Frame w) (tags : Vector Bool (m+1)) (o : WindowExhaustion.Offer A)
    (sent : o∈NativeColdPhysical.messages c f tags p.index p.key) :
    ∃i,o.destination=c.anchor.get i ∧ pts.time dist o.destination≤o.candidate := by
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp sent
  exact ⟨q.target,rfl,baseline slots c d src dist metric access p named located prior q⟩

omit [DecidableEq A] in
private theorem isolate_machine (s : Store A B h) (r : Range h) :
    (NativeColdIntervals.isolate s r).machine=s.machine := by
  cases after_ : NativeSplitBlocks.next r.last <;> simp [NativeColdIntervals.isolate,after_,NativeColdOffers.partition]

variable {point : T → V} (loc : Addressing A T g) (prices : Model V) (src : V)

omit [DecidableEq T] in
theorem opened (metric : ∀v,IsDistance G src v (prices.distance v)) (access : Access slots c d)
    (target : ∀i,prices.baseline (loc.ports.template (c.anchor.get i)).address=pts.time prices.distance (c.anchor.get i))
    (p : Pivot A h m) (named : slots.names.get p.leaf=some p.handle) (located : NativeColdPivot.child d p.leaf=some p.index)
    (early : pts.time prices.distance p.handle≤p.key) {w : ℝ} (f : Frame w) (tags : Vector Bool (m+1))
    (s : State A T g h) {mask} (sync : Synced slots s.store) (ok : Correct 3 h s.store.bank mask)
    (old : NativeRolePrices.Priced (g:=G) (src:=src) (point:=point) prices loc (physical s)) :
    NativeRolePrices.Priced (g:=G) (src:=src) (point:=point) prices loc
      (physical (NativeColdPivot.openChild slots c d f tags s p).physical) := by
  let part := NativeColdIntervals.isolate s.store (d.bounds.get p.index)
  let cut := {s with store:=part}
  have was : cut.store.machine=s.store.machine := isolate_machine s.store (d.bounds.get p.index)
  obtain ⟨retained,bound⟩ := NativeColdIntervals.actual sync ok (d.bounds.get p.index)
  let out := NativeColdPhysical.release slots c f tags p.index p.key cut
  let os := NativeColdPhysical.messages c f tags p.index p.key
  have changed : out.store.machine=os.foldl WindowExhaustion.update cut.store.machine :=
    (NativeColdPhysical.registered slots c f tags p.index p.key cut retained bound).1
  have real : ∀o∈os,prices.baseline (loc.ports.template o.destination).address≤o.candidate := by
    intro o sent
    obtain ⟨i,at_,safe⟩ := messages slots c d src prices.distance metric access p named located early f tags o sent
    rw [at_,target];rwa [at_] at safe
  constructor
  · change NativePrices.BookOK prices G src point out.store.machine.body
    rw [changed,(ClosedPhysicalRoot.delivered os cut.store.machine).1,was]
    exact old.1
  · intro a
    change prices.baseline (loc.ports.template a).address≤out.store.machine.key a
    rw [changed,was]
    exact NativePrices.apply_offers prices loc.ports (.leaf a) s.store.machine (fun b _ => old.2 b) os real a rfl

omit [DecidableEq T] in
theorem first (s : State A T g h) (sync : Synced slots s.store)
    (r : Range h) (f : Frame w) (tags : Vector Bool (m+1))
    (leaders : Array (Index h)) (regular : NativeCappedReach.Lower slots pts prices.distance s)
    (access : Access slots c d) (cap : ∀i,NativeCappedReach.Covers slots (d.bounds.get i) pts prices.distance f.cap)
    {p : Pivot A h m} (chosen : (NativeColdForce.step slots leaders c d f r tags s).pivot=some p) :
    slots.names.get p.leaf=some p.handle ∧ NativeColdPivot.child d p.leaf=some p.index ∧ pts.time prices.distance p.handle≤p.key := by
  rw [NativeColdForce.chosen] at chosen
  cases outcome : (NativeColdPivot.step slots c d f r tags s).pivot with
  | some q =>
    have same : q=p := Option.some.inj (by simpa [outcome] using chosen)
    subst q
    rw [NativeColdOrder.selected] at outcome
    let got := (NativeSplitBank.query 3 h s.store.bank r.first r.last).state
    obtain ⟨leaf,named,key,_,_,location,_,_⟩ := NativeColdPivot.found slots d f r tags s got outcome
    have value := NativeColdReadback.synced sync r.first r.last
    change NativeColdOffers.raw s.store.machine.key (slots.names.get got.1)=got.2 at value
    rw [←leaf,named,key] at value
    exact ⟨named,location,(regular _ _ named).trans_eq (WithTop.coe_inj.mp value)⟩
  | none =>
    cases close_ : NativeColdForce.finalCell f with
    | false => simp [outcome,close_] at chosen
    | true =>
      have actual : NativeColdForce.next slots leaders d f r tags s=some p := by simpa [outcome,close_] using chosen
      obtain ⟨key,named,cached,_,_,_⟩ := NativeColdForce.offered slots leaders d f r tags s actual
      exact ⟨named,cached,key ▸ cap p.index p.handle ⟨p.leaf,access.bounds _ _ _ named cached,named⟩⟩

end UndirectedSSSP.NativeCappedQuotes
