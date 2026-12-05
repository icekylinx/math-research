import NativeSoftBodyExpiryKeys
import NativeSoftBodyExpiryCoverage
import NativeSoftBodyMatchedDonor

/-! Resolve an expired fixed-cut donor of the physical callback at live
raw prices. Notifications read the retained indexed store; the physical
ready predicate applies the ticket's own price adjustment and tagged cut. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyExpiryGate
open scoped NNReal
open IndexedPassiveRetirement (Addressing Storage TicketOrder)
open NativeSoftBodyExpiryKeys (Quoted Sources)
open NativeSoftBodyLiveTransfer (Offer)
open NativePhysicalCalendar (Sample cutsFor)
open NativeCuts (Cut)
open ClosedPhysicalRoot (Ports)
open MarkTree (Site)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

variable {A T : Type} [DecidableEq T] (addr : Addressing T n) (ports : Ports A T)

def quotes (inbox : NativeSoftBodyPending.Bank n b) (body : Fin b) (s : Storage n ℝ≥0)
    (test : Fin n → ℝ → Bool) : List (Offer n) :=
  (NativeSoftBodyNotifications.flush inbox body s).1.map fun e =>
    ⟨e.1,ports.adjust (addr.decode e.1) e.2,test⟩

def Witnessed (s : Storage n ℝ≥0) (xs : List (Offer n)) : Prop :=
  ∀x v,(x,v)∈NativeSoftBodyLiveTransfer.raw xs → Quoted ports addr s x v

theorem observed (inbox : NativeSoftBodyPending.Bank n b) (body : Fin b) (s : Storage n ℝ≥0)
    (test : Fin n → ℝ → Bool) : Witnessed addr ports s (quotes addr ports inbox body s test) := by
  intro x v present
  obtain ⟨entry,listed,eq⟩ := List.mem_map.mp present
  obtain ⟨⟨i,z⟩,read,rfl⟩ := List.mem_map.mp listed
  have same : i=x := congrArg Prod.fst eq
  subst x
  have value : ports.adjust (addr.decode i) z=v := congrArg Prod.snd eq
  subst v
  exact NativeSoftBodyExpiryKeys.read ports addr _ _ _
    ((NativeSoftBodyNotifications.price inbox body s i z).mp read).2

theorem append {a b : List (Offer n)} {s : Storage n ℝ≥0}
    (left : Witnessed addr ports s a) (right : Witnessed addr ports s b) : Witnessed addr ports s (a++b) := by
  intro x v h
  change (x,v)∈(a++b).map _ at h
  rw [List.map_append] at h
  exact (List.mem_append.mp h).elim (left x v) (right x v)

theorem carry (mono : ∀t,Monotone (ports.adjust t)) {a b : Storage n ℝ≥0}
    (step : NativeSoftBodyExpiryWrites.Bounds addr a b) {xs : List (Offer n)}
    (past : Witnessed addr ports a xs) : Witnessed addr ports b xs :=
  fun x v h => NativeSoftBodyExpiryKeys.carried ports addr mono step (past x v h)

variable {full : MarkTree.Tree ℝ} (loc : NativePhysicalCalendar.Addressing A T full)

def event (a : Sample A T full) : RawRetirement.Event T ℝ≥0 :=
  ⟨[],ClosedPhysicalRoot.gate loc.ports (cutsFor loc a.reading.cut) a.reading.event⟩

inductive Ended (a : Sample A T full) : Cut ℝ → Site full → Prop where
  | frame {sub : MarkTree.Tree ℝ} {w : ℝ} {tag : Option ℝ}
      (path : NativeClockPhysical.Path full sub) (mono : NativeCappedCutSpans.OrderedPath path)
      (win : NativeClockMachine.Parent tag) (f next : NativeClockMachine.Frame w)
      (fs : List (NativeClockMachine.Frame w)) (ordered : NativeClockMachine.Ordered win (f::fs))
      (seen : next∈fs) (inside : NativeCappedCutSpans.Window path next.slice.lower next.slice.rightCut a)
      (x : Site sub) : Ended a f.slice.rightCut (path.embed x)
  | child {V I : Type} {G : OriginalOutput.Graph V ℝ≥0 I} {pts : NativeClockGaps.Anchors A V}
      {sub : MarkTree.Tree ℝ} {h k : Nat}
      (slots : NativeColdOffers.Handles A h) (leaders : Array (NativeSplitBlocks.Index h))
      (g : NativeColdProgram.Group G pts h (NativeColdProgram.Program G pts h k) sub) (name : Site sub→Option A)
      (roster : NativeCappedShape.Roster slots leaders g name) (layout : NativeCappedTemporalLayout.GroupData slots g name)
      (path : NativeClockPhysical.Path full sub) (mono : NativeCappedCutSpans.OrderedPath path) (f : NativeClockMachine.Frame g.width)
      (i j : Fin (g.count+1)) (next : NativeCappedFenceSweep.Following (g.directory.bounds.get i) (g.directory.bounds.get j))
      (during : NativeCappedCutFrames.During g path f j a) (x : Site (g.target i)) :
      Ended a f.slice.rightCut (path.embed (NativeCappedShape.embed (g.route i) x))

theorem passed {a : Sample A T full} {cap : Cut ℝ} {site : Site full} (ended : Ended a cap site) :
    cap.Included (a.reading.cut site) := by
  cases ended with
  | frame path mono win f next fs ordered seen inside x =>
    exact NativeSoftBodyExpiryCuts.laterFrame path mono win f fs ordered seen inside x
  | child slots leaders g name roster layout path mono f i j next during x =>
    rw [NativeSoftBodyExpiryCuts.laterChild slots leaders g name roster layout path mono f i j next during x]
    exact Cut.inc_refl _

def retired (s : NativeSoftBodyFusedDonor.State n m) (i : Fin m) (cap : Cut ℝ)
    (region : NativeOwnerLedger.Interval) (ready : Fin n→ℝ→Bool) (xs : List (Offer n)) :=
  let pending := NativeSoftBodyMatchedDonor.receive (NativeSoftBodyLiveTransfer.target s.world i region)
    (NativeSoftBodyMatchedDonor.open_ s i cap region ready) xs
  (NativeSoftBodyOpenOccurrence.expire pending.donor.local_).released

theorem pending (a : Sample A T full) (s : NativeSoftBodyFusedDonor.State n m) (valid : NativeBodyDonors.Good s.world)
    (store : Storage n ℝ≥0) (original : Sources (Quoted loc.ports addr store) s.world.donors)
    (i : Fin m) (cap : Cut ℝ) (region : NativeOwnerLedger.Interval) (ready : Fin n→ℝ→Bool)
    (xs : List (Offer n)) (offers : Witnessed addr loc.ports store xs)
    (t : T) (hit : addr.slot t∈retired s i cap region ready xs)
    (home : loc.ports.ticketRoot t≤loc.ports.root)
    (ended : Ended a cap (loc.address (loc.ports.ticket t)))
    (live : (store.view addr).done t=none) :
    ∃z,NativeSoftBodyHeapClosure.price addr (RawRetirement.InCut (event loc a)) store t=some z := by
  classical
  unfold retired at hit
  rw [NativeSoftBodyMatchedDonor.received] at hit
  obtain ⟨v,record,inside⟩ := NativeSoftBodyExpiryDonors.live s.world valid i cap region ready xs (addr.slot t) hit
  have witnessed : Quoted loc.ports addr store (addr.slot t) v :=
    record.elim (original i _ _) (offers _ _)
  obtain ⟨z,stored,lower⟩ := witnessed t rfl
  refine ⟨z,RawRetirement.eligible_some.mpr ⟨live,stored,?_⟩⟩
  change ClosedPhysicalRoot.gate loc.ports (cutsFor loc a.reading.cut) a.reading.event t z=true
  unfold ClosedPhysicalRoot.gate
  apply decide_eq_true
  rcases lt_or_eq_of_le home with before|same
  · exact .inl before
  · exact .inr ⟨same,passed ended (cap.downward lower inside)⟩

end UndirectedSSSP.NativeSoftBodyExpiryGate
