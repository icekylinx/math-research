import NativeSoftBodyLightTransfer
import NativeSoftBodyGrowingAt

/-! Queue the early and late priced outputs of a native donor. The warm
master chooses the opening cap. Each released key is checked against the
same leaf's finer physical LCA cut before entering a child occurrence. -/

noncomputable section
namespace UndirectedSSSP.NativeSoftBodyLightDonor
open NativeSoftBodyLightTransfer (State Receipt reserve offer)
open NativeSoftBodyGrowingLifecycle (Cursor Valid)
open NativeSoftBodyGrowingAt (frame)
open NativeSoftBodyOnlineOwner (Target)
open NativeSoftBodyFusedOccurrence (At)
open NativeDonorBank (Bin Local)
open NativeCuts (Cut)
open MarkTree (Site)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
variable {g : MarkTree.Tree ℝ} {v : NativeVirtualTree.View g} {p : NativeWarmPaths.Spine v.tree}
variable {physical : NativeColdGeometry.View A none g} (body : Fin n→Option (Fin b)) (compare : DecidableLE ℝ)
variable (src : NativeSoftBodyEulerQueries.Index) (owners : Array Nat) (slots : Vector Nat n) (a : At v p physical)

def send (s : State n m b) (t : Target) (item : Option (Fin n × ℝ)) : State n m b :=
  match item with
  | none => s
  | some (x,z) => offer body s t x z (NativeSoftBodyLiveTransfer.Test.admits compare src slots (frame owners a) x z)

def openBin (s : State n m b) (bin : Bin n ℝ) (cap : Cut ℝ) (region : NativeOwnerLedger.Interval) :=
  let born := reserve s bin.parent region
  let cursor := NativeSoftBodyGrowingLifecycle.start bin (NativeSoftBodyLiveTransfer.rule cap)
  let routed := cursor.session.first.foldl (fun w x =>
    send body compare src owners slots a w born.1 ((bin.donor.key.get x).map fun z=>(x,z))) born.2
  (cursor,born.1,routed)

def lower (t : Target) (s : State n m b) (cursor : Cursor n ℝ) (x : Fin n) (z : ℝ) :=
  let changed := NativeSoftBodyGrowingLifecycle.lower cursor x z
  (changed.state,send body compare src owners slots a s t changed.move)

def arrive (t : Target) (s : State n m b) (cursor : Cursor n ℝ) (x : Fin n) (z : ℝ) :=
  let changed := NativeSoftBodyGrowingLifecycle.arrive cursor x z
  (changed.state,send body compare src owners slots a s t changed.move)

def take (s : State n m b) (id : Nat) : List (Receipt n) × State n m b :=
  match s.waiting[id]? with
  | none => ([],{s with reads:=s.reads+1})
  | some batch => (batch,{s with waiting:=s.waiting.setIfInBounds id [],reads:=s.reads+1})

theorem opened (s : State n m b) (bin : Bin n ℝ) (ok : Local bin) (cap : Cut ℝ) (region : NativeOwnerLedger.Interval) :
    let out := openBin body compare src owners slots a s bin cap region
    Valid bin out.1 ∧ out.2.1.child=s.shared.owners.counts.size ∧
      ∀x∈out.1.session.first,∃z,bin.donor.key.get x=some z ∧ cap.Admits z := by
  have down : HeapThresholdReport.Downward (NativeSoftBodyLiveTransfer.rule cap) := by
    intro u z le yes
    exact (NativeSoftBodyExpiryDonors.admitted cap u).mpr (cap.downward le ((NativeSoftBodyExpiryDonors.admitted cap z).mp yes))
  have hit := HeapDonorOccurrence.start_holds ok.valid ok.cert down bin.count ok.count.le bin.marks ok.free
  refine ⟨NativeSoftBodyGrowingLifecycle.started bin ok _ down,rfl,?_⟩
  intro x seen
  obtain ⟨z,price,gate⟩ := (hit.2.2 x).mp seen
  exact ⟨z,price,(NativeSoftBodyExpiryDonors.admitted cap z).mp gate⟩

theorem lowered (t : Target) (s : State n m b) (cursor : Cursor n ℝ) (bin : Bin n ℝ) (ok : Valid bin cursor)
    (x : Fin n) (z : ℝ) : Valid bin (lower body compare src owners slots a t s cursor x z).1 :=
  NativeSoftBodyGrowingLifecycle.lowered bin cursor ok x z

theorem arrived (t : Target) (s : State n m b) (cursor : Cursor n ℝ) (bin : Bin n ℝ) (ok : Valid bin cursor)
    (x : Fin n) (z : ℝ) (fresh : cursor.session.opened.donor.key.get x=none) :
    Valid bin (arrive body compare src owners slots a t s cursor x z).1 :=
  NativeSoftBodyGrowingLifecycle.arrived bin cursor ok x z fresh

theorem consumed (s : State n m b) (id : Nat) (batch : List (Receipt n)) (stored : s.waiting[id]?=some batch) :
    let next := take s id
    next.1=batch ∧ next.2.waiting[id]?=some [] ∧ (take next.2 id).1=[] ∧ next.2.reads=s.reads+1 ∧
      ∀other,other≠id → next.2.waiting[other]?=s.waiting[other]? := by
  have room : id<s.waiting.size := by
    by_contra outside
    simp [getElem?_neg outside] at stored
  have clear : (s.waiting.setIfInBounds id [])[id]?=some [] := Array.getElem?_setIfInBounds_self_of_lt room
  simp only [take,stored,clear]
  exact ⟨rfl,rfl,rfl,rfl,fun j away=>Array.getElem?_setIfInBounds_ne (by omega)⟩

theorem descends (index : NativeSoftBodyActiveFrames.Source g) (s : State n m b) (t : Target)
    (x : Fin n) (site : Site g) (atSite : slots.get x=NativeClockLCA.offset site) (z : ℝ)
    (below : ¬((NativeCappedPatchedPaths.leaf a.slot.pos a.window.hi).cuts site).Admits z)
    (e : NativeSoftBodyLightDirectory.Edge) (tail : List NativeSoftBodyLightDirectory.Edge)
    (active : (s.shared.owners.routes.get x).ready=false) (owned : (s.shared.owners.routes.get x).owner=t.parent)
    (path : s.paths.get x=e::tail) (actual : (s.shared.owners.routes.get x).remaining=e.region::tail.map (·.region))
    (same : e.region=t.region) (batch : List (Receipt n)) (room : s.waiting[t.child]?=some batch) :
    let out := send body compare index.index (NativeCappedFrameOwners.build physical (NativeCutPatches.index g)) slots a s t (some (x,z))
    out.waiting[t.child]?=some (⟨x,z,e.child,tail.head?.map (·.separator)⟩::batch) ∧
      out.paths.get x=tail ∧ (out.shared.owners.routes.get x).owner=t.child := by
  have gate := NativeSoftBodyGrowingAt.actual index a compare slots x site atSite z
  have denied := Bool.eq_false_iff.mpr (fun yes => below (gate.mp yes))
  simp only [send,denied]
  have routed := NativeSoftBodyLightTransfer.descend body s t x z e tail active owned path actual same batch room
  exact ⟨routed.1,routed.2.1,routed.2.2.2.1⟩

end UndirectedSSSP.NativeSoftBodyLightDonor
