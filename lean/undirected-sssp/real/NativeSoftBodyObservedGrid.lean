import NativeSoftBodyGridCalls

/-! Lift the calendar boundary evidence from a selected child to its
parent. The direct physical route can cross any number of shared-scale
wrappers while introducing just one independent packet. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyObservedGrid
open NativeSoftBodyPacketAtlas (Row)
open NativeSoftBodyPacketLifetime (stamp)
open NativeSoftBodyPacketAncestry (signs)
open NativeSoftBodyClockTrail (Trail)
open NativeSoftBodyScopedBoundary (Source)
open NativeSoftBodyGridMemo (Edge)
open NativeSoftBodyFusedProgram (Bridge)
open NativeClockMachine (Frame Parent Memo)
open NativeColdGeometry (Tree View)
open NativeSchedule (Reading Contains lowerCut)
open NativeCuts (Cut)
open NativeAlignment (OnGrid)
open MarkTree (Site)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

structure Seen (lookup : Nat → Option Row) (base : Option Row) (id : Nat) (v : View A tag t)
    (lo : ℝ) (hi : Cut ℝ) (r : Reading t) : Prop where
  during : Contains lo hi r.event.key
  live : (signs v r.address).2=true
  trail : Trail lookup r.event.key base (signs v r.address).1
  low : ∀pair∈(signs v r.address).1,id≤pair.1
  cuts : ∀y,Source lookup (signs v r.address).1 (signs v y).1 lo hi (r.cut y)

def lift (f : Frame w) (route : NativeColdTerminal.Route w t u) (r : Reading u) : Reading t :=
  ⟨r.event,NativeCappedShape.embed route r.address,NativeCappedRouteCuts.lift f route r.cut⟩

theorem lifted (f : Frame w) (route : NativeColdTerminal.Route w t u) (r : NativeCutPatches.Visit u) :
    (NativeSoftBodyWarmTimeline.lift (NativeCappedPatchedPaths.down f route (NativeCappedPatchedPaths.origin t)) r).reading=lift f route r.reading := by
  let p : NativeClockPhysical.Path t t := ⟨id,id⟩
  have equal := NativeSoftBodyTimelineReceipts.lifted route f p r
  change _=(⟨r.event,(NativeColdTerminal.descend f route p).embed r.path.site,(NativeColdTerminal.descend f route p).lift r.path.cuts⟩ : Reading t) at equal
  rw [NativeCappedShape.embedded,NativeCappedRouteCuts.lifted] at equal
  exact equal

theorem combine {id parent : Nat} {v : View A ctx t} {head : NativeColdFrontier.Head A u} {route : NativeColdTerminal.Route w t u}
    (bridge : Bridge v head route id parent) (top : ∀x : Site t,(id,w)∈(signs v x).1) (later : id<head.id)
    (f : Frame w) {m : Memo} (stored : lookup id=some (w,stamp m)) (link : Edge base w (stamp m))
    (on : OnGrid m.origin w f.nominal) (cap : f.cap=m.cap) {r : Reading u}
    (inner : Seen lookup (lookup id) head.id (head.view (p:=some w)) f.slice.lower f.slice.rightCut r) :
    Seen lookup base id v f.lo f.hi (lift f route r) := by
  have within := (NativeLocalCursor.cell_exact f.active f.nominal f.lo f.hi r.event.key).mp inner.during
  have positive : m.origin≤f.nominal := by
    obtain ⟨j,eq⟩ := on
    rw [eq];exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) f.positive.le)
  have path := bridge.ancestry r.address
  refine ⟨⟨within.2.2.1,within.2.2.2.1⟩,?_,?_,?_,NativeSoftBodyScopedBoundary.lift bridge top f r.address r.cut inner.cuts stored on cap⟩
  · change (signs v (NativeCappedShape.embed route r.address)).2=true
    rw [path];exact inner.live
  · change Trail lookup r.event.key base (signs v (NativeCappedShape.embed route r.address)).1
    rw [path]
    exact .cons stored link (positive.trans within.1) (within.2.2.2.2.trans cap.le)
      (fun z h => later.trans_le (inner.low z h)) (stored ▸ inner.trail)
  · change ∀pair∈(signs v (NativeCappedShape.embed route r.address)).1,id≤pair.1
    rw [path];intro pair known
    rcases List.mem_cons.mp known with rfl|rest
    · exact le_rfl
    · exact later.le.trans (inner.low _ rest)

private theorem advanced (w : ℝ) (pos : 0<w) (p : Parent tag) (m : Memo) (d e : Nat) (f : Frame w)
    (mem : f∈(NativeClockMachine.advance w pos p m d e).frames) : f.lo=p.lo ∧ f.hi=p.hi := by
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp mem
  exact ⟨rfl,rfl⟩

theorem frame (w : ℝ) (pos : 0<w) (span : ℝ) (p : Parent tag) (old : Option Memo) (quote_ : Unit → Option ℝ)
    (f : Frame w) (hit : f∈(NativeClockMachine.enter w pos span p old quote_).frames) : f.lo=p.lo ∧ f.hi=p.hi := by
  cases old with
  | some m => exact advanced w pos p m _ _ f hit
  | none =>
    cases val : quote_ () with
    | none => simp [NativeClockMachine.enter,val] at hit
    | some z =>
      by_cases inside : p.lo≤z ∧ p.hi.Admits z
      · simp only [NativeClockMachine.enter,val,ite_eq_left inside] at hit
        exact advanced w pos p _ _ _ f hit
      · simp [NativeClockMachine.enter,val,inside] at hit

end UndirectedSSSP.NativeSoftBodyObservedGrid
