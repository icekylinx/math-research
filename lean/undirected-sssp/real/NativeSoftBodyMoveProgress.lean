import NativeSoftBodyGrowingDelivery

/-! The physical price emitted by a subordinate donor is the very same
ticket and value fed to that donor. A newly queued move consumes one
edge of that ticket's stored light prefix. These statements hold for every
bank state and justify unbounded delivery by structural descent. -/

noncomputable section
namespace UndirectedSSSP.NativeSoftBodyMoveProgress
open NativeSoftBodyChildCells (Cell Rack)
open NativeSoftBodyChildInbox (State)
open NativeSoftBodyOnlineOwner (Target)
open NativeSoftBodyGrowingDelivery (Shared)
open NativeSoftBodyLightDirectory (Edge)

private theorem lower (c : NativeSoftBodyGrowingLifecycle.Cursor n ℝ) (x : Fin n) (z : ℝ) :
    (NativeSoftBodyGrowingLifecycle.lower c x z).move=none ∨
      (NativeSoftBodyGrowingLifecycle.lower c x z).move=some (x,z) := by
  change (HeapDonorOccurrence.offer c.session.admit c.session.opened x z).moved=none ∨
    (HeapDonorOccurrence.offer c.session.admit c.session.opened x z).moved=some (x,z)
  unfold HeapDonorOccurrence.offer
  split
  · exact .inl rfl
  · split
    · exact .inl rfl
    · split
      · split
        · exact .inr rfl
        · exact .inl rfl
      · exact .inl rfl

private theorem arrive (c : NativeSoftBodyGrowingLifecycle.Cursor n ℝ) (x : Fin n) (z : ℝ) :
    (NativeSoftBodyGrowingLifecycle.arrive c x z).move=none ∨
      (NativeSoftBodyGrowingLifecycle.arrive c x z).move=some (x,z) := by
  change (NativeSoftBodyGrowingDonor.arrive c.session x z).direct=none ∨
    (NativeSoftBodyGrowingDonor.arrive c.session x z).direct=some (x,z)
  unfold NativeSoftBodyGrowingDonor.arrive
  split
  · exact .inr rfl
  · exact .inl rfl

private theorem feed (c : Cell n) (x : Fin n) (z : ℝ) :
    (NativeSoftBodyChildCells.feed c x z).move=none ∨
      ∃t,(NativeSoftBodyChildCells.feed c x z).move=some (t,x,z) := by
  cases held : c.held with
  | none => cases key : c.base.donor.key.get x <;> exact .inl (by simp [NativeSoftBodyChildCells.feed,held,key])
  | some a =>
    cases key : a.cursor.session.opened.donor.key.get x with
    | none =>
      rcases arrive a.cursor x z with off|on
      · exact .inl (by simp [NativeSoftBodyChildCells.feed,held,key,off])
      · exact .inr ⟨a.target,by simp [NativeSoftBodyChildCells.feed,held,key,on]⟩
    | some v =>
      rcases lower a.cursor x z with off|on
      · exact .inl (by simp [NativeSoftBodyChildCells.feed,held,key,off])
      · exact .inr ⟨a.target,by simp [NativeSoftBodyChildCells.feed,held,key,on]⟩

theorem put (r : Rack n) (id i : Nat) (x : Fin n) (z : ℝ) :
    let out := NativeSoftBodyChildCells.put r id i x z
    out.moves=r.moves ∨ ∃t,out.moves=(t,x,z)::r.moves := by
  have edit (c : Cell n) : (NativeSoftBodyChildCells.feed c x z).move.elim r.moves (fun v=>v::r.moves)=r.moves ∨
      ∃t,(NativeSoftBodyChildCells.feed c x z).move.elim r.moves (fun v=>v::r.moves)=(t,x,z)::r.moves := by
    rcases feed c x z with off|⟨t,on⟩
    · exact .inl (by rw [off];rfl)
    · exact .inr ⟨t,by rw [on];rfl⟩
  unfold NativeSoftBodyChildCells.put
  dsimp only
  split
  · exact .inl rfl
  · split
    · exact edit _
    · exact .inl rfl
  · split
    · exact .inl rfl
    · exact edit _

def Progress (s out : State n) (x : Fin n) (z : ℝ) :=
  out.rack.moves=s.rack.moves ∨ ∃e tail t,s.paths.get x=e::tail ∧ out.paths.get x=tail ∧ out.rack.moves=(t,x,z)::s.rack.moves

theorem placed (s : State n) (t : Target) (x : Fin n) (z : ℝ) :
    Progress s (NativeSoftBodyChildInbox.place s t x z) x z := by
  cases path : s.paths.get x with
  | nil => exact .inl (by simp [NativeSoftBodyChildInbox.place,path,NativeSoftBodyChildInbox.reject])
  | cons e tail =>
    cases opened : s.queues[t.child]? with
    | none => exact .inl (by simp [NativeSoftBodyChildInbox.place,path,opened,NativeSoftBodyChildInbox.reject])
    | some q =>
      by_cases hit : e.region=t.region
      · let next := NativeSoftBodyChildCells.slot e.child (tail.head?.map Edge.separator)
        rcases put s.rack t.child next x z with off|⟨a,on⟩
        · exact .inl (by simpa only [NativeSoftBodyChildInbox.place,path,opened,hit,ite_true,next] using off)
        · exact .inr ⟨e,tail,a,path,by simp [NativeSoftBodyChildInbox.place,path,opened,hit,NativeDonorBank.read_set],
            by simpa only [NativeSoftBodyChildInbox.place,path,opened,hit,ite_true,next] using on⟩
      · exact .inl (by simp [NativeSoftBodyChildInbox.place,path,opened,hit,NativeSoftBodyChildInbox.reject])

theorem dispatched (owner : Fin n→Option (Fin b)) (s : Shared n m b) (t : Target) (x : Fin n) (z : ℝ) (vote : Bool) :
    Progress s.children (NativeSoftBodyGrowingDelivery.dispatch owner s t x z vote).children x z := by
  let old := NativeSoftBodyGrowingDelivery.deliver owner s t (x,vote)
  have same : old.children=s.children := by unfold old NativeSoftBodyGrowingDelivery.deliver;dsimp only;split <;> rfl
  unfold NativeSoftBodyGrowingDelivery.dispatch
  dsimp only
  split
  · exact .inl rfl
  · split
    · exact .inl (congrArg (fun c => c.rack.moves) same)
    · change Progress s.children (NativeSoftBodyChildInbox.place old.children t x z) x z
      rw [same];exact placed s.children t x z

end UndirectedSSSP.NativeSoftBodyMoveProgress
