import NativeDonorBank

/-! A donor occurrence can stay open while the physical clock calls other
children. Each arriving decrease returns its own transfer immediately.
Only its first positive callback asks to remove the master's proxy. -/

namespace UndirectedSSSP.NativeSoftBodyOpenOccurrence
open HandledHeap (Queue Site liveSet)
open HeapDonorOccurrence (Opened Run)
open HeapDeleteCost (workPotential)
variable {W : Type*} [LinearOrder W]

structure Session (n : Nat) (W : Type*) where
  capacity : Nat
  admit : W → Bool
  first : List (Site n)
  opened : Opened n W
  reverseLate : List (Site n × W)
  work : Nat

def positive (s : Session n W) := !s.first.isEmpty || !s.reverseLate.isEmpty

def begin_ (b : NativeDonorBank.Bin n W) (admit : W → Bool) : Session n W :=
  let first := HeapDonorOccurrence.start b.count b.donor admit b.marks
  ⟨b.count,admit,first.released,first.opened,[],first.work⟩

structure Update (n : Nat) (W : Type*) where
  session : Session n W
  moved : Option (Site n × W)
  detach : Bool

def offer (s : Session n W) (x : Site n) (key : W) : Update n W :=
  let changed := HeapDonorOccurrence.offer s.admit s.opened x key
  let late := match changed.moved with
    | none => s.reverseLate
    | some transfer => transfer::s.reverseLate
  ⟨{s with opened:=changed.opened,reverseLate:=late,work:=s.work+changed.work},
    changed.moved,!positive s && changed.moved.isSome⟩

def expire (s : Session n W) : Run n W :=
  let last := HeapDonorOccurrence.expire s.capacity s.opened
  ⟨s.first,s.reverseLate.reverse,last,s.work+last.work⟩

/-- A client can return from any callback before it receives the next offer. -/
def feed (s : Session n W) : List (Site n × W) → Session n W
  | [] => s
  | (x,k)::tail => feed (offer s x k).session tail

theorem pause (s : Session n W) (before after : List (Site n × W)) :
    feed s (before++after)=feed (feed s before) after := by
  induction before generalizing s with
  | nil => rfl
  | cons h t ih => exact ih _

theorem observed (s : Session n W) (stream : List (Site n × W)) :
    let journal := HeapDonorOccurrence.updates s.admit s.opened stream
    feed s stream={s with opened:=journal.opened,reverseLate:=journal.moves.reverse++s.reverseLate,work:=s.work+journal.work} := by
  induction stream generalizing s with
  | nil => simp [feed,HeapDonorOccurrence.updates]
  | cons a tail ih =>
    obtain ⟨x,key⟩ := a
    rw [feed,ih]
    cases moved : (HeapDonorOccurrence.offer s.admit s.opened x key).moved <;>
      simp [HeapDonorOccurrence.updates,offer,moved,Nat.add_assoc]

theorem matched (b : NativeDonorBank.Bin n W) (admit : W → Bool) (offers : List (Site n × W)) :
    expire (feed (begin_ b admit) offers) = HeapDonorOccurrence.run b.count b.donor admit b.marks offers := by
  rw [observed]
  simp [expire,begin_,HeapDonorOccurrence.run]

/-- The count in the physical bin pays for both threshold sweeps. It also
bounds every retained handle during a pause, independent of later offers. -/
theorem account (b : NativeDonorBank.Bin n W) (ok : NativeDonorBank.Local b) (admit : W → Bool)
    (down : HeapThresholdReport.Downward admit) (offers : List (Site n × W)) :
    let result := expire (feed (begin_ b admit) offers)
    let k := result.released.length
    result.released.Nodup ∧ result.released.toFinset ⊆ liveSet b.donor.forest ∧
    liveSet result.final.donor.forest=liveSet b.donor.forest\result.released.toFinset ∧
    HeapOfferReadiness.Invariant result.final.donor ∧ HeapDegreeHistory.Certified result.final.donor.forest ∧
    (∀x,result.final.marks.get x=false) ∧
    result.work+2*workPotential result.final.donor.forest ≤ 2*workPotential b.donor.forest+1+
      57*offers.length+523*(k*(b.count.log2-k.log2)+4*k) := by
  rw [matched]
  exact HeapDonorOccurrence.run_account ok.valid ok.cert down _ ok.count.le _ ok.free offers

def detachCount (s : Session n W) : List (Site n × W) → Nat
  | [] => 0
  | (x,key)::offers =>
    let out := offer s x key
    out.detach.toNat+detachCount out.session offers

theorem once (s : Session n W) (offers : List (Site n × W)) :
    (positive s).toNat+detachCount s offers=(positive (feed s offers)).toNat := by
  induction offers generalizing s with
  | nil => simp [feed,detachCount]
  | cons entry tail ih =>
    obtain ⟨x,key⟩ := entry
    let out := offer s x key
    have tick : (positive s).toNat+out.detach.toNat=(positive out.session).toNat := by
      cases h : (HeapDonorOccurrence.offer s.admit s.opened x key).moved <;>
        cases a : s.first.isEmpty <;> cases b : s.reverseLate.isEmpty <;> simp [out,offer,positive,h,a,b]
    change (positive s).toNat+(out.detach.toNat+detachCount out.session tail)=(positive (feed out.session tail)).toNat
    rw [←Nat.add_assoc,tick,ih]

end UndirectedSSSP.NativeSoftBodyOpenOccurrence
