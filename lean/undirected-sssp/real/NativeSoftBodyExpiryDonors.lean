import NativeSoftBodyExpiryCuts
import NativeSoftBodyLiveTransfer

/-! Each ticket emitted by the real two-batch donor has an attained
admitted price. The first price comes from its physical donor handle.
A later price comes from the particular accepted incoming offer. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyExpiryDonors
open NativeCuts (Cut)
open NativeSoftBodyLiveTransfer (rule)
open NativeDonorBank (Bin Local)
open HeapDonorOccurrence (Opened)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

theorem admitted (c : Cut ℝ) (v : ℝ) : rule c v = true ↔ c.Admits v := by
  cases h : c.closed <;> simp [rule,NativeCuts.Cut.Admits,h,not_le]

private theorem move (accept : ℝ → Bool) (s : Opened n ℝ) (x : Fin n) (k : ℝ)
    (v : Fin n × ℝ) (hit : (HeapDonorOccurrence.offer accept s x k).moved=some v) :
    v=(x,k) ∧ accept k=true := by
  cases marked : s.marked.get x with
  | true => simp [HeapDonorOccurrence.offer,marked] at hit
  | false =>
    cases key : s.donor.key.get x with
    | none => simp [HeapDonorOccurrence.offer,marked,key] at hit
    | some old =>
      by_cases lower : k<old
      · cases ok : accept k with
        | false => simp [HeapDonorOccurrence.offer,marked,key,lower,ok] at hit
        | true =>
          have eq : (x,k)=v := by simpa [HeapDonorOccurrence.offer,marked,key,lower,ok] using hit
          exact ⟨eq.symm,rfl⟩
      · simp [HeapDonorOccurrence.offer,marked,key,lower] at hit

private theorem journal (accept : ℝ → Bool) (s : Opened n ℝ) (xs : List (Fin n × ℝ))
    (v : Fin n × ℝ) (seen : v∈(HeapDonorOccurrence.updates accept s xs).moves) :
    v∈xs ∧ accept v.2=true := by
  induction xs generalizing s with
  | nil => simp [HeapDonorOccurrence.updates] at seen
  | cons a xs ih =>
    obtain ⟨x,k⟩ := a
    let edit := HeapDonorOccurrence.offer accept s x k
    change v∈edit.moved.toList++(HeapDonorOccurrence.updates accept edit.opened xs).moves at seen
    rcases List.mem_append.mp seen with first|later
    · cases h : edit.moved with
      | none => simp [h] at first
      | some u =>
        have eq : v=u := by simpa [h] using first
        subst u
        obtain ⟨rfl,ok⟩ := move accept s x k v h
        exact ⟨List.mem_cons_self,ok⟩
    · obtain ⟨inside,ok⟩ := ih edit.opened later
      exact ⟨List.mem_cons_of_mem _ inside,ok⟩

def attained (b : Bin n ℝ) (xs : List (Fin n × ℝ)) (x : Fin n) (v : ℝ) : Prop :=
  b.donor.key.get x = some v ∨ (x,v)∈xs

theorem released (b : Bin n ℝ) (good : Local b) (c : Cut ℝ) (xs : List (Fin n × ℝ)) (x : Fin n)
    (seen : x∈(NativeSoftBodyOpenOccurrence.expire
      (NativeSoftBodyOpenOccurrence.feed (NativeSoftBodyOpenOccurrence.begin_ b (rule c)) xs)).released) :
    ∃v,attained b xs x v ∧ c.Admits v := by
  rw [NativeSoftBodyOpenOccurrence.matched] at seen
  let first := HeapDonorOccurrence.start b.count b.donor (rule c) b.marks
  let tail := HeapDonorOccurrence.updates (rule c) first.opened xs
  change x∈first.released++tail.moves.map Prod.fst at seen
  rcases List.mem_append.mp seen with early|late
  · have down : HeapThresholdReport.Downward (rule c) := by
      intro a z smaller ok
      exact (admitted c a).mpr (c.downward smaller ((admitted c z).mp ok))
    have hits := (HeapDonorOccurrence.start_holds good.valid good.cert down b.count good.count.le b.marks good.free).2.2
    obtain ⟨v,raw,passed⟩ := (hits x).mp early
    exact ⟨v,.inl raw,(admitted c v).mp passed⟩
  · obtain ⟨⟨y,v⟩,receipt,eq⟩ := List.mem_map.mp late
    change y=x at eq
    subst y
    obtain ⟨written,passed⟩ := journal _ _ _ _ receipt
    exact ⟨v,.inr written,(admitted c v).mp passed⟩

theorem live (s : NativeBodyDonors.World n m ℝ) (good : NativeBodyDonors.Good s) (i : Fin m)
    (cut : Cut ℝ) (region : NativeOwnerLedger.Interval) (ready : Fin n → ℝ → Bool)
    (xs : List (NativeSoftBodyLiveTransfer.Offer n)) (x : Fin n)
    (seen : x∈(NativeSoftBodyOpenOccurrence.expire
      (NativeSoftBodyLiveTransfer.feed (NativeSoftBodyLiveTransfer.target s i region)
        (NativeSoftBodyLiveTransfer.start s i cut region ready) xs).local_).released) :
    ∃v,attained (s.donors.bins.get i) (NativeSoftBodyLiveTransfer.raw xs) x v ∧ cut.Admits v := by
  rw [(NativeSoftBodyLiveTransfer.feed_spec (NativeSoftBodyLiveTransfer.target s i region)
    (NativeSoftBodyLiveTransfer.start s i cut region ready) xs).1] at seen
  exact released _ (good.bank.local_ i) cut _ x seen

end UndirectedSSSP.NativeSoftBodyExpiryDonors
