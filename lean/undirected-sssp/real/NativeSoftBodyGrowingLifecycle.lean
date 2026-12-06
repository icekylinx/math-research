import NativeSoftBodyGrowingDonor

/-! Close a growing matched donor at its current population. The opening and
expiry sweeps share the denominator produced by the actual inserts. Direct
transfers never occupy a stale heap handle and do not enter the cleanup bill. -/

namespace UndirectedSSSP.NativeSoftBodyGrowingLifecycle
open HandledHeap (Site liveSet)
open HeapDeleteCost (workPotential)
open HeapThresholdDrain (price)
open NativeSoftBodyOpenOccurrence (Session)
open NativeSoftBodyGrowingDonor (energy)
open NativeDonorBank (Bin Local)

variable {W : Type*} [LinearOrder W]

structure Cursor (n : Nat) (W : Type*) where
  session : Session n W
  raw : Nat
  direct : List (Site n × W)

def start (b : Bin n W) (admit : W → Bool) : Cursor n W :=
  ⟨NativeSoftBodyOpenOccurrence.begin_ b admit,0,[]⟩

structure Step (n : Nat) (W : Type*) where
  state : Cursor n W
  move : Option (Site n × W)

def arrive (s : Cursor n W) (x : Site n) (v : W) : Step n W :=
  let out := NativeSoftBodyGrowingDonor.arrive s.session x v
  let direct := match out.direct with
    | some event => event::s.direct
    | none => s.direct
  ⟨⟨out.session,s.raw+1,direct⟩,out.direct⟩

def lower (s : Cursor n W) (x : Site n) (v : W) : Step n W :=
  let out := NativeSoftBodyOpenOccurrence.offer s.session x v
  ⟨⟨out.session,s.raw+1,s.direct⟩,out.moved⟩

structure Valid (b : Bin n W) (s : Cursor n W) : Prop where
  local_ : NativeSoftBodyGrowingDonor.Good s.session
  paid : s.session.work+energy s.session ≤
    2*workPotential b.donor.forest+1+523*price s.session.capacity s.session.first.length+57*s.raw

theorem started (b : Bin n W) (ok : Local b) (admit : W → Bool)
    (down : HeapThresholdReport.Downward admit) : Valid b (start b admit) := by
  obtain ⟨valid,paid⟩ := NativeSoftBodyGrowingDonor.initial b ok admit down
  exact ⟨valid,by simpa [start,NativeSoftBodyOpenOccurrence.begin_] using paid⟩

private theorem monotone (a b k : Nat) (bound : a≤b) : price a k≤price b k := by
  have quot := Nat.div_le_div_right (c:=k) bound
  have logs : (a/k).log2≤(b/k).log2 := by
    rcases Nat.eq_zero_or_pos (a/k) with zero | pos
    · simp [zero]
    · exact (Nat.le_log2 (pos.trans_le quot).ne').mpr ((Nat.log2_self_le pos.ne').trans quot)
  exact Nat.mul_le_mul_right k (Nat.add_le_add_right logs 1)

theorem arrived (b : Bin n W) (s : Cursor n W) (valid : Valid b s) (x : Site n) (v : W)
    (fresh : s.session.opened.donor.key.get x=none) : Valid b (arrive s x v).state := by
  let out := NativeSoftBodyGrowingDonor.arrive s.session x v
  obtain ⟨local_,cost,_⟩ := NativeSoftBodyGrowingDonor.arrived s.session valid.local_ x v fresh
  have cap : s.session.capacity≤out.session.capacity := by
    cases yes : s.session.admit v <;> simp [out,NativeSoftBodyGrowingDonor.arrive,yes,NativeSoftBodyGrowingDonor.inserted]
  have first : out.session.first=s.session.first := by
    cases yes : s.session.admit v <;> simp [out,NativeSoftBodyGrowingDonor.arrive,yes,NativeSoftBodyGrowingDonor.inserted]
  have priceLe := monotone _ _ s.session.first.length cap
  have before := valid.paid
  refine ⟨local_,?_⟩
  change out.session.work+energy out.session ≤
    2*workPotential b.donor.forest+1+523*price out.session.capacity out.session.first.length+57*(s.raw+1)
  rw [first]
  change out.session.work+energy out.session≤s.session.work+energy s.session+15 at cost
  omega

theorem lowered (b : Bin n W) (s : Cursor n W) (valid : Valid b s) (x : Site n) (v : W) :
    Valid b (lower s x v).state := by
  let out := NativeSoftBodyOpenOccurrence.offer s.session x v
  obtain ⟨local_,cost⟩ := NativeSoftBodyGrowingDonor.lowered s.session valid.local_ x v
  have before := valid.paid
  refine ⟨local_,?_⟩
  change out.session.work+energy out.session ≤
    2*workPotential b.donor.forest+1+523*price s.session.capacity s.session.first.length+57*(s.raw+1)
  change out.session.work+energy out.session≤s.session.work+energy s.session+57 at cost
  omega

def released (s : Cursor n W) := s.session.first.length+s.session.opened.cleanup.length

def finish (b : Bin n W) (s : Cursor n W) : Bin n W × Nat :=
  let closed := HeapDonorOccurrence.expire s.session.capacity s.session.opened
  (⟨closed.donor,closed.marks,s.session.capacity-released s,b.parent⟩,s.session.work+closed.work)

theorem closed (b : Bin n W) (s : Cursor n W) (valid : Valid b s) :
    let out := finish b s
    let k := released s
    let P := s.session.capacity
    Local out.1 ∧
      (∀ x,out.1.donor.key.get x = if x∈s.session.opened.cleanup then none else s.session.opened.donor.key.get x) ∧
      k+out.1.count=P ∧
      out.2+2*workPotential out.1.donor.forest≤2*workPotential b.donor.forest+1+57*s.raw+
        523*(k*(P.log2-k.log2)+4*k) := by
  let q := s.session.opened.donor
  let flags := s.session.opened.cleanup
  let a := s.session.first.length
  let c := flags.length
  let P := s.session.capacity
  have room : a+(liveSet q.forest).card=P := valid.local_.capacity
  have subset : flags.toFinset⊆liveSet q.forest := valid.local_.holds.pending
  have length : flags.toFinset.card=c := List.toFinset_card_of_nodup valid.local_.holds.distinct
  have nlate := Finset.card_le_card subset
  have count := Finset.card_sdiff_add_card_eq_card subset
  have fits : a+c≤P := by omega
  have limit : (liveSet q.forest).card≤P := by omega
  obtain ⟨ok,hist,free,members,keys,cost⟩ := HeapDonorOccurrence.expire_spec valid.local_.holds P limit
  let final := HeapDonorOccurrence.expire P s.session.opened
  have card : (liveSet final.donor.forest).card=P-(a+c) := by
    rw [members]
    change ((liveSet q.forest)\flags.toFinset).card=P-(a+c)
    omega
  have split_ := TransferAccounting.two_batches P a c fits
  have prices : price P a+price P c≤(a+c)*(P.log2-(a+c).log2)+4*(a+c) := by
    unfold price
    rw [Nat.add_mul,Nat.add_mul,Nat.one_mul,Nat.one_mul,
      Nat.mul_comm (P/a).log2 a,Nat.mul_comm (P/c).log2 c]
    omega
  refine ⟨⟨ok,hist,card,free⟩,keys,?_,?_⟩
  · change a+c+(P-(a+c))=P
    omega
  · have past := valid.paid
    change s.session.work+2*workPotential q.forest≤2*workPotential b.donor.forest+1+523*price P a+57*s.raw at past
    change final.work+2*workPotential final.donor.forest≤2*workPotential q.forest+515*price P c at cost
    change s.session.work+final.work+2*workPotential final.donor.forest≤
      2*workPotential b.donor.forest+1+57*s.raw+523*((a+c)*(P.log2-(a+c).log2)+4*(a+c))
    omega

end UndirectedSSSP.NativeSoftBodyGrowingLifecycle
