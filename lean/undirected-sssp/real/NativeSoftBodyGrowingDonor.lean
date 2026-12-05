import NativeSoftBodyOpenOccurrence

/-! A live matched occurrence can accept unplaced, newly arriving tickets.
Admission uses its frozen cut. An accepted fresh ticket is delivered directly,
while a non-qualifying fresh ticket enters the opened heap. Stale marked handles
remain in that heap until the single expiry sweep. -/

namespace UndirectedSSSP.NativeSoftBodyGrowingDonor
open HandledHeap (Site liveSet)
open HeapDeleteCost (workPotential)
open NativeSoftBodyOpenOccurrence (Session begin_)
open NativeDonorBank (Bin Local read_set)
open HeapDonorOccurrence (Opened Holds)

variable {W : Type*} [LinearOrder W]

def energy (s : Session n W) := 2*workPotential s.opened.donor.forest

structure Good (s : Session n W) : Prop where
  holds : Holds s.opened s.admit (liveSet s.opened.donor.forest)
  capacity : s.first.length+(liveSet s.opened.donor.forest).card=s.capacity
  late : s.opened.cleanup=s.reverseLate.map Prod.fst

theorem initial (b : Bin n W) (ok : Local b) (admit : W → Bool) (down : HeapThresholdReport.Downward admit) :
    let s := begin_ b admit
    Good s ∧ s.work+energy s≤2*workPotential b.donor.forest+1+523*HeapThresholdDrain.price b.count s.first.length := by
  let s := begin_ b admit
  obtain ⟨held,unique,admitted⟩ := HeapDonorOccurrence.start_holds ok.valid ok.cert down b.count ok.count.le b.marks ok.free
  have sub : s.first.toFinset ⊆ liveSet b.donor.forest := by
    intro x mem
    obtain ⟨v,old,_⟩ := (admitted x).mp (List.mem_toFinset.mp mem)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(ok.valid.keyLive x).mpr ⟨v,old⟩⟩
  have members : liveSet s.opened.donor.forest=liveSet b.donor.forest\s.first.toFinset := held.members
  have size := Finset.card_sdiff_add_card_eq_card sub
  have len : s.first.toFinset.card=s.first.length := List.toFinset_card_of_nodup unique
  refine ⟨⟨members.symm ▸ held,?_,rfl⟩,?_⟩
  · change s.first.length+(liveSet s.opened.donor.forest).card=b.count
    rw [members]
    have pop := ok.count
    omega
  · exact HeapThresholdDrain.amortized ok.valid ok.cert down b.count ok.count.le

def inserted (s : Session n W) (x : Site n) (v : W) : Session n W :=
  ⟨s.capacity+1,s.admit,s.first,{s.opened with donor:=HandledHeap.insert s.opened.donor x v},
    s.reverseLate,s.work+1⟩

theorem live_insert (s : Session n W) (x : Site n) (v : W) :
    liveSet (inserted s x v).opened.donor.forest=insert x (liveSet s.opened.donor.forest) := by
  ext y
  have read := read_set s.opened.donor.forest.live x y true
  change (HandledHeap.insert s.opened.donor x v).forest.live.get y =
    (if y=x then true else s.opened.donor.forest.live.get y) at read
  simp only [liveSet,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert]
  change (HandledHeap.insert s.opened.donor x v).forest.live.get y=true ↔
    y=x ∨ s.opened.donor.forest.live.get y=true
  rw [read]
  by_cases same : y=x <;> simp [same]

theorem insert_paid (s : Session n W) (ok : Good s) (x : Site n) (v : W)
    (new_ : s.opened.donor.key.get x=none) (outside : s.admit v=false) :
    Good (inserted s x v) ∧ (inserted s x v).work+energy (inserted s x v)=s.work+energy s+15 := by
  let q := s.opened.donor
  have absent : q.forest.live.get x=false := by
    cases h : q.forest.live.get x with
    | false => rfl
    | true =>
      obtain ⟨w,key⟩ := (ok.holds.valid.keyLive x).mp h
      rw [new_] at key
      contradiction
  have free : x∉liveSet q.forest := by simp [liveSet,absent]
  have members := live_insert s x v
  refine ⟨⟨⟨HeapOfferReadiness.insert_invariant ok.holds.valid x v absent,
    ok.holds.cert.insert x ok.holds.valid.parents absent,rfl,?_,ok.holds.bits,ok.holds.distinct,?_⟩,?_,ok.late⟩,?_⟩
  · intro y k seen
    have read := read_set q.key x y (some v)
    change (HandledHeap.insert q x v).key.get y=if y=x then some v else q.key.get y at read
    change (HandledHeap.insert q x v).key.get y=some k at seen
    rw [read] at seen
    by_cases same : y=x
    · rw [if_pos same] at seen
      exact (Option.some.inj seen) ▸ outside
    · exact ok.holds.outside y k (by simpa [same] using seen)
  · intro y mem
    rw [members]
    exact Finset.mem_insert_of_mem (ok.holds.pending mem)
  · change s.first.length+(liveSet (inserted s x v).opened.donor.forest).card=s.capacity+1
    rw [members,Finset.card_insert_of_notMem free]
    have eq := ok.capacity
    change s.first.length+((liveSet s.opened.donor.forest).card+1)=s.capacity+1
    omega
  · change s.work+1+2*(7*HandledHeap.potential (HandledHeap.insertRoot q.forest x))=
      s.work+2*(7*HandledHeap.potential q.forest)+15
    rw [HandledHeap.insertRoot_credit _ _ absent]
    omega

theorem lowered (s : Session n W) (ok : Good s) (x : Site n) (v : W) :
    let out := NativeSoftBodyOpenOccurrence.offer s x v
    Good out.session ∧ out.session.work+energy out.session≤s.work+energy s+57 := by
  let u := HeapDonorOccurrence.offer s.admit s.opened x v
  obtain ⟨hold,notes,spent⟩ := HeapDonorOccurrence.offer_step ok.holds x v
  have members : liveSet u.opened.donor.forest=liveSet s.opened.donor.forest := hold.members
  refine ⟨⟨members.symm ▸ hold,?_,?_⟩,?_⟩
  · change s.first.length+(liveSet u.opened.donor.forest).card=s.capacity
    rw [members,ok.capacity]
  · change u.opened.cleanup=(match u.moved with | none => s.reverseLate | some p => p::s.reverseLate).map Prod.fst
    rw [show u.opened.cleanup = u.moved.toList.map Prod.fst ++ s.opened.cleanup from notes,ok.late]
    cases u.moved <;> rfl
  · change s.work+u.work+2*workPotential u.opened.donor.forest ≤ s.work+2*workPotential s.opened.donor.forest+57
    change u.work+2*workPotential u.opened.donor.forest ≤ 2*workPotential s.opened.donor.forest+57 at spent
    omega

structure Arrival (n : Nat) (W : Type*) where
  session : Session n W
  direct : Option (Site n × W)

def arrive (s : Session n W) (x : Site n) (v : W) : Arrival n W :=
  if s.admit v then ⟨{s with work:=s.work+1},some (x,v)⟩ else ⟨inserted s x v,none⟩

theorem arrived (s : Session n W) (ok : Good s) (x : Site n) (v : W)
    (absent : s.opened.donor.key.get x=none) :
    let out := arrive s x v
    Good out.session ∧ out.session.work+energy out.session≤s.work+energy s+15 ∧
    (out.direct=some (x,v) ↔ s.admit v=true) := by
  cases read : s.admit v with
  | false =>
    obtain ⟨valid,paid⟩ := insert_paid s ok x v absent read
    exact ⟨by simpa [arrive,read] using valid,by simpa [arrive,read] using paid.le,by simp [arrive,read]⟩
  | true =>
    simp only [arrive,read,ite_true]
    exact ⟨⟨ok.holds,ok.capacity,ok.late⟩,by dsimp [energy];omega,by simp⟩

end UndirectedSSSP.NativeSoftBodyGrowingDonor
