import NativeOwnerCounts

/-! Physical donor registry for a body. Each active ticket stores its unique
current donor slot. Registration binds an empty bin to the ticket's actual owner.
A drain reads that bin's stored size, consumes exactly its two batches, subtracts
their size, and clears precisely their old locations. -/

namespace UndirectedSSSP.NativeDonorBank

open HandledHeap (Queue Site liveSet)
open NativeOwnerLedger (Route Hook Interval deliver)
open HeapOfferReadiness (Invariant)
open HeapDegreeHistory (Certified)
open NativeDonorCharges (Batch Fits)
open HeapDeleteCost (workPotential)

variable {n m : Nat} {W : Type*} [LinearOrder W]

structure Bin (n : Nat) (W : Type*) where
  donor : Queue n W
  marks : Vector Bool n
  count : Nat
  parent : Nat

structure Bank (n m : Nat) (W : Type*) where
  bins : Vector (Bin n W) m
  position : Vector (Option (Site m)) n

def empty (n m : Nat) (W : Type*) : Bank n m W :=
  ⟨Vector.replicate m ⟨HandledHeap.blank n W,Vector.replicate n false,0,0⟩,Vector.replicate n none⟩

structure Local (b : Bin n W) : Prop where
  valid : Invariant b.donor
  cert : Certified b.donor.forest
  count : (liveSet b.donor.forest).card=b.count
  free : ∀ x, b.marks.get x=false

structure Good (s : Bank n m W) (routes : Vector Route n) : Prop where
  local_ : ∀ i, Local (s.bins.get i)
  position : ∀ i x, x∈liveSet (s.bins.get i).donor.forest ↔ s.position.get x=some i
  owned : ∀ i x, s.position.get x=some i →
    (routes.get x).ready=false ∧ (routes.get x).owner=(s.bins.get i).parent

theorem empty_good (routes : Vector Route n) : Good (empty n m W) routes := by
  refine ⟨fun i => ?_,?_,?_⟩
  · simp [empty,Vector.get]
    exact ⟨HeapOfferReadiness.blank_invariant ..,HeapDegreeHistory.empty_certified n,
      by simp [HandledHeap.blank,HandledHeap.empty,liveSet,Vector.get],by simp [Vector.get]⟩
  · simp [empty,HandledHeap.blank,HandledHeap.empty,liveSet,Vector.get]
  · simp [empty,Vector.get]

def set (t : Vector A k) (i : Site k) (value : A) := t.set i.val value i.isLt

theorem read_set (t : Vector A k) (i j : Site k) (value : A) :
    (set t i value).get j=if j=i then value else t.get j := by
  by_cases same : j=i
  · subst j; exact (Vector.getElem_set_self i.isLt).trans (by simp)
  · rw [ite_eq_right same]
    exact Vector.getElem_set_ne i.isLt j.isLt (fun eq => same (Fin.ext eq.symm))

/-- This protection is consulted only on arrival in a donor. A raw decrease of
an existing resident is handled by that donor's online occurrence operations. -/
def allowed (s : Bank n m W) (routes : Vector Route n) (i : Site m) (x : Site n) : Bool :=
  (s.position.get x).isNone && !(routes.get x).ready &&
    ((s.bins.get i).count==0 || (s.bins.get i).parent==(routes.get x).owner)

def attach (s : Bank n m W) (routes : Vector Route n) (i : Site m) (x : Site n) (price : W) : Bank n m W :=
  if allowed s routes i x then
    let old := s.bins.get i
    let born := {old with donor := HandledHeap.insert old.donor x price, count := old.count+1, parent := (routes.get x).owner}
    ⟨set s.bins i born,set s.position x (some i)⟩
  else s

private theorem insert_live (q : Queue n W) (x : Site n) (k : W) (y : Site n) :
    (HandledHeap.insert q x k).forest.live.get y=if y=x then true else q.forest.live.get y :=
  read_set q.forest.live x y true

omit [LinearOrder W] in
private theorem live_iff (q : Queue n W) (x : Site n) : x ∈ liveSet q.forest ↔ q.forest.live.get x=true := by
  simp [liveSet]

def potential (s : Bank n m W) : Nat := ∑ i : Site m, 2*workPotential (s.bins.get i).donor.forest

private theorem sum_set (t : Vector A k) (f : A → Nat) (i : Site k) (v : A) :
    (∑ j : Site k, f ((set t i v).get j)) + f (t.get i) = (∑ j : Site k, f (t.get j)) + f v := by
  let F (j : Site k) := f ((set t i v).get j)
  let G (j : Site k) := f (t.get j)
  have identical : ∑ j ∈ Finset.univ.erase i, F j = ∑ j ∈ Finset.univ.erase i, G j :=
    Finset.sum_congr rfl (fun j mem => by simp [F,G,read_set,(Finset.mem_erase.mp mem).1])
  have center : F i=f v := by simp [F,read_set]
  have old := Finset.sum_erase_add (s:=Finset.univ) G (Finset.mem_univ i)
  have new_ := Finset.sum_erase_add (s:=Finset.univ) F (Finset.mem_univ i)
  change (∑ j, F j) + G i = (∑ j, G j) + f v
  omega

theorem attach_valid {s : Bank n m W} {routes : Vector Route n} (good : Good s routes) (i : Site m) (x : Site n)
    (price : W) : Good (attach s routes i x price) routes ∧ potential (attach s routes i x price) ≤ potential s+14 := by
  by_cases add : allowed s routes i x=true
  · have cond := add
    simp [allowed] at cond
    obtain ⟨⟨vacant,active⟩,binding⟩ := cond
    let old := s.bins.get i
    let q := old.donor
    let new_ : Bin n W := ⟨HandledHeap.insert q x price,old.marks,old.count+1,(routes.get x).owner⟩
    have ready : q.forest.live.get x=false := by
      cases on : q.forest.live.get x with
      | false => rfl
      | true =>
        have held := (good.position i x).mp ((live_iff q x).mpr on)
        simp [vacant] at held
    have absent : x∉liveSet q.forest := by simp [live_iff,ready]
    have membership : liveSet new_.donor.forest=insert x (liveSet q.forest) := by
      ext y
      rw [Finset.mem_insert,live_iff,live_iff]
      change (HandledHeap.insert q x price).forest.live.get y = true ↔ _
      rw [insert_live]
      by_cases same : y=x <;> simp [same]
    have oldOk := good.local_ i
    have ok : Local new_ := ⟨HeapOfferReadiness.insert_invariant oldOk.valid x price ready,
      oldOk.cert.insert x oldOk.valid.parents ready,
      by rw [membership,Finset.card_insert_of_notMem absent]; exact congrArg (·+1) oldOk.count,oldOk.free⟩
    have credits : 2*workPotential new_.donor.forest=2*workPotential q.forest+14 := by
      change 2*(7*HandledHeap.potential (HandledHeap.insertRoot q.forest x))=2*(7*HandledHeap.potential q.forest)+14
      rw [HandledHeap.insertRoot_credit _ _ ready]
      omega
    have balance := sum_set s.bins (fun b => 2*workPotential b.donor.forest) i new_
    rw [show attach s routes i x price=⟨set s.bins i new_,set s.position x (some i)⟩ from by simp [attach,add,new_,q,old]]
    refine ⟨⟨?_,?_,?_⟩,?_⟩
    · intro j
      change Local ((set s.bins i new_).get j)
      rw [read_set]
      split <;> first | exact ok | exact good.local_ _
    · intro j y
      change y∈liveSet ((set s.bins i new_).get j).donor.forest ↔ (set s.position x (some i)).get y=some j
      rw [read_set,read_set]
      by_cases same : j=i
      · subst j
        simp only [↓reduceIte]
        rw [membership,Finset.mem_insert]
        by_cases chosen : y=x <;> simp [chosen,q,old,good.position]
      · simp only [ite_eq_right same,good.position]
        by_cases chosen : y=x <;> simp [chosen,vacant,Ne.symm same]
    · intro j y placed
      change (set s.position x (some i)).get y=some j at placed
      change _ ∧ (routes.get y).owner=((set s.bins i new_).get j).parent
      rw [read_set] at placed ⊢
      by_cases chosen : y=x
      · obtain rfl := Option.some.inj (by simpa [chosen] using placed)
        simp [chosen,new_,active]
      · have there : s.position.get y=some j := by simpa [chosen] using placed
        obtain ⟨alive,parent⟩ := good.owned j y there
        refine ⟨alive,?_⟩
        by_cases together : j=i
        · subst j
          have has := Finset.card_pos.mpr ⟨y,(good.position i y).mpr there⟩
          have positive : 0<(s.bins.get i).count := oldOk.count ▸ has
          have sameOwner := binding.resolve_left (Nat.ne_of_gt positive)
          simpa [new_,old] using parent.trans sameOwner
        · simpa [together] using parent
    · change (∑ j, 2*workPotential ((set s.bins i new_).get j).donor.forest) ≤ potential s+14
      unfold potential
      change (∑ j, 2*workPotential ((set s.bins i new_).get j).donor.forest) +
          2*workPotential (s.bins.get i).donor.forest =
        (∑ j, 2*workPotential (s.bins.get j).donor.forest) + 2*workPotential new_.donor.forest at balance
      change 2*workPotential new_.donor.forest=2*workPotential (s.bins.get i).donor.forest+14 at credits
      rw [credits] at balance
      let f := ∑ j, 2*workPotential ((set s.bins i new_).get j).donor.forest
      let g := ∑ j, 2*workPotential (s.bins.get j).donor.forest
      let extra := 2*workPotential (s.bins.get i).donor.forest
      change f+extra = g+(extra+14) at balance
      exact (show f=g+14 from Nat.add_right_cancel (show f+extra=(g+14)+extra from
        balance.trans (by ac_rfl))).le
  · simp [attach,add,good]

structure Request (n m : Nat) (W : Type*) where
  slot : Site m
  admit : W → Bool
  stream : List (Site n × W)
  region : Interval
  ready : Site n → Bool

def batch (s : Bank n m W) (counts : Array Nat) (r : Request n m W) : Batch n W :=
  let b := s.bins.get r.slot
  ⟨b.donor,b.count,b.marks,r.admit,r.stream,b.parent,r.region,r.ready,NativeOwnerCounts.lookup counts b.parent⟩

def clear (t : Vector (Option (Site m)) n) (xs : List (Site n)) :=
  xs.foldl (fun t x => set t x none) t

theorem cleared (t : Vector (Option (Site m)) n) (xs : List (Site n)) (x : Site n) :
    (clear t xs).get x=if x∈xs then none else t.get x := by
  induction xs generalizing t with
  | nil => simp [clear]
  | cons y ys ih =>
    change (clear (set t y none) ys).get x=_
    rw [ih,read_set]
    by_cases same : x=y <;> by_cases present : x∈ys <;> simp [same,present]

def commit (s : Bank n m W) (slot : Site m) (done : HeapDonorOccurrence.Run n W) : Bank n m W :=
  let old := s.bins.get slot
  let fresh := {old with donor := done.final.donor, marks := done.final.marks, count := old.count-done.released.length}
  ⟨set s.bins slot fresh,clear s.position done.released⟩

theorem batch_fits {s : Bank n m W} {routes : Vector Route n} {counts : Array Nat} {serial : Nat}
    (good : Good s routes) (cache : NativeOwnerCounts.Accurate counts routes Finset.univ serial) (r : Request n m W)
    (down : HeapThresholdReport.Downward r.admit) : Fits (batch s counts r) routes Finset.univ := by
  let b := s.bins.get r.slot
  have local_ := good.local_ r.slot
  have owners (x : Site n) (on : x∈liveSet b.donor.forest) :=
    And.intro (Finset.mem_univ x) (good.owned r.slot x ((good.position r.slot x).mp on))
  exact ⟨local_.valid,local_.cert,local_.count,local_.free,down,owners,NativeOwnerCounts.covers cache b.parent b.donor owners⟩

/-- Clearing the specified receipts simultaneously preserves the physical count,
the unique current slot, ownership of every other donor, and reusable mark banks.
The two potentials of the local occurrence are exactly the change in bank potential. -/
theorem commit_valid {s : Bank n m W} {routes : Vector Route n}
    (good : Good s routes) (counts : Array Nat) (r : Request n m W) (serial : Nat)
    (down : HeapThresholdReport.Downward r.admit) :
    let b := batch s counts r
    let out := commit s r.slot b.result
    let h := b.issue serial
    Good out (deliver routes h) ∧
      potential out + 2*workPotential b.donor.forest = potential s + 2*workPotential b.result.final.donor.forest := by
  let b := batch s counts r
  let fixed := s.bins.get r.slot
  let h := b.issue serial
  let done := b.result
  let fresh : Bin n W := ⟨done.final.donor,done.final.marks,fixed.count-done.released.length,fixed.parent⟩
  have local_ := good.local_ r.slot
  obtain ⟨distinct,subset,installed,inv,cert,clearMarks,_⟩ := HeapDonorOccurrence.run_account
    local_.valid local_.cert down fixed.count local_.count.le fixed.marks local_.free r.stream
  change liveSet done.final.donor.forest = liveSet fixed.donor.forest \ done.released.toFinset at installed
  change done.released.toFinset ⊆ liveSet fixed.donor.forest at subset
  change done.released.Nodup at distinct
  have different : h.handles.Nodup := distinct
  have ok : Local fresh := ⟨inv,cert,by
    change (liveSet done.final.donor.forest).card=_
    rw [installed,Finset.card_sdiff_of_subset subset,List.toFinset_card_of_nodup distinct]
    exact congrArg (·-done.released.length) local_.count,clearMarks⟩
  have mem (x : Site n) : x∈liveSet fresh.donor.forest ↔ s.position.get x=some r.slot ∧ x∉done.released := by
    change x∈liveSet done.final.donor.forest ↔ _
    rw [installed,Finset.mem_sdiff,List.mem_toFinset,good.position]
  have fromHere (x : Site n) (moved : x∈done.released) : s.position.get x=some r.slot :=
    (good.position r.slot x).mp (subset (List.mem_toFinset.mpr moved))
  have bank : commit s r.slot b.result = ⟨set s.bins r.slot fresh,clear s.position done.released⟩ := rfl
  change Good (commit s r.slot b.result) (deliver routes h) ∧
    potential (commit s r.slot b.result)+2*workPotential b.donor.forest=potential s+2*workPotential done.final.donor.forest
  rw [bank]
  refine ⟨⟨?_,?_,?_⟩,sum_set s.bins (fun bin => 2*workPotential bin.donor.forest) r.slot fresh⟩
  · intro j
    change Local ((set s.bins r.slot fresh).get j)
    rw [read_set]; split <;> first | exact ok | exact good.local_ _
  · intro j x
    change x∈liveSet ((set s.bins r.slot fresh).get j).donor.forest ↔ (clear s.position done.released).get x=some j
    rw [read_set,cleared]
    by_cases which : j=r.slot
    · subst j
      simp only [↓reduceIte,mem]
      by_cases transferred : x∈done.released <;> simp [transferred]
    · rw [ite_eq_right which,good.position]
      by_cases transferred : x∈done.released
      · simp [transferred,fromHere x transferred,Ne.symm which]
      · simp [transferred]
  · intro j x assigned
    change (clear s.position done.released).get x=some j at assigned
    rw [cleared] at assigned
    by_cases left : x∈done.released
    · simp [left] at assigned
    · have same : s.position.get x=some j := by simpa [left] using assigned
      have stayed : (deliver routes h).get x=routes.get x := by
        simpa only [show h.handles=done.released from rfl,left,↓reduceIte] using
          NativeDonorLedger.deliver_read h different routes x
      change _ ∧ ((deliver routes h).get x).owner=((set s.bins r.slot fresh).get j).parent
      rw [stayed,read_set]
      by_cases which : j=r.slot
      · subst j
        simpa [fresh,fixed] using good.owned _ x same
      · simpa [which] using good.owned j x same

end UndirectedSSSP.NativeDonorBank
