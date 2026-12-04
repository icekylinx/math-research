import NativeOwnerLedger

/-! Bridge the two physical donor batches to the two branches charged by the owner
ledger. One fresh occurrence name is shared by its child transfers and terminal
releases. Populations are recovered from the actual updated route array. -/

namespace UndirectedSSSP.NativeDonorLedger

open HandledHeap (Queue Site liveSet)
open HeapOfferReadiness (Invariant)
open HeapDegreeHistory (Certified)
open HeapThresholdReport (Downward)
open HeapDeleteCost (workPotential)
open NativeOwnerLedger (Route Hook Stop Interval members unit dispatch write deliver)

variable {n : Nat} {W : Type*} [LinearOrder W]

def descends (h : Hook n) (s : Route) (x : Site n) : Bool :=
  match s.remaining with
  | [] => false
  | a::_ => decide (a=h.interval) && !(h.readyNow x)

def stop (h : Hook n) (s : Route) (x : Site n) : Stop :=
  if descends h s x then .child h.child else .ready h.child

def number : Stop → Nat
  | .child id | .ready id => id

def Fresh (slots : Vector Route n) (pool : Finset (Site n)) (serial : Nat) : Prop :=
  ∀ t ∈ pool, ∀ a ∈ (slots.get t).history, number a < serial

private theorem dispatch_history (h : Hook n) (s : Route) (x : Site n)
    (active : s.ready = false) (atParent : s.owner = h.parent) :
    (dispatch h x s).history = stop h s x :: s.history := by
  cases row : s.remaining with
  | nil => simp [dispatch,active,atParent,row,stop,descends]
  | cons v tail =>
    by_cases same : v=h.interval <;> cases ready : h.readyNow x <;>
      simp [dispatch,active,atParent,row,stop,descends,same,ready]

private theorem write_read (h : Hook n) (slots : Vector Route n) (x y : Site n) :
    (write h slots x).get y = if y=x then dispatch h x (slots.get x) else slots.get y := by
  by_cases same : y=x
  · subst y; exact (Vector.getElem_set_self x.isLt).trans (by simp)
  · have ne : x.val ≠ y.val := fun eq => same (Fin.ext eq.symm)
    rw [ite_eq_right same]
    exact Vector.getElem_set_ne x.isLt y.isLt ne

private theorem reads (h : Hook n) (xs : List (Site n)) (unique : xs.Nodup) (slots : Vector Route n) (t : Site n) :
    (xs.foldl (write h) slots).get t = if t ∈ xs then dispatch h t (slots.get t) else slots.get t := by
  induction xs generalizing slots with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih (List.nodup_cons.mp unique).2,write_read]
    by_cases same : t=x
    · subst t
      simp [(List.nodup_cons.mp unique).1]
    · by_cases included : t∈xs <;> simp [included,same]

theorem deliver_read (h : Hook n) (unique : h.handles.Nodup) (slots : Vector Route n) (t : Site n) :
    (deliver slots h).get t = if t ∈ h.handles then dispatch h t (slots.get t) else slots.get t :=
  reads h h.handles unique slots t

private theorem untouched_suffix {w history : List Stop} {tag : Stop}
    (suffix : tag::w <:+ history) : tag ∈ history := suffix.sublist.subset List.mem_cons_self

private theorem same_length_suffix {α : Type*} (a b : α) (tail : List α) :
    a::tail <:+ b::tail ↔ a=b := by
  rw [List.suffix_cons_iff]
  constructor
  · rintro (same | old)
    · exact (List.cons.inj same).1
    · have := old.length_le
      simp at this
  · rintro rfl; exact Or.inl rfl

/-- Every physical donor slot at the beginning of this occurrence belongs to its
single source owner. Unlike the projected population, this predicate is local to
the present root addresses and the current owner tag. -/
def Owns (slots : Vector Route n) (pool : Finset (Site n)) (q : Queue n W) (parent : Nat) (source : List Stop) : Prop :=
  ∀ x ∈ liveSet q.forest, x∈pool ∧ (slots.get x).ready=false ∧
    (slots.get x).owner=parent ∧ (slots.get x).history=source

def group (h : Hook n) (slots : Vector Route n) (tag : Stop) : Finset (Site n) :=
  h.handles.toFinset.filter fun t => stop h (slots.get t) t = tag

private theorem members_iff (pool : Finset (Site n)) (hist : Site n → List Stop) (word : List Stop) (x : Site n) :
    x ∈ members pool hist word ↔ x ∈ pool ∧ word <:+ hist x := by simp [members]

/-- Each new branch consists exactly of its actually delivered receipts. The fresh
serial excludes old histories, including histories on the same static light edge. -/
theorem exact_groups {h : Hook n} {slots : Vector Route n} {pool : Finset (Site n)} {source : List Stop}
    (unique : h.handles.Nodup) (fresh : Fresh slots pool h.child)
    (owners : ∀ x ∈ h.handles, x ∈ pool ∧ (slots.get x).ready=false ∧
      (slots.get x).owner=h.parent ∧ (slots.get x).history=source)
    (tag : Stop) (thisHook : number tag=h.child) :
    members pool (fun t => ((deliver slots h).get t).history) (tag::source) = group h slots tag := by
  ext x
  rw [members_iff, group, Finset.mem_filter, List.mem_toFinset,deliver_read h unique slots]
  by_cases moved : x ∈ h.handles
  · obtain ⟨member,active,current,location⟩ := owners x moved
    rw [ite_eq_left moved,dispatch_history h _ _ active current,location,same_length_suffix]
    simp [moved,member,eq_comm]
  · rw [ite_eq_right moved]
    simp only [moved,false_and,iff_false]
    rintro ⟨inside,suffix⟩
    have old := fresh x inside tag (untouched_suffix suffix)
    omega

omit [LinearOrder W] in
private theorem populations {h : Hook n} {slots : Vector Route n} {pool : Finset (Site n)} {q : Queue n W}
    {source : List Stop} (known : Owns slots pool q h.parent source) (unique : h.handles.Nodup) :
    (liveSet q.forest).card ≤ (members pool (fun t => ((deliver slots h).get t).history) source).card := by
  apply Finset.card_le_card
  intro x member
  obtain ⟨inside,active,current,location⟩ := known x member
  apply (members_iff _ _ _ _).mpr
  refine ⟨inside,?_⟩
  rw [deliver_read h unique slots]
  by_cases moved : x ∈ h.handles
  · rw [ite_eq_left moved,dispatch_history h _ _ active current,location]
    exact List.suffix_cons _ _
  · rw [ite_eq_right moved,location]

private theorem log_mono {a b : Nat} (le : a ≤ b) : a.log2 ≤ b.log2 := by
  by_cases zero : a=0
  · simp [zero]
  · exact (Nat.le_log2 ((Nat.pos_of_ne_zero zero).trans_le le).ne').mpr ((Nat.log2_self_le zero).trans le)

private theorem split_cost (P S a b : Nat) (sourceSize : P ≤ S) :
    (a+b)*(P.log2-(a+b).log2)+4*(a+b) ≤
      a*(S.log2-a.log2+4) + b*(S.log2-b.log2+4) := by
  have hi := log_mono sourceSize
  have la := log_mono (Nat.le_add_right a b)
  have lb := log_mono (Nat.le_add_left b a)
  have A := Nat.mul_le_mul_left a (by omega : P.log2-(a+b).log2 ≤ S.log2-a.log2)
  have B := Nat.mul_le_mul_left b (by omega : P.log2-(a+b).log2 ≤ S.log2-b.log2)
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm 4 a,Nat.mul_comm 4 b]
  omega

private theorem group_card (h : Hook n) (slots : Vector Route n) (unique : h.handles.Nodup) :
    h.handles.length = (group h slots (.child h.child)).card + (group h slots (.ready h.child)).card := by
  let a := group h slots (.child h.child)
  let b := group h slots (.ready h.child)
  have joined : a ∪ b = h.handles.toFinset := by
    ext x
    by_cases d : descends h (slots.get x) x <;> simp [a,b,group,stop,d]
  have separate : Disjoint a b := by
    apply Finset.disjoint_left.mpr
    intro x left right
    have c := (Finset.mem_filter.mp left).2
    have r := (Finset.mem_filter.mp right).2
    cases c.symm.trans r
  have count := Finset.card_union_of_disjoint separate
  rw [joined,List.toFinset_card_of_nodup unique] at count
  exact count

/-- The two real Fibonacci batches at this child charge their actual two destination
populations. The donor's cached size equals its initial live cardinality, and each
physical slot can sit at this owner's path even when other groups share that path. -/
theorem charge {q : Queue n W} (valid : Invariant q) (cert : Certified q.forest) {admit : W → Bool}
    (down : Downward admit) (P : Nat) (count : (liveSet q.forest).card=P)
    (marks : Vector Bool n) (free : ∀ x, marks.get x = false) (stream : List (Site n × W))
    (slots : Vector Route n) (pool : Finset (Site n)) (parent child : Nat) (region : Interval)
    (readyNow : Site n → Bool) (source : List Stop) (known : Owns slots pool q parent source)
    (fresh : Fresh slots pool child) :
    let result := HeapDonorOccurrence.run P q admit marks stream
    let hook := NativeOwnerLedger.fromDonor result parent child region readyNow
    let hist := fun t => ((deliver slots hook).get t).history
    let childWord := .child child :: source
    let terminalWord := .ready child :: source
    result.work + 2*workPotential result.final.donor.forest ≤ 2*workPotential q.forest + 1 + 57*stream.length +
      523*((members pool hist childWord).card*unit pool hist childWord +
        (members pool hist terminalWord).card*unit pool hist terminalWord) := by
  let result := HeapDonorOccurrence.run P q admit marks stream
  let h := NativeOwnerLedger.fromDonor result parent child region readyNow
  let hist := fun t => ((deliver slots h).get t).history
  obtain ⟨unique,subset,_,_,_,_,work⟩ := HeapDonorOccurrence.run_account valid cert down P count.le marks free stream
  have unique' : h.handles.Nodup := unique
  have owners (x : Site n) (mem : x ∈ h.handles) := known x (subset (List.mem_toFinset.mpr mem))
  have childId : number (Stop.child child)=h.child := rfl
  have terminalId : number (Stop.ready child)=h.child := rfl
  have childPop := exact_groups unique' fresh owners (.child child) childId
  have readyPop := exact_groups unique' fresh owners (.ready child) terminalId
  let a := (members pool hist (.child child::source)).card
  let b := (members pool hist (.ready child::source)).card
  let S := (members pool hist source).card
  have partition : result.released.length = a+b := by
    change h.handles.length = _ + _
    dsimp only [a,b,hist]
    rw [childPop,readyPop]
    exact group_card h slots unique'
  have large : P ≤ S := count ▸ populations known unique'
  have divide := split_cost P S a b large
  change result.work + 2*workPotential result.final.donor.forest ≤ 2*workPotential q.forest + 1 + 57*stream.length +
    523*(result.released.length*(P.log2-result.released.length.log2)+4*result.released.length) at work
  rw [partition] at work
  change result.work + 2*workPotential result.final.donor.forest ≤ _ + _ + _ +
    523*(a*(S.log2-a.log2+4)+ b*(S.log2-b.log2+4))
  omega

end UndirectedSSSP.NativeDonorLedger
