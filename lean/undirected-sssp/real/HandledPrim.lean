import HeapDeleteMin
import TruncatedPrim

/-! A direct handle at each target for the truncated Prim frontier. The heap
compares keys, and a parallel table retains the exact input dart. The two
structures are related to the existing cut representation. -/
namespace UndirectedSSSP.HandledPrim

open TruncatedPrim (Site Dart Graph Table Represents read write head price eligible)
open Finset

variable {n m : Nat} {W : Type*} [LinearOrder W]

structure State (n m : Nat) (W : Type*) where
  darts : Table n m
  queue : HandledHeap.Queue n W
  count : Nat
  touched : List (Site n)

structure Agrees (g : Graph n m W) (s : State n m W) : Prop where
  keys : ∀ v, s.queue.key.get v=(read s.darts v).map (price g)
  minimum : HandledHeap.Minimum s.queue.key s.queue.minimum
  live : ∀ v, s.queue.forest.live.get v=true ↔ v∈TruncatedPrim.domain s.darts
  count : s.count=(TruncatedPrim.domain s.darts).card
  logged : ∀ v∈TruncatedPrim.domain s.darts, v∈s.touched

/-- One allocation of the frontier's nine dense vectors. Growths can reuse
this storage through the logged clearing operation. -/
def blank (n m : Nat) (W : Type*) : State n m W :=
  ⟨TruncatedPrim.blank n m,HandledHeap.blank n W,0,[]⟩

theorem blank_agrees (g : Graph n m W) : Agrees g (blank n m W) := by
  have empty : TruncatedPrim.domain (TruncatedPrim.blank n m)=∅ := by
    simp [TruncatedPrim.domain,TruncatedPrim.blank,TruncatedPrim.read]
  refine ⟨?_,HandledHeap.blank_minimum n W,?_,?_,?_⟩
  · simp [blank,HandledHeap.blank,TruncatedPrim.blank,TruncatedPrim.read,Vector.get]
  · simp [blank,empty,HandledHeap.blank,HandledHeap.empty,Vector.get]
  · simp [blank,empty]
  · simp [blank,empty]

private def set (a : Vector A n) (v : Site n) (x : A) : Vector A n := a.set v.val x v.isLt

private theorem get_set (a : Vector A n) (v y : Site n) (x : A) :
    (set a v x).get y=if y=v then x else a.get y := by
  by_cases same : y=v
  · subst y
    exact (Vector.getElem_set_self v.isLt).trans (by simp)
  · have different : v.val≠y.val := fun eq => same (Fin.ext eq.symm)
    rw [ite_eq_right same]
    exact Vector.getElem_set_ne v.isLt y.isLt different

private theorem read_write (t : Table n m) (v y : Site n) (o : Option (Dart m)) :
    read (write t v o) y=if y=v then o else read t y :=
  get_set t v y o

private theorem cascade_live (f : HandledHeap.Forest n) (v : Site n) (fuel : Nat) :
    (HandledHeap.cascade f v fuel).forest.live=f.live := by
  induction fuel generalizing f v with
  | zero => rfl
  | succ fuel ih =>
    cases parent : f.parent.get v with
    | none => simp [HandledHeap.cascade,parent]
    | some p =>
      cases mark : f.marked.get v with
      | false => simp [HandledHeap.cascade,parent,mark,HandledHeap.setMark]
      | true =>
        have same : (HandledHeap.cut f v p).live=f.live := rfl
        simpa [HandledHeap.cascade,parent,mark] using (ih (HandledHeap.cut f v p) p).trans same

private theorem decrease_live (q : HandledHeap.Queue n W) (v : Site n) (k : W) :
    (HandledHeap.decrease q v k).1.forest.live=q.forest.live := by
  unfold HandledHeap.decrease HandledHeap.decreaseTopology
  cases parent : q.forest.parent.get v with
  | none => simp
  | some p =>
    cases key : q.key.get p with
    | none => simp [key]
    | some old =>
      by_cases less : k<old
      · have same : (HandledHeap.cut q.forest v p).live=q.forest.live := rfl
        simpa [key,less,HandledHeap.cutCascade] using
          (cascade_live (HandledHeap.cut q.forest v p) p n).trans same
      · simp [key,less]

private def insertAt (g : Graph n m W) (s : State n m W) (d : Dart m) : State n m W :=
  let v := head g d
  ⟨write s.darts v (some d),HandledHeap.insert s.queue v (price g d),s.count+1,v::s.touched⟩

private def decreaseAt (g : Graph n m W) (s : State n m W) (d : Dart m) : State n m W × Nat :=
  let v := head g d
  let q := HandledHeap.decrease s.queue v (price g d)
  (⟨write s.darts v (some d),q.1,s.count,s.touched⟩,q.2)

/-- Offer the exact dart to the direct handle of its target. The second
output counts physical cascading cuts performed by decreases. -/
def offer (g : Graph n m W) (s : State n m W) (d : Dart m) : State n m W × Nat :=
  match read s.darts (head g d) with
  | none => (insertAt g s d,0)
  | some old =>
    if price g d<price g old then decreaseAt g s d else (s,0)

theorem offer_table (g : Graph n m W) (s : State n m W) (d : Dart m) :
    (offer g s d).1.darts=TruncatedPrim.offer g s.darts d := by
  cases was : read s.darts (head g d) with
  | none => simp [offer,TruncatedPrim.offer,insertAt,was]
  | some old =>
    by_cases less : price g d<price g old <;> simp [offer,TruncatedPrim.offer,decreaseAt,was,less]

theorem offer_rep (g : Graph n m W) (P : Dart m→Prop) (s : State n m W) (d : Dart m)
    (correct : Represents g P s.darts) : Represents g (fun p => P p ∨ p=d) (offer g s d).1.darts := by
  rw [offer_table]
  exact TruncatedPrim.offer_rep g P s.darts correct d

private theorem keys_write (g : Graph n m W) (s : State n m W) (v : Site n) (d : Dart m) (h : Agrees g s) :
    ∀ y, (set s.queue.key v (some (price g d))).get y=(read (write s.darts v (some d)) y).map (price g) := by
  intro y
  rw [get_set,read_write]
  split <;> simp [h.keys]

private theorem insert_agrees {g : Graph n m W} {s : State n m W} (h : Agrees g s) (d : Dart m)
    (fresh : read s.darts (head g d)=none) : Agrees g (insertAt g s d) := by
  let v := head g d
  have notThere : v∉TruncatedPrim.domain s.darts := by
    change head g d∉TruncatedPrim.domain s.darts
    simp [TruncatedPrim.domain_mem,fresh]
  have dom : TruncatedPrim.domain (write s.darts v (some d))=insert v (TruncatedPrim.domain s.darts) := by
    simp [TruncatedPrim.domain_write]
  refine ⟨keys_write g s v d h,HandledHeap.insert_minimum s.queue v (price g d) ?_ h.minimum,?_,?_,?_⟩
  · rw [h.keys]
    simp [v,fresh]
  · intro y
    change (set s.queue.forest.live v true).get y=true ↔ y∈TruncatedPrim.domain (write s.darts v (some d))
    rw [get_set,dom,Finset.mem_insert]
    by_cases eq : y=v <;> simp [eq,h.live]
  · change s.count+1=(TruncatedPrim.domain (write s.darts v (some d))).card
    rw [dom,Finset.card_insert_of_notMem notThere,h.count]
  · intro y mem
    change y∈TruncatedPrim.domain (write s.darts v (some d)) at mem
    rcases Finset.mem_insert.mp (dom ▸ mem) with eq | previous
    · exact List.mem_cons.mpr (Or.inl eq)
    · exact List.mem_cons_of_mem _ (h.logged y previous)

private theorem decrease_agrees {g : Graph n m W} {s : State n m W} (h : Agrees g s)
    (d old : Dart m) (stored : read s.darts (head g d)=some old) (lower : price g d<price g old) :
    Agrees g (decreaseAt g s d).1 := by
  let v := head g d
  have live : v∈TruncatedPrim.domain s.darts := (TruncatedPrim.domain_mem _ _).mpr ⟨old,stored⟩
  have dom : TruncatedPrim.domain (write s.darts v (some d))=TruncatedPrim.domain s.darts := by
    simpa [TruncatedPrim.domain_write] using Finset.insert_eq_of_mem live
  have key : s.queue.key.get v=some (price g old) := by simp [h.keys,show read s.darts v=some old from stored]
  refine ⟨keys_write g s v d h,HandledHeap.decrease_minimum s.queue v (price g d) ?_ h.minimum,?_,?_,?_⟩
  · intro k looked
    have eq : price g old=k := Option.some.inj (key.symm.trans looked)
    exact eq ▸ lower.le
  · intro y
    change (HandledHeap.decrease s.queue v (price g d)).1.forest.live.get y=true ↔
      y∈TruncatedPrim.domain (write s.darts v (some d))
    rw [decrease_live,dom,h.live]
  · change s.count=(TruncatedPrim.domain (write s.darts v (some d))).card
    rw [dom,h.count]
  · intro y mem
    change y∈TruncatedPrim.domain (write s.darts v (some d)) at mem
    exact h.logged y (dom ▸ mem)

theorem offer_agrees {g : Graph n m W} {s : State n m W} (h : Agrees g s) (d : Dart m) :
    Agrees g (offer g s d).1 := by
  cases stored : read s.darts (head g d) with
  | none => simpa [offer,stored] using insert_agrees h d stored
  | some old =>
    by_cases lower : price g d<price g old
    · simpa [offer,stored,lower] using decrease_agrees h d old stored lower
    · simpa [offer,stored,lower] using h

theorem offer_credit {g : Graph n m W} {s : State n m W} (h : Agrees g s) (d : Dart m)
    (parents : HandledHeap.Parents s.queue.forest) :
    (offer g s d).2 + HandledHeap.potential (offer g s d).1.queue.forest ≤
      HandledHeap.potential s.queue.forest+4 := by
  cases old : read s.darts (head g d) with
  | none =>
    have absent : head g d∉TruncatedPrim.domain s.darts := by simp [TruncatedPrim.domain_mem,old]
    have off : s.queue.forest.live.get (head g d)=false := Bool.eq_false_iff.mpr (absent ∘ (h.live _).mp)
    simp [offer,old,insertAt,HandledHeap.insert,HandledHeap.insertRoot_credit _ _ off]
  | some p =>
    by_cases lower : price g d<price g p
    · have active := (h.live _).mpr ((TruncatedPrim.domain_mem _ _).mpr ⟨p,old⟩)
      simpa [offer,old,lower,decreaseAt] using
        HandledHeap.decrease_credit s.queue (head g d) (price g d) parents active
    · simp [offer,old,lower]

private def retireAt (s : State n m W) (v : Site n) (q : HandledHeap.Queue n W) : State n m W :=
  ⟨write s.darts v none,q,s.count-1,s.touched⟩

/-- The actual delete-min returns the chosen handle. Recover its exact dart
from that handle's slot, then retire just that slot. -/
def pull (s : State n m W) (capacity : Nat) : Option (Dart m × State n m W) :=
  match HeapDeleteMin.deleteMin s.queue capacity with
  | none => none
  | some removed =>
    (read s.darts removed.handle).map (fun d => (d,retireAt s removed.handle removed.remaining))


theorem pull_touched (s : State n m W) (capacity : Nat) {d : Dart m} {next : State n m W}
    (h : pull s capacity = some (d,next)) : next.touched = s.touched := by
  unfold pull at h
  split at h
  · contradiction
  · rename_i removed _
    cases stored : read s.darts removed.handle with
    | none => simp [stored] at h
    | some q =>
      simp only [stored,Option.map_some,Option.some.injEq,Prod.mk.injEq] at h
      rw [← h.2]
      rfl

def Ready (s : State n m W) : Prop :=
  ∀ v, s.queue.minimum=some v → HeapDeleteMin.Ready s.queue v

private theorem retire_agrees {g : Graph n m W} {s : State n m W} (h : Agrees g s)
    (v : Site n) (d : Dart m) (stored : read s.darts v=some d) (capacity : Nat)
    (ready : HeapDeleteMin.Ready s.queue v) :
    Agrees g (retireAt s v (HeapDeleteMin.finish s.queue v capacity)) := by
  have live : v∈TruncatedPrim.domain s.darts := (TruncatedPrim.domain_mem _ _).mpr ⟨d,stored⟩
  have dom : TruncatedPrim.domain (write s.darts v none)=(TruncatedPrim.domain s.darts).erase v := by
    simp [TruncatedPrim.domain_write]
  refine ⟨?_,HeapDeleteMin.finish_minimum ready capacity,?_,?_,?_⟩
  · intro y
    change (HeapDeleteMin.remainingKeys s.queue v).get y=(read (write s.darts v none) y).map (price g)
    rw [HeapDeleteMin.remainingKey,read_write]
    split <;> simp [h.keys]
  · intro y
    change (HeapDeleteMin.plan s.queue v capacity).state.forest.live.get y=true ↔
      y∈TruncatedPrim.domain (write s.darts v none)
    rw [HeapDeleteMin.plan_live,dom,Finset.mem_erase]
    by_cases same : y=v <;> simp [same,h.live]
  · change s.count-1=(TruncatedPrim.domain (write s.darts v none)).card
    rw [dom,Finset.card_erase_of_mem live,h.count]
  · intro y mem
    change y∈TruncatedPrim.domain (write s.darts v none) at mem
    exact h.logged _ (Finset.mem_of_mem_erase (dom ▸ mem))

private theorem pull_at {g : Graph n m W} {s : State n m W} (h : Agrees g s)
    (v : Site n) (d : Dart m) (small : s.queue.minimum=some v) (row : read s.darts v=some d)
    (capacity : Nat) (ready : HeapDeleteMin.Ready s.queue v) :
    pull s capacity=some (d,retireAt s v (HeapDeleteMin.finish s.queue v capacity)) ∧
      (∀ y e, read s.darts y=some e → price g d≤price g e) := by
  have key : s.queue.key.get v=some (price g d) := by simp [h.keys,row]
  obtain ⟨extract,minimum,_⟩ := HeapDeleteMin.deleteMin_exact capacity small key h.minimum ready
  refine ⟨by simp [pull,extract,row],?_⟩
  intro y e lookup
  exact minimum y (price g e) (by simp [h.keys,lookup])

private theorem minimum_stored {g : Graph n m W} {s : State n m W} (h : Agrees g s)
    (v : Site n) (small : s.queue.minimum=some v) : ∃ d, read s.darts v=some d := by
  have least := h.minimum
  rw [small] at least
  obtain ⟨k,key,_⟩ := least
  rw [h.keys v] at key
  cases entry : read s.darts v with
  | none => simp [entry] at key
  | some d => exact ⟨d,rfl⟩


theorem pull_agrees {g : Graph n m W} {s next : State n m W} (agree : Agrees g s)
    (ready : Ready s) (capacity : Nat) (d : Dart m) (h : pull s capacity = some (d,next)) :
    Agrees g next := by
  cases selected : s.queue.minimum with
  | none => simp [pull,HeapDeleteMin.deleteMin,selected] at h
  | some x =>
    cases key : s.queue.key.get x with
    | none => simp [pull,HeapDeleteMin.deleteMin,selected,key] at h
    | some w =>
      cases stored : read s.darts x with
      | none => simp [pull,HeapDeleteMin.deleteMin,selected,key,stored] at h
      | some q =>
        simp only [pull,HeapDeleteMin.deleteMin,selected,key,stored,Option.map_some,
          Option.some.injEq,Prod.mk.injEq] at h
        rw [← h.2]
        exact retire_agrees agree x q stored capacity (ready x selected)

structure PullResult (g : Graph n m W) (P : Dart m→Prop) (previous : State n m W)
    (d : Dart m) (next : State n m W) : Prop where
  agrees : Agrees g next
  retired : next.darts=write previous.darts (head g d) none
  count : next.count=previous.count-1
  touched : next.touched=previous.touched
  remaining : Represents g (fun p => P p ∧ head g p≠head g d) next.darts
  chosen : P d
  minimum : ∀ e, P e → price g d≤price g e

/-- Extracting through the handled queue selects a minimum of the represented
frontier and refines the corresponding retirement of a target. -/
theorem pull_spec {g : Graph n m W} {s : State n m W} (P : Dart m→Prop) (capacity : Nat)
    (h : Agrees g s) (rep : Represents g P s.darts) (ready : Ready s)
    (d : Dart m) (next : State n m W) (got : pull s capacity=some (d,next)) : PullResult g P s d next := by
  cases smallest : s.queue.minimum with
  | none => simp [pull,HeapDeleteMin.deleteMin,smallest] at got
  | some v =>
    obtain ⟨p,lookup⟩ := minimum_stored h v smallest
    obtain ⟨selected,small⟩ := pull_at h v p smallest lookup capacity (ready v smallest)
    rw [selected] at got
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj got)
    obtain ⟨offered,target⟩ := rep.origin v p lookup
    refine ⟨retire_agrees h v p lookup capacity (ready v smallest),?_,rfl,rfl,?_,offered,?_⟩
    · rw [target]
      rfl
    · rw [target]
      exact TruncatedPrim.retire_rep g P s.darts rep v
    · intro a avail
      obtain ⟨b,there,le⟩ := rep.cheapest a avail
      exact (small _ b there).trans le

theorem pull_empty {g : Graph n m W} {s : State n m W} (P : Dart m→Prop) (capacity : Nat)
    (h : Agrees g s) (rep : Represents g P s.darts) (ready : Ready s)
    (empty : pull s capacity=none) : ∀ d, ¬P d := by
  cases smallest : s.queue.minimum with
  | none =>
    have least := h.minimum
    rw [smallest] at least
    intro d hit
    obtain ⟨a,found,_⟩ := rep.cheapest d hit
    have key := least (head g d)
    simp [h.keys,found] at key
  | some v =>
    obtain ⟨p,row⟩ := minimum_stored h v smallest
    have hit := (pull_at h v p smallest row capacity (ready v smallest)).1
    rw [hit] at empty
    cases empty

/-- When used on a Prim cut, the chosen original ID and its orientation
certify a safe edge of the same numbered Kruskal forest. -/
theorem pull_cut {g : Graph n m W} {s : State n m W} (S : Finset (Site n)) (capacity : Nat)
    (h : Agrees g s) (rep : Represents g (eligible g S) s.darts) (ready : Ready s)
    (d : Dart m) (next : State n m W) (got : pull s capacity=some (d,next)) :
    PullResult g (eligible g S) s d next ∧ TruncatedPrim.CutWitness g d.1 ∧
      g.edge d.1∈Kruskal.forest (TruncatedPrim.input g) := by
  have exact := pull_spec (eligible g S) capacity h rep ready d next got
  exact ⟨exact,⟨S,d,rfl,exact.chosen,exact.minimum⟩,
    TruncatedPrim.safe_minimum g S d exact.chosen exact.minimum⟩

def feed (g : Graph n m W) (s : State n m W) : List (Dart m) → State n m W × Nat
  | [] => (s,0)
  | d::ds =>
    let next := offer g s d
    let rest := feed g next.1 ds
    (rest.1,next.2+rest.2)

theorem feed_table (g : Graph n m W) (s : State n m W) (ds : List (Dart m)) :
    (feed g s ds).1.darts=TruncatedPrim.feed g s.darts ds := by
  induction ds generalizing s with
  | nil => rfl
  | cons d ds ih => simp [feed,TruncatedPrim.feed,ih,offer_table]

theorem feed_agrees {g : Graph n m W} {s : State n m W} (h : Agrees g s) (ds : List (Dart m)) :
    Agrees g (feed g s ds).1 := by
  induction ds generalizing s with
  | nil => exact h
  | cons d ds ih => exact ih (offer_agrees h d)

theorem offer_touches (g : Graph n m W) (s : State n m W) (d : Dart m) :
    (offer g s d).1.touched.length≤s.touched.length+1 := by
  cases old : read s.darts (head g d) with
  | none => simp [offer,old,insertAt]
  | some p =>
    by_cases lower : price g d<price g p <;> simp [offer,old,lower,decreaseAt]

theorem feed_touches (g : Graph n m W) (s : State n m W) (ds : List (Dart m)) :
    (feed g s ds).1.touched.length≤s.touched.length+ds.length := by
  induction ds generalizing s with
  | nil => simp [feed]
  | cons d ds ih =>
    have first := offer_touches g s d
    have rest := ih (offer g s d).1
    simp only [feed,List.length_cons]
    omega

def scan (g : Graph n m W) (A : TruncatedPrim.Rows g) (S : Finset (Site n))
    (s : State n m W) (v : Site n) : State n m W × Nat :=
  feed g s ((A.row v).filter (fun d => decide (head g d∉insert v S)))

/-- After retiring the extracted target, scan exactly its adjacency row and
recover the original cut invariant at the enlarged set. -/
theorem scan_after_pull {g : Graph n m W} (A : TruncatedPrim.Rows g) (S : Finset (Site n))
    {s next : State n m W} {d : Dart m} (rep : Represents g (eligible g S) s.darts)
    (took : PullResult g (eligible g S) s d next) :
    Agrees g (scan g A S next (head g d)).1 ∧
      Represents g (eligible g (insert (head g d) S)) (scan g A S next (head g d)).1.darts := by
  refine ⟨feed_agrees took.agrees _,?_⟩
  rw [scan,feed_table,took.retired]
  exact TruncatedPrim.scan_correct g A S s.darts rep (head g d)

theorem scan_touches (g : Graph n m W) (A : TruncatedPrim.Rows g) (S : Finset (Site n))
    (s : State n m W) (v : Site n) :
    (scan g A S s v).1.touched.length≤s.touched.length+(A.row v).length :=
  (feed_touches g s _).trans (Nat.add_le_add_left (List.length_filter_le _ _) _)

private def clearSlot (s : State n m W) (v : Site n) : State n m W :=
  let q := s.queue
  let f := q.forest
  let reset : HandledHeap.Forest n :=
    { f with
      live := set f.live v false
      parent := set f.parent v none
      left := set f.left v none
      right := set f.right v none
      firstChild := set f.firstChild v none
      degree := set f.degree v 0
      marked := set f.marked v false }
  {s with darts := write s.darts v none, queue := {q with forest := reset,key := set q.key v none}}

private def clearSlots (s : State n m W) : List (Site n) → State n m W
  | [] => s
  | x::xs => clearSlots (clearSlot s x) xs

/-- Reuse the original dense arrays. Only handles inserted in this growth
are reset, including handles retired earlier in the growth. -/
def clear (s : State n m W) : State n m W :=
  let result := clearSlots s s.touched
  {result with
    queue := {result.queue with minimum := none, forest := {result.queue.forest with firstRoot := none}}
    count := 0
    touched := []}

omit [LinearOrder W] in
private theorem clearSlots_read (s : State n m W) (sites : List (Site n)) (v : Site n) :
    let result := clearSlots s sites
    read result.darts v=(if v∈sites then none else read s.darts v) ∧
      result.queue.key.get v=(if v∈sites then none else s.queue.key.get v) ∧
      result.queue.forest.live.get v=(if v∈sites then false else s.queue.forest.live.get v) := by
  induction sites generalizing s with
  | nil => simp [clearSlots]
  | cons x xs ih =>
    have tail := ih (clearSlot s x)
    by_cases same : v=x <;> by_cases later : v∈xs <;>
      simpa [clearSlots,clearSlot,read_write,get_set,same,later] using tail


omit [LinearOrder W] in
private theorem clearSlots_topology (s : State n m W) (sites : List (Site n)) (v : Site n) :
    let result := (clearSlots s sites).queue.forest
    let prior := s.queue.forest
    result.parent.get v = (if v∈sites then none else prior.parent.get v) ∧
    result.firstChild.get v = (if v∈sites then none else prior.firstChild.get v) ∧
    result.degree.get v = (if v∈sites then 0 else prior.degree.get v) := by
  induction sites generalizing s with
  | nil => simp [clearSlots]
  | cons x xs ih =>
    have tail := ih (clearSlot s x)
    by_cases same : v=x <;> by_cases later : v∈xs <;>
      simpa [clearSlots,clearSlot,get_set,same,later] using tail

omit [LinearOrder W] in
theorem clear_topology (s : State n m W) (v : Site n) :
    let result := (clear s).queue.forest
    let prior := s.queue.forest
    result.parent.get v = (if v∈s.touched then none else prior.parent.get v) ∧
    result.firstChild.get v = (if v∈s.touched then none else prior.firstChild.get v) ∧
    result.degree.get v = (if v∈s.touched then 0 else prior.degree.get v) :=
  clearSlots_topology s s.touched v

theorem clear_reads {g : Graph n m W} {s : State n m W} (h : Agrees g s) (v : Site n) :
    read (clear s).darts v=none ∧ (clear s).queue.key.get v=none ∧
      (clear s).queue.forest.live.get v=false := by
  have result := clearSlots_read s s.touched v
  by_cases touched : v∈s.touched
  · simpa [clear,touched] using result
  · have absent : v∉TruncatedPrim.domain s.darts := touched ∘ h.logged v
    have raw : read s.darts v=none := by
      cases he : read s.darts v with
      | none => rfl
      | some d => exact (absent ((TruncatedPrim.domain_mem _ _).mpr ⟨d,he⟩)).elim
    have key : s.queue.key.get v=none := by simp [h.keys,raw]
    have live : s.queue.forest.live.get v=false := Bool.eq_false_iff.mpr (absent ∘ (h.live v).mp)
    simpa [clear,touched,raw,key,live] using result

theorem clear_agrees {g : Graph n m W} {s : State n m W} (h : Agrees g s) : Agrees g (clear s) := by
  have empty : TruncatedPrim.domain (clear s).darts=∅ := by
    ext v
    simp [TruncatedPrim.domain_mem,(clear_reads h v).1]
  refine ⟨fun v => by simp [(clear_reads h v).1,(clear_reads h v).2.1],?_,?_,?_,?_⟩
  · exact fun v => (clear_reads h v).2.1
  · intro v
    simp [empty,(clear_reads h v).2.2]
  · change 0=(TruncatedPrim.domain (clear s).darts).card
    rw [empty,Finset.card_empty]
  · simp [empty]

theorem clear_cut {g : Graph n m W} {s : State n m W} (h : Agrees g s) :
    Represents g (eligible g ∅) (clear s).darts := by
  constructor
  · intro v d got
    simp [(clear_reads h v).1] at got
  · intro d no
    simp [eligible] at no

/-- Initialization writes nine dense cells per target. Clearing writes at
most nine cells per logged insertion and can be paid for by the offers. -/
theorem feed_clear_cells (g : Graph n m W) (s : State n m W) (ds : List (Dart m)) :
    9*(feed g s ds).1.touched.length ≤ 9*(s.touched.length+ds.length) :=
  Nat.mul_le_mul_left 9 (feed_touches g s ds)

end UndirectedSSSP.HandledPrim
