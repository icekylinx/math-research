import NativeSoftBodyReadyHeap

/-! A sparse, stable handled-heap execution of the physical callback. The
journal returned by this loop contains precisely the same writes in the same
order as the indexed transaction. Its counters record actual handled updates,
position visits and heap rebuilds. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyHeapClosure
open scoped NNReal
open IndexedPassiveRetirement (TicketOrder Storage Addressing Cursor)
open NativeSoftBodyReadyHeap (Heap Atlas rankKey edit winner Decreases)
open HeapDeleteCost (workPotential)
open NativePendingPriority (Retirements)

variable {T : Type} [DecidableEq T] (addr : Addressing T n) (order : TicketOrder T)
variable (admit : T → ℝ≥0 → Prop) [∀x z,Decidable (admit x z)]

structure Meter (order : TicketOrder T) where
  heap : Heap order
  work : Nat
  positions : Nat
  rebuilds : Nat

def install (s : Meter order) (t : T) (value : Option ℝ≥0) : Meter order :=
  let indices := order.positions t
  let r := edit order s.heap indices value
  ⟨r.heap,s.work+r.work+1,s.positions+indices.length,s.rebuilds+r.rebuilds⟩

def seed (price : T→Option ℝ≥0) (s : Meter order) (xs : List T) :=
  xs.foldl (fun q t => install order q t (price t)) s

def Paid (a b : Meter order) (requests : Nat) : Prop :=
  b.work+workPotential b.heap.forest+31*a.positions+257*(order.entries.size.log2+1)*a.rebuilds≤
    a.work+workPotential a.heap.forest+31*b.positions+257*(order.entries.size.log2+1)*b.rebuilds+requests

omit [DecidableEq T] in
private theorem install_ok {before after : T→Option ℝ≥0} (s : Meter order) (valid : Atlas order before s.heap)
    (t : T) (away : ∀x,x≠t → before x=after x) :
    let out := install order s t (after t)
    Atlas order after out.heap ∧ Paid order s out 1 := by
  obtain ⟨ok,bill⟩ := NativeSoftBodyReadyHeap.refresh order valid t away
  refine ⟨ok,?_⟩
  unfold Paid install
  dsimp only
  simp only [Nat.mul_add] at bill ⊢
  omega

omit [DecidableEq T] in
private theorem compose {a b c : Meter order} {i j : Nat} (h : Paid order a b i) (k : Paid order b c j) :
    Paid order a c (i+j) := by unfold Paid at *;omega

private theorem seed_ok (price before : T→Option ℝ≥0) (s : Meter order) (valid : Atlas order before s.heap)
    (xs : List T) :
    let out := seed order price s xs
    Atlas order (fun x => if x∈xs then price x else before x) out.heap ∧ Paid order s out xs.length := by
  induction xs generalizing s before with
  | nil => simpa [seed,Paid] using valid
  | cons t xs ih =>
    let now := install order s t (price t)
    let middle := fun x => if x=t then price x else before x
    obtain ⟨ok,bill⟩ := install_ok order (after:=middle) s valid t (fun x diff => by simp only [middle,ite_eq_right diff])
    have center : middle t=price t := ite_eq_left rfl
    rw [center] at ok bill
    obtain ⟨later,total⟩ := ih middle now ok
    have eq : (fun x => if x∈xs then price x else middle x) = fun x => if x∈t::xs then price x else before x := by
      funext x
      by_cases same : x=t <;> by_cases inside : x∈xs <;> simp [middle,same,inside]
    exact ⟨eq ▸ later,by
      change Paid order s (seed order price now xs) (xs.length+1)
      rw [Nat.add_comm];exact compose order bill total⟩

def price (store : Storage n ℝ≥0) := RawRetirement.eligible (store.view addr) admit

structure State (order : TicketOrder T) (n : Nat) where
  store : Storage n ℝ≥0
  meter : Meter order
  touched : List T
  pops : Nat
  writes : Nat

def start (empty : Heap order) (store : Storage n ℝ≥0) (xs : List T) : State order n :=
  ⟨store,seed order (price addr admit store) ⟨empty,0,0,0⟩ xs,xs,0,0⟩

def Good (s : State order n) := Atlas order (price addr admit s.store) s.meter.heap

def Empty (order : TicketOrder T) (q : Heap order) := Atlas order (fun _=>none) q

omit [DecidableEq T] in
theorem blank : Empty order (HandledHeap.blank order.entries.size NativeSoftBodyReadyHeap.Key) :=
  ⟨⟨HeapOfferReadiness.blank_invariant ..,HeapDegreeHistory.empty_certified _⟩,fun _ => by simp [HandledHeap.blank,Vector.get]⟩

omit [DecidableEq T] in
theorem empty_credit (q : Heap order) (good : Empty order q) : workPotential q.forest=0 := by
  have clear (i) : q.forest.live.get i=false := Bool.eq_false_iff.mpr (fun seen => by
    obtain ⟨k,key⟩ := (good.1.heap.keyLive i).mp seen
    rw [good.2] at key
    contradiction)
  suffices HandledHeap.potential q.forest=0 by simp [workPotential,this]
  apply Finset.sum_eq_zero
  intro i _
  change (if q.forest.live.get i then (_ : Nat) else 0)=0
  rw [clear];rfl

theorem started_ready (q : Heap order) (empty : Empty order q) (store : Storage n ℝ≥0) (xs : List T)
    (covers : NativeSoftBodyFrontier.ReadyFrontier addr order admit store xs) :
    Good addr order admit (start addr order admit q store xs) ∧
    Paid order ⟨q,0,0,0⟩ (start addr order admit q store xs).meter xs.length := by
  obtain ⟨ok,work⟩ := seed_ok order (price addr admit store) (fun _ => none) ⟨q,0,0,0⟩ empty xs
  refine ⟨⟨ok.1,?_⟩,work⟩
  intro i
  rw [show (start addr order admit q store xs).meter.heap=(seed order (price addr admit store) ⟨q,0,0,0⟩ xs).heap from rfl,ok.2]
  let x := NativeSoftBodyReadyHeap.item order i
  have listed : x∈order.entries.toList := List.mem_of_getElem? (by simpa only [Array.getElem?_toList,x,NativeSoftBodyReadyHeap.item] using
    (Array.getElem?_eq_getElem i.isLt) : order.entries.toList[i.val]?=some x)
  by_cases known : x∈xs
  · exact congrArg _ (ite_eq_left known)
  · have missing : price addr admit store x=none := by
      cases value : price addr admit store x with
      | none => rfl
      | some z =>
        exact (known (covers x listed z value)).elim
    change (if x∈xs then price addr admit store x else none).map _=(price addr admit store x).map _
    rw [ite_eq_right known,missing]

theorem started (q : Heap order) (empty : Empty order q) (store : Storage n ℝ≥0) (xs : List T)
    (covers : NativeSoftBodyFrontier.Frontier addr order store xs) :
    Good addr order admit (start addr order admit q store xs) ∧
    Paid order ⟨q,0,0,0⟩ (start addr order admit q store xs).meter xs.length :=
  started_ready addr order admit q empty store xs (NativeSoftBodyFrontier.ready_of_finite addr order admit store xs covers)

def update (store : Storage n ℝ≥0) (s : State order n) (t : T) : State order n :=
  {s with store, meter:=install order s.meter t (price addr admit store t),touched:=t::s.touched}

def write (s : State order n) (t : T) (p : ℝ≥0) : State order n :=
  {(update addr order admit (s.store.write addr t p) s t) with writes:=s.writes+1}

def pop (s : State order n) (t : T) (p : ℝ≥0) : State order n :=
  {(update addr order admit (s.store.mark addr t p) s t) with pops:=s.pops+1}

def relax (p : ℝ≥0) : List (T×ℝ≥0) → State order n → State order n
  | [],s => s
  | (t,w)::rest,s => relax p rest (write addr order admit s t (p+w))

def run (rows : T→List (T×ℝ≥0)) : Nat → State order n → State order n
  | 0,s => s
  | fuel+1,s =>
    match winner order s.meter.heap with
    | none => s
    | some (t,z) => run rows fuel (relax addr order admit z (rows t) (pop addr order admit s t z))

private theorem write_good (s : State order n) (good : Good addr order admit s) (t : T) (p : ℝ≥0) :
    Good addr order admit (write addr order admit s t p) ∧ Paid order s.meter (write addr order admit s t p).meter 1 := by
  exact install_ok order s.meter good t (fun x away => by
    dsimp only [price,write,update]
    rw [Storage.write_view]
    simp only [RawRetirement.eligible,RawRetirement.write,ite_eq_right away])

private theorem pop_good (s : State order n) (good : Good addr order admit s) (t : T) (p : ℝ≥0) :
    Good addr order admit (pop addr order admit s t p) ∧ Paid order s.meter (pop addr order admit s t p).meter 1 := by
  exact install_ok order s.meter good t (fun x away => by
    dsimp only [price,pop,update]
    rw [Storage.mark_view]
    simp only [RawRetirement.eligible,RawRetirement.mark,ite_eq_right away])

def Agrees (s : State order n) (v : Retirements T ℝ≥0 n) :=
  s.store=v.cursor.store ∧ s.touched=v.touched

private theorem relaxed (p : ℝ≥0) (xs : List (T×ℝ≥0)) (s : State order n) (v : Retirements T ℝ≥0 n)
    (good : Good addr order admit s) (sync : Agrees order s v) :
    let out := relax addr order admit p xs s
    Good addr order admit out ∧ Agrees order out (NativePendingPriority.retireRows addr order admit p xs v) ∧
      Paid order s.meter out.meter xs.length ∧ out.pops=s.pops ∧ out.writes=s.writes+xs.length := by
  induction xs generalizing s v with
  | nil => exact ⟨good,sync,by simp [Paid,relax],rfl,rfl⟩
  | cons tw xs ih =>
    obtain ⟨t,w⟩ := tw
    let now := write addr order admit s t (p+w)
    let next : Retirements T ℝ≥0 n := ⟨Cursor.offer addr order admit v.cursor t (p+w),t::v.touched⟩
    have same : Agrees order now next := ⟨congrArg (fun b : Storage n ℝ≥0 => b.write addr t (p+w)) sync.1,congrArg (t::·) sync.2⟩
    obtain ⟨ok,bill⟩ := write_good addr order admit s good t (p+w)
    obtain ⟨valid,eq,cost,pp,ww⟩ := ih now next ok same
    exact ⟨valid,eq,by
      change Paid order s.meter (relax addr order admit p xs now).meter (xs.length+1)
      rw [Nat.add_comm];exact compose order bill cost,pp,by
      change (relax addr order admit p xs now).writes=s.writes+(xs.length+1)
      change (relax addr order admit p xs now).writes=s.writes+1+xs.length at ww;omega⟩

theorem replay (rows : T→List (T×ℝ≥0)) (fuel : Nat) (s : State order n) (v : Retirements T ℝ≥0 n)
    (good : Good addr order admit s) (sync : Agrees order s v) (ref : v.cursor.Valid addr order admit) :
    let out := run addr order admit rows fuel s
    Good addr order admit out ∧ Agrees order out (NativePendingPriority.runTracked addr order admit rows fuel v) ∧
      out.pops≥s.pops ∧ out.writes≥s.writes ∧
      Paid order s.meter out.meter (out.pops-s.pops+(out.writes-s.writes)) := by
  induction fuel generalizing s v with
  | zero => exact ⟨good,sync,le_rfl,le_rfl,by simp [run,Paid]⟩
  | succ fuel ih =>
    have best := NativeSoftBodyReadyHeap.winner_exact order good
    have cached := order.best_eq ref
    change winner order s.meter.heap=RawRetirement.minimum (RawRetirement.eligible (s.store.view addr) admit) order.entries.toList at best
    rw [sync.1,←cached] at best
    cases pick : v.cursor.tournament.best with
    | none =>
      rw [run,best,pick,NativePendingPriority.runTracked,pick]
      exact ⟨good,sync,le_rfl,le_rfl,by simp [Paid]⟩
    | some tw =>
      obtain ⟨t,z⟩ := tw
      let now := pop addr order admit s t z
      let next : Retirements T ℝ≥0 n := ⟨Cursor.finish addr order admit v.cursor t z,t::v.touched⟩
      have same : Agrees order now next := ⟨congrArg (fun b : Storage n ℝ≥0 => b.mark addr t z) sync.1,congrArg (t::·) sync.2⟩
      obtain ⟨popOk,popPaid⟩ := pop_good addr order admit s good t z
      let before := relax addr order admit z (rows t) now
      let prior := NativePendingPriority.retire addr order admit rows v t z
      obtain ⟨valid,eq,fees,pops,writes⟩ := relaxed addr order admit z (rows t) now next popOk same
      have ref' : prior.cursor.Valid addr order admit := by
        change (NativePendingPriority.retireRows addr order admit z (rows t) next).cursor.Valid addr order admit
        rw [NativePendingPriority.retireRows_exact]
        exact Cursor.retire_valid addr order admit rows v.cursor ref t z
      obtain ⟨final,agree,pc,wc,paid⟩ := ih before prior valid eq ref'
      rw [run,best,pick,NativePendingPriority.runTracked,pick]
      let out := run addr order admit rows fuel before
      change before.pops=s.pops+1 at pops
      change before.writes=s.writes+(rows t).length at writes
      change before.pops≤out.pops at pc
      change before.writes≤out.writes at wc
      refine ⟨final,agree,by change out.pops≥s.pops;omega,by change out.writes≥s.writes;omega,?_⟩
      have total := compose order popPaid (compose order fees paid)
      change Paid order s.meter out.meter (out.pops-s.pops+(out.writes-s.writes))
      change Paid order s.meter out.meter (1+((rows t).length+(out.pops-before.pops+(out.writes-before.writes)))) at total
      convert total using 1; omega

def close (q : Heap order) (rows : T→List (T×ℝ≥0)) (store : Storage n ℝ≥0) (xs : List T) :=
  run addr order admit rows order.entries.size (start addr order admit q store xs)

theorem actual_ready (q : Heap order) (empty : Empty order q) (rows : T→List (T×ℝ≥0))
    (store : Storage n ℝ≥0) (xs : List T) (found : NativeSoftBodyFrontier.ReadyFrontier addr order admit store xs) :
    let out := close addr order admit q rows store xs
    let ref := NativeSoftBodyFrontier.run addr order admit rows store xs
    out.store=ref.cursor.store ∧ out.touched=ref.touched ∧
      Paid order ⟨q,0,0,0⟩ out.meter (xs.length+out.pops+out.writes) := by
  let s := start addr order admit q store xs
  let v : Retirements T ℝ≥0 n := ⟨NativeSoftBodyFrontier.init addr order admit store xs,xs⟩
  have valid : v.cursor.Valid addr order admit := by
    change (NativeSoftBodyFrontier.init addr order admit store xs).Valid addr order admit
    rw [NativeSoftBodyFrontier.init_eq_ready addr order admit store xs found]
    exact Cursor.init_valid addr order admit store
  obtain ⟨ok,entered⟩ := started_ready addr order admit q empty store xs found
  have run_ := replay addr order admit rows order.entries.size s v ok ⟨rfl,rfl⟩ valid
  let out := close addr order admit q rows store xs
  have paid := run_.2.2.2.2
  change Paid order s.meter out.meter (out.pops-0+(out.writes-0)) at paid
  simp only [Nat.sub_zero] at paid
  refine ⟨run_.2.1.1,run_.2.1.2,?_⟩
  simpa only [Nat.add_assoc] using compose order entered paid

theorem actual (q : Heap order) (empty : Empty order q) (rows : T→List (T×ℝ≥0))
    (store : Storage n ℝ≥0) (xs : List T) (found : NativeSoftBodyFrontier.Frontier addr order store xs) :
    let out := close addr order admit q rows store xs
    let ref := NativeSoftBodyFrontier.run addr order admit rows store xs
    out.store=ref.cursor.store ∧ out.touched=ref.touched ∧
      Paid order ⟨q,0,0,0⟩ out.meter (xs.length+out.pops+out.writes) :=
  actual_ready addr order admit q empty rows store xs (NativeSoftBodyFrontier.ready_of_finite addr order admit store xs found)

structure Page where
  count : Nat
  heap : HandledHeap.Queue count NativeSoftBodyReadyHeap.Key
  blank : heap=HandledHeap.blank count NativeSoftBodyReadyHeap.Key

def pages (rows : Vector (Array T) b) : Vector Page b :=
  rows.map fun xs => ⟨xs.size,HandledHeap.blank xs.size NativeSoftBodyReadyHeap.Key,rfl⟩

omit [DecidableEq T] in
theorem page_count (rows : Vector (Array T) b) (i : Fin b) : ((pages rows).get i).count=(rows.get i).size :=
  congrArg Page.count (Vector.getElem_map ..)

def Page.atOrder (p : Page) (order : TicketOrder T) (eq : p.count=order.entries.size) : Heap order :=
  cast (congrArg (fun k => HandledHeap.Queue k NativeSoftBodyReadyHeap.Key) eq) p.heap

omit [DecidableEq T] in
theorem Page.empty (p : Page) (order : TicketOrder T) (eq : p.count=order.entries.size) :
    Empty order (p.atOrder order eq) := by
  rcases p with ⟨k,q,rfl⟩
  dsimp only at eq
  subst k
  exact NativeSoftBodyHeapClosure.blank order

/-- Only the canonical physical slot of a decoded ticket contributes.
Unused addresses of the backing store can decode to a fallback handle. -/
def retired (done_ : T→Option ℝ≥0) : Finset (Fin n) :=
  Finset.univ.filter fun i => addr.slot (addr.decode i)=i ∧ (done_ (addr.decode i)).isSome

def stock (weight : T→Nat) (done_ : T→Option ℝ≥0) := ∑i ∈ retired addr done_,weight (addr.decode i)

theorem stock_mark (weight : T→Nat) (done_ : T→Option ℝ≥0) (t : T) (v : ℝ≥0) (fresh : done_ t=none) :
    stock addr weight (RawRetirement.mark done_ t v)=stock addr weight done_+weight t := by
  have absent : addr.slot t∉retired addr done_ := by simp [retired,addr.decode_slot,fresh]
  have changed : retired addr (RawRetirement.mark done_ t v)=insert (addr.slot t) (retired addr done_) := by
    ext i
    simp only [retired,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert]
    by_cases same : i=addr.slot t
    · subst i; simp [RawRetirement.mark,addr.decode_slot]
    · by_cases canonical : addr.slot (addr.decode i)=i
      · have neq : addr.decode i≠t := fun eq => same (canonical.symm.trans (congrArg addr.slot eq))
        simp [RawRetirement.mark,canonical,neq,same]
      · simp [canonical,same]
  simp only [stock,changed,Finset.sum_insert absent,addr.decode_slot]
  omega

omit [DecidableEq T] in
theorem stock_le (done_ : T→Option ℝ≥0) : stock addr (fun _ => 1) done_≤n := by
  simpa [stock] using Finset.card_le_univ (retired addr done_)

def rowVolume (weight : T→Nat) := ∑i ∈ (Finset.univ.filter fun i => addr.slot (addr.decode i)=i),weight (addr.decode i)

omit [DecidableEq T] in
theorem stock_capacity (weight : T→Nat) (done_ : T→Option ℝ≥0) : stock addr weight done_≤rowVolume addr weight := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.1⟩
  · intros; omega

private theorem relax_stock (z : ℝ≥0) (xs : List (T×ℝ≥0)) (s : State order n)
    (good : Good addr order admit s) :
    let out := relax addr order admit z xs s
    Good addr order admit out ∧ (out.store.view addr).done=(s.store.view addr).done ∧ out.pops=s.pops ∧
      out.writes=s.writes+xs.length := by
  induction xs generalizing s with
  | nil => exact ⟨good,rfl,rfl,rfl⟩
  | cons tw xs ih =>
    obtain ⟨t,w⟩ := tw
    let now := write addr order admit s t (z+w)
    obtain ⟨ok,unchanged,count,rows⟩ := ih now (write_good addr order admit s good t _).1
    refine ⟨ok,unchanged,count,?_⟩
    change (relax addr order admit z xs now).writes=s.writes+1+xs.length at rows
    change (relax addr order admit z xs now).writes=s.writes+(xs.length+1)
    omega

theorem run_stock (rows : T→List (T×ℝ≥0)) (fuel : Nat) (s : State order n) (good : Good addr order admit s) :
    let out := run addr order admit rows fuel s
    let volume := fun weight st => stock addr weight (Storage.view addr st).done
    out.pops+volume (fun _ => 1) s.store=s.pops+volume (fun _ => 1) out.store ∧
      out.writes+volume (fun t => (rows t).length) s.store=s.writes+volume (fun t => (rows t).length) out.store := by
  induction fuel generalizing s with
  | zero => exact ⟨rfl,rfl⟩
  | succ fuel ih =>
    cases chosen : winner order s.meter.heap with
    | none => exact ⟨by simp [run,chosen],by simp [run,chosen]⟩
    | some pair =>
      obtain ⟨t,z⟩ := pair
      have found := (NativeSoftBodyReadyHeap.winner_exact order good).symm.trans chosen
      have law := RawRetirement.minimum_spec (price addr admit s.store) order.entries.toList
      rw [found] at law
      have fresh := (RawRetirement.eligible_some.mp law.2.1).1
      let marked := pop addr order admit s t z
      let next := relax addr order admit z (rows t) marked
      obtain ⟨valid,unchanged,pp,ww⟩ := relax_stock addr order admit z (rows t) marked (pop_good addr order admit s good t z).1
      have done_ : (next.store.view addr).done=RawRetirement.mark (s.store.view addr).done t z :=
        unchanged.trans (congrArg RawRetirement.Bank.done (Storage.mark_view addr s.store t z))
      have fixed := stock_mark addr (fun _ => 1) _ t z fresh
      have edges := stock_mark addr (fun a => (rows a).length) _ t z fresh
      obtain ⟨pops,writes⟩ := ih next valid
      simp only [run,chosen]
      change next.pops=s.pops+1 at pp
      change next.writes=s.writes+(rows t).length at ww
      dsimp only at pops writes
      rw [done_,fixed,pp] at pops
      rw [done_,edges,ww] at writes
      constructor
      · change (run addr order admit rows fuel next).pops+stock addr (fun _ => 1) (s.store.view addr).done=
          s.pops+stock addr (fun _ => 1) ((run addr order admit rows fuel next).store.view addr).done
        omega
      · change (run addr order admit rows fuel next).writes+stock addr (fun t => (rows t).length) (s.store.view addr).done=
          s.writes+stock addr (fun t => (rows t).length) ((run addr order admit rows fuel next).store.view addr).done
        omega

theorem close_stock (q : Heap order) (empty : Empty order q) (rows : T→List (T×ℝ≥0)) (store : Storage n ℝ≥0)
    (xs : List T) (found : NativeSoftBodyFrontier.ReadyFrontier addr order admit store xs) :
    let out := close addr order admit q rows store xs
    out.pops+stock addr (fun _ => 1) (store.view addr).done=stock addr (fun _ => 1) (out.store.view addr).done ∧
      out.writes+stock addr (fun t => (rows t).length) (store.view addr).done=
        stock addr (fun t => (rows t).length) (out.store.view addr).done := by
  simpa only [close,start,Nat.zero_add] using run_stock addr order admit rows order.entries.size
    (start addr order admit q store xs) (started_ready addr order admit q empty store xs found).1

end UndirectedSSSP.NativeSoftBodyHeapClosure
