import NativeSoftBodyGrowingDelivery
import NativeBucketVolume

/-! At most two root notifications per original registered ticket. Build a
stable calendar once from the true registration, then pop elapsed slabs from
its front even when the outer agenda skips disabled roots. -/

noncomputable section
namespace UndirectedSSSP.NativeSoftBodyHomeCalendar
open NativeSoftBodyFrontierTransaction (Carry Valid)
open NativeSoftBodyGrowingDelivery (note noted)
open IndexedPassiveRetirement (Addressing)
open ClosedPhysicalRoot (Book)

abbrev Event (n : Nat) := Nat × Fin n
abbrev Slabs (n : Nat) := List (List (Event n))

def events (addr : Addressing T n) (home : Fin n→Nat) (tickets : List T) : List (Event n) :=
  tickets.flatMap fun t =>
    let i := addr.slot t
    [(home i,i),(home i+1,i)]

def bucket {n : Nat} (r : Nat) (e : Event n) : Option (Fin r) :=
  if h : e.1<r then some ⟨e.1,h⟩ else none

def arrange (addr : Addressing T n) (home : Fin n→Nat) (r : Nat) (tickets : List T) : Slabs n :=
  let rows := BusinessIndex.bucketed (bucket r) (events addr home tickets)
  (List.finRange r).map rows.get

def mass (xs : Slabs n) := (xs.map List.length).sum

theorem bound (addr : Addressing T n) (home : Fin n→Nat) (r : Nat) (tickets : List T) :
    mass (arrange addr home r tickets)≤2*tickets.length := by
  have size : (events addr home tickets).length=2*tickets.length := by
    induction tickets with
    | nil => rfl
    | cons t ts ih => simp only [events,List.flatMap_cons,List.length_cons,List.length_append,List.length_nil] at ih ⊢;omega
  have total := NativeBucketVolume.bucket_mass (bucket r) (events addr home tickets)
  simpa only [mass,arrange,List.map_map,Function.comp_def,size] using total

theorem registered (addr : Addressing T n) (home : Fin n→Nat) (r : Nat) (tickets : List T)
    (t : T) (included : t∈tickets) (i : Fin r) (due : i.val=home (addr.slot t) ∨ i.val=home (addr.slot t)+1) :
    ∃xs,(arrange addr home r tickets)[i.val]?=some xs ∧ (i.val,addr.slot t)∈xs := by
  let rows := BusinessIndex.bucketed (bucket r) (events addr home tickets)
  refine ⟨rows.get i,?_,?_⟩
  · have hit : (List.finRange r)[i.val]?=some i := by
      rw [List.getElem?_eq_getElem (by simpa using i.isLt)]
      simp
    simp [arrange,List.getElem?_map,hit,rows]
  · rw [show rows.get i=_ from BusinessIndex.bucketed_at _ _ i]
    refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨t,included,?_⟩,?_⟩
    · rcases due with eq | eq <;> simp [eq]
    · simp [bucket,i.isLt]

def send (owner : Fin n→Option (Fin b)) (s : Carry n b) (xs : List (Event n)) : Carry n b :=
  xs.foldl (fun raw e => note owner raw e.2) s

theorem sent {A T : Type} [DecidableEq T] (addr : Addressing T n) (owner : Fin n→Option (Fin b))
    (home : Fin n→Nat) (degree : T→Nat) (book : Book A T) (s : Carry n b)
    (valid : Valid addr owner home degree book s) (xs : List (Event n)) :
    let next := send owner s xs
    Valid addr owner home degree book next ∧ next.arrivals=s.arrivals+xs.length ∧
      ∀x j,x∈next.inbox.pending.get j ↔ x∈s.inbox.pending.get j ∨ (owner x=some j ∧ ∃e∈xs,e.2=x) := by
  induction xs generalizing s with
  | nil => simp [send,valid]
  | cons e xs ih =>
    let after_ := note owner s e.2
    have step := NativeSoftBodyPending.offered owner s.inbox valid.base.2.1 e.2
    obtain ⟨ok,read,members⟩ := ih after_ (noted owner addr home degree book s valid e.2)
    refine ⟨ok,?_,?_⟩
    · change (send owner after_ xs).arrivals=s.arrivals+(e::xs).length
      rw [read]
      change s.arrivals+1+xs.length=s.arrivals+(xs.length+1)
      omega
    · intro x j
      change x∈(send owner after_ xs).inbox.pending.get j ↔ _
      rw [members]
      change ((x∈(NativeSoftBodyPending.offer owner s.inbox e.2).pending.get j ∨ _) ↔ _)
      rw [step.2]
      constructor
      · rintro ((⟨eq,belongs⟩ | old) | ⟨belongs,e',hx,at_⟩)
        · subst x;exact .inr ⟨belongs,e,by simp,rfl⟩
        · exact .inl old
        · exact .inr ⟨belongs,e',List.mem_cons_of_mem _ hx,at_⟩
      · rintro (old | ⟨belongs,e',hx,at_⟩)
        · exact .inl (.inr old)
        · rcases List.mem_cons.mp hx with eq | tail
          · subst e';exact .inl (.inl ⟨at_.symm,by simpa only [at_] using belongs⟩)
          · exact .inr ⟨belongs,e',tail,at_⟩

structure Cursor (n : Nat) where
  rest : Slabs n
  reads : Nat
  delivered : Nat

def openAt (owner : Fin n→Option (Fin b)) : Nat→Cursor n→Carry n b→Cursor n × Carry n b
  | 0,c,s => (c,s)
  | k+1,c,s =>
    match c.rest with
    | [] => (c,s)
    | xs::tail =>
      let next := send owner s xs
      openAt owner k ⟨tail,c.reads+1,c.delivered+(next.arrivals-s.arrivals)⟩ next

theorem opened {A T : Type} [DecidableEq T] (addr : Addressing T n) (owner : Fin n→Option (Fin b))
    (home : Fin n→Nat) (degree : T→Nat) (book : Book A T) (fuel : Nat) (c : Cursor n) (s : Carry n b)
    (valid : Valid addr owner home degree book s) :
    let next := openAt owner fuel c s
    Valid addr owner home degree book next.2 ∧
      next.1.delivered+mass next.1.rest=c.delivered+mass c.rest ∧
      next.1.reads+next.1.rest.length=c.reads+c.rest.length ∧ next.1.rest=c.rest.drop fuel := by
  induction fuel generalizing c s with
  | zero => exact ⟨valid,rfl,rfl,by simp [openAt]⟩
  | succ k ih =>
    cases old : c.rest with
    | nil => simp [openAt,old,valid]
    | cons xs tail =>
      let next := send owner s xs
      have ready := sent addr owner home degree book s valid xs
      let other : Cursor n := ⟨tail,c.reads+1,c.delivered+(next.arrivals-s.arrivals)⟩
      have done_ := ih other next ready.1
      have sum : next.arrivals=s.arrivals+xs.length := ready.2.1
      simp only [openAt,old,List.drop_succ_cons]
      refine ⟨done_.1,?_,?_,done_.2.2.2⟩
      · have paid := done_.2.1
        change (openAt owner k other next).1.delivered+mass (openAt owner k other next).1.rest=
          (c.delivered+(next.arrivals-s.arrivals))+mass tail at paid
        change (openAt owner k other next).1.delivered+mass (openAt owner k other next).1.rest=
          c.delivered+mass (xs::tail)
        change (openAt owner k other next).1.delivered+mass (openAt owner k other next).1.rest=
          c.delivered+(xs.length+mass tail)
        omega
      · have paid := done_.2.2.1
        change (openAt owner k other next).1.reads+(openAt owner k other next).1.rest.length=c.reads+1+tail.length at paid
        simpa only [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using paid

end UndirectedSSSP.NativeSoftBodyHomeCalendar
