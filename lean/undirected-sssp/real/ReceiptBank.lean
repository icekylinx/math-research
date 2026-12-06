import SparseActivation
import MailboxCursor
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Append-only, generation-tagged sparse mailbox bags. Removing a bag on
splitting or serving a leaf retires its whole materialized list, including
stale receipts. Only its current live receipts are forwarded. -/
namespace UndirectedSSSP.ReceiptBank
open scoped BigOperators
open UndirectedSSSP.MailboxCursor (Cell W)
variable {V A : Type*} [DecidableEq V] [DecidableEq A]
noncomputable section

structure Bank (V A : Type*) where
  home : V → Option (A × Nat)
  bin : A → List (V × Nat)
  serial : Nat

def empty : Bank V A := ⟨fun _ => none,fun _ => [],0⟩

structure Valid (b : Bank V A) : Prop where
  stored : ∀ {v a t}, b.home v = some (a,t) → (v,t) ∈ b.bin a
  fresh : ∀ {a v t}, (v,t) ∈ b.bin a → t ≤ b.serial
  bags : ∀ a, (b.bin a).Nodup

omit [DecidableEq V] [DecidableEq A] in
theorem valid_empty : Valid (empty : Bank V A) := by
  refine ⟨?_,?_,fun _ => .nil⟩
  · intro v a t h; cases h
  · intro a v t h; cases h

def installed (b : Bank V A) (v : V) (key : A) := (b.home v).map Prod.fst = some key
instance (b : Bank V A) (v : V) (key : A) : Decidable (installed b v key) := inferInstanceAs (Decidable (_=_))

/-- A nonmoving decrease writes no receipt. Genuine moves append exactly
one fresh record to exactly one addressed bag. -/
def put (b : Bank V A) (v : V) (a : A) : Bank V A :=
  if installed b v a then b else
  ⟨Function.update b.home v (some (a,b.serial+1)),Function.update b.bin a ((v,b.serial+1)::b.bin a),b.serial+1⟩

theorem put_valid {b : Bank V A} (inv : Valid b) (v : V) (a : A) : Valid (put b v a) := by
  by_cases already : installed b v a
  · simpa [put,already] using inv
  · simp only [put,if_neg already]
    refine ⟨?_,?_,?_⟩
    · intro u c t placed
      change Function.update b.home v (some (a,b.serial+1)) u = _ at placed
      change (u,t) ∈ Function.update b.bin a ((v,b.serial+1)::b.bin a) c
      by_cases same : u=v
      · subst u
        simp only [Function.update_self,Option.some.injEq,Prod.mk.injEq] at placed
        obtain ⟨rfl,rfl⟩ := placed
        simp
      · rw [Function.update_of_ne same] at placed
        by_cases eq : c=a
        · subst c; simp [inv.stored placed]
        · simpa [Function.update_of_ne eq] using inv.stored placed
    · intro c u t mem
      change (u,t) ∈ Function.update b.bin a ((v,b.serial+1)::b.bin a) c at mem
      by_cases eq : c=a
      · subst c; rw [Function.update_self] at mem
        rcases List.mem_cons.mp mem with same | old
        · exact (congrArg Prod.snd same).le
        · exact (inv.fresh old).trans (Nat.le_succ _)
      · rw [Function.update_of_ne eq] at mem
        exact (inv.fresh mem).trans (Nat.le_succ _)
    · intro c
      change (Function.update b.bin a ((v,b.serial+1)::b.bin a) c).Nodup
      by_cases eq : c=a
      · subst c; rw [Function.update_self]
        exact List.nodup_cons.mpr ⟨fun bad => (Nat.not_succ_le_self _) (inv.fresh bad),inv.bags _⟩
      · simpa [Function.update_of_ne eq] using inv.bags c

/-- Retiring a settled handle never inserts or scans an old receipt. -/
def retire (b : Bank V A) (v : V) : Bank V A := {b with home := Function.update b.home v none}

omit [DecidableEq A] in
theorem retire_valid {b : Bank V A} (inv : Valid b) (v : V) : Valid (retire b v) := by
  refine ⟨?_,inv.fresh,inv.bags⟩
  intro u a t mem
  by_cases eq : u=v
  · subst u; simp [retire] at mem
  · exact inv.stored (by simpa [retire,Function.update_of_ne eq] using mem)

def live (b : Bank V A) (a : A) : List V :=
  ((b.bin a).filter (fun r => decide (b.home r.1=some (a,r.2)))).map Prod.fst

omit [DecidableEq V] in
theorem live_iff {b : Bank V A} (inv : Valid b) (a : A) (v : V) :
    v ∈ live b a ↔ ∃ t, b.home v=some (a,t) := by
  constructor
  · intro mem
    obtain ⟨⟨u,t⟩,selected,eq⟩ := List.mem_map.mp mem
    subst v
    exact ⟨t,of_decide_eq_true (List.mem_filter.mp selected).2⟩
  · rintro ⟨t,home⟩
    exact List.mem_map.mpr ⟨(v,t),List.mem_filter.mpr ⟨inv.stored home,decide_eq_true home⟩,rfl⟩

omit [DecidableEq V] in
theorem live_unique {b : Bank V A} (inv : Valid b) (a : A) : (live b a).Nodup := by
  apply List.Nodup.map_on ?_ ((inv.bags a).filter _)
  intro x hx y hy eq
  apply Prod.ext eq
  have first := of_decide_eq_true (List.mem_filter.mp hx).2
  have second := of_decide_eq_true (List.mem_filter.mp hy).2
  rw [eq] at first
  exact congrArg (fun p : A × Nat => p.2) (Option.some.inj (first.symm.trans second))

/-- Clear only the listed live IDs, in one pass over that list. -/
def clear (home : V → Option (A × Nat)) : List V → V → Option (A × Nat)
  | [] => home
  | x::xs => clear (Function.update home x none) xs

omit [DecidableEq A] in
theorem clear_spec (h : V → Option (A × Nat)) (xs : List V) (v : V) :
    clear h xs v = if v∈xs then none else h v := by
  induction xs generalizing h with
  | nil => simp [clear]
  | cons x xs ih => by_cases eq : v=x <;> by_cases mem : v∈xs <;> simp_all [clear,Function.update_of_ne]

def drain (b : Bank V A) (a : A) : Bank V A :=
  ⟨clear b.home (live b a),Function.update b.bin a [],b.serial⟩

/-- The same drain is called for subdivision redistribution and for final
leaf activation. A stale entry is never copied into a child or examined
again after the drain of its own physical bag. -/
theorem drain_valid {b : Bank V A} (inv : Valid b) (a : A) : Valid (drain b a) := by
  refine ⟨?_,?_,?_⟩
  · intro v c t mem
    change clear b.home (live b a) v = _ at mem
    rw [clear_spec] at mem
    split at mem <;> rename_i inBag
    · contradiction
    · have different : c≠a := fun eq => inBag ((live_iff inv _ _).mpr ⟨t,eq ▸ mem⟩)
      simpa [drain,Function.update_of_ne different] using inv.stored mem
  · intro c v t mem
    by_cases eq : c=a
    · subst c; simp [drain] at mem
    · exact inv.fresh (a := c) (v := v) (by simpa [drain,Function.update_of_ne eq] using mem)
  · intro c
    by_cases eq : c=a
    · subst c; simp [drain]
    · simpa [drain,Function.update_of_ne eq] using inv.bags c

section Count
variable [Fintype A]

def mass (b : Bank V A) := ∑ a, (b.bin a).length

omit [DecidableEq V] in
private theorem mass_at (b : Bank V A) (a : A) : mass b = (b.bin a).length+∑i ∈ Finset.univ.erase a, (b.bin i).length := by
  unfold mass
  exact (Finset.add_sum_erase Finset.univ (fun i => (b.bin i).length) (Finset.mem_univ a)).symm

theorem put_mass (b : Bank V A) (v : V) (a : A) :
    mass (put b v a) = mass b + (if installed b v a then 0 else 1) := by
  by_cases same : installed b v a
  · simp [put,same]
  · rw [mass_at (put b v a) a,mass_at b a]
    simp only [put,if_neg same,Function.update_self,List.length_cons]
    have eq : (∑ i ∈ Finset.univ.erase a, (Function.update b.bin a ((v,b.serial+1)::b.bin a) i).length) =
        ∑ i ∈ Finset.univ.erase a, (b.bin i).length := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
    rw [eq]; omega

/-- Count all receipts physically inspected, including stale ones. -/
theorem drain_mass (b : Bank V A) (a : A) : (b.bin a).length+mass (drain b a)=mass b := by
  rw [mass_at (drain b a) a,mass_at b a]
  simp only [drain,Function.update_self,List.length_nil,zero_add]
  apply congrArg (fun t => (b.bin a).length+t)
  apply Finset.sum_congr rfl
  intro i hi
  rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]

inductive Traffic : Bank V A → Nat → Nat → Bank V A → Prop
  | initial (b) : Traffic b 0 0 b
  | write : Traffic a issued inspections b → Traffic a (issued+(if installed b v k then 0 else 1)) inspections (put b v k)
  | remove : Traffic a issued inspections b → Traffic a issued inspections (retire b v)
  | splitOrServe : Traffic a issued inspections b → Traffic a issued (inspections+(b.bin k).length) (drain b k)

omit [Fintype A] in
private theorem valid_traffic {initial final : Bank V A} {i j : Nat} (h : Traffic initial i j final) (p : Valid initial) : Valid final := by
  induction h with
  | initial => exact p
  | write _ ih => exact put_valid ih _ _
  | remove _ ih => exact retire_valid ih _
  | splitOrServe _ ih => exact drain_valid ih _

theorem all_inspections {first last : Bank V A} {writes reads : Nat} (trace : Traffic first writes reads last) :
    reads+mass last = writes+mass first := by
  induction trace with
  | initial => omega
  | write _ ih => rw [put_mass]; omega
  | remove _ ih => exact ih
  | splitOrServe _ ih => rw [Nat.add_assoc,drain_mass]; exact ih

end Count

section Exposed
variable {B C : Type*} [DecidableEq B] [DecidableEq C]

abbrev Handle (C : Type*) := C × Nat × Nat

def address (box : C) (c : Cell) : Handle C := (box,c.start,c.shape.height)

/-- Immediately before a slot is exposed, the front cell is a singleton.
Every pending vertex records its first surviving affordable dyadic cell.
The latter inequalities are proved by MailboxCursor.first_cell for decreases
and by MailboxCursor.split_correct for child redistribution. -/
structure Located (pool : Bank V (Handle C)) (s : ThresholdCalendar.State V W)
    (owner : V → B) (box : B → C) (front : C → Nat) (cut : C → Nat → W) : Prop where
  locate : ∀ v∈s.pending, ∃ c t,
    pool.home v=some (address (box (owner v)) c,t) ∧ front (box (owner v)) ≤ c.start ∧
    (c.start=front (box (owner v)) → c.shape.height=0) ∧
    s.label v ≤ cut (box (owner v)) (MailboxCursor.last c) ∧
    ∀ j, front (box (owner v))≤j → j<c.start → cut (box (owner v)) j<s.label v
  retired : ∀ v, v ∉ s.pending → pool.home v=none

omit [DecidableEq V] [DecidableEq B] in
/-- Reading only the addressed physical bag gives exactly the receipt
predicate needed by the sparse atom visits. This includes exact equality
with the deadline and an unrelated adjacent comparison component. -/
theorem exposed_release {pool : Bank V (Handle C)} (safe : Valid pool)
    {s : ThresholdCalendar.State V W} {owner : V → B} {box : B → C} {front : C → Nat} {cut : C → Nat → W}
    (view : Located pool s owner box front cut) (c : C) :
    SparseActivation.Released s owner (fun b => box b=c) (cut c (front c)) (live pool (c,front c,0)) := by
  intro v
  rw [live_iff safe]
  constructor
  · rintro ⟨t,home⟩
    have pending : v ∈ s.pending := by
      by_contra no
      rw [view.retired v no] at home
      cases home
    obtain ⟨p,t',placed,_,_,enough,_⟩ := view.locate v pending
    have same : address (box (owner v)) p=(c,front c,0) := congrArg Prod.fst (Option.some.inj (placed.symm.trans home))
    have cl : box (owner v)=c := congrArg Prod.fst same
    have lower : p.start=front c := congrArg (fun a : Handle C => a.2.1) same
    have height : p.shape.height=0 := congrArg (fun a : Handle C => a.2.2) same
    refine ⟨pending,cl,?_⟩
    simpa [MailboxCursor.last,MailboxCursor.past,lower,height,cl] using enough
  · rintro ⟨pending,cl,eligible⟩
    obtain ⟨p,t,placed,after,leaf,_,before⟩ := view.locate v pending
    have first : p.start=front (box (owner v)) := by
      apply le_antisymm _ after
      apply le_of_not_gt
      intro later
      have missed := before _ le_rfl later
      rw [cl] at missed
      exact (not_le_of_gt missed) eligible
    have h0 := leaf first
    refine ⟨t,?_⟩
    simpa [address,first,h0,cl] using placed

/-- Actual leaf-to-local-heap composition, with the real receipt bag as the
only trigger source. Its wake count is bounded by this barrier's removals. -/
theorem physical_slot {pool : Bank V (Handle C)} (safe : Valid pool)
    {s : ThresholdCalendar.State V W} {owner : V → B} {box : B → C} {front : C → Nat} {cut : C → Nat → W}
    {adj : V → List (V × W)} {seed d : V → W} (m : MultiBox.Metric adj seed d)
    (st : MultiBox.CorrectState adj seed d s) (view : Located pool s owner box front cut) (c : C)
    (cross : SparseActivation.Needed adj owner d s (fun b => box b=c) (cut c (front c))) :
    let rs := live pool (c,front c,0)
    let out := SparseActivation.slot adj owner (cut c (front c)) rs s
    MultiBox.CorrectState adj seed d out ∧
      (∀ x, box (owner x)=c → d x≤cut c (front c) → x ∉ out.pending) ∧
      (SparseActivation.waking owner rs).length+out.pending.length ≤ s.pending.length := by
  have receipts := exposed_release safe view c
  have correct := SparseActivation.slot_correct m s st _ _ _ receipts cross
  exact ⟨correct.1,correct.2.2,SparseActivation.slot_wakes _ _ _ _ receipts⟩

end Exposed

end
end UndirectedSSSP.ReceiptBank
