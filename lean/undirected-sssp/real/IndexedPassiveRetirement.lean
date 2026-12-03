import NativeRoles
import IndexedNativeCalendar

/-! A stable minimum tournament for passive original-edge retirement.
Leaf positions use the actual ticket order, so ties agree with the
reference callback. A raw write refreshes just its own tournament path. -/

namespace UndirectedSSSP.IndexedPassiveRetirement

open UndirectedSSSP.Hardening (Length)

variable {T D : Type*} [Length D] [DecidableRel (fun (x y : D) => x ≤ y)]

abbrev Candidate (T D : Type*) := Option (T × D)

def bestOf (first later : Candidate T D) : Candidate T D :=
  match first, later with
  | none, found => found
  | found, none => found
  | some x, some y => if x.2 ≤ y.2 then some x else some y

@[simp] theorem bestOf_none_left (x : Candidate T D) : bestOf none x = x := by cases x <;> rfl
@[simp] theorem bestOf_none_right (x : Candidate T D) : bestOf x none = x := by cases x <;> rfl

theorem bestOf_assoc (x y z : Candidate T D) : bestOf (bestOf x y) z = bestOf x (bestOf y z) := by
  cases x with
  | none => simp
  | some a =>
    cases y with
    | none => simp
    | some b =>
      cases z with
      | none => simp
      | some c =>
        by_cases ab : a.2 ≤ b.2 <;> by_cases bc : b.2 ≤ c.2
        · have ac : a.2 ≤ c.2 := Length.trans ab bc
          simp [bestOf,ab,bc,ac]
        · simp [bestOf,ab,bc]
        · simp [bestOf,ab,bc]
        · have ac : ¬ a.2 ≤ c.2 := fun ac =>
            ab (Length.trans ac ((Length.total b.2 c.2).resolve_left bc))
          simp [bestOf,ab,bc,ac]

def reduce (xs : List (Candidate T D)) : Candidate T D :=
  xs.foldr bestOf none

theorem reduce_append (xs ys : List (Candidate T D)) :
    reduce (xs ++ ys) = bestOf (reduce xs) (reduce ys) := by
  induction xs with
  | nil => simp [reduce]
  | cons x xs ih =>
    change bestOf x (reduce (xs ++ ys)) = bestOf (bestOf x (reduce xs)) (reduce ys)
    rw [ih,bestOf_assoc]

/-- Node widths are cached; replacement follows one path and updates
each cached winner from its two children. -/
inductive Tournament (T D : Type*) where
  | leaf : Candidate T D → Tournament T D
  | node : Nat → Candidate T D → Tournament T D → Tournament T D → Tournament T D

def Tournament.best : Tournament T D → Candidate T D
  | .leaf winner | .node _ winner _ _ => winner

def join (half : Nat) (left right : Tournament T D) : Tournament T D :=
  .node half (bestOf left.best right.best) left right

def build (values : Nat → Candidate T D) (start : Nat) : Nat → Tournament T D
  | 0 => .leaf (values start)
  | h+1 => join (2^h) (build values start h) (build values (start+2^h) h)

def replace (index : Nat) (value : Candidate T D) : Tournament T D → Tournament T D
  | .leaf _ => .leaf value
  | .node half _ left right =>
    if index < half then join half (replace index value left) right
    else join half left (replace (index-half) value right)

/-- The tree contains exactly the consecutive positions of the given
block, including any empty leaves used as power-of-two padding. -/
inductive Fits : (Nat → Candidate T D) → Nat → Tournament T D → Prop
  | leaf {values} : Fits values 0 (.leaf (values 0))
  | branch {values h left right} :
    Fits values h left → Fits (fun i => values (i+2^h)) h right →
      Fits values (h+1) (join (2^h) left right)

theorem Fits.congr {values next : Nat → Candidate T D} {h : Nat} {tree : Tournament T D}
    (prior : Fits values h tree) (same : ∀ i, i < 2^h → values i = next i) : Fits next h tree := by
  induction prior generalizing next with
  | @leaf values =>
    rw [same 0 (by decide)]
    exact .leaf
  | @branch values h left right _ _ il ir =>
    have width : 2^(h+1) = 2^h+2^h := by rw [pow_succ,Nat.mul_two]
    refine .branch (il (fun i hi => same i ?_)) (ir (fun i hi => same (i+2^h) ?_))
    all_goals omega

theorem build_fits (values : Nat → Candidate T D) (start h : Nat) :
    Fits (fun i => values (i+start)) h (build values start h) := by
  induction h generalizing start with
  | zero => simpa [build] using (Fits.leaf (values := fun i => values (i+start)))
  | succ h ih =>
    apply Fits.branch (ih start)
    apply (ih (start+2^h)).congr
    intro i _
    congr 1
    omega

theorem replace_fits {values : Nat → Candidate T D} {h : Nat} {tree : Tournament T D}
    (prior : Fits values h tree) (index : Nat) (inside : index < 2^h) (value : Candidate T D) :
    Fits (fun i => if i = index then value else values i) h (replace index value tree) := by
  induction prior generalizing index with
  | @leaf values =>
    have atZero : index = 0 := by omega
    subst index
    simpa only [replace,ite_true] using
      (Fits.leaf (values := fun i => if i = 0 then value else values i))
  | @branch values h left right prevLeft prevRight il ir =>
    have width : 2^(h+1) = 2^h+2^h := by rw [pow_succ,Nat.mul_two]
    by_cases first : index < 2^h
    · simp only [join,replace,ite_eq_left first]
      apply Fits.branch (il index first)
      apply prevRight.congr
      intro j _
      have ne : j+2^h ≠ index := by omega
      simp only [ite_eq_right ne]
    · simp only [join,replace,ite_eq_right first]
      apply Fits.branch (prevLeft.congr (fun j bound => ?_))
        ((ir (index-2^h) (by omega)).congr (fun j bound => ?_))
      · have ne : j ≠ index := by omega
        simp only [ite_eq_right ne]
      · have eq : j = index-2^h ↔ j+2^h = index := by omega
        simp only [eq]

theorem Fits.best_eq {values : Nat → Candidate T D} {h : Nat} {tree : Tournament T D}
    (valid : Fits values h tree) :
    tree.best = reduce (List.ofFn fun i : Fin (2^h) => values i.val) := by
  induction valid with
  | leaf => simp [Tournament.best,reduce,List.ofFn_succ]
  | @branch values h left right _ _ il ir =>
    change bestOf left.best right.best = _
    rw [il,ir]
    have width : 2^(h+1) = 2^h+2^h := by rw [pow_succ,Nat.mul_two]
    have split : (List.ofFn fun i : Fin (2^(h+1)) => values i.val) =
        (List.ofFn fun i : Fin (2^h+2^h) => values i.val) := by
      apply List.ext_getElem
      · simpa only [List.length_ofFn] using width
      · simp
    rw [split,List.ofFn_add,reduce_append]
    simp

/-- The left-biased tournament has exactly the original priority rule,
including ties, even when unused positions are padded. -/
theorem reduce_ticket_lookup (price : T → Option D) (sites : List T) (capacity : Nat)
    (enough : sites.length ≤ capacity) :
    reduce (List.ofFn fun i : Fin capacity => sites[i.val]?.bind (fun t => (price t).map (t, ·))) =
      RawRetirement.minimum price sites := by
  induction sites generalizing capacity with
  | nil =>
    change reduce (List.ofFn fun _ : Fin capacity => (none : Candidate T D)) = none
    rw [List.ofFn_const]
    clear enough
    induction capacity with
    | zero => rfl
    | succ capacity ih => simpa only [reduce,List.replicate_succ,List.foldr_cons,bestOf_none_left] using ih
  | cons site rest ih =>
    cases capacity with
    | zero => simp at enough
    | succ k =>
      have restBound : rest.length ≤ k := by simpa using enough
      rw [List.ofFn_succ]
      change bestOf ((price site).map (site, ·))
        (reduce (List.ofFn fun i : Fin k => rest[i.val]?.bind (fun t => (price t).map (t, ·)))) = _
      rw [ih k restBound,RawRetirement.minimum]
      cases price site <;> cases RawRetirement.minimum price rest <;> rfl


section Addressing

variable {n : Nat}

structure Addressing (T : Type*) (n : Nat) where
  slot : T → Fin n
  decode : Fin n → T
  decode_slot : ∀ t, decode (slot t) = t

theorem Addressing.slot_injective (addr : Addressing T n) : Function.Injective addr.slot := by
  intro x y eq
  rw [← addr.decode_slot x, ← addr.decode_slot y,eq]

structure TicketOrder (T : Type*) where
  entries : Array T
  positions : T → List Nat
  positions_exact : ∀ t i, i ∈ positions t ↔ entries[i]? = some t

/-- Bucket the original numbered ticket positions by direct role address.
Duplicate tickets retain every position and the original leftmost tie. -/
def ticketOrder (addr : Addressing T n) (sites : List T) : TicketOrder T := by
  let key := fun x : T × Nat => some (addr.slot x.1)
  let table := BusinessIndex.bucketed key sites.zipIdx
  refine ⟨sites.toArray,fun a => (table.get (addr.slot a)).map Prod.snd,?_⟩
  intro t i
  rw [show table.get (addr.slot t) = (sites.zipIdx).filter (fun w => decide (key w = some (addr.slot t))) from
    BusinessIndex.bucketed_at key sites.zipIdx (addr.slot t)]
  rw [List.getElem?_toArray]
  rw [← List.mk_mem_zipIdx_iff_getElem?]
  constructor
  · rintro h
    obtain ⟨⟨x,j⟩,found,rfl⟩ := List.mem_map.mp h
    have eq := Option.some.inj (of_decide_eq_true (List.mem_filter.mp found).2)
    exact addr.slot_injective eq ▸ (List.mem_filter.mp found).1
  · intro found
    exact List.mem_map.mpr ⟨(t,i),List.mem_filter.mpr ⟨found,decide_eq_true rfl⟩,rfl⟩

def TicketOrder.height (order : TicketOrder T) : Nat := order.entries.size.log2+1

theorem TicketOrder.fits (order : TicketOrder T) : order.entries.size < 2^order.height :=
  Nat.lt_log2_self

def TicketOrder.query (order : TicketOrder T) (price : T → Option D) (i : Nat) : Candidate T D :=
  order.entries[i]?.bind (fun t => (price t).map (t, ·))

def TicketOrder.init (order : TicketOrder T) (price : T → Option D) : Tournament T D :=
  build (order.query price) 0 order.height

theorem TicketOrder.init_fits (order : TicketOrder T) (price : T → Option D) :
    Fits (order.query price) order.height (order.init price) :=
  (build_fits (order.query price) 0 order.height).congr (fun _ _ => rfl)

theorem TicketOrder.best_eq (order : TicketOrder T) {price : T → Option D}
    {tree : Tournament T D} (ready : Fits (order.query price) order.height tree) :
    tree.best = RawRetirement.minimum price order.entries.toList := by
  rw [ready.best_eq]
  simpa only [TicketOrder.query,Array.getElem?_toList] using
    reduce_ticket_lookup price order.entries.toList (2^order.height) (by simpa using order.fits.le)

private def replaceMany (positions : List Nat) (value : Candidate T D) (tree : Tournament T D) :
    Tournament T D := positions.foldl (fun current i => replace i value current) tree

private theorem replaceMany_fits {values : Nat → Candidate T D} {h : Nat} {tree : Tournament T D}
    (prior : Fits values h tree) (positions : List Nat)
    (inside : ∀ i ∈ positions, i < 2^h) (value : Candidate T D) :
    Fits (fun i => if i ∈ positions then value else values i) h (replaceMany positions value tree) := by
  induction positions generalizing values tree with
  | nil => simpa [replaceMany] using prior
  | cons first rest ih =>
    apply (ih (replace_fits prior first (inside _ (List.mem_cons_self ..)) value)
      (fun i member => inside i (List.mem_cons_of_mem _ member))).congr
    intro i _
    by_cases atFirst : i = first <;> by_cases inRest : i ∈ rest <;> simp [atFirst,inRest]

def TicketOrder.refresh (order : TicketOrder T) (price : T → Option D) (t : T) (tree : Tournament T D) :
    Tournament T D :=
  replaceMany (order.positions t) ((price t).map (t, ·)) tree

theorem TicketOrder.refresh_fits (order : TicketOrder T) (t : T) {old next : T → Option D}
    {tree : Tournament T D} (prior : Fits (order.query old) order.height tree)
    (same : ∀ a, a ≠ t → old a = next a) :
    Fits (order.query next) order.height (order.refresh next t tree) := by
  have inside (i : Nat) (found : i ∈ order.positions t) : i < 2^order.height := by
    have within := (Array.getElem?_eq_some_iff.mp ((order.positions_exact t i).mp found)).1
    exact within.trans order.fits
  apply (replaceMany_fits prior (order.positions t) inside ((next t).map (t, ·))).congr
  intro i bound
  by_cases listed : i ∈ order.positions t
  · rw [ite_eq_left listed]
    simp only [TicketOrder.query,(order.positions_exact t i).mp listed,Option.bind_some]
  · rw [ite_eq_right listed]
    unfold TicketOrder.query
    cases read : order.entries[i]? with
    | none => rfl
    | some a =>
      have ne : a ≠ t := fun h => listed ((order.positions_exact t i).mpr (h ▸ read))
      simp only [Option.bind_some,same a ne]

/-- A subsequent callback supplies only the tickets whose eligibility can
have changed. The untouched portion of the tournament stays shared. -/
def TicketOrder.refreshMany (order : TicketOrder T) (price : T → Option D)
    (changed : List T) (tree : Tournament T D) : Tournament T D :=
  changed.foldl (fun current a => order.refresh price a current) tree

theorem TicketOrder.refreshMany_fits (order : TicketOrder T) (changed : List T) {old next : T → Option D}
    {tree : Tournament T D} (prior : Fits (order.query old) order.height tree)
    (same : ∀ a, a ∉ changed → old a = next a) :
    Fits (order.query next) order.height (order.refreshMany next changed tree) := by
  classical
  induction changed generalizing old tree with
  | nil =>
    change Fits (order.query next) order.height tree
    apply prior.congr
    intro i _
    have eq : old = next := funext (fun a => same a (by simp))
    rw [eq]
  | cons first rest ih =>
    let middle := fun a => if a=first then next a else old a
    have midFits := order.refresh_fits first (next := middle) prior (fun a ne => by simp [middle,ne])
    have equal : order.refresh middle first tree = order.refresh next first tree := by simp [TicketOrder.refresh,middle]
    rw [equal] at midFits
    apply ih midFits
    intro a absent
    by_cases hit : a = first
    · simp [middle,hit]
    · exact (ite_eq_right hit).trans (same a (fun h => (List.mem_cons.mp h).elim hit absent))

structure Storage (n : Nat) (D : Type*) where
  raw : Vector (Option D) n
  done : Vector (Option D) n

def Storage.view (addr : Addressing T n) (store : Storage n D) : RawRetirement.Bank T D :=
  ⟨fun t => store.raw.get (addr.slot t),fun t => store.done.get (addr.slot t)⟩

def Storage.load (addr : Addressing T n) (bank : RawRetirement.Bank T D) : Storage n D :=
  ⟨Vector.ofFn (fun i => bank.raw (addr.decode i)),Vector.ofFn (fun i => bank.done (addr.decode i))⟩

omit [Length D] [DecidableRel (fun (x y : D) => x ≤ y)] in
theorem Storage.load_view (addr : Addressing T n) (bank : RawRetirement.Bank T D) :
    (Storage.load addr bank).view addr = bank := by
  have read (f : T → Option D) (t : T) :
      (Vector.ofFn fun i => f (addr.decode i)).get (addr.slot t) = f t :=
    (Vector.getElem_ofFn (addr.slot t).isLt).trans (congrArg f (addr.decode_slot t))
  cases bank with
  | mk raw done =>
    exact (RawRetirement.Bank.mk.injEq ..).mpr ⟨funext (read raw),funext (read done)⟩

def Storage.write (addr : Addressing T n) (store : Storage n D) (t : T) (value : D) : Storage n D :=
  let i := addr.slot t
  {store with raw := store.raw.set i.val (RawRetirement.improved (store.raw.get i) value) i.isLt}

def Storage.mark (addr : Addressing T n) (store : Storage n D) (t : T) (value : D) : Storage n D :=
  let i := addr.slot t
  {store with done := store.done.set i.val (some value) i.isLt}

variable [DecidableEq T]

private theorem Storage.write_view (addr : Addressing T n) (store : Storage n D) (t : T) (value : D) :
    (store.write addr t value).view addr =
      ⟨RawRetirement.write (store.view addr).raw t value,(store.view addr).done⟩ := by
  simp only [Storage.view,RawRetirement.Bank.mk.injEq]
  refine ⟨?_,rfl⟩
  funext x
  by_cases same : x=t
  · subst x
    rw [RawRetirement.write,ite_eq_left rfl]
    exact Vector.getElem_set_self (addr.slot t).isLt
  · have ne : (addr.slot x).val ≠ (addr.slot t).val := fun eq => same (addr.slot_injective (Fin.ext eq))
    rw [RawRetirement.write,ite_eq_right same]
    exact Vector.getElem_set_ne (addr.slot t).isLt (addr.slot x).isLt (Ne.symm ne)

omit [Length D] [DecidableRel (fun (x y : D) => x ≤ y)] in
private theorem Storage.mark_view (addr : Addressing T n) (store : Storage n D) (t : T) (value : D) :
    (store.mark addr t value).view addr =
      ⟨(store.view addr).raw,RawRetirement.mark (store.view addr).done t value⟩ := by
  simp only [Storage.view,RawRetirement.Bank.mk.injEq]
  refine ⟨rfl,?_⟩
  funext x
  by_cases same : x=t
  · subst x
    rw [RawRetirement.mark,ite_eq_left rfl]
    exact Vector.getElem_set_self (addr.slot t).isLt
  · have ne : (addr.slot x).val ≠ (addr.slot t).val := fun eq => same (addr.slot_injective (Fin.ext eq))
    rw [RawRetirement.mark,ite_eq_right same]
    exact Vector.getElem_set_ne (addr.slot t).isLt (addr.slot x).isLt (Ne.symm ne)

end Addressing

section Cursor

variable {n : Nat}
variable (addr : Addressing T n) (order : TicketOrder T)
variable (admit : T → D → Prop) [∀ a z, Decidable (admit a z)]

structure Cursor (T D : Type*) (n : Nat) where
  store : Storage n D
  tournament : Tournament T D

def Cursor.Valid (cursor : Cursor T D n) : Prop :=
  Fits (order.query (RawRetirement.eligible (cursor.store.view addr) admit)) order.height cursor.tournament

def Cursor.init (store : Storage n D) : Cursor T D n :=
  ⟨store,order.init (RawRetirement.eligible (store.view addr) admit)⟩

theorem Cursor.init_valid (store : Storage n D) :
    (Cursor.init addr order admit store).Valid addr order admit :=
  order.init_fits _

/-- Carry the previous tournament into a new callback. External writes
and changed cut admissions contribute their actual touched addresses. -/
def Cursor.reseed (cursor : Cursor T D n) (store : Storage n D) (changed : List T) : Cursor T D n :=
  ⟨store,order.refreshMany (RawRetirement.eligible (store.view addr) admit) changed cursor.tournament⟩

theorem Cursor.reseed_valid {prior : T → D → Prop} [∀ a z, Decidable (prior a z)]
    (cursor : Cursor T D n) (valid : cursor.Valid addr order prior)
    (store : Storage n D) (changed : List T)
    (same : ∀ a, a ∉ changed →
      RawRetirement.eligible (cursor.store.view addr) prior a =
        RawRetirement.eligible (store.view addr) admit a) :
    (Cursor.reseed addr order admit cursor store changed).Valid addr order admit :=
  order.refreshMany_fits changed valid same

variable [DecidableEq T]

def Cursor.offer (cursor : Cursor T D n) (dest : T) (price : D) : Cursor T D n :=
  let store := cursor.store.write addr dest price
  ⟨store,order.refresh (RawRetirement.eligible (store.view addr) admit) dest cursor.tournament⟩

private theorem Cursor.offer_valid (cursor : Cursor T D n) (valid : cursor.Valid addr order admit)
    (dest : T) (price : D) :
    (Cursor.offer addr order admit cursor dest price).Valid addr order admit := by
  apply order.refresh_fits dest valid
  intro a untouched
  simp only [Cursor.offer,Storage.write_view]
  simp only [RawRetirement.eligible,RawRetirement.write,ite_eq_right untouched]

def Cursor.finish (cursor : Cursor T D n) (ticket : T) (price : D) : Cursor T D n :=
  let store := cursor.store.mark addr ticket price
  ⟨store,order.refresh (RawRetirement.eligible (store.view addr) admit) ticket cursor.tournament⟩

private theorem Cursor.finish_valid (cursor : Cursor T D n) (valid : cursor.Valid addr order admit)
    (ticket : T) (price : D) :
    (Cursor.finish addr order admit cursor ticket price).Valid addr order admit := by
  apply order.refresh_fits ticket valid
  intro a untouched
  simp only [Cursor.finish,Storage.mark_view]
  simp only [RawRetirement.eligible,RawRetirement.mark,ite_eq_right untouched]

def Cursor.relax (price : D) : List (T × D) → Cursor T D n → Cursor T D n
  | [], cursor => cursor
  | (dest,weight)::rest,cursor => Cursor.relax price rest (Cursor.offer addr order admit cursor dest (price+weight))

private theorem Cursor.relax_valid (price : D) (rows : List (T × D)) (cursor : Cursor T D n)
    (valid : cursor.Valid addr order admit) :
    (Cursor.relax addr order admit price rows cursor).Valid addr order admit := by
  induction rows generalizing cursor with
  | nil => exact valid
  | cons row rest ih =>
    exact ih _ (Cursor.offer_valid addr order admit cursor valid row.1 (price+row.2))

private theorem Cursor.relax_view (price : D) (rows : List (T × D)) (cursor : Cursor T D n) :
    (Cursor.relax addr order admit price rows cursor).store.view addr =
      ⟨RawRetirement.relax (cursor.store.view addr).raw price rows,(cursor.store.view addr).done⟩ := by
  induction rows generalizing cursor with
  | nil => simp only [Cursor.relax,RawRetirement.relax]
  | cons row rest ih =>
    rcases row with ⟨dest,weight⟩
    rw [Cursor.relax,ih]
    change (⟨RawRetirement.relax ((cursor.store.write addr dest (price+weight)).view addr).raw price rest,
      ((cursor.store.write addr dest (price+weight)).view addr).done⟩ : RawRetirement.Bank T D) = _
    rw [Storage.write_view]
    rfl

def Cursor.retire (rows : T → List (T × D)) (cursor : Cursor T D n) (ticket : T) (price : D) : Cursor T D n :=
  Cursor.relax addr order admit price (rows ticket) (Cursor.finish addr order admit cursor ticket price)

private theorem Cursor.retire_valid (rows : T → List (T × D)) (cursor : Cursor T D n)
    (valid : cursor.Valid addr order admit) (ticket : T) (price : D) :
    (Cursor.retire addr order admit rows cursor ticket price).Valid addr order admit :=
  Cursor.relax_valid addr order admit price _ _ (Cursor.finish_valid addr order admit cursor valid ticket price)

private theorem Cursor.retire_view (rows : T → List (T × D)) (cursor : Cursor T D n)
    (ticket : T) (price : D) :
    (Cursor.retire addr order admit rows cursor ticket price).store.view addr =
      RawRetirement.retire (cursor.store.view addr) rows ticket price := by
  rw [Cursor.retire,Cursor.relax_view]
  change (⟨RawRetirement.relax ((cursor.store.mark addr ticket price).view addr).raw price (rows ticket),
    ((cursor.store.mark addr ticket price).view addr).done⟩ : RawRetirement.Bank T D) = _
  rw [Storage.mark_view]
  rfl

/-- Use the cached winner, refresh the finished ticket, and visit only its
literal outgoing raw rows until the current cut has no admissible work. -/
def Cursor.run (rows : T → List (T × D)) : Nat → Cursor T D n → Cursor T D n
  | 0,cursor => cursor
  | fuel+1,cursor => match cursor.tournament.best with
    | none => cursor
    | some (ticket,price) => Cursor.run rows fuel (Cursor.retire addr order admit rows cursor ticket price)

theorem Cursor.run_exact (rows : T → List (T × D)) (fuel : Nat) (cursor : Cursor T D n)
    (valid : cursor.Valid addr order admit) :
    let final := Cursor.run addr order admit rows fuel cursor
    final.store.view addr =
      RawRetirement.run admit rows order.entries.toList fuel (cursor.store.view addr) ∧
      final.Valid addr order admit := by
  induction fuel generalizing cursor with
  | zero => exact ⟨rfl,valid⟩
  | succ fuel ih =>
    have top := order.best_eq valid
    cases selected : RawRetirement.minimum (RawRetirement.eligible (cursor.store.view addr) admit)
      order.entries.toList with
    | none => simp only [Cursor.run,RawRetirement.run,top,selected,valid,and_self]
    | some pair =>
      rcases pair with ⟨ticket,price⟩
      have next := ih (Cursor.retire addr order admit rows cursor ticket price)
        (Cursor.retire_valid addr order admit rows cursor valid ticket price)
      rw [Cursor.retire_view] at next
      simpa only [Cursor.run,RawRetirement.run,top,selected] using next

end Cursor

section Native

open scoped NNReal
open NativeCuts (Clock Cut)
open NativeRoles (Address)
open PhysicalBusiness (Body GraphRows)
open ProxyCalendar (Fire)
open ClosedPhysicalRoot (Book Ports)

local instance : Clock ℝ := ProxyCalendar.realClock

variable {n : Nat} {T A V E : Type*} [DecidableEq T]
variable {g : OriginalOutput.Graph V ℝ≥0 E} {point : T → V}

def roleAddresses (source : Fin n) : Addressing (Address n) (8*n) :=
  ⟨Address.index,fun i => Address.decode source i.val,Address.decode_index source⟩

/-- A callback may initialize its cursor once from the entry bank. The
inner closure performs only constant-time inspections of the cached
minimum and indexed changes for retired tickets and their physical rows. -/
noncomputable def passive (addr : Addressing T n) (order : TicketOrder T) (rows : GraphRows g point)
    (gate : Fire → T → ℝ≥0 → Bool) (fire : Fire) (old : Body T) : Body T :=
  let event : RawRetirement.Event T ℝ≥0 := ⟨[],gate fire⟩
  let admit := RawRetirement.InCut event
  let initial := Cursor.init addr order admit (Storage.load addr old.bank)
  let closed := Cursor.run addr order admit rows.internal order.entries.size initial
  {old with bank := closed.store.view addr}

theorem passive_exact (addr : Addressing T n) (order : TicketOrder T) (rows : GraphRows g point)
    (ordered : order.entries.toList = rows.tickets)
    (gate : Fire → T → ℝ≥0 → Bool) (fire : Fire) (old : Body T) :
    passive addr order rows gate fire old = rows.passive gate fire old := by
  let event : RawRetirement.Event T ℝ≥0 := ⟨[],gate fire⟩
  let store := Storage.load addr old.bank
  have run := (Cursor.run_exact addr order (RawRetirement.InCut event) rows.internal order.entries.size _
    (Cursor.init_valid addr order (RawRetirement.InCut event) store)).1
  have count : order.entries.size = rows.tickets.length := by
    simpa using congrArg List.length ordered
  unfold passive PhysicalBusiness.GraphRows.passive
  change {old with bank := (Cursor.run addr order (RawRetirement.InCut event) rows.internal order.entries.size
      (Cursor.init addr order (RawRetirement.InCut event) store)).store.view addr} = _
  rw [run,ordered,count]
  simp only [Cursor.init,store,Storage.load_view]
  rfl

/-- Reuse the current finite storage and prior tournament. The calendar
passes the addresses affected by newly delivered receipts or cut changes. -/
noncomputable def resume (addr : Addressing T n) (order : TicketOrder T) (rows : GraphRows g point)
    (gate : Fire → T → ℝ≥0 → Bool) (fire : Fire) (old : Body T)
    (cursor : Cursor T ℝ≥0 n) (store : Storage n ℝ≥0) (changed : List T) : Body T × Cursor T ℝ≥0 n :=
  let event : RawRetirement.Event T ℝ≥0 := ⟨[],gate fire⟩
  let admit := RawRetirement.InCut event
  let entry := Cursor.reseed addr order admit cursor store changed
  let closed := Cursor.run addr order admit rows.internal order.entries.size entry
  ({old with bank := closed.store.view addr},closed)

theorem resume_exact (addr : Addressing T n) (order : TicketOrder T) (rows : GraphRows g point)
    (ordered : order.entries.toList = rows.tickets)
    (gate : Fire → T → ℝ≥0 → Bool) (fire : Fire) (old : Body T)
    (prior : RawRetirement.Event T ℝ≥0) (cursor : Cursor T ℝ≥0 n)
    (before : cursor.Valid addr order (RawRetirement.InCut prior))
    (store : Storage n ℝ≥0) (bank : store.view addr = old.bank) (changed : List T)
    (same : ∀ t, t ∉ changed →
      RawRetirement.eligible (cursor.store.view addr) (RawRetirement.InCut prior) t =
        RawRetirement.eligible (store.view addr) (RawRetirement.InCut ⟨[],gate fire⟩) t) :
    let out := resume addr order rows gate fire old cursor store changed
    out.1 = rows.passive gate fire old ∧ out.2.Valid addr order (RawRetirement.InCut ⟨[],gate fire⟩) := by
  let event : RawRetirement.Event T ℝ≥0 := ⟨[],gate fire⟩
  let admit := RawRetirement.InCut event
  have valid := Cursor.reseed_valid addr order admit cursor before store changed same
  obtain ⟨exactBank,finalValid⟩ := Cursor.run_exact addr order admit rows.internal order.entries.size
    (Cursor.reseed addr order admit cursor store changed) valid
  refine ⟨?_,finalValid⟩
  have count : order.entries.size = rows.tickets.length := by
    simpa using congrArg List.length ordered
  unfold resume PhysicalBusiness.GraphRows.passive
  change {old with bank := (Cursor.run addr order admit rows.internal order.entries.size
      (Cursor.reseed addr order admit cursor store changed)).store.view addr} = _
  rw [exactBank,ordered,count]
  simp only [Cursor.reseed,bank]
  rfl

/-- A closed-root transaction with a tournament passive phase and the
existing two-bucket physical and ready delivery. -/
noncomputable def work {a r : Nat} {ports : Ports A T} {rows : GraphRows g point}
    (addr : Addressing T n) (order : TicketOrder T) (dispatch : IndexedNativeCalendar.Dispatch ports rows a r)
    (cuts : A → Cut ℝ) (site : A) (key : ℝ) (book : Book A T) : Book A T × List (WindowExhaustion.Offer A) :=
  let fire := ClosedPhysicalRoot.event ports site key book.next
  let snapshot := passive addr order rows (ClosedPhysicalRoot.gate ports cuts) fire book.physical
  let result := IndexedNativeCalendar.deliver dispatch site fire snapshot (fun y => cuts (ports.destination y))
  let log := result.2.map (ScalarExecution.Proposal.written fire)
  let localRows := result.2.filter (fun q => q.target.root == ports.root)
  (⟨result.1,book.next+1,(site,fire)::book.events,log++book.offers,(fire,snapshot)::book.samples⟩,
    localRows.map (fun q => ⟨ports.destination q.target,q.scalar,q.frontier.endpoint⟩))

theorem work_exact {a r : Nat} {ports : Ports A T} {rows : GraphRows g point}
    (addr : Addressing T n) (order : TicketOrder T) (ordered : order.entries.toList = rows.tickets)
    (dispatch : IndexedNativeCalendar.Dispatch ports rows a r) (cuts : A → Cut ℝ)
    (site : A) (key : ℝ) (book : Book A T) :
    work addr order dispatch cuts site key book = ClosedPhysicalRoot.work ports rows cuts site key book := by
  simp only [work,ClosedPhysicalRoot.work,passive_exact addr order rows ordered,
    IndexedNativeCalendar.deliver_same dispatch site key book.next]

end Native

end UndirectedSSSP.IndexedPassiveRetirement
