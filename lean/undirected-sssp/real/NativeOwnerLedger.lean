import NativeWarmPaths
import HeapDonorOccurrence

/-! Owner-cohort accounting for Section 9. Per-ticket cursors consume the actual
light-child intervals of the native index. A successful dispatch records its owner
occurrence or one final readiness. Grouping those observations by reached occurrence
prefix gives the exact populations used in the entropy sum. -/

namespace UndirectedSSSP.NativeOwnerLedger

open HandledHeap (Site)
open NativeCutPatches (Index)
open NativeWarmPaths (lightChildren)
open NativePassiveDeltas (leaves)

abbrev Interval := Nat × Nat

/-- Each root-to-owner edge is labeled with its child occurrence. Readiness has its own
terminal branch so that its tickets may be billed separately from the descending group. -/
inductive Stop where
  | child (occurrence : Nat)
  | ready (occurrence : Nat)
deriving DecidableEq

structure Route where
  remaining : List Interval
  history : List Stop
  owner : Nat
  ready : Bool

structure Hook (n : Nat) where
  parent : Nat
  child : Nat
  interval : Interval
  readyNow : Site n → Bool
  handles : List (Site n)

/-- Deliver the receipts that actually left one donor. The caller supplies the live
parent occurrence, the selected native interval, and its genuine per-ticket LCA test. -/
def fromDonor {W : Type*} (r : HeapDonorOccurrence.Run n W) (parent child : Nat) (region : Interval)
    (readyNow : Site n → Bool) : Hook n := ⟨parent,child,region,readyNow,r.released⟩

/-- Ignore a receipt already routed to another occurrence. A non-ready ticket may
descend only by consuming its next static light edge; every other release is terminal. -/
def dispatch (h : Hook n) (x : Site n) (s : Route) : Route :=
  if s.ready || s.owner != h.parent then s else
    match s.remaining with
    | next :: tail =>
      if next = h.interval ∧ h.readyNow x = false then
        ⟨tail,.child h.child :: s.history,h.child,false⟩
      else {s with history := .ready h.child :: s.history,ready := true}
    | [] => {s with history := .ready h.child :: s.history,ready := true}

private def scarcity (s : Route) : Nat :=
  s.history.length + s.remaining.length + (if s.ready then 0 else 1)

private theorem dispatch_scarcity (h : Hook n) (x : Site n) (s : Route) :
    scarcity (dispatch h x s) = scarcity s := by
  unfold dispatch
  split
  · rfl
  · rename_i current
    have active : s.ready = false := by cases e : s.ready <;> simp_all
    cases next : s.remaining with
    | nil => simp [scarcity,active,next]
    | cons a tail =>
      by_cases useChild : a = h.interval ∧ h.readyNow x = false <;>
        simp [useChild,scarcity,active,next] <;> omega

def seed {g : MarkTree.Tree ℝ} (idx : Index g) (address : Site n → MarkTree.Site g)
    (root lo : Nat) : Vector Route n :=
  Vector.ofFn fun x => ⟨lightChildren idx (address x) lo,[],root,false⟩

def write (h : Hook n) (slots : Vector Route n) (x : Site n) : Vector Route n :=
  slots.set x.val (dispatch h x (slots.get x)) x.isLt

def deliver (slots : Vector Route n) (h : Hook n) : Vector Route n := h.handles.foldl (write h) slots

def execute (slots : Vector Route n) (hooks : List (Hook n)) : Vector Route n := hooks.foldl deliver slots

private theorem write_scarcity (h : Hook n) (slots : Vector Route n) (x y : Site n) :
    scarcity ((write h slots x).get y) = scarcity (slots.get y) := by
  by_cases same : x=y
  · subst y
    have eq : (write h slots x).get x = dispatch h x (slots.get x) :=
      (Vector.getElem_set_self x.isLt).trans (by simp)
    rw [eq,dispatch_scarcity]
  · have ne : x.val ≠ y.val := fun e => same (Fin.ext e)
    exact congrArg scarcity (Vector.getElem_set_ne x.isLt y.isLt ne)

private theorem fold_scarcity (h : Hook n) (xs : List (Site n)) (slots : Vector Route n) (x : Site n) :
    scarcity ((xs.foldl (write h) slots).get x) = scarcity (slots.get x) := by
  induction xs generalizing slots with
  | nil => rfl
  | cons y ys ih => exact (ih (write h slots y)).trans (write_scarcity h slots y x)

theorem history_depth {g : MarkTree.Tree ℝ} (idx : Index g) (address : Site n → MarkTree.Site g)
    (root lo : Nat) (hooks : List (Hook n)) (x : Site n) :
    (((execute (seed idx address root lo) hooks).get x).history).length ≤ (leaves g).log2 + 1 := by
  have same (slots : Vector Route n) : scarcity ((execute slots hooks).get x) = scarcity (slots.get x) := by
    induction hooks generalizing slots with
    | nil => rfl
    | cons h hs ih => exact (ih (deliver slots h)).trans (fold_scarcity h h.handles slots x)
  have start := same (seed idx address root lo)
  have limit := NativeWarmPaths.light_count idx (address x) lo
  have initial : (seed idx address root lo).get x = ⟨lightChildren idx (address x) lo,[],root,false⟩ := by
    exact Vector.getElem_ofFn x.isLt
  rw [initial] at start
  change ((execute _ _).get x).history.length + ((execute _ _).get x).remaining.length +
    (if ((execute _ _).get x).ready then 0 else 1) = 0+(lightChildren idx (address x) lo).length+1 at start
  omega

section Populations

variable {T : Type*}

/-- Histories are newest first. Their nonempty suffixes are exactly the visited
child occurrences, including the single terminal stop of a ready ticket. -/
def nodes : List Stop → List (List Stop)
  | [] => []
  | x::xs => (x::xs) :: nodes xs

private theorem mem_nodes (w path : List Stop) : w ∈ nodes path ↔ w ≠ [] ∧ w <:+ path := by
  induction path with
  | nil => simp [nodes]
  | cons x xs ih =>
    rw [nodes,List.mem_cons,ih,List.suffix_cons_iff]
    constructor
    · rintro (rfl | ⟨nonempty,suffix⟩)
      · exact ⟨by simp,.inl rfl⟩
      · exact ⟨nonempty,.inr suffix⟩
    · rintro ⟨nonempty,same | old⟩
      · exact .inl same
      · exact .inr ⟨nonempty,old⟩

private theorem nodes_unique (w : List Stop) : (nodes w).Nodup := by
  induction w with
  | nil => exact .nil
  | cons x xs ih =>
    apply List.nodup_cons.mpr
    refine ⟨fun mem => ?_,ih⟩
    have lt := ((mem_nodes _ _).mp mem).2.length_le
    simp at lt

def members (pool : Finset T) (history : T → List Stop) (w : List Stop) : Finset T :=
  pool.filter fun x => w.isSuffixOf (history x) = true

private theorem mem_members (pool : Finset T) (history : T → List Stop) (x : T) (w : List Stop) :
    x ∈ members pool history w ↔ x ∈ pool ∧ w <:+ history x := by simp [members]

private theorem parent_members (pool : Finset T) (history : T → List Stop) (a : Stop) (w : List Stop) :
    members pool history (a::w) ⊆ members pool history w := by
  intro x mem
  obtain ⟨inside,suffix⟩ := (mem_members pool history x _).mp mem
  exact (mem_members pool history x _).mpr ⟨inside,(List.suffix_cons a w).trans suffix⟩

/-- The per-ticket charge at a nonempty owner, with populations counted from the
actual completed dispatch history of all registered handles. -/
def unit (pool : Finset T) (history : T → List Stop) : List Stop → Nat
  | [] => 0
  | a::w => (members pool history w).card.log2 - (members pool history (a::w)).card.log2 + 4

def branches (pool : Finset T) (history : T → List Stop) : Finset (List Stop) :=
  pool.biUnion fun t => (nodes (history t)).toFinset

def ledger (pool : Finset T) (history : T → List Stop) : Nat :=
  (branches pool history).sum fun w => (members pool history w).card * unit pool history w

/-- Counting each child cohort once equals distributing its charge to the actual
tickets that entered it. Distinct occurrence prefixes have distinct ledger entries. -/
theorem distribute (pool : Finset T) (history : T → List Stop) :
    ledger pool history = pool.sum (fun t => ((nodes (history t)).map (unit pool history)).sum) := by
  let bs := branches pool history
  let fee := unit pool history
  calc
    ledger pool history = bs.sum (fun w => pool.sum (fun t => if w ∈ nodes (history t) then fee w else 0)) := by
      apply Finset.sum_congr rfl
      intro w member
      obtain ⟨t,_,found⟩ := Finset.mem_biUnion.mp member
      have nonempty := ((mem_nodes w (history t)).mp (List.mem_toFinset.mp found)).1
      have eq : pool.filter (fun t => w ∈ nodes (history t)) = members pool history w := by
        ext j
        rw [Finset.mem_filter,mem_members,mem_nodes]
        tauto
      rw [← Finset.sum_filter,eq,Finset.sum_const_nat (m := fee w) (fun _ _ => rfl)]
    _ = pool.sum (fun t => bs.sum (fun w => if w ∈ nodes (history t) then fee w else 0)) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro t inside
      have eq : bs.filter (fun w => w ∈ nodes (history t)) = (nodes (history t)).toFinset := by
        ext w
        simp only [Finset.mem_filter,List.mem_toFinset]
        refine ⟨And.right,fun mem => ⟨?_,mem⟩⟩
        exact Finset.mem_biUnion.mpr ⟨t,inside,List.mem_toFinset.mpr mem⟩
      rw [← Finset.sum_filter,eq,List.sum_toFinset _ (nodes_unique _)]

private theorem logarithm_mono {p k : Nat} (less : k ≤ p) : k.log2 ≤ p.log2 := by
  by_cases zero : k=0
  · simp [zero]
  · exact (Nat.le_log2 ((Nat.pos_of_ne_zero zero).trans_le less).ne').mpr ((Nat.log2_self_le zero).trans less)

theorem ticket_sum (pool : Finset T) (history : T → List Stop) (w : List Stop) :
    ((nodes w).map (unit pool history)).sum + (members pool history w).card.log2 = pool.card.log2 + 4*w.length := by
  induction w with
  | nil => simp [nodes,members]
  | cons a w ih =>
    have smaller := logarithm_mono (Finset.card_le_card (parent_members pool history a w))
    simp only [nodes,List.map_cons,List.sum_cons,unit,List.length_cons]
    omega

theorem population_budget (pool : Finset T) (history : T → List Stop) (depth : Nat)
    (bounded : ∀ t ∈ pool, (history t).length ≤ depth) :
    ledger pool history ≤ pool.card*(pool.card.log2+4*depth) := by
  rw [distribute]
  apply le_trans _ (Finset.sum_const_nat (s := pool) (f := fun _ => pool.card.log2+4*depth) (fun _ _ => rfl)).le
  apply Finset.sum_le_sum
  intro t inside
  have cost := ticket_sum pool history (history t)
  have small := bounded t inside
  omega

end Populations

/-- Across the whole dispatch run, child and terminal cohort charges telescope.
The depth bound comes from the actual light edges of the indexed native tree. -/
theorem routed_budget {g : MarkTree.Tree ℝ} (idx : Index g) (address : Site n → MarkTree.Site g) (root lo : Nat)
    (hooks : List (Hook n)) (pool : Finset (Site n)) :
    let slots := execute (seed idx address root lo) hooks
    ledger pool (fun t => (slots.get t).history) ≤ pool.card*(pool.card.log2+4*((leaves g).log2+1)) :=
  population_budget pool _ _ (fun x _ => history_depth idx address root lo hooks x)

end UndirectedSSSP.NativeOwnerLedger
