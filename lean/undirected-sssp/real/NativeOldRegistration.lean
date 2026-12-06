import NativeCopiedRows
import NativeDelays
import OrderedCuts
import SSSP.AddressRelaxation

/-! Registration on the old clock forest. Receipts and their active roles
share an old base while the physical book continues to distinguish them.
Each numbered operation tests its own delay profile. -/

noncomputable section

namespace UndirectedSSSP.NativeOldRegistration

open scoped NNReal
open NativeRoles (Address Role Edges Operation Wake Table)
open NativeCopiedRows (Copy Placement Registered)
open OrderedCuts (Location PairLe original contracted)
open MarkTree (Site)
open ProxyCalendar.ObservedForest (barrier)

variable {n m b c : Nat} {edges : Edges n m} {trees : Nat → MarkTree.Tree ℝ}

/-- Logical clock base before the passive and active memory placements. -/
def base (a : Address n) : Address n :=
  ⟨a.site, match a.role with
    | .receipt => .sentinel
    | .earlyClone => .early
    | .lateClone => .late
    | r => r⟩

structure Fibers (n c : Nat) (trees : Nat → MarkTree.Tree ℝ) where
  last : Address n → Fin c
  location : Address n → Fin c → Location trees
  ordered : ∀ a i j, i ≤ j → PairLe (original (location a i)) (original (location a j))

/-- Natural indices used by the word-lifting theorem saturate at the last
occupied address of a role. Physical registration visits only live indices. -/
def Fibers.slot (F : Fibers n c trees) (a : Address n) (i : Nat) : Fin c :=
  ⟨min i (F.last a).val, (Nat.min_le_right ..).trans_lt (F.last a).isLt⟩

def Fibers.old (F : Fibers n c trees) (a : Address n) (i : Nat) : Location trees :=
  F.location a (F.slot a i)

theorem Fibers.sorted (F : Fibers n c trees) (a : Address n) {i j : Nat} (order : i ≤ j) :
    PairLe (original (F.old a i)) (original (F.old a j)) :=
  F.ordered a _ _ (min_le_min_right _ order)

def Fibers.placement (F : Fibers n c trees) (container : Copy n c → Nat) : Placement n c where
  live x := decide (x.slot ≤ F.last (base x.role))
  root x := (F.location (base x.role) x.slot).tree
  container := container

/-- Forward leaves are free even at a zero delay. A backward pair is tested
at its actual branching unit. -/
def localTest (fee : ℝ) : {t : MarkTree.Tree ℝ} → Site t → Site t → Bool
  | _, .vertex _, .vertex _ => true
  | _, .left x, .left y => localTest fee x y
  | _, .right x, .right y => localTest fee x y
  | _, .left _, .right _ => true
  | .join _ w _, .right _, .left _ => decide (w ≤ fee)

theorem localTest_exact (fee : ℝ) {t : MarkTree.Tree ℝ} (x y : Site t) :
    localTest fee x y = true ↔ OrderedCuts.permits fee x y := by
  induction t with
  | vertex => cases x; cases y; simp [localTest,OrderedCuts.permits]
  | join l w r il ir =>
    cases x <;> cases y <;> simp [localTest,OrderedCuts.permits,il,ir]

theorem localTest_barrier {fee : ℝ} (nonnegative : 0 ≤ fee) {t : MarkTree.Tree ℝ} (x y : Site t) :
    localTest fee x y = true ↔ barrier x y ≤ fee := by
  induction t with
  | vertex => cases x; cases y; simp [localTest,barrier,nonnegative]
  | join l w r il ir =>
    cases x <;> cases y <;> simp [localTest,barrier,nonnegative,il,ir]

def test (fee : ℝ) (x y : Location trees) : Bool :=
  if same : x.tree = y.tree then localTest fee x.site (same.symm ▸ y.site)
  else decide (x.tree < y.tree)

theorem test_exact (shape : ∀ i, OrderedCuts.Hierarchy (trees i)) (fee : ℝ) (x y : Location trees) :
    test fee x y = true ↔ PairLe (contracted fee x) (contracted fee y) := by
  obtain ⟨i,x⟩ := x
  obtain ⟨j,y⟩ := y
  by_cases same : i = j
  · subst j
    unfold test
    rw [dite_eq_left (show (⟨i,x⟩ : Location trees).tree = (⟨i,y⟩ : Location trees).tree from rfl)]
    exact (localTest_exact fee x y).trans (OrderedCuts.same_root shape fee i x y).symm
  · simpa only [test,dite_eq_right same,decide_eq_true_eq] using
      (OrderedCuts.different_roots (g := trees) fee (x := ⟨i,x⟩) (y := ⟨j,y⟩) same).symm

def permits (F : Fibers n c trees) (ε : ℝ) (factor : ℝ≥0) (cache : Table n b)
    (row : Registered edges c) : Bool :=
  test (NativeDelays.operation ε factor cache row.op).barrier
    (F.location (base row.op.tail) row.fromSlot) (F.location (base row.op.head) row.toSlot)

inductive Demand (edges : Edges n m) where
  | original (ordinal : Nat) (op : Operation edges)
  | host (wake : Wake n)

def Demand.tail : Demand edges → Address n
  | .original _ op => base op.tail
  | .host w => ⟨w.host,.hard⟩

def Demand.head : Demand edges → Address n
  | .original _ op => base op.head
  | .host w => ⟨w.guest,.late⟩

def Demand.fee (ε : ℝ) (factor : ℝ≥0) (cache : Table n b) : Demand edges → ℝ
  | .original _ op => (NativeDelays.operation ε factor cache op).barrier
  | .host w => (NativeDelays.hook ε cache w).barrier

def Demand.Generated (factor : ℝ≥0) (cache : Table n b) : Demand edges → Prop
  | .original i op => (op,i) ∈ (NativeRoles.operations edges cache factor).zipIdx
  | .host w => w ∈ NativeRoles.wakes cache

def Demand.row (F : Fibers n c trees) (ε : ℝ) (factor : ℝ≥0) (cache : Table n b)
    (e : Demand edges) : Addresses.Row (Address n) :=
  OrderedCuts.forestRow (e.fee ε factor cache) e.tail e.head (F.old e.tail) (F.old e.head)
    (fun _ _ h => F.sorted _ h) (fun _ _ h => F.sorted _ h)

def Rows (F : Fibers n c trees) (ε : ℝ) (factor : ℝ≥0) (cache : Table n b)
    (selected : Demand edges → Prop) : Addresses.Row (Address n) → Prop :=
  fun row => ∃ e, selected e ∧ e.row F ε factor cache = row

/-- The selected old donor and receiver copies are retained with the
original ordinal. A host hook occurs in the actual scalar batch list. -/
def InstalledAt (F : Fibers n c trees) (placement : Placement n c) (ε : ℝ) (factor : ℝ≥0)
    (cache : Table n b) (pick : Address n → Fin c) : Demand edges → Prop
  | .original i op =>
    (⟨i,op,pick (base op.tail),pick (base op.head),pick (base op.tail)⟩ : Registered edges c) ∈
      NativeCopiedRows.register (NativeRoles.operations edges cache factor) placement
        (permits F ε factor cache)
  | .host w =>
    let x : Copy n c := ⟨⟨w.host,.hard⟩,pick ⟨w.host,.hard⟩⟩
    let y : Copy n c := ⟨⟨w.guest,.late⟩,pick ⟨w.guest,.late⟩⟩
    ⟨x,.direct x.index.val,[.hostWake (NativeCopiedRows.fire cache placement y) w.beta]⟩ ∈
      (NativeCopiedRows.compiled (edges := edges) cache factor placement
        (permits F ε factor cache)).batches

abbrev Installed (F : Fibers n c trees) (container : Copy n c → Nat) (ε : ℝ) (factor : ℝ≥0)
    (cache : Table n b) (pick : Address n → Fin c) (e : Demand edges) :=
  InstalledAt F (F.placement container) ε factor cache pick e

def Demand.fromRole : Demand edges → Address n
  | .original _ op => op.tail
  | .host w => ⟨w.host,.hard⟩

def Demand.toRole : Demand edges → Address n
  | .original _ op => op.head
  | .host w => ⟨w.guest,.late⟩

theorem installed_at (F : Fibers n c trees) (placement : Placement n c)
    (ε : ℝ) (factor : ℝ≥0) (cache : Table n b) (pick : Address n → Fin c)
    (e : Demand edges) (generated : e.Generated factor cache)
    (fromLive : placement.live ⟨e.fromRole,pick e.tail⟩ = true)
    (toLive : placement.live ⟨e.toRole,pick e.head⟩ = true)
    (yes : test (e.fee ε factor cache) (F.location e.tail (pick e.tail))
      (F.location e.head (pick e.head)) = true) : InstalledAt F placement ε factor cache pick e := by
  cases e with
  | original i op =>
    apply (NativeCopiedRows.register_exact _ _ _ _).mpr
    refine ⟨generated,fromLive,toLive,?_,yes⟩
    change (match op.dispatch with
      | .passive | .direct _ => decide (pick (base op.tail) = pick (base op.tail))
      | .terminal _ | .ready => true) = true
    cases op.dispatch <;> simp
  | host w =>
    exact NativeCopiedRows.compiled_wake _ _ _ _ generated _ _ fromLive toLive



theorem installed_of_test (F : Fibers n c trees) (container : Copy n c → Nat)
    (ε : ℝ) (factor : ℝ≥0) (cache : Table n b) (pick : Address n → Fin c)
    (live : ∀ v, pick v ≤ F.last v) (e : Demand edges) (generated : e.Generated factor cache)
    (yes : test (e.fee ε factor cache) (F.location e.tail (pick e.tail))
      (F.location e.head (pick e.head)) = true) : Installed F container ε factor cache pick e := by
  apply installed_at F (F.placement container) ε factor cache pick e generated _ _ yes
  · cases e <;> exact decide_eq_true (live _)
  · cases e <;> exact decide_eq_true (live _)

/-- Fix the initial slot at zero even when the source has other live copies. -/
def capacity (F : Fibers n c trees) (source v : Address n) :=
  if v = source then 0 else (F.last v).val

theorem capacity_le (F : Fibers n c trees) (source v : Address n) : capacity F source v ≤ (F.last v).val := by
  unfold capacity
  split <;> omega

/-- All lifted source words, including words that change between a clone
and its active proof parent, use one simultaneous old copy per base.
Unselected and unreachable roles impose no reachability obligation. -/
theorem common_installed (F : Fibers n c trees) (shape : ∀ i, OrderedCuts.Hierarchy (trees i))
    (container : Copy n c → Nat) (ε : ℝ) (factor : ℝ≥0) (cache : Table n b)
    (selected : Demand edges → Prop) (generated : ∀ e, selected e → e.Generated factor cache)
    (source : Address n)
    (lifted : ∀ {v} (w : Addresses.Word (Rows F ε factor cache selected) source v),
      ∃ a ≤ capacity F source v, Addresses.Lift 0 w a) :
    ∃ pick : Address n → Fin c, (pick source).val = 0 ∧ (∀ v, pick v ≤ F.last v) ∧
      ∀ e, selected e → Nonempty (Addresses.Word (Rows F ε factor cache selected) source e.tail) →
        test (e.fee ε factor cache) (F.location e.tail (pick e.tail)) (F.location e.head (pick e.head)) = true ∧
        Installed F container ε factor cache pick e := by
  obtain ⟨phi,bounded,passes⟩ := Addresses.simultaneous_reachable 0 (capacity F source) lifted
  let pick := fun v => F.slot v (phi v)
  have value (v) : (pick v).val = phi v := Nat.min_eq_left ((bounded v).trans (capacity_le F source v))
  have live (v) : pick v ≤ F.last v := Nat.min_le_right ..
  refine ⟨pick, ?_, live, ?_⟩
  · exact (value source).trans (Nat.eq_zero_of_le_zero (by simpa [capacity] using bounded source))
  intro e member reachable
  have order := passes (e.row F ε factor cache) ⟨e,member,rfl⟩ reachable
  have yes := (test_exact shape (e.fee ε factor cache) (F.location e.tail (pick e.tail))
    (F.location e.head (pick e.head))).mpr order
  refine ⟨yes,?_⟩
  exact installed_of_test F container ε factor cache pick live e (generated _ member) yes

end UndirectedSSSP.NativeOldRegistration
