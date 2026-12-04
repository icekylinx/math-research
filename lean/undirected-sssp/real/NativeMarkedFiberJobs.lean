import NativeFiberNameIndex
import NativeClockOffsets

/-! Turn finite named old leaves into the calibrated copied executor.
The inverse callback table is built from exactly the occupied slots of
each real role. The root bound and uniqueness are derived from the
actual DFS emission, including repeated names at different leaves. -/

noncomputable section
set_option maxHeartbeats 1000000
namespace UndirectedSSSP.NativeMarkedFiberJobs
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeRoles (Address Table)
open NativeOldRegistration (Fibers base)
open NativeCopiedRows (Copy)
open NativeOldFibers (Marks emitted fiber fibers)
open MarkTree (Site)
open OrderedCuts (Location rank original)
open NativeFiberJobs (Family)

variable {n m b count : Nat} {trees : Nat → MarkTree.Tree ℝ}
abbrev Anchors (n : Nat) (trees : Nat → MarkTree.Tree ℝ) := (i : Nat) → Site (trees i) → Option (Address n)
def marks (A : Anchors n trees) : Marks n trees := fun i u => (A i u).toList
abbrev slots (count : Nat) (A : Anchors n trees) := NativeOldFibers.extra count (marks A) + 1
abbrev table (count : Nat) (A : Anchors n trees) (fallback : Location trees) :=
  fibers count (marks A) fallback _ (NativeOldFibers.capacity_bound count (marks A))
abbrev size (count : Nat) (A : Anchors n trees) (a : Address n) := (fiber count (marks A) (base a)).size
abbrev live (count : Nat) (A : Anchors n trees) (a : Copy n (slots count A)) := decide (a.slot.val < size count A a.role)
abbrev location (count : Nat) (A : Anchors n trees) (fallback : Location trees) (a : Copy n (slots count A)) :=
  (table count A fallback).location (base a.role) a.slot

private theorem base_real (a : Address n) (yes : a.role.real=true) : base a = a := by
  obtain ⟨v,role⟩ := a
  cases role <;> first | rfl | contradiction

private theorem root_of (A : Anchors n trees) (i : Nat) (e : NativeOldFibers.Entry n trees)
    (inside : e ∈ NativeOldFibers.atRoot (marks A) i) : e.2.tree=i := by
  obtain ⟨u,_,atSite⟩ := List.mem_flatMap.mp inside
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp atSite
  rfl

private theorem separate (A : Anchors n trees) (count : Nat) :
    (emitted count (marks A)).Pairwise (fun x y => original x.2 ≠ original y.2) := by
  apply List.pairwise_flatMap.mpr
  refine ⟨?_,List.pairwise_lt_range.imp ?_⟩
  · intro i _
    apply List.pairwise_flatMap.mpr
    refine ⟨?_,(NativeOldFibers.leaves_ordered (trees i)).imp ?_⟩
    · intro u _
      cases read : A i u <;> simp [marks,read]
    · intro x y below a ha b hb eq
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hb
      exact (ne_of_lt below) (congrArg Prod.snd eq)
  · intro i j prior a ha b hb eq
    have root := congrArg Prod.fst eq
    change a.2.tree=b.2.tree at root
    rw [root_of A i a ha,root_of A j b hb] at root
    exact (ne_of_lt prior) root

theorem leaf_keys (A : Anchors n trees) (count : Nat) (a : Address n) :
    (fiber count (marks A) a).toList.Pairwise (fun x y => original x ≠ original y) := by
  rw [NativeOldFibers.fiber_read]
  exact List.pairwise_map.mpr ((separate A count).filter _)

theorem live_read (A : Anchors n trees) (count : Nat) (fallback : Location trees)
    (a : Copy n (slots count A)) (active : live count A a=true) :
    location count A fallback a = (fiber count (marks A) (base a.role))[a.slot.val]'(of_decide_eq_true active) := by
  let xs := fiber count (marks A) (base a.role)
  have bound : a.slot.val < xs.size := of_decide_eq_true active
  change (if h : 0<xs.size then xs[min a.slot.val (xs.size-1)]'(by omega) else fallback) = _
  simp only [dite_eq_left (show 0<xs.size by omega),Nat.min_eq_left (show a.slot.val≤xs.size-1 by omega)]
  rfl

private theorem actual_mark (A : Anchors n trees) (count : Nat) (fallback : Location trees)
    (a : Copy n (slots count A)) (active : live count A a=true) :
    let loc := location count A fallback a
    loc.tree<count ∧ (A loc.tree loc.site).map base = some (base a.role) := by
  intro loc
  have inBucket : loc ∈ (fiber count (marks A) (base a.role)).toList := by
    rw [show loc = _ from live_read A count fallback a active]
    exact List.mem_iff_getElem.mpr ⟨a.slot.val,by simpa using (of_decide_eq_true active : a.slot.val < size count A a.role),rfl⟩
  obtain ⟨j,hj,u,c,member,identity,equal⟩ := (NativeOldFibers.fiber_exact count (marks A) (base a.role) loc).mp inBucket
  have named : A j u = some c := by simpa [marks] using member
  rw [equal]
  exact ⟨hj,by simp [named,identity]⟩

theorem key_inj (t : Nat → MarkTree.Tree ℝ) {x y : Location t} (same : original x=original y) : x=y := by
  obtain ⟨i,a⟩ := x
  obtain ⟨j,b⟩ := y
  obtain ⟨root,pos⟩ := Prod.mk.inj same
  change i=j at root
  subst j
  exact congrArg (Location.mk i) (NativeFiberJobs.rank_injective _ pos)

theorem live_unique (A : Anchors n trees) (count : Nat) (fallback : Location trees) (data : Table n b)
    {a b : Copy n (slots count A)} (onA : live count A a=true) (onB : live count A b=true)
    (realA : NativeBaseJobs.real data a.role=true) (realB : NativeBaseJobs.real data b.role=true)
    (equal : original (location count A fallback a) = original (location count A fallback b)) : a=b := by
  have atA := (actual_mark A count fallback a onA).2
  have atB := (actual_mark A count fallback b onB).2
  rw [key_inj trees equal] at atA
  have role := Option.some.inj (atA.symm.trans atB)
  rw [base_real _ (Bool.and_eq_true_iff.mp realA).1,base_real _ (Bool.and_eq_true_iff.mp realB).1] at role
  obtain ⟨x,i⟩ := a
  obtain ⟨y,j⟩ := b
  change x=y at role
  subst y
  suffices slotsEqual : i=j by rw [slotsEqual]
  have hi : i.val<size count A x := of_decide_eq_true onA
  have hj : j.val<size count A x := of_decide_eq_true onB
  rw [live_read A count fallback _ onA,live_read A count fallback _ onB] at equal
  let xs := fiber count (marks A) (base x)
  have different (a b : Nat) (ab : a<b) (aBound : a<xs.size) (bBound : b<xs.size) :
      original xs[a]≠original xs[b] :=
    (leaf_keys A count (base x)).rel_getElem_of_lt (by simpa using aBound) (by simpa using bBound) ab
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with before | middle | after
  · exact ((different _ _ before hi hj) equal).elim
  · exact middle
  · exact ((different _ _ after hj hi) equal.symm).elim

def handles (data : Table n b) (count : Nat) (A : Anchors n trees) : List (Copy n (slots count A)) :=
  ((NativeRoles.tickets data).filter fun a => a.role.real).flatMap fun a =>
    (List.finRange (size count A a)).map fun i => ⟨a,⟨i.val,i.isLt.trans_le (NativeOldFibers.capacity_bound count (marks A) (base a))⟩⟩

theorem handles_exact (data : Table n b) (count : Nat) (A : Anchors n trees) (a : Copy n (slots count A)) :
    a∈handles data count A ↔ live count A a=true ∧ NativeBaseJobs.real data a.role=true := by
  obtain ⟨role,i⟩ := a
  obtain ⟨v,role⟩ := role
  constructor
  · intro mem
    obtain ⟨_,listed,atIndex⟩ := List.mem_flatMap.mp mem
    obtain ⟨j,_,eq⟩ := List.mem_map.mp atIndex
    cases eq
    obtain ⟨t,real⟩ := List.mem_filter.mp listed
    exact ⟨decide_eq_true j.isLt,Bool.and_eq_true_iff.mpr ⟨real,List.contains_iff_mem.mpr ((NativeRoles.ticket_iff ..).mp t)⟩⟩
  · rintro ⟨active,good⟩
    obtain ⟨present,available⟩ := Bool.and_eq_true_iff.mp good
    have below : i.val<size count A ⟨v,role⟩ := of_decide_eq_true active
    refine List.mem_flatMap.mpr ⟨⟨v,role⟩,List.mem_filter.mpr ⟨(NativeRoles.ticket_iff ..).mpr (List.contains_iff_mem.mp available),present⟩,?_⟩
    exact List.mem_map.mpr ⟨⟨i.val,below⟩,List.mem_finRange _,rfl⟩

def family (data : Table n b) (count : Nat) (A : Anchors n trees) (fallback : Location trees)
    (scope : Copy n (slots count A) → Nat) (bottom : Copy n (slots count A) → ℝ)
    (widths : ∀ i : Fin count, CompleteNativeGrid.PositiveWidths (trees i.val)) : Family n (slots count A) count where
  trees := trees
  fibers := table count A fallback
  live := live count A
  scope := scope
  bottom := bottom
  names := NativeFiberNameIndex.inverse trees count (fun a => original (location count A fallback a)) (handles data count A)
  widths := widths

variable {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
variable (q : mask.Quotient) (p : Parameters) (count : Nat) (A : Anchors q.addresses.size trees) (fallback : Location trees)
  (scope : Copy q.addresses.size (slots count A) → Nat) (bottom : Copy q.addresses.size (slots count A) → ℝ)
  (widths : ∀ i : Fin count, CompleteNativeGrid.PositiveWidths (trees i.val)) (ε : ℝ)

abbrev program := NativeFiberJobs.layout q p (family (NativeRoles.table (geometry q p)) count A fallback scope bottom widths) ε 0

/-- Every live real role is covered by the executed job. No inverse,
root-bound, ordering or per-address callback premise is required. -/
theorem covers_at (start : Fin (slots count A)) (a : Copy q.addresses.size (slots count A)) (active : live count A a=true)
    (present : NativeBaseJobs.real (NativeRoles.table (geometry q p)) a.role=true) :
    NativeCopiedAdmission.Covers (NativeFiberJobs.layout q p (family (NativeRoles.table (geometry q p)) count A fallback scope bottom widths) ε start) a := by
  let data := NativeRoles.table (geometry q p)
  let D := family data count A fallback scope bottom widths
  let loc := location count A fallback a
  let root : Fin count := ⟨loc.tree,(actual_mark A count fallback a active).1⟩
  have cell : D.names root loc.site=some a := by
    apply NativeFiberNameIndex.finds
    · intro x hx y hy eq
      obtain ⟨lx,rx⟩ := (handles_exact data count A x).mp hx
      obtain ⟨ly,ry⟩ := (handles_exact data count A y).mp hy
      exact live_unique A count fallback data lx ly rx ry eq
    · exact (handles_exact data count A a).mpr ⟨active,present⟩
    · rfl
  apply NativeFiberJobs.covers q p D ε start a root loc.site
  exact (NativeFiberJobs.handle_iff D data root loc.site a).mpr ⟨cell,active,present,rfl⟩

theorem covers (a : Copy q.addresses.size (slots count A)) (active : live count A a=true)
    (present : NativeBaseJobs.real (NativeRoles.table (geometry q p)) a.role=true) :
    NativeCopiedAdmission.Covers (program q p count A fallback scope bottom widths ε) a :=
  covers_at q p count A fallback scope bottom widths ε 0 a active present

end UndirectedSSSP.NativeMarkedFiberJobs
