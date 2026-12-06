import NativeGroupCatalog
import NativeForestVolume

/-! Allocate one numbered group catalog for the complete actual forest.
All roots share the same cursor and accumulator. The resulting arrays
have linear size, and every internal node has its complete child roster. -/
namespace UndirectedSSSP.NativeForestCatalog
open NativeMergeHierarchy (Tree)
open NativeGroupRosters (Entry Result walk)
open NativeGroupCatalog (ParentFirst Complete)
open NativeGroupChildren (Earlier selected)
open NativeLevelGroups (size)
variable {n : Nat} {I : Type*}

theorem preserve (t : Tree n I Nat) (order : t.Ordered) (start : Nat) (tail : List (Entry n I))
    (bound : ∀e∈tail,e.node<start) (parents : ParentFirst tail) (complete : Complete tail) :
    Complete (walk t none start tail).entries := by
  intro a seen l e r eq
  by_cases fresh : start≤a.node
  · exact NativeGroupCatalog.fresh_complete t order none start tail (by simp [Earlier])
      bound parents a seen fresh l e r eq
  · have old : a∈tail := (NativeGroupCatalog.added t none start tail a seen).resolve_right fresh
    have earlier : Earlier (some (a.node,e.height)) start := by
      rintro q atQ;obtain rfl := Option.some.inj atQ;exact bound a old
    rw [NativeGroupChildren.earlier t none _ start tail earlier (by simp)]
    exact complete a old l e r eq

def run : List (Tree n I Nat) → Nat → List (Entry n I) → Result n I
  | [],start,tail => ⟨start,tail,0⟩
  | t::ts,start,tail =>
    let first := walk t none start tail
    let rest := run ts first.next first.entries
    ⟨rest.next,rest.entries,first.visits+rest.visits⟩

theorem next (ts : List (Tree n I Nat)) (start : Nat) (tail : List (Entry n I)) :
    (run ts start tail).next=start+(ts.map size).sum := by
  induction ts generalizing start tail with
  | nil => simp [run]
  | cons t ts ih => simp [run,ih,NativeGroupRosters.next,Nat.add_assoc]

theorem visits (ts : List (Tree n I Nat)) (start : Nat) (tail : List (Entry n I)) :
    (run ts start tail).visits=(ts.map size).sum := by
  induction ts generalizing start tail with
  | nil => rfl
  | cons t ts ih => simp [run,ih,NativeGroupRosters.visits]

theorem count (ts : List (Tree n I Nat)) (start : Nat) (tail : List (Entry n I)) :
    (run ts start tail).entries.length≤(ts.map size).sum+tail.length := by
  induction ts generalizing start tail with
  | nil => simp [run]
  | cons t ts ih =>
    have first := NativeGroupRosters.count t none start tail
    have rest := ih (walk t none start tail).next (walk t none start tail).entries
    change (run ts (walk t none start tail).next (walk t none start tail).entries).entries.length≤_
    simp only [List.map_cons,List.sum_cons]
    omega

theorem invariants (ts : List (Tree n I Nat)) (ordered : ∀t∈ts,t.Ordered)
    (start : Nat) (tail : List (Entry n I)) (bound : ∀e∈tail,e.node<start)
    (uniq : (tail.map Entry.node).Nodup) (parents : ParentFirst tail) (complete : Complete tail) :
    let out := run ts start tail
    (∀e∈out.entries,e.node<out.next) ∧ (out.entries.map Entry.node).Nodup ∧
      ParentFirst out.entries ∧ Complete out.entries := by
  induction ts generalizing start tail with
  | nil => exact ⟨bound,uniq,parents,complete⟩
  | cons t ts ih =>
    exact ih (fun u mem => ordered u (List.mem_cons_of_mem _ mem))
      (walk t none start tail).next (walk t none start tail).entries
      (NativeGroupRosters.bounded t none start tail bound)
      (NativeGroupRosters.unique t none start tail bound uniq)
      (NativeGroupCatalog.parents t none start tail (by simp [Earlier]) parents)
      (preserve t (ordered t List.mem_cons_self) start tail bound parents complete)

structure Catalog (n : Nat) (I : Type*) where
  slots : Nat
  entries : List (Entry n I)
  bounded : ∀e∈entries,e.node<slots
  unique : (entries.map Entry.node).Nodup
  parents : ParentFirst entries
  complete : Complete entries

def build (ts : List (Tree n I Nat)) (ordered : ∀t∈ts,t.Ordered) : Catalog n I :=
  let out := run ts 0 []
  have valid := invariants ts ordered 0 [] (by simp) (by simp) (by simp [ParentFirst]) (by simp [Complete])
  ⟨out.next,out.entries,valid.1,valid.2.1,valid.2.2.1,valid.2.2.2⟩

theorem volume (ts : List (Tree n I Nat)) :
    (ts.map size).sum+ts.length=2*(ts.flatMap Tree.leaves).length := by
  have node (t : Tree n I Nat) : size t+1=2*t.leaves.length := by
    induction t with
    | leaf => rfl
    | join l e r il ir => simp only [size,Tree.leaves,List.length_append];omega
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have one := node t
    simp only [List.map_cons,List.sum_cons,List.length_cons,List.flatMap_cons,List.length_append]
    omega

theorem linear (ts : List (Tree n I Nat)) (ordered : ∀t∈ts,t.Ordered)
    (partition : (ts.flatMap Tree.leaves).Perm (List.finRange n)) :
    (build ts ordered).slots≤2*n ∧ (build ts ordered).entries.length≤2*n ∧
      (run ts 0 []).visits≤2*n := by
  have leaves : (ts.flatMap Tree.leaves).length=n := by simpa using partition.length_eq
  have physical := volume ts
  rw [leaves] at physical
  have count := count ts 0 []
  have number : (build ts ordered).slots=(ts.map size).sum := by
    change (run ts 0 []).next=_
    simp [next]
  rw [number,visits]
  change _ ∧ (run ts 0 []).entries.length≤_ ∧ _
  simp only [List.length_nil,Nat.add_zero] at count
  omega

abbrev Member (c : Catalog n I) := {e : Entry n I // e∈c.entries}
def node (c : Catalog n I) (e : Member c) : Fin c.slots := ⟨e.val.node,c.bounded e.val e.property⟩

def parent (c : Catalog n I) (e : Member c) : Fin (c.slots+1) :=
  match at_ : e.val.parent with
  | none => ⟨c.slots,by omega⟩
  | some p => ⟨p.1,(c.parents e.val e.property p at_).trans ((c.bounded e.val e.property).trans (Nat.lt_succ_self _))⟩

theorem node_injective (c : Catalog n I) : Function.Injective (node c) := by
  intro a b same
  apply Subtype.ext
  exact List.inj_on_of_nodup_map c.unique a.property b.property (congrArg Fin.val same)

end UndirectedSSSP.NativeForestCatalog
