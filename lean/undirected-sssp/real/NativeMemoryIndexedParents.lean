import NativeMemoryOrdinalLookup
import NativeVirtualParents

/-! Materialize sparse physical parent rows as direct array pointers.
Every parent is resolved in one common cached integer directory; no
reader reconstructs its ancestor list. The real parent-index queries
are included in the preparation counter. -/

noncomputable section
set_option maxHeartbeats 1800000
namespace UndirectedSSSP.NativeMemoryIndexedParents
open NativeVirtualParents (Node)
open NativeMemoryJumpTable (Row)
variable {g : MarkTree.Tree ℝ} {n : Nat}

def keys (source : Vector (Node g×Option (Node g)) n) : Vector Nat n := source.map (fun row => row.1.enter)

def resolve (directory : NativeMemoryOrdinalLookup.Table n) (self : Fin n) : Option (Node g)→Fin n×Nat
  | none => (self,0)
  | some p =>
    let found := NativeMemoryOrdinalLookup.lookup directory p.enter
    (found.1.getD self,found.2)

structure Built (n : Nat) where
  pointers : Row n
  comparisons : Nat

def results (source : Vector (Node g×Option (Node g)) n) : Vector (Fin n×Nat) n :=
  let directory := NativeMemoryOrdinalLookup.build (keys source)
  Vector.ofFn fun i => resolve directory i (source.get i).2

def build (source : Vector (Node g×Option (Node g)) n) : Built n :=
  let rows := results source
  ⟨rows.map Prod.fst,(rows.toList.map Prod.snd).sum⟩

theorem resolved (source : Vector (Node g×Option (Node g)) n) (i : Fin n) :
    (results source).get i=resolve (NativeMemoryOrdinalLookup.build (keys source)) i (source.get i).2 :=
  Vector.getElem_ofFn _

theorem root (source : Vector (Node g×Option (Node g)) n) (i : Fin n) (none_ : (source.get i).2=none) :
    (build source).pointers.get i=i := by
  have row : (build source).pointers.get i=((results source).get i).1 := Vector.getElem_map ..
  rw [row,resolved,none_];rfl

theorem parent (source : Vector (Node g×Option (Node g)) n) (ordered : StrictMono (keys source).get)
    (i j : Fin n) (edge : (source.get i).2=some (source.get j).1) :
    (build source).pointers.get i=j := by
  have row : (build source).pointers.get i=((results source).get i).1 := Vector.getElem_map ..
  rw [row,resolved,edge]
  have key : (keys source).get j=(source.get j).1.enter := Vector.getElem_map ..
  simp only [resolve,←key,NativeMemoryOrdinalLookup.found _ ordered,Option.getD_some]

theorem each (source : Vector (Node g×Option (Node g)) n) (i : Fin n) :
    ((results source).get i).2≤Accounting.bits n+1 := by
  rw [resolved]
  cases at_ : (source.get i).2 with
  | none => exact Nat.zero_le _
  | some p => exact NativeMemoryOrdinalLookup.work (keys source) p.enter

theorem work (source : Vector (Node g×Option (Node g)) n) :
    (build source).comparisons≤n*(Accounting.bits n+1) := by
  have bound (xs : List (Fin n×Nat)) (inside : ∀row∈xs,row∈(results source).toList) :
      (xs.map Prod.snd).sum≤xs.length*(Accounting.bits n+1) := by
    induction xs with
    | nil => simp
    | cons row rest ih =>
      have member := inside row List.mem_cons_self
      obtain ⟨i,hi,at_⟩ := List.mem_iff_getElem.mp member
      have charged : row.2≤Accounting.bits n+1 := by
        have bound : i<n := by simpa only [Vector.length_toList] using hi
        have eq : (results source).get ⟨i,bound⟩=row := at_
        simpa only [eq] using each source ⟨i,bound⟩
      have tail := ih (fun x hx => inside x (List.mem_cons_of_mem row hx))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,one_mul]
      omega
  have all := bound (results source).toList (fun _ h => h)
  simpa only [build,Vector.length_toList] using all

end UndirectedSSSP.NativeMemoryIndexedParents
