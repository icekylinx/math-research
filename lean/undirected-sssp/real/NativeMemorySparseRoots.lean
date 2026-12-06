import NativeMemorySparseBody
import NativeMemoryRootLookup

/-! Arrays of occupied roots retain sparse body caches. Their binary
lookup has the same virtual-leaf meaning as the reference root bank,
without retaining or rebuilding the reference virtual tree. -/

noncomputable section
set_option maxHeartbeats 2000000
namespace UndirectedSSSP.NativeMemorySparseRoots
open NativeCappedForest (ClockTree)
open NativeCopiedRows (Copy)
open NativeRoles (Table)
open NativeMemoryTargets (byBody byRoot rows)
open NativeMemorySparseBody (Body)
open OrderedCuts (Location)
open NativeVirtualTree (View)
variable {n b c : Nat} {trees : Nat→ClockTree}

structure Root (trees : Nat→ClockTree) where
  index : Nat
  body : Body (trees index)

def Root.reference (row : Root trees) : NativeMemoryPlan.Root trees :=
  ⟨row.index,NativeMemorySparseBody.reference row.body⟩

def read (row : Root trees) (i : Nat) : Option (Body (trees i)) :=
  if same : row.index=i then some (same ▸ row.body) else none

def atRoot : List (Root trees)→(i : Nat)→Option (Body (trees i))
  | [],_ => none
  | row::rest,i => if same : row.index=i then some (same ▸ row.body) else atRoot rest i

theorem linear (xs : List (Root trees)) (i : Nat) :
    atRoot xs i=(xs.find? (fun row => decide (row.index=i))).bind (fun row => read row i) := by
  induction xs with
  | nil => rfl
  | cons row rest ih =>
    by_cases same : row.index=i
    · simp [atRoot,read,same]
    · simp [atRoot,read,same,ih]

theorem reference_linear (xs : List (Root trees)) (i : Nat) :
    (atRoot xs i).bind NativeMemorySparseBody.reference=NativeMemoryPlan.atRoot (xs.map Root.reference) i := by
  induction xs with
  | nil => rfl
  | cons row rest ih =>
    by_cases same : row.index=i
    · subst i
      simp [atRoot,Root.reference,NativeMemoryPlan.atRoot]
    · simp [atRoot,Root.reference,NativeMemoryPlan.atRoot,same,ih]

def lookup (xs : Array (Root trees)) (i : Nat) : Option (Body (trees i))×Nat :=
  let hit := NativeSortedLookup.lookup Root.index xs i
  (hit.1.bind (fun row => read row i),hit.2)

theorem lookup_reference (xs : Array (Root trees)) (i : Nat)
    (sorted : xs.toList.Pairwise (fun a b => a.index<b.index)) :
    (lookup xs i).1.bind NativeMemorySparseBody.reference=
      NativeMemoryPlan.atRoot (xs.toList.map Root.reference) i := by
  unfold lookup
  dsimp only
  rw [NativeSortedLookup.exact Root.index xs i sorted,←linear]
  exact reference_linear xs.toList i

theorem comparisons (xs : Array (Root trees)) (i : Nat) : (lookup xs i).2≤xs.size.log2+2 :=
  NativeSortedLookup.comparisons Root.index xs i

variable (indices : ∀i,NativeClockLCA.Index (trees i)) (ready : ∀i,indices i=NativeClockLCA.prepare (trees i))

def group (whereAt : Copy n c→Location trees) (g : BodyRootVolume.Run (Copy n c)) : Root trees :=
  ⟨(whereAt g.first).tree,NativeMemorySparseBody.build (indices (whereAt g.first).tree) (ready _)
    (NativeMemorySparseBody.intervals _) (rows whereAt g)⟩

theorem group_reference (whereAt : Copy n c→Location trees) (g : BodyRootVolume.Run (Copy n c)) :
    (group indices ready whereAt g).reference=NativeMemoryPlan.group whereAt g := by
  apply congrArg (NativeMemoryPlan.Root.mk (whereAt g.first).tree)
  exact NativeMemorySparseBody.reference_build (indices (whereAt g.first).tree) (ready _)
    (NativeMemorySparseBody.intervals _) (rows whereAt g)

def roots (whereAt : Copy n c→Location trees) (xs : List (Copy n c)) : List (Root trees) :=
  (byRoot whereAt xs).1.map (group indices ready whereAt)

theorem roots_reference (whereAt : Copy n c→Location trees) (xs : List (Copy n c)) :
    (roots indices ready whereAt xs).map Root.reference=NativeMemoryPlan.roots whereAt xs := by
  simp only [roots,NativeMemoryPlan.roots,List.map_map]
  apply List.map_congr_left
  intro part _
  exact group_reference indices ready whereAt part

theorem ordered (whereAt : Copy n c→Location trees) (xs : List (Copy n c)) :
    (roots indices ready whereAt xs).Pairwise (fun a b => a.index<b.index) := by
  have old := NativeMemoryRootLookup.roots_ordered whereAt xs
  rw [←roots_reference indices ready] at old
  exact (List.pairwise_map (f:=Root.reference) (R:=fun a b => a.index<b.index)).mp old

def bank (data : Table n b) (whereAt : Copy n c→Location trees) (xs : List (Copy n c)) :
    Vector (Array (Root trees)) b := (byBody data xs).map (fun members => (roots indices ready whereAt members).toArray)

theorem bank_read (data : Table n b) (whereAt : Copy n c→Location trees) (xs : List (Copy n c)) (body : Fin b) (i : Nat) :
    (lookup ((bank indices ready data whereAt xs).get body) i).1.bind NativeMemorySparseBody.reference=
      NativeMemoryPlan.atRoot ((NativeMemoryPlan.bank data whereAt xs).get body) i := by
  have new : (bank indices ready data whereAt xs).get body=(roots indices ready whereAt ((byBody data xs).get body)).toArray :=
    Vector.getElem_map ..
  have old : (NativeMemoryPlan.bank data whereAt xs).get body=NativeMemoryPlan.roots whereAt ((byBody data xs).get body) :=
    Vector.getElem_map ..
  rw [new,old,lookup_reference _ i (by simpa only [List.toList_toArray] using ordered indices ready whereAt ((byBody data xs).get body))]
  rw [List.toList_toArray,roots_reference]

theorem bank_size (data : Table n b) (whereAt : Copy n c→Location trees) (xs : List (Copy n c)) (body : Fin b) :
    ((bank indices ready data whereAt xs).get body).size=
      ((NativeMemoryRootLookup.bank data whereAt xs).get body).size := by
  have new : (bank indices ready data whereAt xs).get body=(roots indices ready whereAt ((byBody data xs).get body)).toArray :=
    Vector.getElem_map ..
  have old : (NativeMemoryRootLookup.bank data whereAt xs).get body=((NativeMemoryPlan.bank data whereAt xs).get body).toArray :=
    Vector.getElem_map ..
  rw [new,old]
  have old' : (NativeMemoryPlan.bank data whereAt xs).get body=NativeMemoryPlan.roots whereAt ((byBody data xs).get body) :=
    Vector.getElem_map ..
  rw [old',List.size_toArray,List.size_toArray]
  simpa only [List.length_map] using congrArg List.length (roots_reference indices ready whereAt ((byBody data xs).get body))

end UndirectedSSSP.NativeMemorySparseRoots
