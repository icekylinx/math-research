import NativeMemorySparsePlan

/-! Every successful binary root lookup returns a sparse cache bounded
by that body's actual roster size. The proof follows the returned array
row, including repeated old sites and arbitrary root numbers. -/

noncomputable section
set_option maxHeartbeats 1800000
namespace UndirectedSSSP.NativeMemorySparseBounds
open NativeCappedForest (ClockTree)
open NativeCopiedRows (Copy)
open NativeRoles (Table)
open NativeMemoryTargets (byBody byRoot)
open NativeMemorySparseBody (Body)
open NativeMemorySparseRoots (Root read lookup roots bank)
open OrderedCuts (Location)
variable {n b c : Nat} {trees : Nat→ClockTree}

theorem read_population (row : Root trees) (i : Nat) (body : Body (trees i)) (hit : read row i=some body) :
    body.bases.length=row.body.bases.length := by
  by_cases same : row.index=i
  · subst i
    have equals : row.body=body := by simpa only [NativeMemorySparseRoots.read,dite_true,Option.some.injEq] using hit
    rw [←equals]
  · simp [NativeMemorySparseRoots.read,same] at hit

theorem lookup_population (rows : Array (Root trees)) (sorted : rows.toList.Pairwise (fun a b => a.index<b.index))
    (cap : Nat) (bound : ∀row∈rows.toList,row.body.bases.length≤cap)
    (i : Nat) (body : Body (trees i)) (hit : (lookup rows i).1=some body) : body.bases.length≤cap := by
  change (NativeSortedLookup.lookup Root.index rows i).1.bind (fun row => read row i)=some body at hit
  rw [NativeSortedLookup.exact Root.index rows i sorted] at hit
  obtain ⟨row,found,returned⟩ := Option.bind_eq_some_iff.mp hit
  exact (read_population row i body returned).trans_le (bound row (List.mem_of_find?_eq_some found))

theorem member_length {X : Type*} (groups : List (BodyRootVolume.Run X)) (g : BodyRootVolume.Run X) (member : g∈groups) :
    g.members.length≤(groups.flatMap BodyRootVolume.Run.members).length := by
  induction groups with
  | nil => contradiction
  | cons h rest ih =>
    rcases List.mem_cons.mp member with eq | inside
    · subst h
      simp only [List.flatMap_cons,List.length_append]
      exact Nat.le_add_right _ _
    · exact (ih inside).trans (by simp only [List.flatMap_cons,List.length_append];omega)

theorem group_length (whereAt : Copy n c→Location trees) (xs : List (Copy n c))
    (g : BodyRootVolume.Run (Copy n c)) (member : g∈(byRoot whereAt xs).1) : g.members.length≤xs.length := by
  have bound := member_length (byRoot whereAt xs).1 g member
  simpa only [byRoot,BodyRootVolume.runs_flatten,SSSP.OrderedGrouping.Costs.sort_correct,List.length_mergeSort] using bound

variable (indices : ∀i,NativeClockLCA.Index (trees i)) (ready : ∀i,indices i=NativeClockLCA.prepare (trees i))

theorem group_population (whereAt : Copy n c→Location trees) (g : BodyRootVolume.Run (Copy n c)) :
    (NativeMemorySparseRoots.group indices ready whereAt g).body.bases.length≤g.members.length := by
  rw [show (NativeMemorySparseRoots.group indices ready whereAt g).body.bases.length=
      (NativeMemoryTargets.rows whereAt g).length from NativeMemorySparseBody.population
        (indices (whereAt g.first).tree) (ready _) (NativeMemorySparseBody.intervals _) (NativeMemoryTargets.rows whereAt g)]
  exact List.length_filterMap_le _ _

theorem roots_population (whereAt : Copy n c→Location trees) (xs : List (Copy n c))
    (row : Root trees) (member : row∈roots indices ready whereAt xs) : row.body.bases.length≤xs.length := by
  obtain ⟨g,listed,rfl⟩ := List.mem_map.mp member
  exact (group_population indices ready whereAt g).trans (group_length whereAt xs g listed)

theorem bank_population (data : Table n b) (whereAt : Copy n c→Location trees) (xs : List (Copy n c))
    (owner : Fin b) (i : Nat) (body : Body (trees i))
    (hit : (lookup ((bank indices ready data whereAt xs).get owner) i).1=some body) :
    body.bases.length≤((byBody data xs).get owner).length := by
  have cached : (bank indices ready data whereAt xs).get owner=(roots indices ready whereAt ((byBody data xs).get owner)).toArray :=
    Vector.getElem_map ..
  rw [cached] at hit
  apply lookup_population _ (by simpa only [List.toList_toArray] using NativeMemorySparseRoots.ordered indices ready whereAt ((byBody data xs).get owner))
    ((byBody data xs).get owner).length _ i body hit
  intro row member
  exact roots_population indices ready whereAt ((byBody data xs).get owner) row (by simpa only [List.toList_toArray] using member)

end UndirectedSSSP.NativeMemorySparseBounds
