import NativeMemoryIndexedAncestry

/-! Highest-affordable queries on the actual shared virtual parent
arrays. Widths and doubling levels are cached once; a reader performs
only the measured logarithmic number of indexed comparisons. -/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2000000
namespace UndirectedSSSP.NativeMemoryAffordableIndex
open NativeVirtualParents (Node Times assemble)
open NativeMemoryIndexedAncestry (label)
open AffordablePlacement (Container)
open BarrierOrder (HeightOrdered)
open MarkTree (Site)
variable {g : MarkTree.Tree ℝ}

theorem nested_height (order : HeightOrdered g) {c d : Container g} (inside : c.Nested d) : c.height≤d.height := by
  induction d with
  | here => exact Container.height_le order c
  | left d ih =>
    cases c with
    | here => contradiction
    | left c => exact ih order.2.2.1 inside
    | right c => contradiction
  | right d ih =>
    cases c with
    | here => contradiction
    | left c => contradiction
    | right c => exact ih order.2.2.2 inside

theorem leaf_nested (x : Site g) (c : Container g) : (Container.leaf x).Nested c ↔ c.Holds x := by
  induction x with
  | vertex b => cases c;rfl
  | left x ih => cases c with
    | here => rfl
    | left c => exact ih c
    | right c => rfl
  | right x ih => cases c with
    | here => rfl
    | left c => rfl
    | right c => exact ih c

theorem antisymm {c d : Container g} (cd : c.Nested d) (dc : d.Nested c) : c=d := by
  by_contra diff
  have first := (AffordablePlacement.nested_strict cd diff).1
  have last := (AffordablePlacement.nested_strict dc (Ne.symm diff)).1
  exact lt_asymm first last

structure Cache (n : Nat) where
  parents : NativeMemoryJumpTable.Row n
  levels : NativeMemoryJumpTable.Built n
  widths : Vector ℝ n

variable (times : Times g) (sites : List (Container g))
local notation "a" => assemble times sites
local notation "src" => NativeMemoryAssemblyIndex.source times sites
local notation "par" => (NativeMemoryAssemblyIndex.build times sites).pointers

def prepare : Cache (a).parents.rows.length :=
  let parent := par
  ⟨parent,NativeMemoryJumpTable.build parent (Accounting.bits (a).parents.rows.length),
    (src).map (fun r => r.1.old.height)⟩

def query (cache : Cache n) (budget : ℝ) (i : Fin n) : Fin n×Nat :=
  NativeMemoryAncestorTotal.query cache.parents cache.levels (fun j => decide (cache.widths.get j≤budget)) i

theorem widths (i : Fin (a).parents.rows.length) :
    (prepare times sites).widths.get i=(label times sites i).old.height := Vector.getElem_map ..

theorem comparisons (budget : ℝ) (i : Fin (a).parents.rows.length) :
    (query (prepare times sites) budget i).2=Accounting.bits (a).parents.rows.length :=
  NativeMemoryAncestorTotal.comparisons ..

theorem selected (order : HeightOrdered g) (budget : ℝ) (i : Fin (a).parents.rows.length)
    (fits : (label times sites i).old.height≤budget) :
    let result := (query (prepare times sites) budget i).1
    (label times sites i).old.Nested (label times sites result).old ∧
      (label times sites result).old.height≤budget ∧
      ∀j,(label times sites i).old.Nested (label times sites j).old → (label times sites j).old.height≤budget →
        (label times sites j).old.Nested (label times sites result).old := by
  let test := fun j => decide ((prepare times sites).widths.get j≤budget)
  have paid (j : Fin (a).parents.rows.length) : test j=true ↔ (label times sites j).old.height≤budget := by
    simp only [test,widths,decide_eq_true_eq]
  have down (j : Fin (a).parents.rows.length) (accepted : test ((par).get j)=true) : test j=true := by
    have above := (NativeMemoryIndexedAncestry.ancestry times sites j ((par).get j)).mp ⟨1,rfl⟩
    exact (paid j).mpr ((nested_height order above).trans ((paid _).mp accepted))
  obtain ⟨⟨k,hit⟩,accepted,best⟩ := NativeMemoryAncestorTotal.complete par (NativeMemoryAssemblyIndex.before times sites)
    test down i ((paid i).mpr fits)
  let result := (query (prepare times sites) budget i).1
  change result=(par).get^[k] i at hit
  change test result=true at accepted
  refine ⟨(NativeMemoryIndexedAncestry.ancestry times sites i result).mp ⟨k,hit.symm⟩,(paid result).mp accepted,?_⟩
  intro j above affordable
  obtain ⟨s,atS⟩ := (NativeMemoryIndexedAncestry.ancestry times sites i j).mpr above
  have yes : test ((par).get^[s] i)=true := atS ▸ (paid j).mpr affordable
  obtain ⟨d,atD⟩ := best s yes
  change result=(par).get^[d] ((par).get^[s] i) at atD
  rw [atS] at atD
  exact (NativeMemoryIndexedAncestry.ancestry times sites j result).mp ⟨d,atD.symm⟩

end UndirectedSSSP.NativeMemoryAffordableIndex
