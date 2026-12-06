import NativeMemorySparseIndex
import NativeMemoryIndexCost

/-! Retain the assembled sparse source rows before constructing the
integer parent pointers, ancestor levels, width vector and lookup table.
All four arrays share the same source value.  The measured counters cover
parent comparisons and the actual doubling-array reads and writes. -/

noncomputable section
namespace UndirectedSSSP.NativeMemoryRetainedIndex
open NativeVirtualParents (Node Times assemble)
open NativeMemorySparseIndex (Cached)
open NativeMemoryIndexedPlacement (Directory)
open AffordablePlacement (Container)
variable {g : MarkTree.Tree ℝ} {n : Nat}

structure Result (g : MarkTree.Tree ℝ) (n : Nat) where
  data : Directory g n
  ordinals : NativeMemoryOrdinalLookup.Table n
  comparisons : Nat
  reads : Nat
  writes : Nat

def compile (source : Vector (Node g × Option (Node g)) n) : Result g n :=
  let parent := NativeMemoryIndexedParents.build source
  let levels := NativeMemoryJumpTable.build parent.pointers (Accounting.bits source.toArray.size)
  let widths := source.map (fun r => r.1.old.height)
  let data := { nodes := source.map Prod.fst, ancestors := ⟨parent.pointers,levels,widths⟩ : Directory g n }
  let ordinals := NativeMemoryOrdinalLookup.build (NativeMemoryIndexedParents.keys source)
  ⟨data,ordinals,parent.comparisons,levels.reads,levels.writes⟩

theorem work (source : Vector (Node g × Option (Node g)) n) :
    (compile source).comparisons+(compile source).reads+(compile source).writes≤
      (4*n+1)*Accounting.bits n+n := by
  have parents := NativeMemoryIndexedParents.work source
  have levels := (NativeMemoryJumpTable.work (NativeMemoryIndexedParents.build source).pointers
    (Accounting.bits n)).1
  simp only [compile,Vector.size_toArray]
  calc
    _ = (NativeMemoryIndexedParents.build source).comparisons+
        ((NativeMemoryJumpTable.build (NativeMemoryIndexedParents.build source).pointers (Accounting.bits n)).reads+
        (NativeMemoryJumpTable.build (NativeMemoryIndexedParents.build source).pointers (Accounting.bits n)).writes) := by omega
    _ ≤ n*(Accounting.bits n+1)+(3*n+1)*Accounting.bits n := by rw [levels];omega
    _ = _ := by ring

theorem volume (source : Vector (Node g × Option (Node g)) n) :
    (compile source).data.nodes.toArray.size+(compile source).data.ancestors.parents.toArray.size+
      (compile source).data.ancestors.widths.toArray.size+(compile source).ordinals.rows.size=4*n := by
  simp only [compile,Vector.size_toArray,NativeMemoryOrdinalLookup.size]
  omega

variable (times : Times g) (nodes : List (Container g))

theorem directory :
    (compile (NativeMemoryAssemblyIndex.source times nodes)).data=
      NativeMemoryIndexedPlacement.build times nodes := by
  simp only [compile,Vector.size_toArray]
  rfl

def build : Cached times nodes :=
  let source := NativeMemoryAssemblyIndex.source times nodes
  let compiled := compile source
  { data := compiled.data
    ordinals := compiled.ordinals
    named := fun i => by
      rw [directory]
      exact NativeMemoryIndexedPlacement.named times nodes i
    indexed := by rw [directory]; rfl
    located := rfl }

theorem actual : build times nodes=NativeMemorySparseIndex.build times nodes := by
  unfold build NativeMemorySparseIndex.build
  simp only [directory]
  rfl

end UndirectedSSSP.NativeMemoryRetainedIndex
