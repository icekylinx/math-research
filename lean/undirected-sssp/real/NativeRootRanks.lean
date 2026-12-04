import NativeParentRanks

/-! Create one unlabelled rank-zero DFS task at each listed root. -/
namespace UndirectedSSSP.NativeRootRanks
open NativeParentRanks (Task Rows Good)
variable {n k : Nat} {I : Type*}
def seeds (roots : Vector (Fin n) k) : List (Task n I) :=
  List.ofFn (fun c => ⟨⟨roots.get c,none,0⟩,0⟩)

theorem valid (roots : Vector (Fin n) k) (adj : Rows n I) (rank : Fin n → Nat) (init : ∀c,rank (roots.get c)=0)
    (u : Task n I) (has : u∈seeds roots) : Good adj rank u := by
  obtain ⟨c,rfl⟩ := List.mem_ofFn.mp has
  exact init c
end UndirectedSSSP.NativeRootRanks
