import NativeGraftReadyRows

/-! Each true interior incidence retains the three active receiver rows
for every registered direct, once-only, and late-clone launch. -/
noncomputable section
set_option quotPrecheck false
namespace UndirectedSSSP.NativeGraftInteriorOperations
open scoped NNReal
open NativeRoles (Address Source Target Operation Edges)
open OriginalOutput (Incident)
def sources (x : Fin n) : List (Source n) :=
  [⟨.sentinel,.direct ⟨x,.sentinel⟩⟩,⟨.late,.direct ⟨x,.late⟩⟩,⟨.lateClone,.terminal ⟨x,.late⟩⟩,⟨.receipt,.ready⟩]
def targets : List Target := [⟨.sentinel,.scalar rfl⟩,⟨.early,.scalar rfl⟩,⟨.late,.scalar rfl⟩]

theorem registered {edges : Edges n m} (data : NativeRoles.Table n b) (factor : ℝ≥0) (id : Fin m)
    {x y : Fin n} (edge : Incident (OriginalRows.graph edges) id x (edges.get id).weight y) (j : Fin b)
    (sx : (data.get x).hard=false) (sy : (data.get y).hard=false) (ox : (data.get x).body=some j) (oy : (data.get y).body=some j)
    (src : Source n) (hs : src∈sources x) (dst : Target) (hz : dst∈targets) :
    NativeRoles.attach edges id x y edge src dst∈NativeRoles.operations edges data factor := by
  apply NativeRoles.directed_mem_operations data factor id edge
  rw [NativeRoles.directed,if_pos (NativeRoles.interior_of_body data sx sy ox oy)]
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨src,hs,List.mem_map.mpr ⟨dst,hz,rfl⟩⟩

end UndirectedSSSP.NativeGraftInteriorOperations
