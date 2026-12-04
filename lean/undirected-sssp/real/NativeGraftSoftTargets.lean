import NativeGraftInteriorOperations

/-! Exterior soft receiver rows retain the original direction and
edge identifier for both passive exits and each real active callback. -/
noncomputable section
set_option quotPrecheck false
namespace UndirectedSSSP.NativeGraftSoftTargets
open scoped NNReal
open NativeRoles (Source Target Edges Role)
open OriginalOutput (Incident)
def outputs : List Target :=
  [⟨.entry,.write .receipt⟩,⟨.entry,.write .exterior⟩,⟨.sentinel,.write .direct⟩,
    ⟨.early,.write .direct⟩,⟨.late,.write .direct⟩]++NativeGraftInteriorOperations.targets

theorem registered {edges : Edges n m} (T : NativeRoles.Table n b) (factor : ℝ≥0) (i : Fin m) {u v : Fin n}
    (edge : Incident (OriginalRows.graph edges) i u (edges.get i).weight v) (outside : NativeRoles.Boundary T u v)
    (soft : (T.get v).hard=false) (src : Source n) (from_ : src∈NativeRoles.externalSources T factor u v (edges.get i).weight)
    (dst : Target) (to_ : dst∈outputs) : NativeRoles.attach edges i u v edge src dst∈NativeRoles.operations edges T factor := by
  apply NativeRoles.directed_mem_operations T factor i edge
  unfold NativeRoles.directed
  rw [if_neg (by rw [outside];decide)]
  apply List.mem_flatMap.mpr
  refine ⟨src,from_,List.mem_map.mpr ⟨dst,?_,rfl⟩⟩
  change dst∈(if (T.get v).hard then _ else _)
  rw [soft];exact to_

theorem real {r : Role} (mode : r=.sentinel ∨ r=.early ∨ r=.late) : r.real=true := by
  rcases mode with rfl|rfl|rfl <;> rfl

theorem pair {r : Role} (mode : r=.sentinel ∨ r=.early ∨ r=.late) :
    (⟨r,.write .direct⟩ : Target)∈outputs ∧ (⟨r,.scalar (real mode)⟩ : Target)∈outputs := by
  rcases mode with rfl|rfl|rfl <;> simp [outputs,NativeGraftInteriorOperations.targets]

end UndirectedSSSP.NativeGraftSoftTargets
