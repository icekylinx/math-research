import NativeBranchDispatch

/-! Split an attained original route at its last exterior edge. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryLightSuffix
open scoped NNReal
open NativeSmallBranchInput (Input)
open NativeBranchDispatch (atom distance flags)
open LocalArms (Uses)
variable {n m h : Nat}

inductive Light (P : Input n m h) : Fin n → Fin n → ℝ≥0 → Prop
  | nil (x) : Light P x x 0
  | snoc {x u v w} (prev : Light P x u w) (id : Fin m)
      (edge : Uses P.edges u id v) (kept : (flags P).get id=true) :
      Light P x v (w+(P.edges.get id).weight)

variable (P : Input n m h)

theorem Light.owner {x y w} (path : Light P x y w) : atom P x=atom P y := by
  induction path with
  | nil => rfl
  | snoc _ id edge kept ih =>
    exact ih.trans ((NativeBareComponents.connected P.edges (flags P) _ _).mpr
      (.cons ⟨id,edge,kept⟩ (.nil _)))

def Beginning (v : Fin n) : Prop :=
  NativeSmallBranchMetrics.length P v=distance P v ∨
    ∃u id,Uses P.edges u id v ∧ (flags P).get id=false ∧
      distance P u+(P.edges.get id).weight=distance P v

theorem suffix (y : Fin n) :
    ∃z t,Beginning P z ∧ Light P z y t ∧ distance P z+t=distance P y := by
  have known := NativeBranchDispatch.metric P
  induction known.attained y with
  | @start v le =>
    exact ⟨v,0,Or.inl (le_antisymm le (known.seedLower v)),.nil v,add_zero _⟩
  | @step u v w _ one lower ih =>
    obtain ⟨_,id,edge,price⟩ := (NativeBranchDispatch.incidence P).mp one
    have tight := le_antisymm lower (known.triangle one)
    cases kept : (flags P).get id with
    | false =>
      exact ⟨v,0,Or.inr ⟨u,id,edge,kept,by rw [price];exact tight⟩,.nil v,add_zero _⟩
    | true =>
      obtain ⟨z,t,begins,path,total⟩ := ih
      refine ⟨z,t+_,begins,.snoc path id edge kept,?_⟩
      rw [← add_assoc,total,price]
      exact tight

end UndirectedSSSP.NativeOrdinaryLightSuffix
