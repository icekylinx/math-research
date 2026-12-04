import ReferenceFineScales

/-! Section 5.3 uses the surviving edges of the supplied owner tree after
contracting fine fibers. The input to this pass is the real numbered
radial graph. Threshold reachability in its bare quotient is preserved
for both inclusive and strict tests without any new weight ordering. -/
noncomputable section
namespace UndirectedSSSP.NativeBareCorridors

open scoped NNReal
open OriginalSSSP (Edges)
open OriginalOutput (Incident)
open ReferenceFineSelection (AuxId armSlot Site)
open ReferenceFineForest (ArmIndex treeRows)
open ReferenceRadialAuxiliary (compile)
open Bottleneck (Path)
open LocalArms (Uses)
variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
    {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
    {included : ∀ v,OriginalMarks.selected p v=true → g.stage.hard.get v=true}
local notation "Result" => ReferencePivots.Result g included
variable (out : ReferencePivots.Result g included) (eta : ℝ≥0) (positive : ∀ i,0<(es i).cost) (limit : Nat) (nonzero : 0<limit)
set_option quotPrecheck false
local notation "F" => ReferenceFineScales.fine out eta positive limit nonzero
local notation "A" => compile out eta positive
local notation "Q" => (ReferenceFinePhysical.index out eta positive limit nonzero).size

/-- The host function of `F` is a semantic accessor. Its executable form is
one lookup in the dense owner slots of the fine quotient. -/
def owners : Vector (Fin Q) (out.reference.index.size+1) :=
  let idx : Vector (Option (Fin Q)) (out.reference.index.size+1) :=
    (ReferenceFinePhysical.index out eta positive limit nonzero).owner
  let fallback : Fin Q := (F).host 0
  idx.map (fun v : Option (Fin Q) => v.getD fallback)

theorem owner_read (x : Site out) : (owners out eta positive limit nonzero).get x=(F).host x := by
  let v := ReferenceFinePhysical.owner out eta positive limit nonzero
  have read := ReferenceMarkedForest.number_read v x
  rw [owners,show ((_ : Vector (Option (Fin Q)) _).map _).get x = _ from Vector.getElem_map _ x.isLt]
  change ((ReferenceMarkedForest.dense v).owner.get x).getD _=ReferenceMarkedForest.number v x
  rw [read]; rfl

def surviving : List (ArmIndex out) :=
  let own := owners out eta positive limit nonzero
  let tree := treeRows out
  (List.finRange _).filter (fun j => decide (own.get (tree.get j).left≠own.get (tree.get j).right))

theorem kept (j : ArmIndex out) : j∈surviving out eta positive limit nonzero ↔
    (F).host ((treeRows out).get j).left≠(F).host ((treeRows out).get j).right := by
  simp only [surviving,List.mem_filter,FiniteMetric.member_range,true_and,decide_eq_true_eq,owner_read]

def handles := (surviving out eta positive limit nonzero).map (armSlot out eta positive)

theorem bare_get (i : AuxId out eta positive) : (F).bare.get i=
    ⟨(F).host ((A).get i).left,(F).host ((A).get i).right,((A).get i).weight⟩ := Vector.getElem_map _ i.isLt

def Step (allow : ℝ≥0 → Prop) (x y : Fin Q) : Prop :=
  ∃ i∈handles out eta positive limit nonzero,Uses (F).bare x i y ∧ allow ((F).bare.get i).weight

private theorem lift_step (allow : ℝ≥0 → Prop) {x y : Site out} {j : ArmIndex out}
    (row : Incident (OriginalSSSP.Graph (treeRows out)) j x ((treeRows out).get j).weight y)
    (low : allow ((treeRows out).get j).weight) : Path (Step out eta positive limit nonzero allow) ((F).host x) ((F).host y) := by
  by_cases same : (F).host x=(F).host y
  · rw [same]; exact .nil _
  · obtain ⟨e,read,_,ends⟩ := row
    obtain rfl := Option.some.inj read
    have h : (F).host ((treeRows out).get j).left≠(F).host ((treeRows out).get j).right := by
      rcases ends with ⟨a,b⟩ | ⟨a,b⟩ <;> rw [a,b] <;> first | exact same | exact Ne.symm same
    let i := armSlot out eta positive j
    have eq : (F).bare.get i=⟨(F).host ((treeRows out).get j).left,(F).host ((treeRows out).get j).right,((treeRows out).get j).weight⟩ := by
      rw [bare_get,ReferenceFineForest.tree_read]
    have u : Uses (F).bare ((F).host x) i ((F).host y) := by
      refine ⟨(F).bare.get i,rfl,rfl,?_⟩
      rw [eq]
      rcases ends with ⟨a,b⟩ | ⟨a,b⟩
      · exact .inl ⟨congrArg (F).host a,congrArg (F).host b⟩
      · exact .inr ⟨congrArg (F).host a,congrArg (F).host b⟩
    exact .cons ⟨i,List.mem_map.mpr ⟨j,(kept out eta positive limit nonzero j).mpr h,rfl⟩,u,by simpa only [eq] using low⟩ (.nil _)

theorem replacement (allow : ℝ≥0 → Prop) (down : ∀{a b},a≤b → allow b → allow a)
    (i : AuxId out eta positive) (afford : allow ((F).bare.get i).weight) :
    Path (Step out eta positive limit nonzero allow) ((F).bare.get i).left ((F).bare.get i).right := by
  have pay : allow ((A).get i).weight := by simpa only [bare_get] using afford
  have physical := ReferenceFinePhysical.replacement out eta positive i
  have convert {x y} (path : Path (ReferenceFinePhysical.Below out ((A).get i).weight) x y) :
      Path (Step out eta positive limit nonzero allow) ((F).host x) ((F).host y) := by
    induction path with
    | nil => exact .nil _
    | cons e _ ih =>
      obtain ⟨j,cheap,row⟩ := e
      exact (lift_step out eta positive limit nonzero allow row (down cheap pay)).append ih
  rw [bare_get]
  exact convert physical

theorem threshold (allow : ℝ≥0 → Prop) (down : ∀ {a b},a≤b → allow b → allow a) (x y : Fin Q) :
    Path (Step out eta positive limit nonzero allow) x y ↔
      Path (fun u v => ∃i,Uses (F).bare u i v ∧ allow ((F).bare.get i).weight) x y := by
  constructor
  · exact Path.mono (fun ⟨i,_,inc,low⟩ => ⟨i,inc,low⟩)
  · intro path
    induction path with
    | nil => exact .nil _
    | cons e _ ih =>
      obtain ⟨i,⟨row,read,_,ends⟩,pay⟩ := e
      obtain rfl := Option.some.inj read
      have span := replacement out eta positive limit nonzero allow down i pay
      rcases ends with ⟨s,t⟩ | ⟨s,t⟩
      · exact (s ▸ t ▸ span).append ih
      · have back := Kruskal.reverse_path (r:=Step out eta positive limit nonzero allow)
          (fun ⟨i,kept,inc,ok⟩ => ⟨i,kept,inc.reverse,ok⟩) span
        exact (s ▸ t ▸ back).append ih

end UndirectedSSSP.NativeBareCorridors
