import ReferenceGateCorridors

/-! Price bounds at a change of pivot-deleted reference tree component.
The test concerns the actual retained MST and permits repeated numerical
radii or distinct branches with the same recovered pivot. -/
noncomputable section
namespace UndirectedSSSP.ReferencePivotBlocks
open scoped NNReal
open ReferenceGateRadii (radius owner tag)
open ReferenceDetours (Host FullId)
open TruncatedPrim (Dart Walk tail head)
open Bottleneck (Path)
variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
  {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
  {included : ∀ x,OriginalMarks.selected p x=true → g.stage.hard.get x=true}
local notation "Result" => ReferencePivots.Result g included
private abbrev red (out : Result) := HostReferencePairs.reduce out.reference.edges
private abbrev graph (out : Result) := ReferenceMarkedForest.graph (red out)
private abbrev selected (out : Result) := ReferenceMarkedForest.unionIds out.first out.connected

theorem pivot_radius (out : Result) (x : Host out) (marked : ReferenceCorridors.pivotBits out x=true) :
    radius out x=0 := by
  obtain ⟨_,_,_,route⟩ := ReferenceGateRadii.recorded out x
  rw [ReferenceGateCorridors.pivot_fixed out x marked] at route
  apply le_antisymm _ zero_le
  apply ReferenceOwnerRadii.route_minimax out route (keep:=[]) (by simp) (by simp) (.nil _)

def Step (out : Result) (x y : Host out) : Prop :=
  ∃ d : Dart (HostReferencePairs.representatives out.reference.edges).length,
    d.1∈selected out ∧ tail (graph out) d=x ∧ head (graph out) d=y ∧
      ReferenceCorridors.pivotBits out x=false ∧ ReferenceCorridors.pivotBits out y=false

def Separated (out : Result) (x y : Host out) : Prop :=
  ReferenceCorridors.pivotBits out x=true ∨ ReferenceCorridors.pivotBits out y=true ∨ ¬Path (Step out) x y

private theorem tag_high {out : Result} {cap : ℝ≥0} {x y : Host out}
    (same : tag out cap x=tag out cap y) (large : cap<radius out x) : cap<radius out y := by
  by_contra! low
  have h := not_le_of_gt large
  simp [tag,h,low] at same

private theorem high_unmarked (out : Result) {x : Host out} {cap : ℝ≥0} (large : cap<radius out x) :
    ReferenceCorridors.pivotBits out x=false := by
  cases mark : ReferenceCorridors.pivotBits out x with
  | false => rfl
  | true =>
    rw [pivot_radius out x mark] at large
    exact False.elim ((not_lt_of_ge zero_le) large)

private theorem high_path (out : Result) {cap : ℝ≥0} {x y : Host out}
    (walk : MSTCutReplacement.Reach (graph out) ((selected out).toFinset.filter (fun i => ((red out).get i).weight≤cap)) x y)
    (large : cap<radius out x) : Path (Step out) x y := by
  induction walk with
  | nil => exact .nil _
  | cons first rest ih =>
    obtain ⟨d,mem,src,dst⟩ := first
    obtain ⟨known,cheap⟩ := Finset.mem_filter.mp mem
    have next := tag_high (ReferenceGateRadii.tree_step out (List.mem_toFinset.mp known) cheap src dst) large
    exact .cons ⟨d,List.mem_toFinset.mp known,src,dst,high_unmarked out large,high_unmarked out next⟩ (ih next)

theorem separated_row (out : Result) (i : FullId out)
    (different : Separated out (out.reference.edges.get i).left (out.reference.edges.get i).right) :
    max (radius out (out.reference.edges.get i).left) (radius out (out.reference.edges.get i).right)≤(out.reference.edges.get i).weight := by
  let x := (out.reference.edges.get i).left
  let y := (out.reference.edges.get i).right
  let cost := (out.reference.edges.get i).weight
  have eq := ReferenceGateRadii.full out i le_rfl
  have first : radius out x≤cost := by
    by_contra! large
    have next := tag_high eq large
    rcases different with a | b | c
    · exact Bool.noConfusion ((high_unmarked out large).symm.trans a)
    · exact Bool.noConfusion ((high_unmarked out next).symm.trans b)
    · exact c (high_path out (ReferenceMarkedForest.full_reference_bottleneck out.reference.edges out.first out.connected i) large)
  have second : radius out y≤cost := by
    by_contra! large
    exact (not_lt_of_ge first) (tag_high eq.symm large)
  exact max_le first second

theorem Separated.reverse {out : Result} {x y : Host out} (h : Separated out x y) : Separated out y x := by
  rcases h with a | b | c
  · exact .inr (.inl a)
  · exact .inl b
  · right; right
    intro p
    apply c
    apply Kruskal.reverse_path _ p
    rintro u v ⟨⟨i,face⟩,kept,l,r,a,b⟩
    exact ⟨(i,!face),kept,by cases face <;> exact r,by cases face <;> exact l,b,a⟩

end UndirectedSSSP.ReferencePivotBlocks
