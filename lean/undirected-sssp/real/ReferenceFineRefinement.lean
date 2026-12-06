import ReferenceFineMinimax

/-! Compare the actual new fine arms to the existing radial owner arms.
The old retained route is available without solving any fine distances. -/

noncomputable section

namespace UndirectedSSSP.ReferenceFineRefinement

open scoped NNReal
open OriginalOutput (Edge Incident)
open ReferenceDetours (Host)
open ReferenceRadialAuxiliary (project projectRow)
open ReferenceFineForest (treeRows choose marked)
open ReferenceFineSelection (Site)
open ReferenceOwners (PaidRoute)
open ReferenceFineMetrics (Entry table Trail)

variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
  {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
  {included : ∀ x, OriginalMarks.selected p x=true → g.stage.hard.get x=true}

local notation "Result" => ReferencePivots.Result g included
private abbrev reduced (out : Result) := HostReferencePairs.reduce out.reference.edges

abbrev FineEntry (out : Result) :=
  Entry (out.reference.index.size+1) (ReferenceOwners.uncut out).length

/-- The actual direct table from the priced fine forest traversal. -/
def prices (out : Result) (eta : ℝ≥0) (positive : ∀ i, 0 < (es i).cost)
    (limit : Nat) (nonzero : 0<limit) :=
  table (treeRows out) (choose out eta positive limit nonzero).kept
    (marked out eta positive limit nonzero)

private theorem populated (out : Result) (eta : ℝ≥0) (positive : ∀ i, 0 < (es i).cost)
    (limit : Nat) (nonzero : 0<limit) (x : Site out) :
    ((prices out eta positive limit nonzero).get x).isSome := by
  obtain ⟨row,read⟩ := ReferenceFineMetrics.table_complete (treeRows out)
    (choose out eta positive limit nonzero).kept (marked out eta positive limit nonzero)
    (ReferenceFineForest.reaches_mark out eta positive limit nonzero) x
  change (prices out eta positive limit nonzero).get x=some row at read
  rw [read]
  rfl

def priceAt (out : Result) (eta : ℝ≥0) (positive : ∀ i, 0 < (es i).cost)
    (limit : Nat) (nonzero : 0<limit) (x : Site out) : FineEntry out :=
  ((prices out eta positive limit nonzero).get x).get (populated out eta positive limit nonzero x)

theorem priceAt_trail (out : Result) (eta : ℝ≥0) (positive : ∀ i, 0 < (es i).cost)
    (limit : Nat) (nonzero : 0<limit) (x : Site out) :
    (priceAt out eta positive limit nonzero x).item.record.site=x ∧
      ∃ vs edges, Trail (treeRows out) (choose out eta positive limit nonzero).kept
        (marked out eta positive limit nonzero) (priceAt out eta positive limit nonzero x) vs edges ∧ vs.Nodup := by
  have read : (prices out eta positive limit nonzero).get x=some (priceAt out eta positive limit nonzero x) :=
    (Option.some_get _).symm
  exact (ReferenceFineMetrics.table_read read).2

private def Below (out : Result) (b : ℝ≥0) (x y : Site out) : Prop :=
  ∃ id : ReferenceFineForest.ArmIndex out, ((treeRows out).get id).weight≤b ∧
    Incident (OriginalSSSP.Graph (treeRows out)) id x ((treeRows out).get id).weight y

private theorem old_step (out : Result) {x y : Host out} {i : ReferenceRadialAuxiliary.ReducedId out}
    (used : (y,i)∈ReferenceOwners.adjacency out x) {bound : ℝ≥0} (cheap : ((reduced out).get i).weight≤bound) :
    Below out bound (project out x) (project out y) := by
  obtain ⟨⟨row,read,_,ends⟩,keep,_⟩ := (ReferenceMarkedForest.selected_row _ _ _ _ _ _).mp used
  have actual : (reduced out).get i=row := Option.some.inj read
  subst row
  obtain ⟨slot,within,found⟩ := List.mem_iff_getElem.mp keep
  let j : ReferenceFineForest.ArmIndex out := ⟨slot,within⟩
  have ran : (treeRows out).get j = projectRow out ((reduced out).get i) := by
    unfold treeRows ReferenceRadialAuxiliary.armRows
    rw [show ((_ : Vector (Edge (Host out) ℝ≥0) (ReferenceOwners.uncut out).length).map
      (projectRow out)).get j = _ from Vector.getElem_map _ j.isLt]
    rw [Vector.getElem_map]
    change projectRow out ((reduced out).get (ReferenceOwners.uncut out)[slot]) = _
    rw [found]
  refine ⟨j,?_,(treeRows out).get j,rfl,rfl,?_⟩
  · rwa [ran]
  · rw [ran]
    rcases ends with ⟨a,b⟩ | ⟨a,b⟩
    · exact .inl ⟨congrArg (project out) a,congrArg (project out) b⟩
    · exact .inr ⟨congrArg (project out) a,congrArg (project out) b⟩

private theorem old_route {out : Result} {root x vs ids radius}
    (paid : PaidRoute out root x vs ids radius) :
    Bottleneck.Path (Below out radius) (project out root) (project out x) := by
  induction paid with
  | seed => exact .nil _
  | @step a b vs ds r id _ used _ ih =>
    have prior : Bottleneck.Path (Below out (max r ((reduced out).get id).weight))
        (project out root) (project out a) :=
      ih.mono (fun ⟨j,small,edge⟩ => ⟨j,small.trans (le_max_left _ _),edge⟩)
    exact prior.append (.cons (old_step out used (le_max_right _ _)) (.nil _))

/-- The actual fine bottleneck never exceeds the bottleneck of the old
owner arm, with no fine-distance calculation or extra geometric premise. -/
theorem refines (out : Result) (eta : ℝ≥0) (positive : ∀ i, 0 < (es i).cost)
    (limit : Nat) (nonzero : 0<limit) (x : Host out) :
    (priceAt out eta positive limit nonzero (project out x)).radius ≤
      ((ReferenceRadialArms.prices out).get x).radius := by
  obtain ⟨_,root,_,_,_,pivot,route,_,_⟩ := ReferenceRadialArms.recorded_arm out x
  have fromRoot := old_route route
  have joined : project out root=0 := by simp [project,pivot]
  rw [joined] at fromRoot
  have back := Kruskal.reverse_path (r := Below out _) (fun ⟨id,paid,row⟩ => ⟨id,paid,row.reverse⟩) fromRoot
  obtain ⟨site,vs,edges,metric,simple⟩ := priceAt_trail out eta positive limit nonzero (project out x)
  apply ReferenceFineMinimax.route_radius_le (ReferenceFineForest.connected out eta positive limit nonzero)
    metric simple (ReferenceFineForest.source_marked out eta positive limit nonzero)
  rw [site]
  exact back

end UndirectedSSSP.ReferenceFineRefinement
