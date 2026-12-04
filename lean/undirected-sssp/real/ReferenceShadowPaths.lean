import ReferenceGateCorridors
import ReferenceShadows

/-! Actual owner parents reach their recovered pivot. Every affordable
finite descendant demand opens the complete recorded upward route. -/
noncomputable section
namespace UndirectedSSSP.ReferenceShadowPaths
open scoped NNReal
open Bottleneck (Path)
open ReferenceShadows (ParentIndex Demand TreeLink Descends)

section DemandPaths
variable {n e : Nat}

def Link (table : ParentIndex n e) (ds : List (Demand n)) (admit : ℝ≥0 → Prop) (x y : Fin n) : Prop :=
  ∃ edge∈ReferenceShadows.treeLinks table ds,admit (ofLex edge.stamp).1 ∧ edge.child=x ∧ edge.parent=y

theorem demand_route (table : ParentIndex n e) (ds : List (Demand n)) (admit : ℝ≥0 → Prop)
    (downward : ∀ {a b},a≤b → admit b → admit a) {d : Demand n} (present : d∈ds) (cheap : admit d.price)
    {x : Fin n} (up : Descends table d.anchor x) : Path (Link table ds admit) d.anchor x := by
  have follow {v w : Fin n} (before : Descends table d.anchor v) (tail : Descends table v w) :
      Path (Link table ds admit) v w := by
    induction tail with
    | nil => exact .nil _
    | @cons a b c first later ih =>
      obtain ⟨id,parent⟩ := (table.up_iff a b).mp first
      obtain ⟨stamp,emitted,paid⟩ := (ReferenceShadows.tree_link_admits table ds parent admit downward).mpr
        ⟨d,present,before,cheap⟩
      exact .cons ⟨⟨a,b,id,stamp⟩,emitted,paid,rfl,rfl⟩ (ih (before.append (.cons first (.nil _))))
  exact follow (.nil _) up
end DemandPaths

section Owners
open ReferenceDetours (Host)
open ReferenceOwners (Item)
open TruncatedPrim (Walk tail head)
variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
  {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
  {included : ∀ x,OriginalMarks.selected p x=true → g.stage.hard.get x=true}
local notation "Result" => ReferencePivots.Result g included
private abbrev graph (out : Result) := ReferenceMarkedForest.graph (HostReferencePairs.reduce out.reference.edges)

private theorem child_walk (out : Result) {x y : Host out} {i : ReferenceCorridors.EdgeId out}
    (edge : (y,i)∈ReferenceOwners.adjacency out x) : Walk (graph out) (ReferenceOwners.uncut out) x y := by
  obtain ⟨⟨row,read,_,ends⟩,kept,_⟩ := (ReferenceMarkedForest.selected_row _ _ _ _ _ _).mp edge
  have equal := Option.some.inj read
  subst row
  rcases ends with ⟨src,dst⟩ | ⟨dst,src⟩
  · exact .cons ⟨(i,false),kept,src,dst⟩ (.nil _)
  · exact .cons ⟨(i,true),kept,src,dst⟩ (.nil _)

private theorem route_depth (out : Result) (depth : Nat) :
    ∀ item∈(ReferenceOwners.trace out).items,item.record.depth=depth →
      ∃ root,Descends (ReferenceShadows.ownerIndex out) item.record.site root ∧
        ReferenceCorridors.pivotBits out root=true ∧
          Walk (graph out) (ReferenceOwners.uncut out) root item.record.site := by
  induction depth using Nat.strong_induction_on with
  | ind depth ih =>
    intro item found level
    rcases ReferenceRadialArms.trace_kind out found with ⟨_,_,mark⟩ | ⟨prior,seen,id,parent,next,edge⟩
    · exact ⟨item.record.site,.nil _,mark,.nil _⟩
    · obtain ⟨root,up,mark,walk⟩ := ih prior.record.depth (by omega) prior seen rfl
      have saved := ReferenceShadows.owner_index_child out found parent
      have step := ((ReferenceShadows.ownerIndex out).up_iff _ _).mpr ⟨id,saved⟩
      exact ⟨root,.cons step up,mark,walk.append (child_walk out edge)⟩

theorem owner_route (out : Result) (x : Host out) :
    Descends (ReferenceShadows.ownerIndex out) x (ReferenceGateRadii.owner out x) := by
  obtain ⟨item,read⟩ := ReferenceOwnerCoverage.complete out x
  obtain ⟨seen,site⟩ := (ReferenceOwners.recovered out x item).mp read
  obtain ⟨root,up,mark,walk⟩ := route_depth out item.record.depth item seen rfl
  rw [site] at up walk
  have owner := (ReferenceRadialArms.recovery_owner out read).trans
    (ReferenceOwnerRadii.recovered_owner out read mark walk)
  change ReferenceGateRadii.owner out x=root at owner
  rwa [owner]

end Owners
end UndirectedSSSP.ReferenceShadowPaths
