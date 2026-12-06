import NativeBareCorridors

/-! The surviving owner edges have original fundamental cuts on the bare
quotient. Each cut is constant on every fine fiber. A crossing quotient
row pays its edge price, and any surviving tree row crossing this same
cut has the same original endpoints. -/
noncomputable section
namespace UndirectedSSSP.NativeBareTreeCuts

open scoped NNReal
open OriginalSSSP (Edges)
open OriginalOutput (Incident)
open ReferenceFineSelection (AuxId armSlot Site)
open ReferenceFineForest (ArmIndex treeRows choose marked)
open ReferenceFineRefinement (priceAt priceAt_trail)
open ReferenceFineMetrics (Entry Trail)
open ReferenceRadialAuxiliary (compile project)
open NativeBareCorridors (surviving kept bare_get)
open TruncatedPrim (Walk)
variable {N M : Nat}

private theorem reverse {E : Edges N M} {ids : List (Fin M)} {x y : Fin N}
    (path : Walk (ReferenceMarkedForest.graph E) ids x y) : Walk (ReferenceMarkedForest.graph E) ids y x := by
  apply Kruskal.reverse_path _ path
  rintro a b ⟨⟨i,b⟩,inside,h,k⟩
  exact ⟨(i,!b),inside,by cases b <;> exact k,by cases b <;> exact h⟩

private theorem trail {E : Edges N M} {ids : List (Fin M)} {mark : Fin N → Bool} {t vs ds}
    (p : Trail E ids mark t vs ds) : Walk (ReferenceMarkedForest.graph E) ids t.item.host t.item.record.site := by
  induction p with
  | root => exact .nil _
  | @step p vs ds x j _ inc inside _ ih =>
    obtain ⟨e,read,_,ends⟩ := inc
    obtain rfl := Option.some.inj read
    apply ih.append
    apply Bottleneck.Path.cons _ (.nil _)
    rcases ends with ⟨a,b⟩|⟨a,b⟩
    · exact ⟨(j,false),inside,a,b⟩
    · exact ⟨(j,true),inside,b,a⟩

variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
    {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
    {included : ∀ v,OriginalMarks.selected p v=true → g.stage.hard.get v=true}
variable (out : ReferencePivots.Result g included) (eta : ℝ≥0) (positive : ∀ i,0<(es i).cost) (limit : Nat) (nonzero : 0<limit)
set_option quotPrecheck false
local notation "F" => ReferenceFineScales.fine out eta positive limit nonzero
local notation "A" => compile out eta positive
local notation "Q" => (ReferenceFinePhysical.index out eta positive limit nonzero).size
local notation "E" => treeRows out
local notation "chosen" => (choose out eta positive limit nonzero).kept

private theorem route (x : Site out) :
    Walk (ReferenceMarkedForest.graph (E)) chosen ((F).mark ((F).host x)) x := by
  obtain ⟨atX,vs,ds,t,_⟩ := priceAt_trail out eta positive limit nonzero x
  have w := trail t
  rw [atX] at w
  let v := ReferenceFinePhysical.owner out eta positive limit nonzero
  change Walk _ _ ((ReferenceMarkedForest.dense v).roots.get (ReferenceMarkedForest.number v x)) x
  rw [ReferenceMarkedForest.number_rep]
  exact w

theorem inside (j : ArmIndex out) (h : j∈chosen) : (F).host ((E).get j).left=(F).host ((E).get j).right := by
  let v := ReferenceFinePhysical.owner out eta positive limit nonzero
  change ReferenceMarkedForest.number v _=ReferenceMarkedForest.number v _
  apply (ReferenceMarkedForest.number_eq v _ _).mpr
  let a := ((E).get j).left
  let b := ((E).get j).right
  have go := route out eta positive limit nonzero a
  have endWalk := route out eta positive limit nonzero b
  change Walk _ chosen ((ReferenceMarkedForest.dense v).roots.get (ReferenceMarkedForest.number v a)) a at go
  change Walk _ chosen ((ReferenceMarkedForest.dense v).roots.get (ReferenceMarkedForest.number v b)) b at endWalk
  rw [ReferenceMarkedForest.number_rep] at go endWalk
  exact ReferenceFineMinimax.marked_walk_unique (ReferenceFineForest.connected out eta positive limit nonzero)
    (ReferenceFinePhysical.owner_marked out eta positive limit nonzero a)
    (ReferenceFinePhysical.owner_marked out eta positive limit nonzero b)
    (go.append (.cons ⟨(j,false),h,rfl,rfl⟩ (reverse endWalk)))

private theorem constant {side : Site out → Bool}
    (stable : ∀j∈chosen,side ((E).get j).left=side ((E).get j).right) (x : Site out) :
    side ((F).mark ((F).host x))=side x := by
  have stays {u v} (w : Walk (ReferenceMarkedForest.graph (E)) chosen u v) : side u=side v := by
    induction w with
    | nil => rfl
    | cons edge _ ih =>
      obtain ⟨⟨j,b⟩,has,rfl,rfl⟩ := edge
      cases b
      · exact (stable j has).trans ih
      · exact (stable j has).symm.trans ih
  exact stays (route out eta positive limit nonzero x)

structure Part (j : ArmIndex out) where
  side : Fin Q → Bool
  separates : side ((F).host ((E).get j).left)≠side ((F).host ((E).get j).right)
  only : ∀l : ArmIndex out,side ((F).host ((E).get l).left)≠side ((F).host ((E).get l).right) →
    (E).get l=(E).get j
  lower : ∀i : AuxId out eta positive,side ((F).bare.get i).left≠side ((F).bare.get i).right →
    ((E).get j).weight≤((F).bare.get i).weight

theorem actual (j : ArmIndex out) (remaining : j∈surviving out eta positive limit nonzero) :
    Nonempty (Part out eta positive limit nonzero j) := by
  let v := (ReferenceOwners.uncut out).get j
  obtain ⟨cut⟩ := ReferenceRadialTree.fundamental out eta positive (List.get_mem (ReferenceOwners.uncut out) j)
  have single (l : ArmIndex out) (cross : cut.side ((E).get l).left≠cut.side ((E).get l).right) : (E).get l=(E).get j := by
    rw [ReferenceFinePhysical.literal] at cross
    have eq := cut.only _ (List.get_mem _ l) cross
    rw [ReferenceFinePhysical.literal,ReferenceFinePhysical.literal out j,eq]
  have stable (l : ArmIndex out) (ret : l∈chosen) : cut.side ((E).get l).left=cut.side ((E).get l).right := by
    by_contra changeSide
    have eq := single l changeSide
    have fixed := inside out eta positive limit nonzero l ret
    rw [eq] at fixed
    exact ((kept out eta positive limit nonzero j).mp remaining) fixed
  let side := fun c => cut.side ((F).mark c)
  have atSite (x : Site out) : side ((F).host x)=cut.side x := constant out eta positive limit nonzero stable x
  refine ⟨⟨side,?_,?_,?_⟩⟩
  · rw [atSite,atSite,ReferenceFinePhysical.literal]
    exact cut.separates
  · intro l crossing
    rw [atSite,atSite] at crossing
    exact single _ crossing
  · intro i crossing
    rw [bare_get] at crossing ⊢
    change side ((F).host ((A).get i).left)≠side ((F).host ((A).get i).right) at crossing
    rw [atSite,atSite] at crossing
    rw [ReferenceFinePhysical.literal]
    exact cut.minPrice i crossing

end UndirectedSSSP.NativeBareTreeCuts
