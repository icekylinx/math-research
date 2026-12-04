import NativePlanningDetours
import NativePhysicalRoot
import NativeDeletionVolume

/-! The large bounded-distortion instance uses the four-pass physical
MST, one unit of mass per genuine planning vertex and the sixty-fourth
power pivot budget. The same retained tree supplies the pruning mask.
Every pivot-deleted branch has fewer than the prescribed number of
vertices. -/
noncomputable section
namespace UndirectedSSSP.NativeLargePivots
open scoped NNReal
open OriginalSSSP (Edges)
open TruncatedPrim (Connected Dart tail head)
open Bottleneck (Path)
open PostorderMarks (groups flags labels edge)
open TreeMarks (Forest)
open MSTTreeBuilder (Named Rooted)
variable {n m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n)

abbrev limit := ReferencePivots.cap

def tree :=
  let graph := OriginalLocal.tagged es
  let kept := (HandledPrimMST.four graph conn).kept
  NativePhysicalRoot.rooted graph (TruncatedPrim.rows graph) kept s (HandledPrimMST.spanning graph conn s)

def shape (t : Named n m) := AutomaticMarkedMST.shape t .nil .nil
def pick (t : Named n m) (s : Fin n) := ReferencePivots.select (Vector.replicate n 1) (shape t) s

structure Stage (s : Fin n) (j : Nat) where
  mst : Rooted (OriginalLocal.tagged es) (HandledPrimMST.four (OriginalLocal.tagged es) conn).kept s
  selection : ReferencePivots.Selection n
  marked : Vector Bool n
  keep : Vector Bool m
  sealed : selection=pick mst.tree s
  mask : marked=MSTTreeBuilder.flagIds n selection.pivots
  checked : keep=NativePlanningDetours.flags es (NativePlanningDetours.prepare es mst.tree j)

def prepare (j : Nat) : Stage es conn s j :=
  let mst := tree es conn s
  let chosen := pick mst.tree s
  let marked := MSTTreeBuilder.flagIds n chosen.pivots
  let cache := NativePlanningDetours.prepare es mst.tree j
  ⟨mst,chosen,marked,NativePlanningDetours.flags es cache,rfl,rfl,rfl⟩

variable {es conn s} {j : Nat} (p : Stage es conn s j)
theorem marked (v : Fin n) : p.marked.get v=true ↔ v∈p.selection.pivots := by
  rw [p.mask]; exact MSTTreeBuilder.flagged _ _

theorem source : p.marked.get s=true := by
  apply (marked p s).mpr
  rw [p.sealed]; exact ReferencePivots.selected_source ..

private theorem unit_mass (f : Forest (Fin n)) : GlobalCost.totalMass (Vector.replicate n 1).get f=f.size := by
  induction f <;> simp_all [GlobalCost.totalMass,Forest.size,Vector.get]

theorem count : p.selection.pivots.length≤17*(1+n/limit n) := by
  rw [p.sealed]
  apply ReferencePivots.selected_bound
  have total : (shape p.mst.tree).size=n := AutomaticMarkedMST.shape_size p.mst
  rw [unit_mass,total]; omega

theorem origin : p.selection.marked.map Prod.fst=shape p.mst.tree := by
  rw [p.sealed]
  exact (NativeDeletionVolume.branch_erase _).trans (NativeDeletionVolume.seal_erase ..)

theorem group {G : List (Fin n)} (inside : G∈groups p.selection.marked) : G.length<limit n := by
  rw [p.sealed] at inside
  let weight := Vector.replicate n 1
  have size := NativeAtomVolume.groups_mass weight.get _ _ (ReferencePivots.selected_small weight (shape p.mst.tree) s) _ inside
  have unit : weight.get=fun _ => 1 := funext fun i => Vector.getElem_replicate i.isLt
  rw [unit] at size
  simpa using size

def Step (u v : Fin n) : Prop :=
  ∃ d : Dart m,d.1∈p.mst.tree.ids ∧ tail (OriginalLocal.tagged es) d=u ∧ head (OriginalLocal.tagged es) d=v ∧
    p.marked.get u=false ∧ p.marked.get v=false

theorem branch (x : Fin n) (free : p.marked.get x=false) :
    ∃ G : List (Fin n),G.length<limit n ∧ ∀y,Path (Step p) x y → y∈G := by
  let f := p.selection.marked
  have eq : labels Prod.fst f=labels id (shape p.mst.tree) := by
    rw [←origin p,PostorderMarks.labels_map]; rfl
  have clear {v : Fin n} (off : p.marked.get v=false) : v∉flags f := by
    intro mem
    have hit : v∈p.selection.pivots := by
      change v∈flags p.selection.marked at mem
      rw [p.sealed] at mem ⊢
      exact (ReferencePivots.node_mem _ s v).mpr (.inr mem)
    exact Bool.noConfusion (off.symm.trans ((marked p v).mpr hit))
  obtain ⟨G,listed,whole⟩ := PostorderMarks.component_group f (eq.symm ▸ AutomaticMarkedMST.shape_unique p.mst.valid) (fun _ => True)
    x (eq.symm ▸ AutomaticMarkedMST.shape_all p.mst x) (clear free)
  refine ⟨G,group p listed,fun y walk => whole _ ?_⟩
  have actual {u v} (hop : Step p u v) : edge Prod.fst f u v ∧ u∉flags f ∧ v∉flags f ∧ True ∧ True := by
    obtain ⟨d,kept,atU,atV,left,right⟩ := hop
    have adjacent := NativeDeletionVolume.from_dart p.mst.valid d kept
    rw [atU,atV] at adjacent
    have pure : edge id (shape p.mst.tree) u v := AutomaticMarkedMST.in_shape p.mst.tree .nil .nil _ _ (.inl adjacent)
    rw [←origin p] at pure
    exact ⟨(PostorderMarks.edge_map id Prod.fst f u v).mp pure,clear left,clear right,trivial,trivial⟩
  have across {u v} (path : Path (Step p) u v) : Relation.ReflTransGen (fun a b => edge Prod.fst f a b ∧ a∉flags f ∧ b∉flags f ∧ True ∧ True) u v := by
    induction path with
    | nil => exact .refl
    | cons step _ ih => exact .head (actual step) ih
  exact across walk

theorem numbered (i : Fin m) :
    ∃ d : ℝ≥0,PathBound.Weighted (LocalArms.physical es) (es.get i).left (es.get i).right (d:ℝ) ∧
      (p.keep.get i=true ↔ (es.get i).weight≤2^j*d) := by
  have all (v : Fin n) : v∈p.mst.tree.sites := p.mst.allSites ▸ Finset.mem_univ _
  obtain ⟨d,route,h⟩ := NativePlanningDetours.exact_test es p.mst.valid j i (all _) (all _)
  exact ⟨d,NativePlanningRoutes.original es route,p.checked ▸ h⟩

theorem prim_work : HandledPrimFourCost.fourWork (OriginalLocal.tagged es) conn≤1000*(m+n*Accounting.L n) :=
  HandledPrimFourCost.fourWork_le _ _

end UndirectedSSSP.NativeLargePivots
