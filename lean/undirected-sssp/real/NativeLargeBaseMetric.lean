import NativeLargeBaseRoot
import NativePlanningRoutes
import NativePhysicalRoot
import NativeClockGaps

/-! Cache true MST depths and one LCA directory for the base graph.
The numerical quote is obtained by indexed reads and its two original
tree arms supply the physical route to the lower service. -/
noncomputable section
namespace UndirectedSSSP.NativeLargeBaseMetric
open scoped NNReal
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeClockGaps (Route Leg Anchors)
variable {n m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n)
set_option quotPrecheck false
local notation "g" => OriginalLocal.tagged es
local notation "ids" => (NativeTwoPass.run g conn).kept

def anchor : Anchors (Fin n) (Fin n) := ⟨id,fun _ => 0⟩

structure Cache (n m : Nat) where
  tree : MSTTreeBuilder.Named n m
  directory : IndexedLCA.Index n m
  depths : Vector ℝ≥0 n

def mst := NativePhysicalRoot.rooted g (TruncatedPrim.rows g) ids s (NativeTwoPass.spanning g conn s)

def prepare : Cache n m :=
  let tree := (mst es conn s).tree
  ⟨tree,IndexedLCA.build tree,NativePlanningDepths.table es tree⟩

def Cache.quote (cache : Cache n m) (x y : Fin n) :=
  let u := IndexedLCA.query cache.tree cache.directory x y
  let z := cache.depths.get u
  (cache.depths.get x+cache.depths.get y)-(z+z)

private theorem route_of {x y : Fin n} {z : ℝ} (path : PathBound.Weighted (LocalArms.physical es) x y z) :
    ∃w : ℝ≥0,(w:ℝ)=z ∧ Nonempty (Route (OriginalSSSP.Graph es) x y w) := by
  induction path with
  | nil x => exact ⟨0,rfl,⟨.point x⟩⟩
  | @cons x y v w t hop _ ih =>
    obtain ⟨i,used,rfl⟩ := hop
    obtain ⟨tail,e,⟨rest⟩⟩ := ih
    exact ⟨(es.get i).weight+tail,by rw [NNReal.coe_add,e],⟨.join (.edge i _ used) rest⟩⟩

theorem realized (x y : Fin n) :
    Nonempty (Route (OriginalSSSP.Graph es) x y ((prepare es conn s).quote x y)) := by
  let tree := mst es conn s
  let t := tree.tree
  let u := IndexedLCA.query t (IndexedLCA.build t) x y
  have member (v : Fin n) : v∈t.sites := tree.allSites ▸ Finset.mem_univ _
  obtain ⟨w,paid,travel⟩ := NativePlanningRoutes.detour es tree.valid x y (member x) (member y)
  have exact_ : (prepare es conn s).quote x y=w := by
    change (NativePlanningDepths.table es t).get x+(NativePlanningDepths.table es t).get y-
      ((NativePlanningDepths.table es t).get u+(NativePlanningDepths.table es t).get u)=w
    have proper := EulerAncestors.from_graph tree.valid
    rw [NativePlanningDepths.read es proper (member x), NativePlanningDepths.read es proper (member y),
      NativePlanningDepths.read es proper (member u)]
    rw [←paid,add_tsub_cancel_left]
  obtain ⟨d,eq,road⟩ := route_of es (NativePlanningRoutes.original es travel)
  have same : d=w := NNReal.coe_injective eq
  rw [exact_,←same]
  exact road

def leg (x y : Fin n) : Leg (OriginalSSSP.Graph es) (anchor (n:=n)) x y :=
  ⟨(prepare es conn s).quote x y,Classical.choice (realized es conn s x y),0,by simp [anchor]⟩

theorem amount (x y : Fin n) : (leg es conn s x y).cost=((prepare es conn s).quote x y:ℝ) := by
  simp [leg,NativeClockGaps.Leg.cost]

end UndirectedSSSP.NativeLargeBaseMetric
