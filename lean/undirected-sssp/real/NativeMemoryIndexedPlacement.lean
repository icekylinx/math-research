import NativeMemoryVirtualIndex
import NativeMemoryTargets

/-! Read a physical front/rear placement from the one shared virtual
index. Its physical position is identical to the reference placement,
while its comparison counter measures the shared-array query. -/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2000000
namespace UndirectedSSSP.NativeMemoryIndexedPlacement
open NativeVirtualParents (Node Times assemble)
open NativeMemoryIndexedAncestry (label)
open AffordablePlacement (Container)
open NativeMemoryAffordableIndex (Cache query prepare)
open BarrierOrder (HeightOrdered Before)
open NativeVirtualRosters (nodeRoster lca)
open NativePhysicalExtremes (Position extreme)
open NativeMemoryTargets (Target)
open MarkTree (Site)
variable {g : MarkTree.Tree ℝ}
variable (times : Times g) (nodes : List (Container g)) (order : HeightOrdered g)
local notation "a" => assemble times nodes

structure Directory (g : MarkTree.Tree ℝ) (n : Nat) where
  nodes : Vector (Node g) n
  ancestors : Cache n

def build : Directory g (a).parents.rows.length :=
  ⟨(NativeMemoryAssemblyIndex.source times nodes).map Prod.fst,prepare times nodes⟩

theorem named (i : Fin (a).parents.rows.length) :
    (build times nodes).nodes.get i=label times nodes i := Vector.getElem_map ..

include order in
theorem holds (cache : Cache (a).parents.rows.length) (stored : cache=prepare times nodes)
    (x : Site g) (i : Fin (a).parents.rows.length) (source : (label times nodes i).old=Container.leaf x)
    (budget : ℝ) (nonnegative : 0≤budget) :
    (label times nodes (query cache budget i).1).old.Holds x := by
  subst cache
  have fits : (label times nodes i).old.height≤budget := by
    rw [source,NativeMemoryVirtualIndex.leaf_height];exact nonnegative
  have above := (NativeMemoryAffordableIndex.selected times nodes order budget i fits).1
  rw [source] at above
  exact (NativeMemoryAffordableIndex.leaf_nested x _).mp above

def read (data : Vector (Node g) (a).parents.rows.length) (aligned : ∀j,data.get j=label times nodes j)
    (cache : Cache (a).parents.rows.length) (stored : cache=prepare times nodes)
    (x : Site g) (i : Fin (a).parents.rows.length) (source : (label times nodes i).old=Container.leaf x)
    (budget : ℝ) (nonnegative : 0≤budget) (front : Bool) : Target x :=
  let result := query cache budget i
  let container := (data.get result.1).old
  have belongs : container.Holds x := by
    dsimp only [container]
    rw [aligned]
    exact holds times nodes order cache stored x i source budget nonnegative
  ⟨extreme front container x belongs,NativeScopedPlacements.moved_anchor front container x belongs,result.2⟩

theorem comparisons (data : Vector (Node g) (a).parents.rows.length) (aligned : ∀j,data.get j=label times nodes j)
    (cache : Cache (a).parents.rows.length) (stored : cache=prepare times nodes)
    (x : Site g) (i : Fin (a).parents.rows.length) (source : (label times nodes i).old=Container.leaf x)
    (budget : ℝ) (nonnegative : 0≤budget) (front : Bool) :
    (read times nodes order data aligned cache stored x i source budget nonnegative front).comparisons=Accounting.bits (a).parents.rows.length := by
  subst cache
  exact NativeMemoryAffordableIndex.comparisons times nodes budget i

def lookup (directory : Directory g (a).parents.rows.length)
    (aligned : ∀j,directory.nodes.get j=label times nodes j) (stored : directory.ancestors=prepare times nodes)
    (x : Site g) (i : Fin (a).parents.rows.length) (source : (label times nodes i).old=Container.leaf x)
    (budget : ℝ) (nonnegative : 0≤budget) (front : Bool) : Target x :=
  read times nodes order directory.nodes aligned directory.ancestors stored x i source budget nonnegative front

variable (xs : List (Site g)) (find : Site g→Site g→Container g) (reads : ∀x y,find x y=lca x y)
  {v : NativeVirtualTree.View g} (built : NativeVirtualTree.build g xs=some v) (ordered : xs.Pairwise Before)
local notation "sites" => nodeRoster find xs

include reads built ordered in
theorem physical (data : Vector (Node g) (assemble times sites).parents.rows.length)
    (aligned : ∀j,data.get j=label times sites j)
    (cache : Cache (assemble times sites).parents.rows.length) (stored : cache=prepare times sites)
    (x : Site v.tree) (i : Fin (assemble times sites).parents.rows.length)
    (source : (label times sites i).old=Container.leaf (v.site x))
    (budget : ℝ) (nonnegative : 0≤budget) (front : Bool) :
    (read times sites order data aligned cache stored (v.site x) i source budget nonnegative front).position=
      (NativeBodyExtremes.lookup v order x budget front (IndexedAffordablePlacement.prepare x)).1 := by
  subst cache
  have node := NativeMemoryVirtualIndex.highest times xs find reads built ordered order budget nonnegative x i source
  let result := (query (prepare times sites) budget i).1
  have same : (label times sites result).old=v.node (AffordablePlacement.highest budget x) := node
  have indexed := IndexedAffordablePlacement.read_highest (IndexedAffordablePlacement.prepare x) (v.ordered order).1 budget
  unfold read NativeBodyExtremes.lookup
  dsimp only
  congr 1
  exact (congrArg Node.old (aligned result)).trans (same.trans (congrArg v.node indexed.symm))

end UndirectedSSSP.NativeMemoryIndexedPlacement
