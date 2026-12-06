import NativeMemoryAffordableIndex

/-! The shared indexed ancestor search selects exactly the old physical
container of the reference virtual-tree highest-affordable placement.
The reference view is used only in the correctness theorem. -/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2200000
namespace UndirectedSSSP.NativeMemoryVirtualIndex
open NativeVirtualParents (Node Times assemble)
open NativeMemoryIndexedAncestry (label)
open AffordablePlacement (Container highest)
open NativeVirtualRosters (nodeRoster lca)
open BarrierOrder (HeightOrdered Before)
open MarkTree (Site)
variable {g : MarkTree.Tree ℝ}

theorem leaf_height (x : Site g) : (Container.leaf x).height=0 := by
  induction x with
  | vertex => rfl
  | left x ih => exact ih
  | right x ih => exact ih

theorem leaf (v : NativeVirtualTree.View g) (x : Site v.tree) :
    v.node (Container.leaf x)=Container.leaf (v.site x) := by
  induction v with
  | leaf b => cases x;rfl
  | left v ih => exact congrArg Container.left (ih x)
  | right v ih => exact congrArg Container.right (ih x)
  | fork l r il ir =>
    cases x with
    | left x => exact congrArg Container.left (il x)
    | right x => exact congrArg Container.right (ir x)

variable (times : Times g) (xs : List (Site g))
  (find : Site g→Site g→Container g) (reads : ∀x y,find x y=lca x y)
  {v : NativeVirtualTree.View g} (built : NativeVirtualTree.build g xs=some v) (ordered : xs.Pairwise Before)
local notation "nodes" => nodeRoster find xs
local notation "a" => assemble times nodes

include reads built ordered in
theorem located (c : Container v.tree) :
    ∃j : Fin (a).parents.rows.length,(label times nodes j).old=v.node c := by
  have member := (NativeVirtualParents.virtual_nodes times xs built ordered find reads (v.node c)).mpr ⟨c,rfl⟩
  obtain ⟨p,present,atP⟩ := List.mem_map.mp member
  obtain ⟨j,atJ⟩ := NativeMemoryAssemblyIndex.locate times nodes p present
  exact ⟨j,(congrArg Node.old atJ).trans atP⟩

include reads built ordered in
theorem recovered (j : Fin (a).parents.rows.length) :
    ∃c : Container v.tree,v.node c=(label times nodes j).old := by
  apply (NativeVirtualParents.virtual_nodes times xs built ordered find reads _).mp
  exact List.mem_map.mpr ⟨label times nodes j,NativeMemoryAssemblyIndex.occurs times nodes j,rfl⟩

include reads built ordered in
theorem highest (order : HeightOrdered g) (budget : ℝ) (nonnegative : 0≤budget) (x : Site v.tree)
    (i : Fin (a).parents.rows.length) (source : (label times nodes i).old=Container.leaf (v.site x)) :
    let result := (NativeMemoryAffordableIndex.query (NativeMemoryAffordableIndex.prepare times nodes) budget i).1
    (label times nodes result).old=v.node (AffordablePlacement.highest budget x) := by
  let result := (NativeMemoryAffordableIndex.query (NativeMemoryAffordableIndex.prepare times nodes) budget i).1
  have fits : (label times nodes i).old.height≤budget := by rw [source,leaf_height];exact nonnegative
  obtain ⟨above,paid,best⟩ := NativeMemoryAffordableIndex.selected times nodes order budget i fits
  change (label times nodes i).old.Nested (label times nodes result).old at above
  change (label times nodes result).old.height≤budget at paid
  obtain ⟨c,atC⟩ := recovered times xs find reads built ordered result
  have holds : c.Holds x := by
    apply (v.holds c x).mp
    apply (NativeMemoryAffordableIndex.leaf_nested (v.site x) (v.node c)).mp
    simpa only [source,←atC] using above
  have affordable : c.height≤budget := by rw [←v.node_height c,atC];exact paid
  have low : (label times nodes result).old.Nested (v.node (AffordablePlacement.highest budget x)) := by
    rw [←atC]
    exact (v.nested c _).mpr (AffordablePlacement.highest_contains budget x c holds affordable)
  obtain ⟨j,atJ⟩ := located times xs find reads built ordered (AffordablePlacement.highest budget x)
  have high : (label times nodes j).old.Nested (label times nodes result).old := by
    apply best j
    · rw [source,atJ]
      apply (NativeMemoryAffordableIndex.leaf_nested _ _).mpr
      exact (v.holds _ x).mpr (AffordablePlacement.highest_holds budget x)
    · rw [atJ,v.node_height]
      exact AffordablePlacement.highest_fits budget nonnegative x
  rw [atJ] at high
  exact NativeMemoryAffordableIndex.antisymm low high

theorem comparisons (budget : ℝ) (i : Fin (a).parents.rows.length) :
    (NativeMemoryAffordableIndex.query (NativeMemoryAffordableIndex.prepare times nodes) budget i).2≤
      Accounting.bits (2*xs.length) := by
  rw [NativeMemoryAffordableIndex.comparisons]
  apply LocalCosts.bits_mono
  have count := (NativeVirtualParents.assemble_work times nodes).2.2.2
  have rows := congrArg List.length (NativeVirtualParents.assemble_rows times nodes)
  rw [List.length_map] at rows
  rw [NativeVirtualRosters.nodeRoster_size] at count
  omega

end UndirectedSSSP.NativeMemoryVirtualIndex
