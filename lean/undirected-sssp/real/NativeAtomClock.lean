import NativeAtomSnapshot

/-! One shared local tree and one stored address vector for an actual
atom. This is the exact selected-tree implementation; its large-instance
sorting charge is not the recursive three-log bound. -/
noncomputable section
namespace UndirectedSSSP.NativeAtomClock
open scoped NNReal
open NativeLocalCenters (Occurrence)
open NativeAtomPorts (Atom)
open NativeRoles (Address)
open NativeCappedForest (ClockTree)
open OrderedCuts (permits Hierarchy)
open MarkTree (Site)
variable {n m k q : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
    {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
    {ports : Fin q→Address n} {K factor : ℝ≥0}
variable (one : 1≤K) (ε cap : ℝ≥0) (a : Atom g ports K factor)

structure Compiled where
  cache : NativeAtomSnapshot.Raw one ε cap a
  tree : ClockTree
  addresses : Vector (Site tree) q
  tree_exact : tree=a.tree one ε cap
  addresses_exact : ∀i,HEq (addresses.get i) (a.address one ε cap i)

def build : Compiled one ε cap a :=
  let cache := NativeAtomSnapshot.prepare one ε cap a
  let view := NativeAtomMerges.view (NativeBaseCuts.family cache.state cache.root)
  let addresses := Vector.ofFn (fun i => view.site (cache.site i))
  ⟨cache,view.tree,addresses,cache.tree,fun i => by
    rw [show addresses.get i=view.site (cache.site i) from Vector.getElem_ofFn i.isLt]
    exact cache.address i⟩

variable {one ε cap a}

theorem Compiled.positive (c : Compiled one ε cap a) : CompleteNativeGrid.PositiveWidths c.tree := by
  rw [c.tree_exact]
  exact a.positive one ε cap

theorem Compiled.ordered (c : Compiled one ε cap a) : Hierarchy c.tree := by
  rw [c.tree_exact]
  exact a.shape one ε cap

theorem Compiled.short (c : Compiled one ε cap a) (fl : 1≤factor)
    (e : Occurrence g ports factor) (present : e∈a.shortRows ε cap) :
    permits (e.demand.fee ε factor (NativeRoles.table g))
      (c.addresses.get e.fromPort) (c.addresses.get e.toPort) := by
  rcases c with ⟨cache,tree,addresses,eq,exact_⟩
  subst tree
  rw [eq_of_heq (exact_ e.fromPort),eq_of_heq (exact_ e.toPort)]
  exact a.short_paid one ε cap fl e present

theorem Compiled.classify (c : Compiled one ε cap a) (fl : 1≤factor)
    (e : Occurrence g ports factor) (present : e∈a.rows) :
    permits (e.demand.fee ε factor (NativeRoles.table g))
      (c.addresses.get e.fromPort) (c.addresses.get e.toPort) ∨
        (cap:ℝ)≤e.demand.fee ε factor (NativeRoles.table g) := by
  rcases c with ⟨cache,tree,addresses,eq,exact_⟩
  subst tree
  rw [eq_of_heq (exact_ e.fromPort),eq_of_heq (exact_ e.toPort)]
  exact a.classify one ε cap fl e present

end UndirectedSSSP.NativeAtomClock
