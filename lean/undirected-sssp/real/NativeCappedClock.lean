import NativeAtomClock

/-! Cap the stored local tree once, then contract zero-width joins.
Every actual internal occurrence has a legal concrete entry-to-entry
move, including the long rows which reset at the real parent cap. -/
noncomputable section
namespace UndirectedSSSP.NativeCappedClock
open scoped NNReal
open NativeLocalCenters (Occurrence)
open NativeAtomPorts (Atom)
open NativeRoles (Address)
open NativeCappedForest (ClockTree capSite)
open NativeAtomClock (Compiled)
open OrderedCuts (Hierarchy permits)
open MarkTree (Site)
variable {n m k q : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
    {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
    {ports : Fin q→Address n} {K factor : ℝ≥0}
variable {one : 1≤K} {ε cap : ℝ≥0} {a : Atom g ports K factor}

structure Clipped (ε : ℝ≥0) (a : Atom g ports K factor) where
  tree : ClockTree
  addresses : Vector (Site tree) q
  positive : CompleteNativeGrid.PositiveWidths tree
  ordered : Hierarchy tree
  legal : ∀e∈a.rows,permits (e.demand.fee ε factor (NativeRoles.table g))
    (addresses.get e.fromPort) (addresses.get e.toPort)

def build (c : Compiled one ε cap a) (fl : 1≤factor) : Clipped ε a := by
  let capped := NativeCappedForest.cap (cap:ℝ) c.tree
  let view := NativeAtomMerges.view capped
  let addresses := c.addresses.map (fun x => view.site (capSite cap x))
  have atSlot (i : Fin q) : addresses.get i=view.site (capSite cap (c.addresses.get i)) := Vector.getElem_map _ i.isLt
  refine ⟨view.tree,addresses,view.positive,view.ordered (NativeCappedForest.cap_ordered _ _ c.ordered),?_⟩
  intro e present
  rw [atSlot,atSlot]
  apply view.paid
  rcases c.classify fl e present with short|long
  · exact NativeCappedForest.cap_permits cap _ _ short
  · exact OrderedCuts.permits_below
      (OrderedCuts.below_mono long _ (NativeCappedForest.cap_below (cap:ℝ) c.tree)) _ _

theorem original (c : Compiled one ε cap a) (fl : 1≤factor) (e : Occurrence g ports factor) (present : e∈a.rows) :
    permits (e.demand.fee ε factor (NativeRoles.table g))
      ((build c fl).addresses.get e.fromPort) ((build c fl).addresses.get e.toPort) :=
  (build c fl).legal e present

end UndirectedSSSP.NativeCappedClock
