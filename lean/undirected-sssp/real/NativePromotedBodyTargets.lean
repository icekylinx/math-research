import NativePlateauHosts
import NativeBodyExtremes
import NativeVirtualRosters

/-! A highest affordable virtual container can be raised through the
equal-unit ancestors suppressed by its sparse body. Its physical host
changes, but exactly the same body-visible old sites remain inside.
The promoted target retains its original endpoint and its width. -/
noncomputable section
namespace UndirectedSSSP.NativePromotedBodyTargets
open NativeCappedForest (ClockTree)
open NativeVirtualTree (View)
open NativeVirtualRosters (lca)
open NativePlateauHosts (promote)
open AffordablePlacement (Container highest)
open NativePhysicalExtremes (Position extreme)
open NativeScopedPlacements (anchor)
open BarrierOrder (HeightOrdered)
open MarkTree (Site)
variable {t : ClockTree}

private theorem endpoints (x y : Site t) : (lca x y).Holds x ∧ (lca x y).Holds y := by
  induction t with
  | vertex => cases x;cases y;exact ⟨trivial,trivial⟩
  | join l w r il ir =>
    cases x <;> cases y <;> first | exact il _ _ | exact ir _ _ | exact ⟨trivial,trivial⟩

private theorem nested_holds (c d : Container t) (x : Site t) (included : c.Nested d) (inside : c.Holds x) :
    d.Holds x := by
  induction d with
  | here => trivial
  | left d ih =>
    cases c <;> cases x <;> first | exact ih _ _ included inside | exact False.elim included | exact False.elim inside
  | right d ih =>
    cases c <;> cases x <;> first | exact ih _ _ included inside | exact False.elim included | exact False.elim inside

private theorem joint (c : Container t) (order : HeightOrdered t) (x y : Site t)
    (left : c.Holds x) (right : c.Holds y) : (lca x y).height≤c.height := by
  induction c with
  | here => exact Container.height_le order _
  | left c ih =>
    cases x <;> cases y <;> first | exact ih order.2.2.1 _ _ left right | contradiction
  | right c ih =>
    cases x <;> cases y <;> first | exact ih order.2.2.2 _ _ left right | contradiction

def host (v : View t) (budget : ℝ) (x : Site v.tree) : Container t := promote (v.node (highest budget x))

theorem anchored (v : View t) (budget : ℝ) (x : Site v.tree) : (host v budget x).Holds (v.site x) :=
  NativePlateauHosts.holds _ _ ((v.holds _ _).mpr (AffordablePlacement.highest_holds budget x))

theorem retained (v : View t) (budget : ℝ) (x : Site v.tree) : (host v budget x).height=(highest budget x).height :=
  (NativePlateauHosts.retained _).trans (v.node_height _)

theorem visible (v : View t) (ord : HeightOrdered t) (budget : ℝ) (paid : 0≤budget) (x y : Site v.tree) :
    (host v budget x).Holds (v.site y) ↔ (highest budget x).Holds y := by
  constructor
  · intro inside
    have bounded := joint (host v budget x) ord (v.site x) (v.site y) (anchored v budget x) inside
    rw [NativeVirtualRosters.lca_lift,v.node_height,retained] at bounded
    have fits := bounded.trans (AffordablePlacement.highest_fits budget paid x)
    exact nested_holds _ _ y (AffordablePlacement.highest_contains budget x (lca x y) (endpoints x y).1 fits)
      (endpoints x y).2
  · exact fun inside => NativePlateauHosts.holds _ _ ((v.holds _ _).mpr inside)

theorem highest_physical (v : View t) (ord : HeightOrdered t) (budget : ℝ) (x : Site v.tree) :
    host v budget x=highest (highest budget x).height (v.site x) := by
  rw [←v.node_height (highest budget x)]
  exact NativePlateauHosts.highest_at ord _ _ ((v.holds _ _).mpr (AffordablePlacement.highest_holds budget x))

def lookup (v : View t) (ord : HeightOrdered t) (x : Site v.tree) (budget : ℝ) (first : Bool)
    (cache : IndexedAffordablePlacement.Cache x) : Position t :=
  let found := (IndexedAffordablePlacement.read cache budget).1.container
  have eq : found=highest budget x := IndexedAffordablePlacement.read_highest cache (v.ordered ord).1 budget
  let c := promote (v.node found)
  have moved : c.Holds (v.site x) := by
    rw [show c=host v budget x from congrArg (fun d => promote (v.node d)) eq]
    exact anchored v budget x
  extreme first c (v.site x) moved

theorem source (v : View t) (ord : HeightOrdered t) (x : Site v.tree) (budget : ℝ) (first : Bool)
    (cache : IndexedAffordablePlacement.Cache x) : anchor (lookup v ord x budget first cache)=v.site x :=
  NativeScopedPlacements.moved_anchor ..

theorem container (v : View t) (ord : HeightOrdered t) (x : Site v.tree) (budget : ℝ) (first : Bool)
    (cache : IndexedAffordablePlacement.Cache x) : (lookup v ord x budget first cache).container=host v budget x := by
  unfold lookup
  rw [(NativePhysicalExtremes.extreme_coords ..).1,IndexedAffordablePlacement.read_highest cache (v.ordered ord).1]
  rfl

end UndirectedSSSP.NativePromotedBodyTargets
