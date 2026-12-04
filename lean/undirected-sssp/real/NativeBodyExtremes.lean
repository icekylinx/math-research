import NativePhysicalExtremes
import NativeMemoryCopies

/-! Perform the highest-affordable query in one body/root virtual tree.
Its answer is an actual first or last physical group of the containing
root. Bounds use the native LCA charge between the two physical
pointers and the comparison count of the indexed virtual query. -/

noncomputable section
set_option maxHeartbeats 1000000
namespace UndirectedSSSP.NativeBodyExtremes
open NativePhysicalExtremes (Position extreme site address)
open NativeRegularExtremes (Frame)
open NativeCappedForest (ClockTree)
open NativeVirtualTree (View)
open MarkTree (Site)
open OrderedCuts (Hierarchy Below rank)
open CompleteNativeGrid (PositiveWidths)
open AffordablePlacement (Address Container Role highest front rear)
open BarrierOrder (HeightOrdered unit)
open IndexedAffordablePlacement (Cache)
open ProxyCalendar.ObservedForest (barrier)

variable {t : ClockTree}

private theorem root_below {t : ClockTree} {w : ℝ} (nonneg : 0≤w) (bound : Below w t) : unit t≤w := by
  cases t with
  | vertex => exact nonneg
  | join => exact bound.1

theorem ordered (shape : Hierarchy t) (positive : PositiveWidths t) : HeightOrdered t := by
  induction t with
  | vertex => trivial
  | join l w r il ir =>
    exact ⟨root_below positive.1.le shape.1,root_below positive.1.le shape.2.1,
      il shape.2.2.1 positive.2.1,ir shape.2.2.2 positive.2.2⟩

/-- One indexed query selects the actual old container. The second
component counts only the layout comparisons performed by this query. -/
def lookup (v : View t) (order : HeightOrdered t) (x : Site v.tree) (budget : ℝ) (first : Bool) (cache : Cache x) :
    Position t × Nat :=
  let result := IndexedAffordablePlacement.read cache budget
  let c := result.1.container
  have belongs : c.Holds x := by
    change (IndexedAffordablePlacement.read cache budget).1.container.Holds x
    rw [IndexedAffordablePlacement.read_highest cache (v.ordered order).1]
    exact AffordablePlacement.highest_holds budget x
  ⟨extreme first (v.node c) (v.site x) ((v.holds c x).mpr belongs),result.2⟩

private theorem shape_of (v : View t) (order : HeightOrdered t) (x : Site v.tree) (budget : ℝ) (first : Bool)
    (cache : Cache x) :
    (lookup v order x budget first cache).1.container = v.node (highest budget x) ∧
    (lookup v order x budget first cache).1.tick = if first then v.slot (front (highest budget x)) else v.slot (rear (highest budget x)) := by
  let c := (IndexedAffordablePlacement.read cache budget).1.container
  have chosen : c=highest budget x := IndexedAffordablePlacement.read_highest cache (v.ordered order).1 budget
  have h : c.Holds x := chosen ▸ AffordablePlacement.highest_holds budget x
  have coords := NativePhysicalExtremes.extreme_coords first (v.node c) (v.site x) ((v.holds c x).mpr h)
  refine ⟨coords.1.trans (congrArg v.node chosen),?_⟩
  rw [←chosen]
  cases first
  · exact coords.2.trans (v.slot_rear c).symm
  · exact coords.2.trans (v.slot_front c).symm

private theorem addr_eq {x y : Address t} (node : x.container=y.container) (slot : x.slot=y.slot) (same : x.rank=y.rank) : x=y := by
  obtain ⟨_,_,_,_⟩ := x
  obtain ⟨_,_,_,_⟩ := y
  cases node
  cases slot
  cases same
  rfl

abbrev pos (v : View t) (order : HeightOrdered t) (r : Role v.tree) (cache : Cache r.anchor) :=
  (lookup v order r.anchor r.budget r.atFront cache).1

def ranked (f : Frame t) (v : View t) (order : HeightOrdered t) (r : Role v.tree) (cache : Cache r.anchor) : Role v.tree :=
  {r with rank := rank (site f (pos v order r cache))}

theorem aligned (f : Frame t) (v : View t) (order : HeightOrdered t) (r : Role v.tree) (cache : Cache r.anchor) :
    address f (pos v order r cache) = v.address (AffordablePlacement.place (ranked f v order r cache)) := by
  obtain ⟨node,tick⟩ := shape_of v order r.anchor r.budget r.atFront cache
  apply addr_eq
  · simpa only [address,pos,View.address,AffordablePlacement.place_container,ranked] using node
  · cases mode : r.atFront <;> simpa [address,pos,ranked,AffordablePlacement.place,mode,Address.first,Address.last,View.address] using tick
  · cases mode : r.atFront <;> simp [address,View.address,AffordablePlacement.place,ranked,mode,Address.first,Address.last]

theorem comparisons (old : HeightOrdered t) (xs : List (Site t)) {v : View t} (built : NativeVirtualTree.build t xs=some v)
    (r : Role v.tree) (cache : Cache r.anchor) :
    (lookup v old r.anchor r.budget r.atFront cache).2≤xs.length.log2+1 :=
  NativeVirtualTree.place_comparisons xs built r cache

/-- A reset, a long edge, or a change of terminal uses the physical root
LCA. Both endpoint budgets are allowed, even across suppressed
one-child paths of the body/root view. -/
theorem paid (f : Frame t) (positive : PositiveWidths t) (shape : Hierarchy t) (v : View t)
    (x y : Role v.tree) (a : Cache x.anchor) (b : Cache y.anchor) (hx : 0≤x.budget) (hy : 0≤y.budget) :
    let old := ordered shape positive
    barrier (site f (pos v old x a)) (site f (pos v old y b)) ≤
      max (barrier (v.site x.anchor) (v.site y.anchor)) (max x.budget y.budget) := by
  intro old
  have actual := NativePhysicalExtremes.realized f shape positive (pos v old x a) (pos v old y b)
  rw [aligned f v old x a,aligned f v old y b,v.moved_barrier] at actual
  rw [v.barrier_eq]
  exact actual.trans (AffordablePlacement.place_bound (v.ordered old).1
    (ranked f v old x a) (ranked f v old y b) hx hy)

private theorem forwards (f : Frame t) (positive : PositiveWidths t) (shape : Hierarchy t) (v : View t)
    (x y : Role v.tree) (a : Cache x.anchor) (b : Cache y.anchor)
    (before : (AffordablePlacement.place (ranked f v (ordered shape positive) x a)).Before
      (AffordablePlacement.place (ranked f v (ordered shape positive) y b))) :
    barrier (site f (pos v (ordered shape positive) x a)) (site f (pos v (ordered shape positive) y b))≤0 := by
  let order := ordered shape positive
  have actual := NativePhysicalExtremes.realized f shape positive (pos v order x a) (pos v order y b)
  rw [aligned f v order x a,aligned f v order y b,v.moved_barrier] at actual
  exact actual.trans_eq (ite_eq_left before)

/-- A nonreset passive step between distinct affordable containers
emits into a physically forward leaf of the shared root. -/
theorem passive (f : Frame t) (positive : PositiveWidths t) (shape : Hierarchy t) (v : View t)
    (x y : Role v.tree) (a : Cache x.anchor) (b : Cache y.anchor)
    (first : x.atFront=false) (last : y.atFront=false)
    (monotone : x.budget≤y.budget) (legal : barrier (v.site x.anchor) (v.site y.anchor)≤y.budget)
    (different : highest x.budget x.anchor≠highest y.budget y.anchor) :
    barrier (site f (pos v (ordered shape positive) x a)) (site f (pos v (ordered shape positive) y b))≤0 := by
  apply forwards f positive shape v x y a b
  simp only [AffordablePlacement.place,ranked,first,last,Bool.false_eq_true,ite_false]
  rw [v.barrier_eq] at legal
  exact AffordablePlacement.passive_forward _ _ monotone legal different _ _

/-- A nonreset active step between distinct affordable containers is
physically forward for the reversed, nonincreasing selection. -/
theorem active (f : Frame t) (positive : PositiveWidths t) (shape : Hierarchy t) (v : View t)
    (x y : Role v.tree) (a : Cache x.anchor) (b : Cache y.anchor)
    (first : x.atFront=true) (last : y.atFront=true)
    (monotone : y.budget≤x.budget) (legal : barrier (v.site x.anchor) (v.site y.anchor)≤x.budget)
    (different : highest x.budget x.anchor≠highest y.budget y.anchor) :
    barrier (site f (pos v (ordered shape positive) x a)) (site f (pos v (ordered shape positive) y b))≤0 := by
  apply forwards f positive shape v x y a b
  simp only [AffordablePlacement.place,ranked,first,last,ite_true]
  rw [v.barrier_eq] at legal
  exact AffordablePlacement.active_forward _ _ monotone legal different _ _

end UndirectedSSSP.NativeBodyExtremes
