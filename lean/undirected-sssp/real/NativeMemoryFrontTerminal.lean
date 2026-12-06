import NativeMemoryActiveObserver
import NativeMemoryContainers

/-! Every callback in a selected front group precedes an affordable
fixed terminal, as well as a terminal moved to any rear group containing
its old site. The terminal can select a different memory. -/
noncomputable section
set_option maxHeartbeats 1800000
namespace UndirectedSSSP.NativeMemoryFrontTerminal
open NativeCappedForest (ClockTree)
open NativeVirtualTree (View)
open MarkTree (Site)
open AffordablePlacement (Container highest front rear oldSlot Role)
open NativeRegularExtremes (Frame)
open NativeLaneGeometry (physical address)
open NativePhysicalExtremes (Position fixed)
open NativeLanePointers (Pointer origin placed)
open NativeMemoryContainers (Found)
open NativeScopedPlacements (anchor)
open NativeEndpointMotion (Rear)
open NativeOldRegistration (test localTest)
open BarrierOrder (HeightOrdered)
open CompleteNativeGrid (PositiveWidths)
open ProxyCalendar.ObservedForest (barrier)
variable {trees : Nat→ClockTree} {t : ClockTree} {ν : ℝ}

private theorem front_to_old (v : View t) (x y : Site v.tree) (fee : ℝ)
    (paid : barrier x y≤fee) : front (v.node (highest fee x))<oldSlot (v.site y) := by
  let a := highest fee x
  let b := highest fee y
  have bound := (AffordablePlacement.old_between ((v.holds b y).mpr (AffordablePlacement.highest_holds fee y))).1
  by_cases same : a=b
  · change front (v.node a)<_;rw [same];exact bound
  rcases AffordablePlacement.active_layout x y (le_refl fee) paid with equal|sub|disjoint
  · exact (same equal).elim
  · have cmp := (AffordablePlacement.nested_strict sub (Ne.symm same)).1
    have moved := v.slot_increases _ _ cmp ((AffordablePlacement.slots b).1.le.trans (AffordablePlacement.slots b).2)
    rw [v.slot_front,v.slot_front] at moved;exact moved.trans bound
  · have moved := v.slot_increases _ _ disjoint ((AffordablePlacement.slots b).1.le.trans (AffordablePlacement.slots b).2)
    rw [v.slot_rear,v.slot_front] at moved;exact ((AffordablePlacement.slots _).1.trans moved).trans bound

private theorem rear_tick (p : Position t) (u : Site t) (late : Rear u p) : oldSlot u≤p.tick := by
  rcases late with rfl|⟨c,h,rfl⟩
  · rw [(NativePhysicalExtremes.fixed_coords u).2]
  · rw [(NativePhysicalExtremes.extreme_coords false c u h).2];exact (AffordablePlacement.old_between h).2.le

def Visible (bank : (i : Nat)→Option (View (trees i))) (y : Pointer trees) :=
  ∃(v : View (trees y.root)) (u : Site v.tree),bank y.root=some v ∧ v.site u=anchor y.position

theorem forward (f : ∀i,Frame (NativeLaneAnchors.tree ν (trees i))) (np : 0<ν)
    (bank : (i : Nat)→Option (View (trees i))) (c x y : Pointer trees) (widths : PositiveWidths (trees x.root))
    (fee : ℝ) (nn : 0≤fee) (first : Found bank x fee true) (last : Visible bank y)
    (paid : test fee (origin x) (origin y)=true) (late : Rear (anchor y.position) y.position)
    (home : c.root=x.root) (scope : c.position.tick=x.position.tick) :
    test 0 (placed f c) (placed f y)=true := by
  obtain ⟨r,c,k⟩ := c
  obtain ⟨i,x,h⟩ := x
  obtain ⟨s,y,l⟩ := y
  change r=i at home;subst r
  by_cases eq : i=s
  · subst s
    obtain ⟨v,u,ord,found,hx⟩ := first
    obtain ⟨v',w,read,hy⟩ := last
    change bank i=some v at found;change bank i=some v' at read
    obtain rfl := Option.some.inj (found.symm.trans read)
    let sender : Role v.tree := ⟨u,fee,true,0⟩
    change x=NativeBodyExtremes.pos v ord sender (IndexedAffordablePlacement.prepare u) at hx
    change v.site w=anchor y at hy
    have old : localTest fee (anchor x) (anchor y)=true := by simpa [test,origin] using paid
    have cost := (NativeOldRegistration.localTest_barrier nn _ _).mp old
    rw [hx,NativeLaneVirtual.source,←hy,v.barrier_eq] at cost
    have between := front_to_old v u w fee cost
    have tick := congrArg AffordablePlacement.Address.slot
      (NativeLaneVirtual.aligned (f i) v ord sender (IndexedAffordablePlacement.prepare u) h)
    change (NativeBodyExtremes.pos v ord sender _).tick=v.slot (front (highest fee u)) at tick
    rw [v.slot_front] at tick
    have strict : c.tick<y.tick := calc
      c.tick = x.tick := scope
      _ = front (v.node (highest fee u)) := hx ▸ tick
      _ < oldSlot (v.site w) := between
      _ ≤ y.tick := hy ▸ rear_tick y (anchor y) late
    have go := NativeLaneGeometry.forward (f i) np widths c y k l (.inl strict)
    simpa [test,placed] using (NativeOldRegistration.localTest_barrier (fee:=0) le_rfl _ _).mpr go
  · change (if h : i=s then _ else decide (i<s))=true at paid ⊢
    rw [dite_eq_right eq] at paid ⊢;exact paid

open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest Handle capacity roster scope)
open NativeMemoryOperating (pointer)
open NativeMemoryRegistration (micro)
open NativeMemoryTargets (direction budget)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (δ ε : ℝ)
local notation "G" => geometry q p
local notation "T" => NativeRoles.table G
local notation "M" => NativeBodyMemory.fromGeometry G
local notation "clock" => NativeMemoryJobs.clock q p D δ ε (micro q)
local notation "initial" => NativeMemoryJobs.start q p D δ

theorem actual (c x y : Handle q D) (j : Fin (G).bodyCount)
    (listed : c∈roster q p D) (named : x∈roster q p D) (head : y∈roster q p D)
    (oc : ((T).get c.site).body=some j) (ox : ((T).get x.site).body=some j) (oy : ((T).get y.site).body=some j)
    (da : direction c.role.role=some true) (dx : direction x.role.role=some true)
    (dy : direction y.role.role=none ∨ direction y.role.role=some false)
    (ep : 0≤ε) (home : (clock c).tree=(clock x).tree) (same : scope q p D δ ε c=scope q p D δ ε x)
    (paid : test (budget M ε x) (initial x) (initial y)=true) :
    test 0 (clock c) (clock y)=true := by
  let i := (initial x).tree
  have num := NativeMemoryJobs.root_valid q p D δ x ((NativeMemoryJobs.roster_exact q p D x).mp named).2
  let bank := NativeMemoryContainers.views q p D δ j
  obtain ⟨v,w,_,lookup,where_,_⟩ := NativeMemoryPlan.selects T (initial) (roster q p D) y head j oy
  have value := NativeMemoryContainers.actual q p D δ ε j x named ox dx
  have visible : Visible bank (pointer q p D δ ε y) := ⟨v,w,lookup,where_.trans (NativeMemoryJobs.targets q p D δ ε y).source.symm⟩
  have finalPos : Rear (anchor (pointer q p D δ ε y).position) (pointer q p D δ ε y).position := by
    rcases dy with frozen|late
    · exact .inl (NativeMemoryOperating.stationary q p D δ ε y frozen)
    · exact NativeMemoryOperating.rear q p D δ ε y late
  rw [←NativeMemoryOperating.origin_eq q p D δ ε x,←NativeMemoryOperating.origin_eq q p D δ ε y] at paid
  exact forward (NativeMemoryJobs.frames q p D δ ε (micro q)) (NativeMemoryRegistration.micro_positive q) bank
    (pointer q p D δ ε c) (pointer q p D δ ε x) (pointer q p D δ ε y)
    ((NativeMemoryJobs.first q p D δ i).positive (D.positive ⟨i,num⟩)) _
    (NativeMemoryRegistration.allowance q p D ε ep x).1 value visible paid finalPos home
    ((NativeMemoryActiveObserver.front q p D δ ε c listed j oc da).trans (same.trans (NativeMemoryActiveObserver.front q p D δ ε x named j ox dx).symm))

end UndirectedSSSP.NativeMemoryFrontTerminal
