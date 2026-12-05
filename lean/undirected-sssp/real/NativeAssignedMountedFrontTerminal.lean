import NativeAssignedMountedActiveObserver
import NativeMemoryFrontTerminal

/-! An actual promoted front container precedes every affordable fixed or rear terminal in its body view. -/
noncomputable section
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 3000000
namespace UndirectedSSSP.NativeAssignedMountedFrontTerminal
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest Handle capacity roster)
open NativeOldRegistration (test base)
open NativeMemoryTargets (direction)
open NativeBodyMemory (radius)
open NativeLanePointers (origin)
open OrderedCuts (original)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size)
  (δ : ℝ) (seed : Fin (capacity q D)) (inside : D.fallback.tree<D.count)
  (dp : 0≤δ) (guard : 1≤p.guard) (η : ℝ)
local notation "G" => geometry q p
local notation "T" => NativeRoles.table G
local notation "M" => NativeBodyMemory.fromGeometry G
local notation "E" => HardeningPipeline.edges q.numerical
local notation "ops" => NativeRoles.operations E T p.guard
local notation "μ" => NativeMemoryRegistration.micro q
local notation "μpos" => NativeMemoryRegistration.micro_positive q
local notation "first_" => NativeAssignedRegularExecution.family q p D δ seed inside dp guard (fun _=>0) (fun _=>0)
local notation "assigned" => NativeAssignedPromotedJobs.program q p D δ seed inside dp guard η (μ) (μpos)
local notation "before" => NativeAssignedPromotedJobs.start q p D δ seed inside dp guard
local notation "frame" => NativeAssignedPromotedJobs.frames q p D δ seed inside dp guard η (μ)
local notation "point" => NativeAssignedPromotedJobs.clock q p D δ seed inside dp guard η (μ)
local notation "ptr" => NativeAssignedMountedMotion.pointer q p D δ seed inside dp guard η
local notation "scope_" => NativeAssignedMountedScopes.scope q p D δ seed inside dp guard η
local notation "wish" => NativeAssignedPromotedJobs.targets q p D δ seed inside dp guard η


open NativeCappedForest (ClockTree)
open NativeVirtualTree (View)
open MarkTree (Site)
open AffordablePlacement (front rear oldSlot)
open NativeRegularExtremes (Frame)
open NativeLanePointers (Pointer placed)
open NativeScopedPlacements (anchor)
open NativePhysicalExtremes (Position)
open NativeEndpointMotion (Rear)
open BarrierOrder (HeightOrdered)
open CompleteNativeGrid (PositiveWidths)
open ProxyCalendar.ObservedForest (barrier)
open NativeAssignedMountedScopes (Found)
open NativeMemoryFrontTerminal (Visible)

section Geometry
variable {trees : Nat→ClockTree} {t : ClockTree} {ν : ℝ}

private theorem front_to_old (v : View t) (ord : HeightOrdered t) (x y : Site v.tree)
    (fee : ℝ) (nn : 0≤fee) (paid : barrier (v.site x) (v.site y)≤fee) :
    front (NativePromotedBodyTargets.host v fee x)<oldSlot (v.site y) := by
  have between := (AffordablePlacement.old_between (NativePromotedBodyTargets.anchored v fee y)).1
  rcases NativePromotedBodyOrder.active v ord x y fee fee nn le_rfl paid with same|earlier
  · rw [same];exact between
  · exact earlier.trans between

private theorem rear_tick (p : Position t) (u : Site t) (late : Rear u p) : oldSlot u≤p.tick := by
  rcases late with rfl|⟨c,h,rfl⟩
  · rw [(NativePhysicalExtremes.fixed_coords u).2]
  · rw [(NativePhysicalExtremes.extreme_coords false c u h).2];exact (AffordablePlacement.old_between h).2.le

theorem forward (f : ∀i,Frame (NativeLaneAnchors.tree ν (trees i))) (np : 0<ν)
    (bank : (i : Nat)→Option (View (trees i))) (c x y : Pointer trees)
    (widths : PositiveWidths (trees x.root)) (fee : ℝ) (nn : 0≤fee)
    (first : Found bank x fee true) (last : Visible bank y)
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
    change bank i=some v at found
    change bank i=some v' at read
    obtain rfl := Option.some.inj (found.symm.trans read)
    change x=NativePromotedBodyTargets.lookup v ord u fee true (IndexedAffordablePlacement.prepare u) at hx
    change v.site w=anchor y at hy
    have old : NativeOldRegistration.localTest fee (anchor x) (anchor y)=true := by
      simpa [test,origin] using paid
    have cost := (NativeOldRegistration.localTest_barrier nn _ _).mp old
    rw [hx,NativePromotedBodyTargets.source,←hy] at cost
    have between := front_to_old v ord u w fee nn cost
    have tick : x.tick=front (NativePromotedBodyTargets.host v fee u) := by
      rw [hx]
      unfold NativePromotedBodyTargets.lookup
      rw [(NativePhysicalExtremes.extreme_coords ..).2,
        IndexedAffordablePlacement.read_highest (IndexedAffordablePlacement.prepare u) (v.ordered ord).1]
      rfl
    have strict : c.tick<y.tick := calc
      c.tick = x.tick := scope
      _ = front (NativePromotedBodyTargets.host v fee u) := tick
      _ < oldSlot (v.site w) := between
      _ ≤ y.tick := hy ▸ rear_tick y (anchor y) late
    have go := NativeLaneGeometry.forward (f i) np widths c y k l (.inl strict)
    simpa [test,placed] using (NativeOldRegistration.localTest_barrier (fee:=0) le_rfl _ _).mpr go
  · change (if h : i=s then _ else decide (i<s))=true at paid ⊢
    rw [dite_eq_right eq] at paid ⊢
    exact paid
end Geometry

open NativeMemoryTargets (budget)

theorem actual (c x y : Handle q D) (j : Fin (G).bodyCount)
    (listed : c∈roster q p D) (named : x∈roster q p D) (head : y∈roster q p D)
    (oc : ((T).get c.site).body=some j) (ox : ((T).get x.site).body=some j) (oy : ((T).get y.site).body=some j)
    (da : direction c.role.role=some true) (dx : direction x.role.role=some true)
    (dy : direction y.role.role=none ∨ direction y.role.role=some false)
    (ep : 0≤η) (home : ((point) c).tree=((point) x).tree) (same : (scope_) c=(scope_) x)
    (paid : test (budget M η x) ((before) x) ((before) y)=true) :
    test 0 ((point) c) ((point) y)=true := by
  let i := ((before) x).tree
  have num := NativeAssignedPromotedJobs.root_valid q p D δ seed inside dp guard x
    ((NativeMemoryJobs.roster_exact q p D x).mp named).2
  let bank := NativeAssignedMountedScopes.views q p D δ seed inside dp guard j
  obtain ⟨v,w,_,lookup,where_,_⟩ := NativeMemoryPlan.selects T (before) (roster q p D) y head j oy
  have value := NativeAssignedMountedScopes.actual q p D δ seed inside dp guard η j x named ox dx
  have visible : Visible bank ((ptr) y) := ⟨v,w,lookup,where_.trans ((wish) y).source.symm⟩
  have finalPos : Rear (anchor ((ptr) y).position) ((ptr) y).position := by
    rcases dy with frozen|late
    · exact .inl (NativeAssignedMountedMotion.stationary q p D δ seed inside dp guard η y frozen)
    · exact NativeAssignedMountedMotion.rear q p D δ seed inside dp guard η y late
  rw [←NativeAssignedMountedMotion.origin_eq q p D δ seed inside dp guard η x,
    ←NativeAssignedMountedMotion.origin_eq q p D δ seed inside dp guard η y] at paid
  exact forward (frame) (μpos) bank ((ptr) c) ((ptr) x) ((ptr) y)
    ((first_).widths ⟨i,num⟩) _ (NativeMemoryRegistration.allowance q p D η ep x).1 value visible paid finalPos home
    ((NativeAssignedMountedActiveObserver.front q p D δ seed inside dp guard η c listed j oc da).trans
      (same.trans (NativeAssignedMountedActiveObserver.front q p D δ seed inside dp guard η x named j ox dx).symm))

end UndirectedSSSP.NativeAssignedMountedFrontTerminal
