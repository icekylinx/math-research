import NativePromotedOperating

/-! Nonreset operations on the registered promoted family either share
their actual numeric scope or advance in the physical sixteen-lane
frame at zero barrier. Both rows use the same owner-specific view. -/
noncomputable section
set_option maxHeartbeats 1600000
set_option quotPrecheck false
namespace UndirectedSSSP.NativePromotedContainers
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeCappedForest (ClockTree)
open NativeLanePointers (Pointer origin placed)
open NativePromotedOperating (pointer)
open NativeMemoryJobs (Forest Handle)
open NativePhysicalExtremes (Position)
open NativeVirtualTree (View)
open NativeRegularExtremes (Frame)
open NativeOldRegistration (test)
open NativeMemoryTargets (direction budget)
open NativePromotedBodyTargets (lookup host)
open BarrierOrder (HeightOrdered)
open CompleteNativeGrid (PositiveWidths)
open AffordablePlacement (Role highest)
open OrderedCuts (Location)
open ProxyCalendar.ObservedForest (barrier)
open MarkTree (Site)
variable {trees : Nat→ClockTree} {ν : ℝ}

def Found (views : (i : Nat)→Option (View (trees i))) (x : Pointer trees) (fee : ℝ) (front : Bool) : Prop :=
  ∃ (v : View (trees x.root)) (u : Site v.tree) (ord : HeightOrdered (trees x.root)),
    views x.root=some v ∧ x.position=lookup v ord u fee front (IndexedAffordablePlacement.prepare u)

theorem ordered (frames : ∀i, Frame (NativeLaneAnchors.tree ν (trees i))) (positive : 0<ν)
    (views : (i : Nat)→Option (View (trees i))) (x y : Pointer trees) (widths : PositiveWidths (trees x.root))
    (a b : ℝ) (front : Bool) (first : Found views x a front) (last : Found views y b front)
    (monotone : if front then b≤a else a≤b) (nnA : 0≤a) (nnB : 0≤b)
    (old : test (if front then a else b) (origin x) (origin y)=true) :
    (x.root=y.root ∧ AffordablePlacement.front x.position.container=AffordablePlacement.front y.position.container) ∨
      test 0 (placed frames x) (placed frames y)=true := by
  obtain ⟨i,x,k⟩ := x
  obtain ⟨j,y,l⟩ := y
  by_cases same : i=j
  · subst j
    change ∃(v : View (trees i)) (u : Site v.tree) (o : HeightOrdered (trees i)), views i=some v ∧ x=lookup v o u a front _ at first
    change ∃(v : View (trees i)) (u : Site v.tree) (o : HeightOrdered (trees i)), views i=some v ∧ y=lookup v o u b front _ at last
    obtain ⟨v,u,ord,read,eq⟩ := first
    obtain ⟨v',w,_,read',eq'⟩ := last
    have vv : v=v' := Option.some.inj (read.symm.trans read')
    subst v'
    simp only [eq,eq'] at old ⊢
    have nn : 0≤if front then a else b := by cases front <;> assumption
    have cut : barrier (v.site u) (v.site w)≤(if front then a else b) := by
      change (if h : i=i then _ else _)=true at old
      rw [dite_eq_left rfl] at old
      have prior := (NativeOldRegistration.localTest_barrier nn _ _).mp old
      simpa only [origin,NativePromotedBodyTargets.source] using prior
    by_cases identical : host v a u=host v b w
    · left
      refine ⟨trivial,?_⟩
      change AffordablePlacement.front (lookup _ _ _ _ _ _).container=AffordablePlacement.front (lookup _ _ _ _ _ _).container
      rw [NativePromotedBodyTargets.container,NativePromotedBodyTargets.container,identical]
    · right
      change (if h : i=i then _ else _)=true
      rw [dite_eq_left rfl]
      apply (NativeOldRegistration.localTest_barrier (fee:=0) le_rfl _ _).mpr
      cases front with
      | false => exact NativePromotedBodyOrder.passive_free v ord u w a b (frames i) positive widths _ _ k l nnA monotone cut identical
      | true => exact NativePromotedBodyOrder.active_free v ord u w a b (frames i) positive widths _ _ k l nnB monotone cut identical
  · right
    change (if h : i=j then _ else decide (i<j))=true at old ⊢
    rw [dite_eq_right same] at old ⊢
    exact old

variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size)
local notation "G" => geometry q p
local notation "T" => NativeRoles.table G
local notation "M" => NativeBodyMemory.fromGeometry G
local notation "μ" => NativeMemoryRegistration.micro q

open NativeMemoryContainers (views)


theorem actual (δ ε : ℝ) (body : Fin (geometry q p).bodyCount) (x : Handle q D)
    (listed : x∈NativeMemoryJobs.roster q p D) (owner : ((T).get x.site).body=some body)
    {front : Bool} (mode : direction x.role.role=some front) :
    Found (views q p D δ body) (pointer q p D δ ε x) (budget M ε x) front := by
  obtain ⟨v,u,ord,atV,found⟩ := NativeMemoryContainers.actual q p D δ ε body x listed owner mode
  refine ⟨v,u,ord,atV,?_⟩
  change (NativePromotedMemoryPlan.target _).position=_
  have eq := NativePromotedMemoryPlan.target_position (NativeMemoryJobs.targets q p D δ ε x)
  exact eq.trans ((congrArg NativePromotedMemoryPlan.placed found).trans (NativePromotedMemoryJobs.lookup_position ..))

theorem pass (δ ε : ℝ) (ep : 0≤ε) (body : Fin (geometry q p).bodyCount) (x y : Handle q D)
    (xs : x∈NativeMemoryJobs.roster q p D) (ys : y∈NativeMemoryJobs.roster q p D)
    (ownerX : ((T).get x.site).body=some body) (ownerY : ((T).get y.site).body=some body)
    (front : Bool) (dirX : direction x.role.role=some front) (dirY : direction y.role.role=some front)
    (mono : if front then budget M ε y≤budget M ε x else budget M ε x≤budget M ε y)
    (paid : test (if front then budget M ε x else budget M ε y)
      (NativeMemoryJobs.start q p D δ x) (NativeMemoryJobs.start q p D δ y)=true) :
    ((NativeMemoryJobs.start q p D δ x).tree=(NativeMemoryJobs.start q p D δ y).tree ∧
      NativePromotedMemoryJobs.scope q p D δ ε x=NativePromotedMemoryJobs.scope q p D δ ε y) ∨
      test 0 (NativePromotedMemoryJobs.clock q p D δ ε μ x) (NativePromotedMemoryJobs.clock q p D δ ε μ y)=true := by
  let i := (NativeMemoryJobs.start q p D δ x).tree
  have bound := NativeMemoryJobs.root_valid q p D δ x ((NativeMemoryJobs.roster_exact q p D x).mp xs).2
  rw [←NativePromotedOperating.origin_eq q p D δ ε x,←NativePromotedOperating.origin_eq q p D δ ε y] at paid
  apply ordered (NativePromotedMemoryJobs.frames q p D δ ε μ) (NativeMemoryRegistration.micro_positive q)
    (views q p D δ body) (pointer q p D δ ε x) (pointer q p D δ ε y)
    ((NativeMemoryJobs.first q p D δ i).positive (D.positive ⟨i,bound⟩)) _ _ front
    (actual q p D δ ε body x xs ownerX dirX) (actual q p D δ ε body y ys ownerY dirY) mono (NativeMemoryRegistration.allowance q p D ε ep x).1 (NativeMemoryRegistration.allowance q p D ε ep y).1 paid

end UndirectedSSSP.NativePromotedContainers
