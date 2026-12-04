import NativeMemoryOperating
import NativeLaneVirtual

/-! Two occupied movable endpoints in a common body use the same cached
view in each root. Their stored container IDs agree, or the actual
nonreset passive/reversed active move goes forward at zero price. -/
noncomputable section
set_option maxHeartbeats 1600000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeMemoryContainers
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeCappedForest (ClockTree)
open NativeLanePointers (Pointer origin placed)
open NativeMemoryOperating (pointer)
open NativeMemoryJobs (Forest Handle)
open NativePhysicalExtremes (Position)
open NativeVirtualTree (View)
open NativeRegularExtremes (Frame)
open NativeOldRegistration (test)
open NativeMemoryTargets (direction budget)
open NativeBodyExtremes (pos)
open BarrierOrder (HeightOrdered)
open CompleteNativeGrid (PositiveWidths)
open AffordablePlacement (Role highest)
open OrderedCuts (Location)
open ProxyCalendar.ObservedForest (barrier)
open MarkTree (Site)
variable {trees : Nat→ClockTree} {ν : ℝ}

def Found (views : (i : Nat)→Option (View (trees i))) (x : Pointer trees) (fee : ℝ) (front : Bool) : Prop :=
  ∃ (v : View (trees x.root)) (u : Site v.tree) (ord : HeightOrdered (trees x.root)),
    views x.root=some v ∧ x.position=pos v ord (⟨u,fee,front,0⟩ : Role v.tree) (IndexedAffordablePlacement.prepare u)

private theorem container {t : ClockTree} (v : View t) (ord : HeightOrdered t) (r : Role v.tree) :
    (pos v ord r (IndexedAffordablePlacement.prepare r.anchor)).container=v.node (highest r.budget r.anchor) := by
  have eq := NativeLaneVirtual.aligned (ν:=1) (NativeScopedPlacements.assemble (NativeLaneAnchors.tree 1 t) [])
    v ord r (IndexedAffordablePlacement.prepare r.anchor) 0
  have atC := congrArg AffordablePlacement.Address.container eq
  simpa only [NativeLaneGeometry.address,NativeVirtualTree.View.address,AffordablePlacement.place_container,NativeLaneVirtual.ranked] using atC

theorem ordered (frames : ∀i, Frame (NativeLaneAnchors.tree ν (trees i))) (positive : 0<ν)
    (views : (i : Nat)→Option (View (trees i))) (x y : Pointer trees) (widths : PositiveWidths (trees x.root))
    (a b : ℝ) (front : Bool) (first : Found views x a front) (last : Found views y b front)
    (monotone : if front then b≤a else a≤b) (nn : 0≤if front then a else b)
    (old : test (if front then a else b) (origin x) (origin y)=true) :
    (x.root=y.root ∧ AffordablePlacement.front x.position.container=AffordablePlacement.front y.position.container) ∨
      test 0 (placed frames x) (placed frames y)=true := by
  obtain ⟨i,x,k⟩ := x
  obtain ⟨j,y,l⟩ := y
  by_cases same : i=j
  · subst j
    change ∃(v : View (trees i)) (u : Site v.tree) (o : HeightOrdered (trees i)), views i=some v ∧ x=pos v o (⟨u,a,front,0⟩ : Role v.tree) _ at first
    change ∃(v : View (trees i)) (u : Site v.tree) (o : HeightOrdered (trees i)), views i=some v ∧ y=pos v o (⟨u,b,front,0⟩ : Role v.tree) _ at last
    obtain ⟨v,u,ord,read,eq⟩ := first
    obtain ⟨v',w,_,read',eq'⟩ := last
    have vv : v=v' := Option.some.inj (read.symm.trans read')
    subst v'
    let X : Role v.tree := ⟨u,a,front,0⟩
    let Y : Role v.tree := ⟨w,b,front,0⟩
    change x=pos v ord X _ at eq
    change y=pos v ord Y _ at eq'
    simp only [eq,eq'] at old ⊢
    have cut : barrier (v.site u) (v.site w)≤(if front then a else b) := by
      change (if h : i=i then _ else _)=true at old
      rw [dite_eq_left rfl] at old
      have prior := (NativeOldRegistration.localTest_barrier nn _ _).mp old
      simpa only [origin,NativeLaneVirtual.source,X,Y] using prior
    by_cases equal : highest a u=highest b w
    · left
      refine ⟨trivial,?_⟩
      rw [container,container]
      exact congrArg (fun c => AffordablePlacement.front (v.node c)) equal
    · right
      change (if h : i=i then _ else _)=true
      rw [dite_eq_left rfl]
      apply (NativeOldRegistration.localTest_barrier (fee:=0) le_rfl _ _).mpr
      cases front with
      | false => exact NativeLaneVirtual.passive (frames i) v positive widths ord X Y _ _ k l rfl rfl monotone cut equal
      | true => exact NativeLaneVirtual.active (frames i) v positive widths ord X Y _ _ k l rfl rfl monotone cut equal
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

abbrev views (δ : ℝ) (body : Fin (geometry q p).bodyCount) :=
  NativeMemoryPlan.atRoot ((NativeMemoryPlan.bank T (NativeMemoryJobs.start q p D δ) (NativeMemoryJobs.roster q p D)).get body)

theorem actual (δ ε : ℝ) (body : Fin (geometry q p).bodyCount) (x : Handle q D)
    (listed : x∈NativeMemoryJobs.roster q p D) (owner : ((T).get x.site).body=some body)
    {front : Bool} (mode : direction x.role.role=some front) :
    Found (views q p D δ body) (pointer q p D δ ε x) (budget M ε x) front := by
  let i := (NativeMemoryJobs.start q p D δ x).tree
  have bound : i<D.count := NativeMemoryJobs.root_valid q p D δ x ((NativeMemoryJobs.roster_exact q p D x).mp listed).2
  obtain ⟨v,u,_,read,_,_,loc,_⟩ := NativeMemoryPlan.computes T M ε (NativeMemoryJobs.start q p D δ)
    (NativeMemoryJobs.roster q p D) (NativeMemoryJobs.height q p D δ) x listed body owner bound mode
  exact ⟨v,u,NativeMemoryJobs.height q p D δ ⟨i,bound⟩,read,by simpa only [pointer,NativeMemoryJobs.targets_exact] using loc⟩

theorem pass (δ ε : ℝ) (ep : 0≤ε) (body : Fin (geometry q p).bodyCount) (x y : Handle q D)
    (xs : x∈NativeMemoryJobs.roster q p D) (ys : y∈NativeMemoryJobs.roster q p D)
    (ownerX : ((T).get x.site).body=some body) (ownerY : ((T).get y.site).body=some body)
    (front : Bool) (dirX : direction x.role.role=some front) (dirY : direction y.role.role=some front)
    (mono : if front then budget M ε y≤budget M ε x else budget M ε x≤budget M ε y)
    (paid : test (if front then budget M ε x else budget M ε y)
      (NativeMemoryJobs.start q p D δ x) (NativeMemoryJobs.start q p D δ y)=true) :
    ((NativeMemoryJobs.start q p D δ x).tree=(NativeMemoryJobs.start q p D δ y).tree ∧
      NativeMemoryJobs.scope q p D δ ε x=NativeMemoryJobs.scope q p D δ ε y) ∨
      test 0 (NativeMemoryJobs.clock q p D δ ε μ x) (NativeMemoryJobs.clock q p D δ ε μ y)=true := by
  let i := (NativeMemoryJobs.start q p D δ x).tree
  have bound := NativeMemoryJobs.root_valid q p D δ x ((NativeMemoryJobs.roster_exact q p D x).mp xs).2
  rw [←NativeMemoryOperating.origin_eq q p D δ ε x,←NativeMemoryOperating.origin_eq q p D δ ε y] at paid
  apply ordered (NativeMemoryJobs.frames q p D δ ε μ) (NativeMemoryRegistration.micro_positive q)
    (views q p D δ body) (pointer q p D δ ε x) (pointer q p D δ ε y)
    ((NativeMemoryJobs.first q p D δ i).positive (D.positive ⟨i,bound⟩)) _ _ front
    (actual q p D δ ε body x xs ownerX dirX) (actual q p D δ ε body y ys ownerY dirY) mono _ paid
  cases front
  · exact (NativeMemoryRegistration.allowance q p D ε ep y).1
  · exact (NativeMemoryRegistration.allowance q p D ε ep x).1

end UndirectedSSSP.NativeMemoryContainers
