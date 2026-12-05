import NativeAssignedMountedMotion
import NativePromotedBodyOrder
import NativeMemoryContainers

/-! Two occupied movable endpoints in a common body use the same cached
view in each root. Their stored container IDs agree, or the actual
nonreset passive/reversed active move goes forward at zero price. -/
noncomputable section
set_option maxHeartbeats 1600000
set_option quotPrecheck false
set_option Elab.async false
namespace UndirectedSSSP.NativeAssignedMountedScopes
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeCappedForest (ClockTree)
open NativeLanePointers (Pointer origin placed)
open NativeMemoryJobs (Forest Handle capacity)
open NativePhysicalExtremes (Position)
open NativeVirtualTree (View)
open NativeRegularExtremes (Frame)
open NativeOldRegistration (test)
open NativeMemoryTargets (direction budget)
open NativeBodyExtremes (pos)
open BarrierOrder (HeightOrdered)
open CompleteNativeGrid (PositiveWidths)
open AffordablePlacement (Role highest)
open OrderedCuts (Location original)
open ProxyCalendar.ObservedForest (barrier)
open MarkTree (Site)
variable {trees : Nat→ClockTree} {ν : ℝ}

def Found (views : (i : Nat)→Option (View (trees i))) (x : Pointer trees) (fee : ℝ) (front : Bool) : Prop :=
  ∃(v : View (trees x.root)) (u : Site v.tree) (o : HeightOrdered (trees x.root)),
    views x.root=some v ∧ x.position=NativePromotedBodyTargets.lookup v o u fee front (IndexedAffordablePlacement.prepare u)

theorem ordered (frames : ∀i,Frame (NativeLaneAnchors.tree ν (trees i))) (positive : 0<ν)
    (views : (i : Nat)→Option (View (trees i))) (x y : Pointer trees) (widths : PositiveWidths (trees x.root))
    (a b : ℝ) (front : Bool) (first : Found views x a front) (last : Found views y b front)
    (monotone : if front then b≤a else a≤b) (na : 0≤a) (nb : 0≤b)
    (old : test (if front then a else b) (origin x) (origin y)=true) :
    (x.root=y.root ∧ AffordablePlacement.front x.position.container=AffordablePlacement.front y.position.container) ∨
      test 0 (placed frames x) (placed frames y)=true := by
  obtain ⟨i,x,k⟩ := x
  obtain ⟨j,y,l⟩ := y
  by_cases same : i=j
  · subst j
    obtain ⟨v,u,ord,read,eq⟩ := first
    obtain ⟨v',w,_,read',eq'⟩ := last
    have sameView : v=v' := Option.some.inj (read.symm.trans read')
    subst v'
    change x=NativePromotedBodyTargets.lookup v ord u a front _ at eq
    change y=NativePromotedBodyTargets.lookup v ord w b front _ at eq'
    simp only [eq,eq'] at old ⊢
    have nn : 0≤if front then a else b := by cases front <;> assumption
    have cut : barrier (v.site u) (v.site w)≤(if front then a else b) := by
      change (if h : i=i then _ else _)=true at old
      rw [dite_eq_left rfl] at old
      have prior := (NativeOldRegistration.localTest_barrier nn _ _).mp old
      simpa only [origin,NativePromotedBodyTargets.source] using prior
    by_cases equal : NativePromotedBodyTargets.host v a u=NativePromotedBodyTargets.host v b w
    · left
      refine ⟨trivial,?_⟩
      simp only [NativePromotedBodyTargets.container,equal]
    · right
      change (if h : i=i then _ else _)=true
      rw [dite_eq_left rfl]
      apply (NativeOldRegistration.localTest_barrier (fee:=0) le_rfl _ _).mpr
      cases front with
      | false => exact NativePromotedBodyOrder.passive_free v ord u w a b (frames i) positive widths _ _ k l na monotone cut equal
      | true => exact NativePromotedBodyOrder.active_free v ord u w a b (frames i) positive widths _ _ k l nb monotone cut equal
  · right
    change (if h : i=j then _ else decide (i<j))=true at old ⊢
    rw [dite_eq_right same] at old ⊢
    exact old

variable {n m : Nat} {s : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es s}
  (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size)
  (δ : ℝ) (seed : Fin (capacity q D)) (inside : D.fallback.tree<D.count) (dp : 0≤δ) (guard : 1≤p.guard)
  (η : ℝ)
local notation "G" => geometry q p
local notation "T" => NativeRoles.table (G)
local notation "E" => HardeningPipeline.edges q.numerical
local notation "ops" => NativeRoles.operations (E) (T) p.guard
local notation "μ" => NativeMemoryRegistration.micro q
local notation "μpos" => NativeMemoryRegistration.micro_positive q
local notation "first_" => NativeAssignedRegularExecution.family q p D δ seed inside dp guard (fun _=>0) (fun _=>0)
local notation "firstJob" => NativeAssignedRegularExecution.program q p D δ seed inside dp guard (fun _=>0) (fun _=>0)
local notation "assigned" => NativeAssignedPromotedJobs.program q p D δ seed inside dp guard η (μ) (μpos)
local notation "before" => NativeAssignedPromotedJobs.start q p D δ seed inside dp guard
local notation "ref_" => NativeMemoryRegistration.raw q p D δ η seed


open NativeMemoryOperating (currentRow strip)
open NativeLanePointers (Pointer origin placed)
open NativeMemoryTargets (direction)
open NativeEndpointMotion (Rear)
open NativeCappedForest (ClockTree)
open NativePhysicalExtremes (fixed)
open NativeScopedPlacements (anchor)
open MarkTree (Site)
local notation "firstEq" => NativeAssignedRegularExecution.installed q p D δ seed inside dp guard (fun _=>0) (fun _=>0)
local notation "oldFrames" => NativeAssignedRegularForest.frame D (NativeFiberJobs.source q seed) (G) δ p.guard inside dp guard
local notation "rawTarget" => NativeAssignedPromotedJobs.sparse q p D δ seed inside dp guard η
local notation "wish" => NativeAssignedPromotedJobs.targets q p D δ seed inside dp guard η
local notation "frame" => NativeAssignedPromotedJobs.frames q p D δ seed inside dp guard η (μ)
local notation "point" => NativeAssignedPromotedJobs.clock q p D δ seed inside dp guard η (μ)


local notation "at_" => NativeAssignedMountedMotion.pointer q p D δ seed inside dp guard η
local notation "order_" => NativeAssignedPromotedJobs.height q p D δ seed inside dp guard
local notation "M" => NativeBodyMemory.fromGeometry (G)
local notation "pool" => NativeMemoryJobs.roster q p D
def scope (a : Handle q D) := AffordablePlacement.front (((wish) a).position.container)
def views (body : Fin (geometry q p).bodyCount) := NativeMemoryPlan.atRoot ((NativeMemoryPlan.bank (T) (before) (pool)).get body)

theorem actual (body : Fin (geometry q p).bodyCount) (a : Handle q D) (listed : a∈(pool))
    (owner : ((T).get a.site).body=some body) {front : Bool} (dir : direction a.role.role=some front) :
    Found (views q p D δ seed inside dp guard body) ((at_) a) (budget (M) η a) front := by
  let i := ((before) a).tree
  have valid := NativeAssignedPromotedJobs.root_valid q p D δ seed inside dp guard a ((NativeMemoryJobs.roster_exact q p D a).mp listed).2
  obtain ⟨v,x,_,read,_,_,found,_⟩ := NativeMemoryPlan.computes (T) (M) η (before) (pool) (order_) a listed body owner valid dir
  refine ⟨v,x,(order_) ⟨i,valid⟩,read,?_⟩
  change ((wish) a).position=_
  rw [NativeAssignedPromotedJobs.targets,NativePromotedMemoryPlan.target_position,NativeMemorySparsePlan.position,found,
    NativePromotedMemoryJobs.lookup_position]
  rfl

theorem pass (ep : 0≤η) (body : Fin (geometry q p).bodyCount) (a b : Handle q D) (xa : a∈(pool)) (xb : b∈(pool))
    (oa : ((T).get a.site).body=some body) (ob : ((T).get b.site).body=some body)
    (front : Bool) (da : direction a.role.role=some front) (db : direction b.role.role=some front)
    (mono : if front then budget (M) η b≤budget (M) η a else budget (M) η a≤budget (M) η b)
    (paid : test (if front then budget (M) η a else budget (M) η b) ((before) a) ((before) b)=true) :
    (((before) a).tree=((before) b).tree ∧ scope q p D δ seed inside dp guard η a=scope q p D δ seed inside dp guard η b) ∨
      test 0 ((point) a) ((point) b)=true := by
  let i := ((before) a).tree
  have valid := NativeAssignedPromotedJobs.root_valid q p D δ seed inside dp guard a ((NativeMemoryJobs.roster_exact q p D a).mp xa).2
  rw [←NativeAssignedMountedMotion.origin_eq q p D δ seed inside dp guard η a,←NativeAssignedMountedMotion.origin_eq q p D δ seed inside dp guard η b] at paid
  exact ordered (frame) (μpos) (views q p D δ seed inside dp guard body) ((at_) a) ((at_) b) ((first_).widths ⟨i,valid⟩)
    _ _ front (actual q p D δ seed inside dp guard η body a xa oa da) (actual q p D δ seed inside dp guard η body b xb ob db)
    mono (NativeMemoryRegistration.allowance q p D η ep a).1 (NativeMemoryRegistration.allowance q p D η ep b).1 paid

end UndirectedSSSP.NativeAssignedMountedScopes
