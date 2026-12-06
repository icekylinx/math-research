import NativeAssignedMountedRear
import NativeMemorySameBase

/-! Same-base passive gates on the actual assigned/promoted family.
Aliased logical bases share the first-pass coordinate. The promoted rear
bank sends its late clone to the real terminal at zero physical price. -/
noncomputable section
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 2600000
namespace UndirectedSSSP.NativeAssignedMountedTerminals
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest Handle capacity roster)
open NativeCopiedRows (Copy)
open NativeMemoryCopies (drop old bottom)
open NativeMemoryTargets (direction budget largest)
open NativeOldRegistration (base test)
open NativeBodyMemory (radius)
open OrderedCuts (Location)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size)
  (δ : ℝ) (seed : Fin (capacity q D)) (inside : D.fallback.tree<D.count)
  (dp : 0≤δ) (guard : 1≤p.guard)
local notation "G" => geometry q p
local notation "T" => NativeRoles.table G
local notation "M" => NativeBodyMemory.fromGeometry G
local notation "before" => NativeAssignedPromotedJobs.start q p D δ seed inside dp guard
local notation "first_" => NativeAssignedRegularExecution.family q p D δ seed inside dp guard (fun _=>0) (fun _=>0)

theorem old_base (a b : Handle q D) (role : base a.role=base b.role)
    (slot : old a.slot=old b.slot) : (before) a=(before) b := by
  have equal : NativeAssignedRegularRegistration.key D.names (drop a)=
      NativeAssignedRegularRegistration.key D.names (drop b) := by
    change (⟨base a.role,old a.slot⟩ : Copy q.addresses.size (capacity q D)).index=
      (⟨base b.role,old b.slot⟩ : Copy q.addresses.size (capacity q D)).index
    rw [role,slot]
  unfold NativeAssignedPromotedJobs.start
  rw [NativeAssignedRegularExecution.installed]
  simp only [NativeAssignedRegularExecution.semantic,NativeAssignedRegularPayments.actual,equal]

variable (η : ℝ)
local notation "μ" => NativeMemoryRegistration.micro q
local notation "μpos" => NativeMemoryRegistration.micro_positive q
local notation "frame" => NativeAssignedPromotedJobs.frames q p D δ seed inside dp guard η (μ)
local notation "point" => NativeAssignedPromotedJobs.clock q p D δ seed inside dp guard η (μ)
local notation "ptr" => NativeAssignedMountedMotion.pointer q p D δ seed inside dp guard η

theorem same (ep : 0≤η) (a b : Handle q D) (listed : a∈roster q p D)
    (role : base a.role=base b.role) (slot : old a.slot=old b.slot) :
    test (max (μ) (2*η*radius G a.site)) ((point) a) ((point) b)=true := by
  let root : Fin D.count := ⟨((before) a).tree,
    NativeAssignedPromotedJobs.root_valid q p D δ seed inside dp guard a
      ((NativeMemoryJobs.roster_exact q p D a).mp listed).2⟩
  have equal := old_base q p D δ seed inside dp guard a b role slot
  have sites : a.site=b.site :=
    (congrArg NativeRoles.Address.site role : (base a.role).site=(base b.role).site)
  have radii : radius G a.site=radius G b.site := congrArg (radius G) sites
  apply NativeMemorySameBase.pair (μpos) (frame) ((ptr) a) ((ptr) b)
  · rwa [NativeAssignedMountedMotion.origin_eq,NativeAssignedMountedMotion.origin_eq]
  · exact (first_).widths root
  · exact NativeAssignedMountedMotion.hierarchy q p D δ seed inside dp guard root
  · exact mul_nonneg (mul_nonneg (by norm_num) ep) (NNReal.coe_nonneg _)
  · exact NativeAssignedMountedMotion.amount q p D δ seed inside dp guard η ep a
  · rw [radii]
    exact NativeAssignedMountedMotion.amount q p D δ seed inside dp guard η ep b

theorem late (ep : 0≤η) (a b : Handle q D) (listed : a∈roster q p D) (actual : b∈roster q p D)
    (clone : a.role.role=.lateClone) (gate : b.role.role=.late) (site : a.site=b.site)
    (slot : old a.slot=old b.slot)
    (j : Fin (geometry q p).bodyCount) (owner : ((T).get a.site).body=some j) :
    test 0 ((point) a) ((point) b)=true := by
  have sameRole : base a.role=base b.role := by
    simp only [base,clone,gate]
    exact congrArg (fun v => (⟨v,.late⟩ : NativeRoles.Address q.addresses.size)) site
  have loc := old_base q p D δ seed inside dp guard a b sameRole slot
  have endOwner : ((T).get b.site).body=some j := site ▸ owner
  have first : direction a.role.role=some false := clone ▸ rfl
  have last : direction b.role.role=some false := gate ▸ rfl
  have bound : budget M η a≤budget M η b := by
    simp only [budget,clone,gate,reduceCtorEq,ite_true,ite_false]
    exact mul_le_mul_of_nonneg_left
      ((NativeMemoryTerminalBanks.bottom_le M a).trans_eq (congrArg (largest M) site)) ep
  have h := NativeAssignedMountedScopes.pass q p D δ seed inside dp guard η ep j a b listed actual
    owner endOwner false first last bound (by rw [loc];exact NativeMemoryTerminalBanks.self ..)
  rcases h with ⟨root,shared⟩|forward
  · have ahead := NativeAssignedMountedRear.bounded q p D δ seed inside dp guard η a b listed actual
      j j owner endOwner first last root shared (clone ▸ rfl)
    simpa only [gate,NativeRoles.Role.real,ite_true] using ahead
  · exact forward

end UndirectedSSSP.NativeAssignedMountedTerminals
