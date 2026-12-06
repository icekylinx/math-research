import NativeAssignedMountedTerminals
import NativeAssignedQuotedConfiguration
import NativeAssignedCalibratedJobs
import NativePreparedQuotedGate
import NativeGraftGateReceipts
import NativeBaseHigh
import NativeMemoryUnit

/-! Actual promoted high and late callbacks admit their virtual ticket
at the exact site distance. The high gate pays the promoted movement;
the late gate uses its common rear-bank ordering. -/
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2800000
namespace UndirectedSSSP.NativeAssignedMountedGateReceipts
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (geometry)
open NativeCopiedBoundary (label metric)
open NativeMemoryJobs (Forest Handle capacity roster)
open NativePreparedQuotedObservations (Seen)
open NativePassiveReceipts (admits)
open NativeOldRegistration (test base)
open NativeMemoryRegistration (micro)
open NativeMemoryCopies (bottom)
open NativeRoles (Role Address)
open NativeCopiedRows (Copy)
open PhysicalPrices (passive)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (D : Forest q.addresses.size)
  (δ : ℝ) (seed : Fin (capacity q D)) (inside : D.fallback.tree<D.count)
  (dp : 0≤δ) (η : ℝ)
local notation "par" => NativeRadialCompiler.parameters q.addresses.size
local notation "guard" => NativeAssignedCalibratedJobs.guard_ok q.addresses.size
local notation "G" => geometry q par
local notation "T" => NativeRoles.table G
local notation "M" => NativeBodyMemory.fromGeometry G
local notation "cfg" => NativeAssignedQuotedConfiguration.configuration q par D δ seed inside dp guard η
  (micro q) (NativeMemoryRegistration.micro_positive q)
variable (routing : NativePreparedQuotedRouting.Family q (NativeRadialCompiler.parameters q.addresses.size) D (NativeAssignedQuotedConfiguration.configuration q (NativeRadialCompiler.parameters q.addresses.size) D δ seed inside dp (NativeAssignedCalibratedJobs.guard_ok q.addresses.size) η (NativeMemoryRegistration.micro q) (NativeMemoryRegistration.micro_positive q)))

abbrev handle (v : Fin q.addresses.size) (r : Role) (i : Fin (2*capacity q D)) : Handle q D := ⟨⟨v,r⟩,i⟩

private theorem model_j (v : Fin q.addresses.size) :
    ((NativeRoles.baselines (NativeGroupedSolve.geometry q (NativeRadialCompiler.parameters q.addresses.size)) (label q) (metric q))).baseline (⟨v,.sentinel⟩ : Address q.addresses.size).index.val=
      (label q (NativeSoftDemand.Host (NativeGroupedSolve.geometry q (NativeRadialCompiler.parameters q.addresses.size)) v):ℝ)-(((NativeRoles.table (NativeGroupedSolve.geometry q (NativeRadialCompiler.parameters q.addresses.size)))).get v).envelope.b.eval := by
  simp only [RoleBaselines.Model.baseline,NativeRoles.baselines,NativeRoles.Address.decode_index]
  rfl
private theorem model_e (v : Fin q.addresses.size) :
    ((NativeRoles.baselines (NativeGroupedSolve.geometry q (NativeRadialCompiler.parameters q.addresses.size)) (label q) (metric q))).baseline (⟨v,.early⟩ : Address q.addresses.size).index.val=
      (label q (NativeSoftDemand.Host (NativeGroupedSolve.geometry q (NativeRadialCompiler.parameters q.addresses.size)) v):ℝ)-16*(((NativeRoles.table (NativeGroupedSolve.geometry q (NativeRadialCompiler.parameters q.addresses.size)))).get v).envelope.beta := by
  simp only [RoleBaselines.Model.baseline,NativeRoles.baselines,NativeRoles.Address.decode_index]
  rfl
private theorem model_h (v : Fin q.addresses.size) :
    ((NativeRoles.baselines (NativeGroupedSolve.geometry q (NativeRadialCompiler.parameters q.addresses.size)) (label q) (metric q))).baseline (⟨v,.late⟩ : Address q.addresses.size).index.val=
      (label q (NativeSoftDemand.Host (NativeGroupedSolve.geometry q (NativeRadialCompiler.parameters q.addresses.size)) v):ℝ)+16*(((NativeRoles.table (NativeGroupedSolve.geometry q (NativeRadialCompiler.parameters q.addresses.size)))).get v).envelope.beta := by
  simp only [RoleBaselines.Model.baseline,NativeRoles.baselines,NativeRoles.Address.decode_index]
  rfl

variable (compare : DecidableLE ℝ)

include routing compare in
theorem high (ep : 0≤η) (ec : η≤1/65536) (v : Fin q.addresses.size) (j : Fin ((NativeGroupedSolve.geometry q (NativeRadialCompiler.parameters q.addresses.size))).bodyCount) (owner : ((NativeGroupedSolve.geometry q (NativeRadialCompiler.parameters q.addresses.size))).owner.get v=some j)
    (high : (NativeSoftBudgets.classifier (NativeGroupedSolve.geometry q (NativeRadialCompiler.parameters q.addresses.size)) (label q)).low v=false) (c r : Role)
    (roles : (c=.receipt ∧ r=.sentinel) ∨ (c=.earlyClone ∧ r=.early))
    (u z : Fin (2*capacity q D)) (slot : NativeMemoryCopies.old u=NativeMemoryCopies.old z)
    (listed : handle q D v c u∈roster q (NativeRadialCompiler.parameters q.addresses.size) D) (seen : Seen q (NativeRadialCompiler.parameters q.addresses.size) D (NativeAssignedQuotedConfiguration.configuration q (NativeRadialCompiler.parameters q.addresses.size) D δ seed inside dp (NativeAssignedCalibratedJobs.guard_ok q.addresses.size) η (NativeMemoryRegistration.micro q) (NativeMemoryRegistration.micro_positive q)) routing compare (handle q D v r z)) :
    admits seen.root.job.original.location seen.sample (handle q D v c u) (label q v) := by
  let a := handle q D v c u
  let b := handle q D v r z
  let rad := NativeBodyMemory.radius (NativeGroupedSolve.geometry q (NativeRadialCompiler.parameters q.addresses.size)) v
  have matchRole : base a.role=base b.role := by rcases roles with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
  have root := congrArg OrderedCuts.Location.tree (NativeAssignedMountedTerminals.old_base q (NativeRadialCompiler.parameters q.addresses.size) D δ seed inside dp (NativeAssignedCalibratedJobs.guard_ok q.addresses.size) a b matchRole slot)
  have radius : ((((NativeRoles.table (NativeGroupedSolve.geometry q (NativeRadialCompiler.parameters q.addresses.size)))).get v).radius:ℝ)=rad := by rw [NativeRoles.table_read]; rfl
  have rp : 0<rad := NativeMemoryRegistration.soft q (NativeRadialCompiler.parameters q.addresses.size) v j owner
  have fee : max (micro q) (2*η*rad)≤2*rad/65536 := by
    apply max_le
    · have tiny : micro q≤rad/1048576 := NativeMemoryUnit.soft q (NativeRadialCompiler.parameters q.addresses.size) v j owner
      linarith
    · have amount := mul_le_mul_of_nonneg_right ec rp.le
      linarith
  have motion := NativeAssignedMountedTerminals.same q (NativeRadialCompiler.parameters q.addresses.size) D δ seed inside dp (NativeAssignedCalibratedJobs.guard_ok q.addresses.size) η ep a b listed matchRole slot
  change test (max (micro q) (2*η*rad)) (((NativeAssignedQuotedConfiguration.configuration q (NativeRadialCompiler.parameters q.addresses.size) D δ seed inside dp (NativeAssignedCalibratedJobs.guard_ok q.addresses.size) η (NativeMemoryRegistration.micro q) (NativeMemoryRegistration.micro_positive q)).family.clock) a) (((NativeAssignedQuotedConfiguration.configuration q (NativeRadialCompiler.parameters q.addresses.size) D δ seed inside dp (NativeAssignedCalibratedJobs.guard_ok q.addresses.size) η (NativeMemoryRegistration.micro q) (NativeMemoryRegistration.micro_positive q)).family.clock) b)=true at motion
  have paid := NativeMemoryShort.monotone
    ((NativeMemoryRegistration.micro_positive q).le.trans (le_max_left (micro q) (2*η*rad)))
    fee _ _ motion
  apply NativePreparedQuotedGate.admits_at q (NativeRadialCompiler.parameters q.addresses.size) D (NativeAssignedQuotedConfiguration.configuration q (NativeRadialCompiler.parameters q.addresses.size) D δ seed inside dp (NativeAssignedCalibratedJobs.guard_ok q.addresses.size) η (NativeMemoryRegistration.micro q) (NativeMemoryRegistration.micro_positive q)) routing compare seen a (label q v) (2*rad/65536) (by positivity) root paid
  have upper := NativePreparedQuotedGate.lower q (NativeRadialCompiler.parameters q.addresses.size) D (NativeAssignedQuotedConfiguration.configuration q (NativeRadialCompiler.parameters q.addresses.size) D δ seed inside dp (NativeAssignedCalibratedJobs.guard_ok q.addresses.size) η (NativeMemoryRegistration.micro q) (NativeMemoryRegistration.micro_positive q)) routing compare _ seen
  have caps := NativeBaseHigh.paper_caps q v j owner
  have relation := (NativeSoftBudgets.high_iff (NativeGroupedSolve.geometry q (NativeRadialCompiler.parameters q.addresses.size)) (label q) v).mp high
  change (label q v:ℝ)+rad/64<(label q (NativeSoftDemand.Host (NativeGroupedSolve.geometry q (NativeRadialCompiler.parameters q.addresses.size)) v):ℝ) at relation
  have key := PhysicalPrices.high_gate (b:=(((NativeRoles.table (NativeGroupedSolve.geometry q (NativeRadialCompiler.parameters q.addresses.size)))).get v).envelope.b.eval) (m:=bottom (NativeBodyMemory.fromGeometry (NativeGroupedSolve.geometry q (NativeRadialCompiler.parameters q.addresses.size))) a) rp relation
    (by simpa only [radius] using caps.beta) caps.passive (by simpa only [radius] using caps.active)
  rcases roles with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · change ((NativeRoles.baselines (NativeGroupedSolve.geometry q (NativeRadialCompiler.parameters q.addresses.size)) (label q) (metric q))).baseline (⟨v,.sentinel⟩ : Address q.addresses.size).index.val≤_ at upper
    rw [model_j] at upper
    change passive _ _ _ _+_≤_
    rw [radius]
    exact key.1.trans upper
  · change ((NativeRoles.baselines (NativeGroupedSolve.geometry q (NativeRadialCompiler.parameters q.addresses.size)) (label q) (metric q))).baseline (⟨v,.early⟩ : Address q.addresses.size).index.val≤_ at upper
    rw [model_e] at upper
    change passive _ _ _ _+_≤_
    rw [radius]
    exact key.2.trans upper

include routing compare in
theorem late (ep : 0≤η) (v : Fin q.addresses.size) (j : Fin ((NativeGroupedSolve.geometry q (NativeRadialCompiler.parameters q.addresses.size))).bodyCount) (owner : ((NativeGroupedSolve.geometry q (NativeRadialCompiler.parameters q.addresses.size))).owner.get v=some j)
    (u z : Fin (2*capacity q D)) (slot : NativeMemoryCopies.old u=NativeMemoryCopies.old z)
    (listed : handle q D v .lateClone u∈roster q (NativeRadialCompiler.parameters q.addresses.size) D) (active : handle q D v .late z∈roster q (NativeRadialCompiler.parameters q.addresses.size) D)
    (seen : Seen q (NativeRadialCompiler.parameters q.addresses.size) D (NativeAssignedQuotedConfiguration.configuration q (NativeRadialCompiler.parameters q.addresses.size) D δ seed inside dp (NativeAssignedCalibratedJobs.guard_ok q.addresses.size) η (NativeMemoryRegistration.micro q) (NativeMemoryRegistration.micro_positive q)) routing compare (handle q D v .late z)) :
    admits seen.root.job.original.location seen.sample (handle q D v .lateClone u) (label q v) := by
  let a := handle q D v .lateClone u
  let b := handle q D v .late z
  have root := congrArg OrderedCuts.Location.tree (NativeAssignedMountedTerminals.old_base q (NativeRadialCompiler.parameters q.addresses.size) D δ seed inside dp (NativeAssignedCalibratedJobs.guard_ok q.addresses.size) a b rfl slot)
  have paid := NativeAssignedMountedTerminals.late q (NativeRadialCompiler.parameters q.addresses.size) D δ seed inside dp (NativeAssignedCalibratedJobs.guard_ok q.addresses.size) η ep a b listed active rfl rfl rfl slot j
    (by change (((NativeRoles.table (NativeGroupedSolve.geometry q (NativeRadialCompiler.parameters q.addresses.size)))).get v).body=some j; simpa only [NativeRoles.table_read] using owner)
  apply NativePreparedQuotedGate.admits_at q (NativeRadialCompiler.parameters q.addresses.size) D (NativeAssignedQuotedConfiguration.configuration q (NativeRadialCompiler.parameters q.addresses.size) D δ seed inside dp (NativeAssignedCalibratedJobs.guard_ok q.addresses.size) η (NativeMemoryRegistration.micro q) (NativeMemoryRegistration.micro_positive q)) routing compare seen a (label q v) 0 le_rfl root paid
  have lower := NativePreparedQuotedGate.lower q (NativeRadialCompiler.parameters q.addresses.size) D (NativeAssignedQuotedConfiguration.configuration q (NativeRadialCompiler.parameters q.addresses.size) D δ seed inside dp (NativeAssignedCalibratedJobs.guard_ok q.addresses.size) η (NativeMemoryRegistration.micro q) (NativeMemoryRegistration.micro_positive q)) routing compare b seen
  change ((NativeRoles.baselines (NativeGroupedSolve.geometry q (NativeRadialCompiler.parameters q.addresses.size)) (label q) (metric q))).baseline (⟨v,.late⟩ : Address q.addresses.size).index.val≤_ at lower
  rw [model_h] at lower
  apply le_trans _ lower
  have caps := (NativeBaseHigh.paper_caps q v j owner).passive
  let data := ((NativeRoles.table (NativeGroupedSolve.geometry q (NativeRadialCompiler.parameters q.addresses.size)))).get v
  have arm := (NativeRoles.host_sound (NativeGroupedSolve.geometry q (NativeRadialCompiler.parameters q.addresses.size)) v).2
  have tight := (metric q v).2 _ ((metric q (NativeSoftDemand.Host (NativeGroupedSolve.geometry q (NativeRadialCompiler.parameters q.addresses.size)) v)).1.append arm)
  have payment : (label q v:ℝ)≤(label q (NativeSoftDemand.Host (NativeGroupedSolve.geometry q (NativeRadialCompiler.parameters q.addresses.size)) v):ℝ)+(data.radius:ℝ) := by exact_mod_cast tight
  have debt := PhysicalPrices.debt_nonneg (bottom (NativeBodyMemory.fromGeometry (NativeGroupedSolve.geometry q (NativeRadialCompiler.parameters q.addresses.size))) a) (data.radius:ℝ)
  have positive := NativeDelays.cached_beta_nonneg (NativeGroupedSolve.geometry q (NativeRadialCompiler.parameters q.addresses.size)) v
  change (label q v:ℝ)-(data.radius:ℝ)+data.envelope.a.eval/4-PhysicalPrices.debt (bottom (NativeBodyMemory.fromGeometry (NativeGroupedSolve.geometry q (NativeRadialCompiler.parameters q.addresses.size))) a) (data.radius:ℝ)+0≤
    (label q (NativeSoftDemand.Host (NativeGroupedSolve.geometry q (NativeRadialCompiler.parameters q.addresses.size)) v):ℝ)+16*data.envelope.beta
  change data.envelope.a.eval≤data.envelope.beta at caps
  change 0≤data.envelope.beta at positive
  linarith only [payment,debt,caps,positive]


end UndirectedSSSP.NativeAssignedMountedGateReceipts
