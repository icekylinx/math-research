import NativeQuotedRouting
import NativeQuotedGraftGate
import NativeGraftGateReceipts
import NativeBaseHigh
import NativeMemoryUnit

/-! Correctness with independently prepared certified root itineraries.

 A high sentinel or frozen early terminal admits its native-base virtual
ticket at the true site distance. A real late terminal admits its matching
clone under either host classification, at its actual calibrated callback. -/
noncomputable section
set_option maxHeartbeats 2200000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeQuotedGraftGateReceipts
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (geometry)
open NativeGraftPassivePrices (delta epsilon positive)
open NativeCopiedBoundary (label metric)
open NativeMemoryJobs (Forest Handle capacity roster start)
open NativeMemoryProgram (program)
open NativeQuotedObservations (Seen)
open NativePassiveReceipts (admits)
open NativeOldRegistration (test base)
open NativeMemoryRegistration (micro)
open NativeMemoryCopies (bottom)
open NativeRoles (Role Address)
open NativeCopiedRows (Copy)
open PhysicalPrices (passive)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (limit : NativeGraftWords.ServiceForest)
local notation "P" => NativeRadialCompiler.parameters q.addresses.size
local notation "G" => geometry q P
local notation "T" => NativeRoles.table G
local notation "M" => NativeBodyMemory.fromGeometry G
local notation "D" => NativeGraftWords.forest q limit delta positive
variable (routing : NativeQuotedRouting.Family q (NativeRadialCompiler.parameters q.addresses.size)
  (NativeGraftWords.forest q limit delta positive) delta epsilon 0)
local notation "L" => program q P D delta epsilon 0
local notation "point" => NativeMemoryJobs.clock q P D delta epsilon (micro q)
local notation "model" => NativeRoles.baselines G (label q) (metric q)

abbrev handle (v : Fin q.addresses.size) (r : Role) (i : Fin (2*capacity q D)) : Handle q D := ⟨⟨v,r⟩,i⟩

private theorem model_j (v : Fin q.addresses.size) :
    (model).baseline (⟨v,.sentinel⟩ : Address q.addresses.size).index.val=
      (label q (NativeSoftDemand.Host G v):ℝ)-((T).get v).envelope.b.eval := by
  simp only [RoleBaselines.Model.baseline,NativeRoles.baselines,NativeRoles.Address.decode_index]
  rfl
private theorem model_e (v : Fin q.addresses.size) :
    (model).baseline (⟨v,.early⟩ : Address q.addresses.size).index.val=
      (label q (NativeSoftDemand.Host G v):ℝ)-16*((T).get v).envelope.beta := by
  simp only [RoleBaselines.Model.baseline,NativeRoles.baselines,NativeRoles.Address.decode_index]
  rfl
private theorem model_h (v : Fin q.addresses.size) :
    (model).baseline (⟨v,.late⟩ : Address q.addresses.size).index.val=
      (label q (NativeSoftDemand.Host G v):ℝ)+16*((T).get v).envelope.beta := by
  simp only [RoleBaselines.Model.baseline,NativeRoles.baselines,NativeRoles.Address.decode_index]
  rfl

variable (compare : DecidableLE ℝ)

theorem high (v : Fin q.addresses.size) (j : Fin (G).bodyCount) (owner : (G).owner.get v=some j)
    (high : (NativeSoftBudgets.classifier G (label q)).low v=false) (c r : Role)
    (roles : (c=.receipt ∧ r=.sentinel) ∨ (c=.earlyClone ∧ r=.early))
    (u z : Fin (2*capacity q D)) (slot : NativeMemoryCopies.old u=NativeMemoryCopies.old z)
    (listed : handle q limit v c u∈roster q P D) (seen : Seen q P D delta epsilon 0 routing compare (handle q limit v r z)) :
    admits seen.root.job.original.location seen.sample (handle q limit v c u) (label q v) := by
  let a := handle q limit v c u
  let b := handle q limit v r z
  let rad := NativeBodyMemory.radius G v
  have matchRole : base a.role=base b.role := by rcases roles with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
  have root := congrArg OrderedCuts.Location.tree (NativeMemoryTerminalBanks.old_base q P D delta a b matchRole slot)
  have radius : (((T).get v).radius:ℝ)=rad := by rw [NativeRoles.table_read]; rfl
  have rp : 0<rad := NativeMemoryRegistration.soft q P v j owner
  have fee : max (micro q) (2*epsilon*rad)=2*rad/65536 := by
    have tiny : micro q≤rad/1048576 := NativeMemoryUnit.soft q P v j owner
    rw [max_eq_right (by unfold epsilon; linarith)]
    unfold epsilon
    ring
  have paid := NativeMemorySameBase.actual q P D delta epsilon (by norm_num [epsilon]) a b listed matchRole slot
  change test (max (micro q) (2*epsilon*rad)) (point a) (point b)=true at paid
  rw [fee] at paid
  apply NativeQuotedGraftGate.admits_at q P D delta epsilon 0 routing compare seen a (label q v) (2*rad/65536) (by positivity) root paid
  have upper := NativeQuotedGraftGate.lower q P D delta epsilon 0 routing compare _ seen
  have caps := NativeBaseHigh.paper_caps q v j owner
  have relation := (NativeSoftBudgets.high_iff G (label q) v).mp high
  change (label q v:ℝ)+rad/64<(label q (NativeSoftDemand.Host G v):ℝ) at relation
  have key := PhysicalPrices.high_gate (b:=((T).get v).envelope.b.eval) (m:=bottom M a) rp relation
    (by simpa only [radius] using caps.beta) caps.passive (by simpa only [radius] using caps.active)
  rcases roles with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · change (model).baseline (⟨v,.sentinel⟩ : Address q.addresses.size).index.val≤_ at upper
    rw [model_j] at upper
    change passive _ _ _ _+_≤_
    rw [radius]
    exact key.1.trans upper
  · change (model).baseline (⟨v,.early⟩ : Address q.addresses.size).index.val≤_ at upper
    rw [model_e] at upper
    change passive _ _ _ _+_≤_
    rw [radius]
    exact key.2.trans upper

theorem late (v : Fin q.addresses.size) (j : Fin (G).bodyCount) (owner : (G).owner.get v=some j)
    (u z : Fin (2*capacity q D)) (slot : NativeMemoryCopies.old u=NativeMemoryCopies.old z)
    (listed : handle q limit v .lateClone u∈roster q P D) (active : handle q limit v .late z∈roster q P D)
    (seen : Seen q P D delta epsilon 0 routing compare (handle q limit v .late z)) :
    admits seen.root.job.original.location seen.sample (handle q limit v .lateClone u) (label q v) := by
  let a := handle q limit v .lateClone u
  let b := handle q limit v .late z
  have root := congrArg OrderedCuts.Location.tree (NativeMemoryTerminalBanks.old_base q P D delta a b rfl slot)
  have paid := NativeMemoryTerminalBanks.late q P D delta epsilon (by norm_num [epsilon]) a b listed active rfl rfl rfl slot j
    (by change ((T).get v).body=some j; simpa only [NativeRoles.table_read] using owner)
  apply NativeQuotedGraftGate.admits_at q P D delta epsilon 0 routing compare seen a (label q v) 0 le_rfl root paid
  have lower := NativeQuotedGraftGate.lower q P D delta epsilon 0 routing compare b seen
  change (model).baseline (⟨v,.late⟩ : Address q.addresses.size).index.val≤_ at lower
  rw [model_h] at lower
  apply le_trans _ lower
  have caps := (NativeBaseHigh.paper_caps q v j owner).passive
  let data := (T).get v
  have arm := (NativeRoles.host_sound G v).2
  have tight := (metric q v).2 _ ((metric q (NativeSoftDemand.Host G v)).1.append arm)
  have payment : (label q v:ℝ)≤(label q (NativeSoftDemand.Host G v):ℝ)+(data.radius:ℝ) := by exact_mod_cast tight
  have debt := PhysicalPrices.debt_nonneg (bottom M a) (data.radius:ℝ)
  have positive := NativeDelays.cached_beta_nonneg G v
  change (label q v:ℝ)-(data.radius:ℝ)+data.envelope.a.eval/4-PhysicalPrices.debt (bottom M a) (data.radius:ℝ)+0≤
    (label q (NativeSoftDemand.Host G v):ℝ)+16*data.envelope.beta
  change data.envelope.a.eval≤data.envelope.beta at caps
  change 0≤data.envelope.beta at positive
  linarith only [payment,debt,caps,positive]

end UndirectedSSSP.NativeQuotedGraftGateReceipts
