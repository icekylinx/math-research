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
namespace UndirectedSSSP.NativeQuotedGraftSoftFloors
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
    (hi : (NativeSoftBudgets.classifier G (label q)).low v=false) (r : Role) (mode : r=.sentinel ∨ r=.early ∨ r=.late)
    (a : Handle q D) (role : a.role=⟨v,r⟩) (x : Seen q P D delta epsilon 0 routing compare a) :
    (label q v:ℝ)≤x.record.1.key := by
  have low := NativeQuotedGraftGate.lower q P D delta epsilon 0 routing compare a x
  rw [role] at low
  have host := (NativeSoftBudgets.high_iff G (label q) v).mp hi
  have caps := NativeBaseHigh.paper_caps q v j owner
  have rad : (((T).get v).radius:ℝ)=NativeBodyMemory.radius G v := by rw [NativeRoles.table_read];rfl
  have beta := caps.beta
  have B := caps.active
  have pos := NativeDelays.cached_beta_nonneg G v
  rw [rad] at beta B
  change (label q v:ℝ)+NativeBodyMemory.radius G v/64<(label q (NativeSoftDemand.Host G v):ℝ) at host
  change ((T).get v).envelope.beta≤2*NativeBodyMemory.radius G v/1048576 at beta
  change ((T).get v).envelope.b.eval≤16*NativeBodyMemory.radius G v/1048576 at B
  have rn : 0≤NativeBodyMemory.radius G v := NNReal.coe_nonneg _
  rcases mode with rfl|rfl|rfl
  · rw [model_j] at low;linarith only [host,low,B,rn]
  · rw [model_e] at low;linarith only [host,low,beta,rn]
  · rw [model_h] at low;linarith only [host,low,pos,rn]

theorem late (v : Fin q.addresses.size) (a : Handle q D) (role : a.role=⟨v,.late⟩)
    (x : Seen q P D delta epsilon 0 routing compare a) :
    (label q v:ℝ)-((T).get v).radius+16*((T).get v).envelope.beta≤x.record.1.key := by
  have low := NativeQuotedGraftGate.lower q P D delta epsilon 0 routing compare a x
  rw [role,model_h] at low
  have arm := (NativeRoles.host_sound G v).2
  have tight := (metric q v).2 _ ((metric q (NativeSoftDemand.Host G v)).1.append arm)
  have cost : (label q v:ℝ)≤(label q (NativeSoftDemand.Host G v):ℝ)+((T).get v).radius := by exact_mod_cast tight
  linarith only [cost,low]

end UndirectedSSSP.NativeQuotedGraftSoftFloors
