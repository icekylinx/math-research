import NativeAssignedGraftPassivePaths
import NativeAssignedGraftEntryPayment
import NativeAssignedMountedGateReceipts
import NativeScopedGraftOwner

/-! A genuine paid entry and a tight logical body walk determine a
retired virtual ticket at the actual configured high or late callback.
The entire predecessor chain uses the assigned/promoted row book. -/
noncomputable section
set_option maxHeartbeats 3600000
set_option Elab.async false
set_option quotPrecheck false
namespace UndirectedSSSP.NativeAssignedGraftRetired
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (geometry)
open NativeGraftPassivePrices (delta epsilon positive)
open NativeGraftPassivePaths (Witness)
open NativeAssignedGraftChoice (Chosen)
open NativeBodyPaths (Leg Seed)
open NativeRoles (Address Role)
open NativeMemoryJobs (Handle capacity roster)
open NativeCopiedBoundary (label)
open NativePreparedQuotedObservations (Seen)
open NativeCopiedReceipts (compiled)

open RawRetirement (Protected)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (limit : Nat)
local notation "N" => q.addresses.size
local notation "P" => NativeRadialCompiler.parameters N
local notation "G" => geometry q P
local notation "T" => NativeRoles.table G
local notation "D" => NativeAssignedGraftChoice.forest q limit
local notation "cfg" => NativeAssignedGraftChoice.configuration q limit
local notation "inside" => NativeAssignedMountedRows.mounted_root (NativeMemoryGraft.prices q delta) (NativeGraftedClocks.run q limit delta) positive
local notation "guard" => NativeAssignedCalibratedJobs.guard_ok N
variable (routing : NativeAssignedGraftChoice.Routing q limit)
local notation "K" => capacity q D
local notation "L" => NativeAssignedGraftChoice.layout q limit
local notation "copy" => NativeAssignedMountedGateReceipts.handle q D

variable (compare : DecidableLE ℝ)
local notation "O" => Seen q P D (cfg) routing compare
theorem actual {pick : Address N→Fin K} (offered : Chosen q limit pick)
    {start : Fin N} {donor : Handle q D} (writer : O donor) (ticket : Handle q D)
    (witness : Witness q (.mounted limit) pick ⟨start,.entry⟩ ticket) (entry : ticket∈(compiled L).tickets)
    (written : DirectReceipts.Written (compiled L) writer.record ticket .receipt (label q ticket.site))
    (payment : NativePreparedQuotedFirstReceipt.Paid q P D (cfg) routing compare writer ticket) (j : Fin (G).bodyCount)
    (v : Fin N) (owned : (G).owner.get v=some j) (c r : Role)
    (walk : Protected (Seed start) (Leg G j) ⟨v,c⟩) (z : Fin (2*K))
    (chosen : NativeMemoryCopies.old z=pick (NativeOldRegistration.base ⟨v,c⟩))
    (role : ((c=.receipt ∧ r=.sentinel ∨ c=.earlyClone ∧ r=.early) ∧
      (NativeSoftBudgets.classifier G (label q)).low v=false) ∨ c=.lateClone ∧ r=.late)
    (seen : O (copy v r z)) (active : copy v r z∈roster q P D) :
    ∃ u : Fin (2*K),NativeMemoryCopies.old u=NativeMemoryCopies.old z ∧ Witness q (.mounted limit) pick ⟨v,c⟩ (copy v c u) ∧
      copy v c u∈roster q P D ∧ seen.record.2.bank.done (copy v c u)=some (label q v) := by
  obtain ⟨b,valid,chain⟩ := NativeAssignedGraftPassivePaths.lift q limit offered witness walk
  obtain ⟨address,u⟩ := b
  obtain rfl : address=⟨v,c⟩ := valid.role
  have slot : NativeMemoryCopies.old u=NativeMemoryCopies.old z := valid.slot.trans chosen.symm
  let selection := NativePreparedQuotedSelection.closure q P D (cfg) ticket entry
  have path : Protected selection.seed selection.leg (copy v c u) := chain
  have listed := (NativeAssignedGraftPassivePaths.roster_iff q limit _).mpr (selection.covered _ path)
  refine ⟨u,slot,valid,listed,?_⟩
  have finished := NativeAssignedMountedPassivePayments.completed q P D delta 0 (inside) delta.coe_nonneg (guard) epsilon routing compare
    (by norm_num [delta]) (by norm_num [epsilon]) (by norm_num [epsilon,delta]) writer ticket entry
    written payment j (by rw [show ticket.site=start from congrArg Address.site witness.role];exact NativeScopedGraftOwner.start q j walk owned)
    seen.root seen.opened seen.sample seen.archived (by rw [seen.handle];exact owned)
  apply finished.2 _ path
  rcases role with ⟨modes,high⟩ | ⟨rfl,rfl⟩
  · exact NativeAssignedMountedGateReceipts.high q D delta 0 (inside) delta.coe_nonneg epsilon routing compare
      (by norm_num [epsilon]) (by norm_num [epsilon]) v j owned high c r modes u z slot listed seen
  · exact NativeAssignedMountedGateReceipts.late q D delta 0 (inside) delta.coe_nonneg epsilon routing compare
      (by norm_num [epsilon]) v j owned u z slot listed active seen

end UndirectedSSSP.NativeAssignedGraftRetired
