import NativeQuotedRouting
import NativeScopedGraftOwner
import NativeQuotedGraftGateReceipts
import NativeQuotedGraftEntryPayment
import NativeGraftRetired
/-! Correctness with independently prepared certified root itineraries.

 An exterior bank write and a logical tight suffix specify the bank entry
retired at its terminal callback. The actual program determines the intermediate
physical lanes and proves every predecessor cut on the way to this observation. -/
noncomputable section
set_option maxHeartbeats 2400000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeQuotedGraftRetired
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (geometry)
open NativeGraftPassivePrices (delta epsilon positive)
open NativeGraftPassivePaths (Witness Offered)
open NativeBodyPaths (Leg Seed)
open NativeRoles (Address Role)
open NativeMemoryJobs (Handle capacity roster)
open NativeCopiedBoundary (label)
open NativeQuotedObservations (Seen)
open NativeCopiedReceipts (compiled)

open NativeMemoryProgram (program)
open RawRetirement (Protected)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (limit : NativeGraftWords.ServiceForest)
local notation "N" => q.addresses.size
local notation "P" => NativeRadialCompiler.parameters N
local notation "G" => geometry q P
local notation "T" => NativeRoles.table G
local notation "D" => NativeGraftWords.forest q limit delta positive
variable (routing : NativeQuotedRouting.Family q (NativeRadialCompiler.parameters q.addresses.size)
  (NativeGraftWords.forest q limit delta positive) delta epsilon 0)
local notation "K" => capacity q D
local notation "L" => program q P D delta epsilon 0
local notation "copy" => NativeGraftGateReceipts.handle q limit

variable (compare : DecidableLE ℝ)
local notation "O" => Seen q P D delta epsilon 0 routing compare
theorem actual {pick : Address N→Fin K} (offered : Offered q limit pick)
    {start : Fin N} {donor : Handle q D} (writer : O donor) (ticket : Handle q D)
    (witness : Witness q limit pick ⟨start,.entry⟩ ticket) (entry : ticket∈(compiled L).tickets)
    (written : DirectReceipts.Written (compiled L) writer.record ticket .receipt (label q ticket.site))
    (payment : NativeQuotedCompleted.Paid q P D delta epsilon 0 routing compare writer ticket) (j : Fin (G).bodyCount)
    (v : Fin N) (owned : (G).owner.get v=some j) (c r : Role)
    (walk : Protected (Seed start) (Leg G j) ⟨v,c⟩) (z : Fin (2*K))
    (chosen : NativeMemoryCopies.old z=pick (NativeOldRegistration.base ⟨v,c⟩))
    (role : ((c=.receipt ∧ r=.sentinel ∨ c=.earlyClone ∧ r=.early) ∧
      (NativeSoftBudgets.classifier G (label q)).low v=false) ∨ c=.lateClone ∧ r=.late)
    (seen : O (copy v r z)) (active : copy v r z∈roster q P D) :
    ∃ u : Fin (2*K),NativeMemoryCopies.old u=NativeMemoryCopies.old z ∧ Witness q limit pick ⟨v,c⟩ (copy v c u) ∧
      copy v c u∈roster q P D ∧ seen.record.2.bank.done (copy v c u)=some (label q v) := by
  obtain ⟨b,valid,chain⟩ := NativeGraftPassivePaths.lift q limit offered witness walk
  obtain ⟨address,u⟩ := b
  obtain rfl : address=⟨v,c⟩ := valid.role
  have slot : NativeMemoryCopies.old u=NativeMemoryCopies.old z := valid.slot.trans chosen.symm
  let selection := NativeMemoryPassiveSelection.closure q P D delta epsilon 0 ticket entry
  have path : Protected selection.seed selection.leg (copy v c u) := chain
  have listed := (NativeGraftRetired.roster_iff q limit _).mpr (selection.covered _ path)
  refine ⟨u,slot,valid,listed,?_⟩
  have finished := NativeQuotedCompleted.completed q P D delta epsilon 0 routing compare delta.coe_nonneg (by norm_num [delta])
    (by norm_num [epsilon]) (by norm_num [epsilon,delta]) (by norm_num [NativeRadialCompiler.parameters])
    (NativeGraftWords.all_shapes q limit delta positive) writer ticket entry
    written payment j (by rw [show ticket.site=start from congrArg Address.site witness.role];exact NativeScopedGraftOwner.start q j walk owned)
    seen.root seen.opened seen.sample seen.archived (by rw [seen.handle];exact owned)
  apply finished.2 _ path
  rcases role with ⟨modes,high⟩ | ⟨rfl,rfl⟩
  · exact NativeQuotedGraftGateReceipts.high q limit routing compare v j owned high c r modes u z slot listed seen
  · exact NativeQuotedGraftGateReceipts.late q limit routing compare v j owned u z slot listed active seen

end UndirectedSSSP.NativeQuotedGraftRetired
