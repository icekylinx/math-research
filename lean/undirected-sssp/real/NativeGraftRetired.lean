import NativeGraftPassivePaths
import NativeMemoryFirstPayment

/-! An exterior bank write and a logical tight suffix specify the bank entry
retired at its terminal callback. The actual program determines the intermediate
physical lanes and proves every predecessor cut on the way to this observation. -/
noncomputable section
set_option maxHeartbeats 2400000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeGraftRetired
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (geometry)
open NativeGraftPassivePrices (delta epsilon positive)
open NativeGraftPassivePaths (Witness Offered)
open NativeBodyPaths (Leg Seed)
open NativeRoles (Address Role)
open NativeMemoryJobs (Handle capacity roster)
open NativeCopiedBoundary (label)
open NativeCopiedAdmission (Seen)
open NativeCopiedReceipts (compiled)
open NativeCopiedFirstWriters (Payment)
open NativeMemoryProgram (program)
open RawRetirement (Protected)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (limit : NativeGraftWords.ServiceForest)
local notation "N" => q.addresses.size
local notation "P" => NativeRadialCompiler.parameters N
local notation "G" => geometry q P
local notation "T" => NativeRoles.table G
local notation "D" => NativeGraftWords.forest q limit delta positive
local notation "K" => capacity q D
local notation "L" => program q P D delta epsilon 0
local notation "copy" => NativeGraftGateReceipts.handle q limit

theorem roster_iff (a : Handle q D) : a∈roster q P D ↔ a∈(compiled L).tickets := by
  rw [NativeMemoryJobs.roster_exact]
  change _ ↔ a∈NativeCopiedRows.roster T (L).placement
  simp only [NativeCopiedRows.roster,List.mem_filter,List.mem_flatMap,List.mem_map,List.mem_finRange,true_and]
  constructor
  · rintro ⟨declared,used⟩
    exact ⟨⟨a.role,declared,a.slot,by cases a; rfl⟩,used⟩
  · rintro ⟨⟨_,declared,_,rfl⟩,used⟩
    exact ⟨declared,used⟩

theorem actual {pick : Address N→Fin K} (offered : Offered q limit pick)
    {start : Fin N} {donor : Handle q D} (writer : Seen L donor) (ticket : Handle q D)
    (witness : Witness q limit pick ⟨start,.entry⟩ ticket) (entry : ticket∈(compiled L).tickets)
    (written : DirectReceipts.Written (compiled L) writer.record ticket .receipt (label q ticket.site))
    (payment : Payment writer ticket) (j : Fin (G).bodyCount)
    (v : Fin N) (owned : (G).owner.get v=some j) (c r : Role)
    (walk : Protected (Seed start) (Leg G j) ⟨v,c⟩) (z : Fin (2*K))
    (chosen : NativeMemoryCopies.old z=pick (NativeOldRegistration.base ⟨v,c⟩))
    (role : ((c=.receipt ∧ r=.sentinel ∨ c=.earlyClone ∧ r=.early) ∧
      (NativeSoftBudgets.classifier G (label q)).low v=false) ∨ c=.lateClone ∧ r=.late)
    (seen : Seen L (copy v r z)) (active : copy v r z∈roster q P D) :
    ∃ u : Fin (2*K),NativeMemoryCopies.old u=NativeMemoryCopies.old z ∧
      seen.record.2.bank.done (copy v c u)=some (label q v) := by
  obtain ⟨b,valid,chain⟩ := NativeGraftPassivePaths.lift q limit offered witness walk
  obtain ⟨address,u⟩ := b
  obtain rfl : address=⟨v,c⟩ := valid.role
  have slot : NativeMemoryCopies.old u=NativeMemoryCopies.old z := valid.slot.trans chosen.symm
  refine ⟨u,slot,?_⟩
  let selection := NativeMemoryPassiveSelection.closure q P D delta epsilon 0 ticket entry
  have path : Protected selection.seed selection.leg (copy v c u) := chain
  have listed := (roster_iff q limit _).mpr (selection.covered _ path)
  have finished := NativeMemoryPassiveClosure.completed q P D delta epsilon 0 delta.coe_nonneg (by norm_num [delta])
    (by norm_num [epsilon]) (by norm_num [epsilon,delta]) (by norm_num [NativeRadialCompiler.parameters])
    (NativeGraftWords.all_shapes q limit delta positive) writer ticket entry
    written payment seen.root seen.opened seen.sample seen.archived
  apply finished.2 _ path
  rcases role with ⟨modes,high⟩ | ⟨rfl,rfl⟩
  · exact NativeGraftGateReceipts.high q limit v j owned high c r modes u z slot listed seen
  · exact NativeGraftGateReceipts.late q limit v j owned u z slot listed active seen

end UndirectedSSSP.NativeGraftRetired
