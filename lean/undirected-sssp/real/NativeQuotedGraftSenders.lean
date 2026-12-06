import NativeQuotedRouting
import NativeQuotedGraftHardArrival
import NativeQuotedGraftRetired
/-! Correctness with independently prepared certified root itineraries.

 A hard receiver reached from any legal exterior writer gets the exact
direct physical distance and fires at that distance. This permits
arbitrary soft-to-hard and repeated-body returns, with independent old
donor and launch lanes on the actual calibrated physical forest. -/
noncomputable section
set_option maxHeartbeats 3300000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeQuotedGraftSenders
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (geometry)
open NativeMemoryJobs (Handle capacity roster)
open NativeCopiedRows (Copy)
open NativeCopiedBoundary (label)
open NativeMemoryProgram (program)
open NativeQuotedObservations (Seen)
open NativeGraftHardArrival (PhysicalSender nonnegative)
open NativeCopiedReceipts (compiled Callback)
open NativeMemoryOperating (currentRow pointer)
open NativeGraftPassivePrices (delta epsilon positive)
open NativeGraftLowClocks (Chosen actual)
open NativeGraftExteriorFees (Mode Donor Moved)
open NativeOldRegistration (base test)
open NativeRoles (Address Role)
open NativeFiberSelectedPaths (active path)
open NativeMemoryCopies (old)
open OriginalOutput (Incident)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (limit : NativeGraftWords.ServiceForest)
local notation "N" => q.addresses.size
local notation "P" => NativeRadialCompiler.parameters N
local notation "G" => geometry q P
local notation "T" => NativeRoles.table G
local notation "E" => HardeningPipeline.edges q.numerical
local notation "D" => NativeGraftWords.forest q limit delta positive
variable (routing : NativeQuotedRouting.Family q (NativeRadialCompiler.parameters q.addresses.size)
  (NativeGraftWords.forest q limit delta positive) delta epsilon 0)
local notation "K" => capacity q D
local notation "L" => program q P D delta epsilon 0
local notation "F" => NativeMarkedFiberJobs.table (D).count (D).names (D).fallback
local notation "clock" => NativeMemoryJobs.clock q P D delta epsilon (NativeMemoryRegistration.micro q)
local notation "kept" => NativeCopiedRows.register (NativeRoles.operations E T (P).guard) (L).placement (L).permits

open NativeQuotedGraftHardArrival (Sender)
variable (compare : DecidableLE ℝ)
local notation "O" => Seen q P D delta epsilon 0 routing compare
open NativeGraftPassivePaths (Witness)
open NativeQuotedGraftEntryPayment (Received)
open NativeBodyPaths (Seed Leg)
open RawRetirement (Protected)

theorem listed {pick : Address N→Fin K} (choose : Chosen q limit pick) (ad : Address N) (real : NativeBaseJobs.real T ad=true) :
    actual q limit pick ad∈roster q P D := (NativeMemoryJobs.roster_exact q P D _).mpr
  ⟨(NativeRoles.ticket_iff ..).mpr (List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp real).2),NativeGraftLowClocks.live q limit choose _⟩

def direct {pick : Address N→Fin K} (choose : Chosen q limit pick) (u : Fin N) (r : Role) (mode : Mode)
    (origin : Donor mode r) (real : NativeBaseJobs.real T ⟨u,r⟩=true) (fixed : base ⟨u,r⟩=⟨u,r⟩)
    (soft : mode≠.hard→((T).get u).hard=false) (hard : mode=.hard→((T).get u).hard=true)
    (event : O (actual q limit pick ⟨u,r⟩)) (raw : event.record.2.direct (actual q limit pick ⟨u,r⟩)=some (label q u)) :
    Sender q limit routing compare pick u ⟨r,.direct ⟨u,r⟩⟩ where
  mode := mode
  originRole := origin
  ticket := actual q limit pick ⟨u,r⟩
  handle := actual q limit pick ⟨u,r⟩
  seen := event
  token := rfl
  named := fixed.symm
  issued := NativeMemoryCopies.old_pack ..
  launch := NativeMemoryCopies.old_pack ..
  live := NativeGraftLowClocks.live q limit choose _
  roster := listed q limit choose _ real
  path := by rw [fixed];exact NativeFiberSelectedPaths.real q P F delta ⟨u,r⟩ real
  used := .inl ⟨rfl,rfl,raw⟩
  soft := soft
  hard := hard

def clone {pick : Address N→Fin K} (choose : Chosen q limit pick) (u : Fin N) (r c : Role) (mode : Mode)
    (origin : Donor mode c) (real : NativeBaseJobs.real T ⟨u,r⟩=true)
    (fixed : base ⟨u,r⟩=⟨u,r⟩) (matchRole : base ⟨u,c⟩=⟨u,r⟩)
    (soft : mode≠.hard→((T).get u).hard=false) (hard : mode=.hard→((T).get u).hard=true)
    (event : O (actual q limit pick ⟨u,r⟩)) (t : Handle q D) (witness : Witness q limit pick ⟨u,c⟩ t)
    (has : t∈roster q P D) (raw : event.record.2.bank.done t=some (label q u)) :
    Sender q limit routing compare pick u ⟨c,.terminal ⟨u,r⟩⟩ where
  mode := mode
  originRole := origin
  ticket := t
  handle := actual q limit pick ⟨u,r⟩
  seen := event
  token := witness.role
  named := matchRole.symm
  issued := witness.slot
  launch := (NativeMemoryCopies.old_pack ..).trans (congrArg pick (fixed.trans matchRole.symm))
  live := ((NativeMemoryJobs.roster_exact q P D t).mp has).2
  roster := listed q limit choose _ real
  path := witness.reached
  used := .inr ⟨rfl,raw⟩
  soft := soft
  hard := hard

theorem retired {pick : Address N→Fin K} (choose : Chosen q limit pick) {start : Fin N} (root : Received q limit routing compare pick start)
    (u : Fin N) (j : Fin (G).bodyCount) (owned : (G).owner.get u=some j) (r c : Role) (real : NativeBaseJobs.real T ⟨u,r⟩=true)
    (matchRole : base ⟨u,c⟩=base ⟨u,r⟩)
    (gate : ((c=.receipt ∧ r=.sentinel ∨ c=.earlyClone ∧ r=.early) ∧
      (NativeSoftBudgets.classifier G (label q)).low u=false) ∨ c=.lateClone ∧ r=.late)
    (walk : Protected (Seed start) (Leg G j) ⟨u,c⟩) (event : O (actual q limit pick ⟨u,r⟩)) :
    ∃t : Handle q D,Witness q limit pick ⟨u,c⟩ t ∧ t∈roster q P D ∧ event.record.2.bank.done t=some (label q u) := by
  obtain ⟨seed,ticket,donor,writer,write,paid⟩ := root
  obtain ⟨z,_,valid,has,raw⟩ := NativeQuotedGraftRetired.actual q limit routing compare choose.2.2.1 writer _ seed ticket write paid j u owned c r
    walk (actual q limit pick ⟨u,r⟩).slot ((NativeMemoryCopies.old_pack ..).trans (congrArg pick matchRole.symm)) gate event (listed q limit choose _ real)
  exact ⟨_,valid,has,raw⟩

end UndirectedSSSP.NativeQuotedGraftSenders
