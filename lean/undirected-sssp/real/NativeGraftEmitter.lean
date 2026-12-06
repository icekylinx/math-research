import NativeGraftLowClocks

/-! All effects of a chosen exterior incidence use the same donor and the
same native receiving copy. A terminal launch keeps its actual callback
independent of the retired clone's passive lane. -/
noncomputable section
set_option maxHeartbeats 2100000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeGraftEmitter
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (geometry)
open NativeGraftPassivePrices (delta epsilon positive)
open NativeRoles (Address)
open NativeCopiedRows (Copy Registered)
open NativeMemoryJobs (Handle capacity)
open NativeMemoryCopies (read old lane pack tracks)
open NativeOldRegistration (base)
open NativeFiberSelectedPaths (active path)
open NativeCopiedBoundary (label)
open NativeMemoryProgram (program)
open NativeCopiedAdmission (Seen)
open NativeCopiedReceipts (compiled Callback)
open NativeMemoryOperating (currentRow)
open NativeGraftLowClocks (Chosen actual)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (limit : NativeGraftWords.ServiceForest)
local notation "N" => q.addresses.size
local notation "P" => NativeRadialCompiler.parameters N
local notation "G" => geometry q P
local notation "T" => NativeRoles.table G
local notation "M" => NativeBodyMemory.fromGeometry G
local notation "E" => HardeningPipeline.edges q.numerical
local notation "D" => NativeGraftWords.forest q limit delta positive
local notation "K" => capacity q D
local notation "F" => NativeMarkedFiberJobs.table (D).count (D).names (D).fallback
local notation "L" => program q P D delta epsilon 0
local notation "ops" => NativeRoles.operations E T (P).guard
local notation "kept" => NativeCopiedRows.register ops (L).placement (L).permits

theorem native_read {pick : Address N→Fin K} (chosen : Chosen q limit pick) (b : Address N) :
    read M (actual q limit pick b)=some (NativeBodyMemory.native M b.site) :=
  (NativeMemoryCopies.native_live G (NativeMemoryRegistration.prior q P D delta 0).placement
    (NativeMemoryJobs.scope q P D delta epsilon) _ (NativeGraftWords.live_slot q limit delta positive pick chosen.1 b)).2

def Reads (op : NativeRoles.Operation E) {a : Handle q D} (x : Seen L a) (t : Handle q D) (value : ℝ≥0) :=
  (op.dispatch=.direct a.role ∧ t=a ∧ x.record.2.direct t=some value) ∨
    (op.dispatch=.terminal a.role ∧ x.record.2.bank.done t=some value)

theorem installed {pick : Address N→Fin K} (chosen : Chosen q limit pick) (id : Nat) (op : NativeRoles.Operation E)
    (selected : active q P (.original id op)) (reach : Nonempty (path q P F delta (base op.tail)))
    (outside : NativeBodyMemory.sameBody (G).owner.get op.tail.site op.head.site=false)
    (t a : Handle q D) (x : Seen L a) (donor : t.role=op.tail) (oldDonor : old t.slot=pick (base op.tail))
    (oldLaunch : old a.slot=pick (base op.tail)) (liveT : (L).placement.live t=true)
    (liveA : (L).placement.live a=true) (z : ℝ≥0) (raw : Reads q limit op x t z) :
    ∃r : currentRow q D,r∈kept ∧ r.op=op ∧ r.tail=t ∧ r.head=actual q limit pick op.head ∧
      Callback (L).placement r x.record z ∧ Nonempty (path q P F delta (base op.head)) := by
  obtain ⟨r,registered,sameOp,exactTail,slot,headBand,fixed,launch,after⟩ :=
    NativeGraftExteriorRows.actual q limit chosen.2.1 id op selected reach outside t donor oldDonor liveT (lane a.slot)
  have headRole : r.head.role=op.head := congrArg NativeRoles.Operation.head sameOp
  have headEq : r.head=actual q limit pick op.head := by
    cases tracked : tracks op.head.role with
    | true =>
      exact NativeGraftPassivePaths.lane_unique q limit r.head (actual q limit pick op.head) headRole
        (slot.trans (NativeMemoryCopies.old_pack (pick (base op.head)) 0).symm)
        (headBand tracked) (native_read q limit chosen _)
    | false =>
      have parts := NativeMemoryCopies.pack_parts r.head.slot
      rw [slot,fixed tracked] at parts
      change r.head=⟨op.head,pack (pick (base op.head)) 0⟩
      exact congrArg₂ Copy.mk headRole parts.symm
  refine ⟨r,registered,sameOp,exactTail,headEq,?_,after⟩
  rcases raw with ⟨how,rfl,bank⟩|⟨how,bank⟩
  · have origin : (⟨t.role,r.fromSlot⟩ : Handle q D)=t := by
      have eq : r.fromSlot=t.slot := congrArg Copy.slot exactTail
      rw [eq]
    apply Callback.direct t.role ((congrArg NativeRoles.Operation.dispatch sameOp).trans how) (origin ▸ liveA)
    · exact (congrArg (fun b : Handle q D => b.index.val) origin).trans x.address.symm
    · exact exactTail ▸ bank
  · have addr : (⟨a.role,r.launchSlot⟩ : Handle q D)=a := by
      rw [launch a.role how,←oldLaunch,NativeMemoryCopies.pack_parts]
    apply Callback.terminal a.role ((congrArg NativeRoles.Operation.dispatch sameOp).trans how) (addr ▸ liveA)
    · exact (congrArg (fun b : Handle q D => b.index.val) addr).trans x.address.symm
    · exact exactTail ▸ bank

end UndirectedSSSP.NativeGraftEmitter
