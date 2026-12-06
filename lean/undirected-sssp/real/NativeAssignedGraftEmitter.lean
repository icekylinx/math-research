import NativeAssignedGraftChoice
import NativeAssignedMountedOperational

/-! Exterior direct and terminal writes in the actual configured layout.
The selected old slots determine the row, while registration and callback
construction use the assigned/promoted placement and its real observations. -/
noncomputable section
set_option maxHeartbeats 2100000
set_option quotPrecheck false
set_option Elab.async false
namespace UndirectedSSSP.NativeAssignedGraftEmitter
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
open NativeCopiedAdmission (Seen)
open NativeCopiedReceipts (compiled Callback)
open NativeMemoryOperating (currentRow)
open NativeAssignedGraftChoice (Chosen actual)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (limit : Nat)
local notation "N" => q.addresses.size
local notation "P" => NativeRadialCompiler.parameters N
local notation "G" => geometry q P
local notation "T" => NativeRoles.table G
local notation "M" => NativeBodyMemory.fromGeometry G
local notation "E" => HardeningPipeline.edges q.numerical
local notation "D" => NativeAssignedGraftChoice.forest q limit
local notation "K" => capacity q D
local notation "F" => NativeMarkedFiberJobs.table (D).count (D).names (D).fallback
local notation "L" => NativeAssignedGraftChoice.layout q limit
local notation "ops" => NativeRoles.operations E T (P).guard
local notation "kept" => NativeCopiedRows.register ops (L).placement (L).permits

theorem registered (r : currentRow q D) :
    r∈kept ↔ r∈NativeCopiedRows.register (ops)
      (NativeMemoryRegistration.raw q P D delta epsilon 0).placement
      (NativeMemoryRegistration.raw q P D delta epsilon 0).permits :=
  NativeAssignedMountedOperational.registered q P D delta 0
    (NativeAssignedMountedRows.mounted_root (NativeMemoryGraft.prices q delta)
      (NativeGraftedClocks.run q limit delta) positive)
    delta.coe_nonneg (NativeAssignedCalibratedJobs.guard_ok N) epsilon r

def Reads (op : NativeRoles.Operation E) (a : Handle q D) (record : ProxyCalendar.Fire × PhysicalBusiness.Body (Handle q D)) (t : Handle q D) (value : ℝ≥0) :=
  (op.dispatch=.direct a.role ∧ t=a ∧ record.2.direct t=some value) ∨
    (op.dispatch=.terminal a.role ∧ record.2.bank.done t=some value)

theorem installed {pick : Address N→Fin K} (chosen : Chosen q limit pick) (id : Nat) (op : NativeRoles.Operation E)
    (selected : active q P (.original id op)) (reach : Nonempty (path q P F delta (base op.tail)))
    (outside : NativeBodyMemory.sameBody (G).owner.get op.tail.site op.head.site=false)
    (t a : Handle q D) (record : ProxyCalendar.Fire × PhysicalBusiness.Body (Handle q D))
    (address : a.index.val=record.1.address) (donor : t.role=op.tail) (oldDonor : old t.slot=pick (base op.tail))
    (oldLaunch : old a.slot=pick (base op.tail)) (liveT : (L).placement.live t=true)
    (liveA : (L).placement.live a=true) (z : ℝ≥0) (raw : Reads q limit op a record t z) :
    ∃r : currentRow q D,r∈kept ∧ r.op=op ∧ r.tail=t ∧ r.head=actual q limit pick op.head ∧
      Callback (L).placement r record z ∧ Nonempty (path q P F delta (base op.head)) := by
  obtain ⟨r,oldStored,sameOp,exactTail,slot,headBand,fixed,launch,after⟩ :=
    NativeGraftExteriorRows.actual q (.mounted limit) (NativeAssignedGraftChoice.legacy q limit chosen).2.1 id op selected reach outside t donor oldDonor liveT (lane a.slot)
  have headRole : r.head.role=op.head := congrArg NativeRoles.Operation.head sameOp
  have headEq : r.head=actual q limit pick op.head := by
    cases tracked : tracks op.head.role with
    | true =>
      exact NativeGraftPassivePaths.lane_unique q (.mounted limit) r.head (actual q limit pick op.head) headRole
        (slot.trans (NativeMemoryCopies.old_pack (pick (base op.head)) 0).symm)
        (headBand tracked) (NativeAssignedGraftChoice.native_read q limit chosen _)
    | false =>
      have parts := NativeMemoryCopies.pack_parts r.head.slot
      rw [slot,fixed tracked] at parts
      change r.head=⟨op.head,pack (pick (base op.head)) 0⟩
      exact congrArg₂ Copy.mk headRole parts.symm
  refine ⟨r,(registered q limit r).mpr oldStored,sameOp,exactTail,headEq,?_,after⟩
  rcases raw with ⟨how,rfl,bank⟩|⟨how,bank⟩
  · have origin : (⟨t.role,r.fromSlot⟩ : Handle q D)=t := by
      have eq : r.fromSlot=t.slot := congrArg Copy.slot exactTail
      rw [eq]
    apply Callback.direct t.role ((congrArg NativeRoles.Operation.dispatch sameOp).trans how) (origin ▸ liveA)
    · exact (congrArg (fun b : Handle q D => b.index.val) origin).trans address
    · exact exactTail ▸ bank
  · have addr : (⟨a.role,r.launchSlot⟩ : Handle q D)=a := by
      have selected : r.launchSlot=pack (pick (base op.tail)) (lane a.slot) := launch a.role how
      have restored : pack (pick (base op.tail)) (lane a.slot)=a.slot :=
        (congrArg (fun i : Fin K => pack i (lane a.slot)) oldLaunch.symm).trans
          (NativeMemoryCopies.pack_parts a.slot)
      exact congrArg (Copy.mk a.role) (selected.trans restored)
    apply Callback.terminal a.role ((congrArg NativeRoles.Operation.dispatch sameOp).trans how) (addr ▸ liveA)
    · exact (congrArg (fun b : Handle q D => b.index.val) addr).trans address
    · exact exactTail ▸ bank

end UndirectedSSSP.NativeAssignedGraftEmitter
