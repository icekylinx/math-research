import NativeGraftRetired
import NativeMemoryExteriorMotion

/-! Every exterior command at a chosen donor has an installed doubled row.
Its donor is exactly the previously retired physical slot and its terminal
launch uses the separately requested lane. A cross-body receipt reads the
native band at its recipient. -/
noncomputable section
set_option maxHeartbeats 2200000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeGraftExteriorRows
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (geometry)
open NativeGraftPassivePrices (delta epsilon positive)
open NativeRoles (Address)
open NativeCopiedRows (Copy Registered)
open NativeMemoryJobs (Handle capacity)
open NativeMemoryCopies (read old lane pack row tracks)
open NativeOldRegistration (base)
open NativeFiberSelectedPaths (active path)
open NativeCopiedBoundary (label)
open NativeMemoryProgram (program)
open NativeMemoryOperating (currentRow)
open NativeCopiedReceipts (compiled)
open NativeBodyMemory (native choices)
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

def Issued (pick : Address N→Fin K) := ∀(id : Nat) (op : NativeRoles.Operation E),
  active q P (.original id op) → Nonempty (path q P F delta (base op.tail)) →
    NativeGraftRegistration.variant q limit delta positive epsilon pick id op

theorem common : ∃pick : Address N→Fin K, pick ⟨q.source,.hard⟩=0 ∧ Issued q limit pick ∧ NativeGraftPassivePaths.Offered q limit pick := by
  obtain ⟨pick,src,registered⟩ := NativeGraftPassivePrices.common q limit
  exact ⟨pick,src,fun id op sel has => (registered (.original id op) sel has).1,
    fun id op sel has => (registered (.original id op) sel has).2⟩

theorem actual {pick : Address N→Fin K} (issued : Issued q limit pick)
    (id : Nat) (op : NativeRoles.Operation E) (selected : active q P (.original id op))
    (reach : Nonempty (path q P F delta (base op.tail))) (outside : NativeBodyMemory.sameBody (G).owner.get op.tail.site op.head.site=false)
    (a : Handle q D) (donor : a.role=op.tail) (slot : old a.slot=pick (base op.tail)) (live : (L).placement.live a=true)
    (launch : Fin 2) :
    ∃r : currentRow q D,r∈kept ∧ r.op=op ∧ r.tail=a ∧ old r.head.slot=pick (base op.head) ∧
      (tracks op.head.role=true → read M r.head=some (native M op.head.site)) ∧
      (tracks op.head.role=false → lane r.head.slot=0) ∧
      (∀ t,op.dispatch=.terminal t → r.launchSlot=pack (pick (base op.tail)) launch) ∧
      Nonempty (path q P F delta (base op.head)) := by
  have enabled : NativeMemoryJobs.enabled q P D a=true := live
  have visible := (Bool.and_eq_true_iff.mp enabled).2
  change decide ((lane a.slot).val<(choices M a.site).length) && (tracks a.role.role || decide (lane a.slot=0))=true at visible
  obtain ⟨room,type⟩ := Bool.and_eq_true_iff.mp visible
  let index := lane a.slot
  have hi : index.val<(choices M a.site).length := of_decide_eq_true room
  let band := (choices M a.site)[index.val]
  have raw : read M a=some band := List.getElem?_eq_getElem hi
  have available : band∈choices M op.tail.site := by
    rw [←donor]
    exact List.getElem_mem hi
  let pair : NativeBodyMemory.Variant op := ⟨⟨.passive,band,native M op.head.site⟩⟩
  have legal : pair∈NativeBodyMemory.operationVariants G M op := by
    apply (NativeBodyMemory.operationVariants_exact G op pair).mpr
    refine ⟨available,?_⟩
    change native M op.head.site=NativeBodyMemory.move M _ _ op.head.site band
    rw [outside]
    cases h : native M op.head.site <;> cases band <;> simp [NativeBodyMemory.move,h]
  obtain ⟨i,j,k,stored,left,right,single,fixed,_,terminal,_,_⟩ := issued id op selected reach pair legal launch
  let prior : Registered E K := ⟨id,op,pick (base op.tail),pick (base op.head),pick (base op.tail)⟩
  let r := row prior i j k
  have oldSlot : old r.tail.slot=old a.slot := (NativeMemoryCopies.old_pack ..).trans slot.symm
  have exactTail : r.tail=a := by
    cases tracked : tracks op.tail.role with
    | true => exact NativeGraftPassivePaths.lane_unique q limit r.tail a donor.symm oldSlot (left tracked) raw
    | false =>
      have zero : lane a.slot=0 := by
        rw [donor,tracked] at type
        exact of_decide_eq_true type
      have same : r.fromSlot=a.slot := by
        change pack (pick (base op.tail)) i=a.slot
        rw [single tracked,←slot,←zero,NativeMemoryCopies.pack_parts]
      obtain ⟨name,u⟩ := a
      change name=op.tail at donor
      change r.fromSlot=u at same
      exact congrArg₂ Copy.mk donor.symm same
  obtain ⟨walk⟩ := reach
  let demand : NativeDemandWords.Request q.numerical := .original id op
  have after := walk.snoc (demand.row F delta (P).guard T) ⟨demand,selected,rfl⟩ rfl
  refine ⟨r,stored,rfl,exactTail,NativeMemoryCopies.old_pack ..,right,?_,?_,⟨after⟩⟩
  · intro untracked
    exact (NativeMemoryCopies.lane_pack ..).trans (fixed untracked)
  · intro t how
    exact congrArg (pack (pick (base op.tail))) (terminal t how)

end UndirectedSSSP.NativeGraftExteriorRows
