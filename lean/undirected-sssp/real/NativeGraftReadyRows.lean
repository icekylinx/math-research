import NativeGraftEmitter
import NativeMemoryReadyLanes

/-! A real intra-body once-only row simultaneously addresses a forward
passive donor, a backwards memory-selected sentinel, and the requested
active receiver. All three lanes belong to the emitted program. -/
noncomputable section
set_option maxHeartbeats 2100000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeGraftReadyRows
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

open NativeCopiedReadyRows (proxy)
open NativeGraftPassivePaths (Witness)
open NativeBodyMemory (choices move longEdge native)
open NativeMemoryCopies (lift tracks)

theorem installed {pick : Address N→Fin K} (chosen : Chosen q limit pick) (id : Nat) (op : NativeRoles.Operation E)
    (selected : active q P (.original id op)) (t dest : Handle q D)
    (donor : Witness q limit pick op.tail t) (live : (L).placement.live t=true)
    (receiver : dest.role=op.head) (slot : old dest.slot=pick (base op.head))
    (role : op.tail.role=.receipt) (head : tracks op.head.role=true) (ready : op.dispatch=.ready)
    (j : Fin (G).bodyCount) (ox : (G).owner.get op.tail.site=some j) (oy : (G).owner.get op.head.site=some j)
    (past : Option (MemoryBands.Band ℝ)) (endBand : read M dest=some past) :
    let back := move M true (longEdge G op) op.tail.site past
    ∃r : currentRow q D,r∈kept ∧ r.op=op ∧ r.tail=t ∧ r.head=dest ∧
      old r.launchSlot=pick (base op.tail) ∧ proxy r∈NativeMemoryJobs.roster q P D ∧
      read M (proxy r)=some back := by
  intro back
  let baseJ : Address N := ⟨op.tail.site,.sentinel⟩
  have baseEq : base op.tail=baseJ := by unfold base;rw [role]
  have available : past∈choices M op.head.site := by
    have atDest := List.mem_of_getElem? endBand
    exact (congrArg Address.site receiver) ▸ atDest
  have same := (NativeBodyMemory.sameBody_eq (G).owner.get op.tail.site op.head.site).mpr ⟨j,ox,oy⟩
  have genBack : back∈choices M op.tail.site := by
    have moved := NativeBodyMemory.move_available G (NativeMemoryRegistration.soft q P) op.head.site op.tail.site (longEdge G op) available
    rwa [NativeBodyMemory.sameBody_symm _ op.head.site op.tail.site,same] at moved
  let fromJ : Copy N K := ⟨baseJ,pick (base op.tail)⟩
  have activeJ := NativeGraftWords.live_slot q limit delta positive pick chosen.1 baseJ
  have liveJ : (NativeMemoryRegistration.prior q P D delta 0).placement.live fromJ=true := by
    change NativeMarkedFiberJobs.live (D).count (D).names ⟨baseJ,pick (base op.tail)⟩=true
    rw [baseEq];exact activeJ
  obtain ⟨k,on,named,_⟩ := NativeMemoryCopies.represented G (NativeMemoryRegistration.prior q P D delta 0).placement
    (NativeMemoryJobs.scope q P D delta epsilon) fromJ liveJ back genBack
  let v : NativeBodyMemory.Variant op := ⟨⟨.active,back,past⟩⟩
  have variant : v∈NativeBodyMemory.operationVariants G M op := by
    apply (NativeBodyMemory.operationVariants_exact G op v).mpr
    refine ⟨available,?_⟩
    change back=move M _ _ op.tail.site past
    rw [same]
  obtain ⟨i,z,l,keptRow,_,target,_,_,launch,_,_,_⟩ := chosen.2.1 id op selected donor.reached v variant k
  let original : Registered E K := ⟨id,op,pick (base op.tail),pick (base op.head),pick (base op.tail)⟩
  let before := NativeMemoryCopies.row original i z l
  let r := NativeMemoryReadyLanes.retarget before t
  have isTail : r.tail=t := by cases t with | mk a b => exact congrArg (fun ad => Copy.mk ad b) donor.role.symm
  have isHead : r.head=dest := NativeGraftPassivePaths.lane_unique q limit r.head dest receiver.symm
    ((NativeMemoryCopies.old_pack ..).trans slot.symm) (target head) endBand
  have onR := NativeMemoryReadyLanes.actual q P D delta epsilon 0 before keptRow ready t donor.role
    (donor.slot.trans (NativeMemoryCopies.old_pack ..).symm) live
  have atProxy : proxy r=lift fromJ k := by
    have move := launch ready
    change Copy.mk baseJ (pack (pick (base op.tail)) l)=Copy.mk baseJ (pack (pick (base op.tail)) k)
    rw [move]
  have ticket : baseJ∈NativeRoles.tickets T := by
    apply (NativeRoles.ticket_iff ..).mpr
    have soft := NativeMemoryShort.owner_soft q P op.tail.site j ox
    simp [NativeRoles.available,soft]
  refine ⟨r,onR,rfl,isTail,isHead,NativeMemoryCopies.old_pack ..,?_,?_⟩
  · rw [atProxy]
    exact (NativeMemoryJobs.roster_exact q P D _).mpr ⟨ticket,on⟩
  · rw [atProxy]; exact named rfl

end UndirectedSSSP.NativeGraftReadyRows
