import NativeGraftReadyRows
import NativeGraftInteriorOperations
import NativeGraftNativeEntry
import NativeActivePayments
/-! Backwards memory choice along a genuine tight high suffix.
The required source band always has a numbered live sentinel, including
a remembered band distinct from the source's native band. -/
noncomputable section
set_option maxHeartbeats 2100000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeGraftBackwardsLanes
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

open MemoryBands (Band advance)
open NativeBodyMemory (radius)
open NativeMemoryJobs (roster)
open NativeGraftPassivePrices (delta epsilon positive)
open NativeRoles (Address)

def Named (pick : Address N→Fin K) (v : Fin N) (a : Handle q D) (b : Band ℝ) :=
  a.role=⟨v,.sentinel⟩ ∧ old a.slot=pick ⟨v,.sentinel⟩ ∧ a∈roster q P D ∧ read M a=some (some b)

def long (x y : Fin N) (w : ℝ≥0) := decide (4*max (radius G x:ℝ) (radius G y)<(w:ℝ))

theorem long_eq (op : NativeRoles.Operation E) :
    NativeBodyMemory.longEdge G op=long q op.tail.site op.head.site ((E).get op.id).weight := by
  apply Bool.eq_iff_iff.mpr
  simp only [NativeBodyMemory.longEdge,long,decide_eq_true_eq]

theorem represented {pick : Address N→Fin K} (choose : Chosen q limit pick) (x : Fin N) (j : Fin (G).bodyCount)
    (owned : (G).owner.get x=some j) (b : Band ℝ) (available : some b∈choices M x) :
    ∃a : Handle q D,Named q limit pick x a b := by
  let before : Copy N K := ⟨⟨x,.sentinel⟩,pick ⟨x,.sentinel⟩⟩
  have live := NativeGraftWords.live_slot q limit delta positive pick choose.1 (⟨x,.sentinel⟩ : Address N)
  obtain ⟨i,on,raw,_⟩ := NativeMemoryCopies.represented G (NativeMemoryRegistration.prior q P D delta 0).placement
    (NativeMemoryJobs.scope q P D delta epsilon) before live (some b) available
  have ticket : (⟨x,.sentinel⟩ : Address N)∈NativeRoles.tickets T := (NativeRoles.ticket_iff ..).mpr (by
    simp [NativeRoles.available,NativeMemoryShort.owner_soft q P x j owned])
  exact ⟨lift before i,rfl,NativeMemoryCopies.old_pack ..,(NativeMemoryJobs.roster_exact q P D _).mpr ⟨ticket,on⟩,raw rfl⟩

theorem preceding {pick : Address N→Fin K} (choose : Chosen q limit pick) (x y : Fin N) (w : ℝ≥0)
    (j : Fin (G).bodyCount) (ox : (G).owner.get x=some j) (oy : (G).owner.get y=some j)
    (b : Handle q D) (past : Band ℝ) (atY : Named q limit pick y b past) :
    ∃next : Band ℝ,native M x=some next ∧ ∃a : Handle q D,Named q limit pick x a (advance past next (long q x y w)) := by
  obtain ⟨next,nativeX,_,_,_⟩ := NativeGraftNativeEntry.native_bottom q x j ox
  have site : b.site=y := congrArg Address.site atY.1
  have legal : some past∈choices M y := by
    rw [←site];exact NativeMemoryShort.receipt q P D b past atY.2.2.2
  have back := NativeBodyMemory.move_available G (NativeMemoryRegistration.soft q P) y x (long q x y w) legal
  have same := (NativeBodyMemory.sameBody_eq (G).owner.get y x).mpr ⟨j,oy,ox⟩
  simp only [same,NativeBodyMemory.move,nativeX,ite_true] at back
  exact ⟨next,nativeX,represented q limit choose x j ox _ back⟩

theorem native_dest {pick : Address N→Fin K} (choose : Chosen q limit pick) (v : Fin N) (j : Fin (G).bodyCount)
    (owned : (G).owner.get v=some j) :
    ∃b : Band ℝ,native M v=some b ∧ b.bottom≤radius G v ∧ Named q limit pick v (actual q limit pick ⟨v,.sentinel⟩) b := by
  obtain ⟨b,band,_,lo,_⟩ := NativeGraftNativeEntry.native_bottom q v j owned
  have available : (⟨v,.sentinel⟩ : Address N)∈NativeRoles.tickets T := (NativeRoles.ticket_iff ..).mpr (by
    simp [NativeRoles.available,NativeMemoryShort.owner_soft q P v j owned])
  have read := NativeGraftEmitter.native_read q limit choose (⟨v,.sentinel⟩ : Address N)
  change _=some (native M v) at read
  rw [band] at read
  exact ⟨b,band,lo,rfl,NativeMemoryCopies.old_pack ..,(NativeMemoryJobs.roster_exact q P D _).mpr ⟨available,NativeGraftLowClocks.live q limit choose _⟩,read⟩

end UndirectedSSSP.NativeGraftBackwardsLanes
