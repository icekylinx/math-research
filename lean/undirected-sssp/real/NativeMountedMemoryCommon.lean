import NativeMountedMemoryWords

/-! A common source-compatible choice of physical slots for the doubled
writer bank, with one actual registered writer for every protected demand. -/
noncomputable section
namespace UndirectedSSSP.NativeMountedMemoryCommon
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared Operation)
open NativeAtomBank (Bank Entry)
open NativeGraftedClocks (Forest)
open NativeMemoryGraft (Fees)
open NativeWideDefining (Vertex role)
open NativeZeroGraft (plain item)
open NativeOrdinaryGraftedService (field address)
open NativeMountedCopyMemory (Piece pieces atRoot)
open NativeGraftMoves (Port)
open NativeMountedMemoryCoverage (Routed)
open NativeMountedMemoryDirectory (Paid copy)
open NativeMountedMemorySlotBounds (label)
open NativeOldRegistration (Demand)
open OrderedCuts (rank permits)
open MarkTree (Site)
set_option quotPrecheck false
set_option maxHeartbeats 950000
set_option Elab.async false

variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : Prepared q (seed q limit) (back q limit)} {index : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} {bank : Bank q limit p index ε}
variable (fees : Fees q ε) (f : Forest bank) (eps : 0<ε)
local notation "N" => q.addresses.size
local notation "D" => NativeMountedCopyMemory.forest fees f eps
local notation "par" => NativeRadialCompiler.parameters N
local notation "T" => NativeRoles.table (NativeGroupedSolve.geometry q par)
local notation "roads" => NativeMountedExteriorInstall.install f eps
local notation "geom" => NativeGroupedSolve.geometry q par
local notation "G" => NativeWideRows.edges q 4
local notation "whole" => NativeWideBlocks.bank G (NativeWideRows.mesh q 4) (NativeWideRows.macroRow q)

local notation "marks" => NativeMarkedFiberJobs.marks (D).names
local notation "fibers" => NativeMarkedFiberJobs.table (D).count (D).names (D).fallback
local notation "addr" => NativeMarkedFiberJobs.location (D).count (D).names (D).fallback
local notation "copied" => NativeMountedMemoryDirectory.copy fees f eps
local notation "seat" => fun u : Vertex q × Fin 4 => (copied u).slot.val
local notation "basis" => NativeOldRegistration.base
local notation "live_" => NativeMarkedFiberJobs.live (D).count (D).names
local notation "shape" => fun i => (NativeMountedCopyMemory.atRoot (NativeMountedCopyMemory.pieces fees f eps) i).shape
local notation "E" => HardeningPipeline.edges q.numerical


open NativeRoles (Address)
open NativeOldRegistration (Rows)
local notation "idAt" => (NativeWideRows.entries q).get
local notation "chosen" => NativeFiberSelectedPaths.active q par
local notation "dist" => NativeCopiedBoundary.label q
local notation "wordRows" => Rows fibers ε (par).guard T chosen
local notation "R" => NativeOldRegistration.Demand (HardeningPipeline.edges q.numerical)
local notation "mesh" => NativeWideRows.mesh q 4
local notation "mac" => NativeWideRows.macroRow q
local notation "spells" => NativeNumberedLifts.Spells fibers ε (par).guard T chosen G (NativeWideWordLifts.label q)
local notation "letters" => NativeMountedMemoryLifts.Letters (fun o : R => o.row fibers ε (par).guard T) wordRows
local notation "K" => NativeMemoryJobs.capacity q D
local notation "src" => (⟨q.source,.hard⟩ : Address N)

theorem occupied (a : Address N) : 0<(NativeOldFibers.fiber (D).count marks (basis a)).size := by
  obtain ⟨i,x,named⟩ := NativeMountedMemoryCoverage.role_covered fees f eps a
  obtain ⟨j,on,_⟩ := NativeMountedMemoryCoverage.slot D i x a named
  exact (Nat.zero_le j.val).trans_lt (of_decide_eq_true on)

theorem live (pick : Address N→Fin K) (bounded : ∀v,pick v≤(fibers).last v) (a : Address N) :
    (live_) ⟨a,pick (basis a)⟩=true := by
  let total := (NativeOldFibers.fiber (D).count marks (basis a)).size
  have positive : 0<total := occupied fees f eps a
  have small : (pick (basis a)).val≤total-1 := bounded (basis a)
  apply decide_eq_true
  change (pick (basis a)).val<total
  omega

theorem common (η : ℝ) (nonnegative : 0≤η) :
    ∃pick : Address N→Fin K,pick src=0 ∧ (∀v,pick v≤(fibers).last v) ∧
      ∀o,chosen o→Nonempty (NativeFiberSelectedPaths.path q par fibers ε o.tail) →
      ∃r : Routed fees f eps o,r.left=pick (basis o.tail) ∧ r.right=pick (basis o.head) ∧
        NativeMountedMemoryWriters.Record fees f eps η o r := by
  obtain ⟨pick,source,low,allow⟩ := NativeOldRegistration.common_installed fibers shape
    (fun _ => 0) ε (par).guard T chosen (fun _ on => on.1) src (fun word => NativeMountedMemoryWords.bounded fees f eps word)
  refine ⟨pick,Fin.ext source,low,?_⟩
  intro o selected reachable
  have fee := (allow o selected reachable).1
  let a := o.tail
  let b := o.head
  have atL : basis a=a := NativeGraftLocations.tail_base o
  have atR : basis b=b := NativeGraftLocations.head_base o
  let l := pick (basis a)
  let r := pick (basis b)
  have onL : (live_) ⟨a,l⟩=true := live fees f eps pick low a
  have onR : (live_) ⟨b,r⟩=true := live fees f eps pick low b
  have paid : NativeOldRegistration.test (o.fee ε (par).guard T) (addr ⟨a,l⟩) (addr ⟨b,r⟩)=true := by
    change NativeOldRegistration.test _ ((fibers).location (basis a) (pick (basis a))) ((fibers).location (basis b) (pick (basis b)))=true
    rw [atL,atR];exact fee
  let route : Routed fees f eps o := ⟨l,r,onL,onR,paid⟩
  exact ⟨route,rfl,rfl,NativeMountedMemoryWriters.record fees f eps η nonnegative o selected.1 route⟩

end UndirectedSSSP.NativeMountedMemoryCommon
