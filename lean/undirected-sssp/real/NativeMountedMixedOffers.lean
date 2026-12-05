import NativeMountedCopyVolume
import NativeMixedForestBudget
import NativeMountedRetainedService

/-! Deliver each installed interior or exterior discovery quote to the enabled
final handles of its source and destination roles. The retained service
purchases these physical legs in its own registered job itineraries. -/
noncomputable section
namespace UndirectedSSSP.NativeMountedMixedOffers
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeWideDefining (Vertex role)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Bank)
open NativeGraftedClocks (Forest)
open NativeMemoryGraft (Fees)
open NativeClippedBoundaryTape (Row)
open NativeRetimeMixedService (Offer)
open NativeClockGaps (Leg)
set_option quotPrecheck false
set_option maxHeartbeats 1200000

variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : Prepared q (seed q limit) (back q limit)} {index : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} {bank : Bank q limit p index ε}
variable (fees : Fees q ε) (f : Forest bank) (eps : 0<ε)
local notation "N" => q.addresses.size
local notation "D" => NativeMountedCopyMemory.forest fees f eps
local notation "par" => NativeRadialCompiler.parameters N
local notation "H" => NativeMemoryJobs.Handle q D
local notation "copies" => 2*NativeMemoryJobs.capacity q D
local notation "G" => NativeSelectedPaths.graph q.numerical
local notation "points" => NativeOrdinaryGraftedMetric.points q
local notation "pts" => NativeCappedMemory.anchors q par D
local notation "live" => NativeMemoryJobs.enabled q par D

def atSlot (v : Vertex q) (i : Fin copies) : H := ⟨role q v,i⟩

def slots (v : Vertex q) := (List.finRange copies).filter fun i => live (atSlot fees f eps v i)

def lift (r : Row G points) (i j : Fin copies) : Offer G pts := by
  let a := atSlot fees f eps r.src i
  let b := atSlot fees f eps r.dst j
  let leg := r.road.leg
  have first : (pts).offset a=(points).offset r.src := (NativeCappedMemory.projection q D a).2
  have last : (pts).offset b=(points).offset r.dst := (NativeCappedMemory.projection q D b).2
  let l : Leg G pts a b := ⟨leg.horizontal,leg.path,leg.vertical,by rw [first,last];exact leg.shift⟩
  exact ⟨a,b,r.road.amount,⟨l,r.road.priced⟩⟩

def grants (r : Row G points) : List (Offer G pts) :=
  (slots fees f eps r.src).flatMap fun i => (slots fees f eps r.dst).map (lift fees f eps r i)

def inventory := (NativeMountedExteriorInstall.choices f eps).flatMap (grants fees f eps)

theorem purchased (r : Row G points) (issued : r∈NativeMountedExteriorInstall.choices f eps)
    (i j : Fin copies) (enabledA : live (atSlot fees f eps r.src i)=true) (enabledB : live (atSlot fees f eps r.dst j)=true) :
    (NativeRetimeMixedService.adjacent (NativeMemoryPhysicalRoutes.quotes q par D)
      (NativeRetimeMixedService.buckets (inventory fees f eps)) (atSlot fees f eps r.src i) (atSlot fees f eps r.dst j)).amount≤r.road.amount := by
  apply NativeRetimeMixedService.purchased _ _ (lift fees f eps r i j)
  exact List.mem_flatMap.mpr ⟨r,issued,List.mem_flatMap.mpr ⟨i,List.mem_filter.mpr ⟨FiniteMetric.member_range _,enabledA⟩,
    List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨FiniteMetric.member_range _,enabledB⟩,rfl⟩⟩⟩

theorem volume : (inventory fees f eps).length≤4096*(NativeMountedExteriorInstall.choices f eps).length := by
  have count (v : Vertex q) : (slots fees f eps v).length≤64 :=
    ((List.length_filter_le ..).trans_eq List.length_finRange).trans (NativeMountedMemorySlotBounds.doubled fees f eps)
  have each (r : Row G points) : (grants fees f eps r).length≤4096 := by
    have small := NativeMemoryVolume.flat_bound (slots fees f eps r.src) (fun i => (slots fees f eps r.dst).map (lift fees f eps r i)) 64
      (fun _ _ => (List.length_map ..).le.trans (count r.dst))
    exact small.trans ((Nat.mul_le_mul_right 64 (count r.src)).trans_eq (by decide))
  exact (NativeMemoryVolume.flat_bound _ _ 4096 (fun x _ => each x)).trans_eq (Nat.mul_comm ..)

variable (η : ℝ)
local notation "offers" => inventory fees f eps
local notation "R" => NativeMixedForestBudget.routing q par D ε η 0 offers
local notation "L" => NativeMemoryRegistration.raw q par D ε η 0
def route := R

def run (compare : DecidableLE ℝ) := NativeRetainedQuotedAgenda.run q par D ε η 0 R compare

theorem writers (compare : DecidableLE ℝ) : (run fees f eps η compare).carry.rowWrites≤16777216*q.packed.size :=
  (NativeRetainedQuotedAgenda.row_bound q par D ε η 0 R compare).trans (NativeMountedMemoryService.registered_rows fees f eps η)

theorem retirements (compare : DecidableLE ℝ) : (run fees f eps η compare).carry.pops≤512*N := by
  have spent := (NativeRetainedQuotedAgenda.retirement_stock q par D ε η 0 R compare).1
  have cap := NativeMountedMemorySlotBounds.doubled fees f eps
  exact spent.trans ((Nat.mul_le_mul_left (8*N) cap).trans_eq (by omega))

def failed (compare : DecidableLE ℝ) :=
  ((NativeRetainedQuotedAgenda.run q par D ε η 0 R compare).opened.map (NativeMixedForestBudget.entry q par D ε η 0 offers)).sum

theorem failed_bound (compare : DecidableLE ℝ) :
    (failed fees f eps η compare:ℝ)≤70*((498816*N:Nat):ℝ)+48*((L).jobs.map (NativeMixedForestBudget.bill q par D ε η 0 offers)).sum := by
  unfold failed
  rw [(NativeRetainedQuotedAgenda.actual q par D ε η 0 R compare).1]
  exact NativeMixedForestBudget.bounded q par D ε η 0 offers compare _ (NativeMountedCopyVolume.final fees f eps par _ _ _)

end UndirectedSSSP.NativeMountedMixedOffers
