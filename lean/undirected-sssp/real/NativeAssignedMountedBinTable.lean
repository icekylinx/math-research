import NativeAssignedMountedCopyEndpoints
import NativeAssignedGraftBinIndex
import NativeMountedCopyVolume
import NativeMountedCopyUniqueness

/-! Numeric access to the original ordinary bin in the actual mounted root.
The builders share first-registration coordinates and scan each native leaf
once. Every enabled occurrence reads the ordinal of its installed tape bin. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2400000
namespace UndirectedSSSP.NativeAssignedMountedBinTable
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeMemoryGraft (Fees)
open NativeGraftedClocks (Forest)
open NativeGraftInnerSources (old)
open NativeRetimeMixedService (adjacent buckets)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {ε : ℝ≥0}
variable (fees : Fees q ε) (f : Forest (NativeGraftPhysicalRouter.canonical q limit ε)) (eps : 0<ε) (η : ℝ)
local notation "N" => q.addresses.size
local notation "P" => NativeRadialCompiler.parameters N
local notation "D" => NativeMountedCopyMemory.forest fees f eps
local notation "H" => NativeMemoryJobs.Handle q D
local notation "good" => NativeAssignedMountedRows.mounted_root fees f eps
local notation "guard" => NativeAssignedCalibratedJobs.guard_ok N
local notation "micro" => NativeMemoryRegistration.micro q
local notation "mp" => NativeMemoryRegistration.micro_positive q
local notation "Y" => (NativeAssignedMountedService.configuration fees f eps η).family
local notation "page" => NativeAssignedInertAnchors.expanded q P D ε 0 good ε.coe_nonneg guard η micro mp
local notation "key" => fun a : H => old q (NativeAssignedMountedOrigins.origin fees f eps a)

local notation "atOld" => NativeAssignedMountedOrigins.location fees f eps

open OrderedCuts (rank)
open MarkTree (Site)
open NativeWideDefining (Vertex role)
open NativeOrdinaryGraftedMetric (points)
local notation "rt" => fun i : Fin f.roots.size => f.roots[i]
local notation "tape" => NativeMountedExteriorInstall.install f eps
local notation "payment" => fun i : Fin f.roots.size => NativeMountedCopyCalendar.payment fees f eps (rt i) (f.member i)
local notation "current" => NativeCappedMemory.anchors q P D
local notation "live" => NativeMemoryJobs.enabled q P D
local notation "slot" => NativeAssignedMountedSeamUnits.slot fees f eps
local notation "back" => NativeAssignedMountedSeamUnits.beforeAt fees f eps
local notation "roots" => NativeMountedCopyMemory.atRoot (NativeMountedCopyMemory.pieces fees f eps)
local notation "edge" => NativeAdjacentBoundaries.edges
local notation "cross" => NativeAssignedMountedBridgeSources.crossing fees f eps η

open NativeAssignedGraftBinIndex (Division walk table)
local notation "prior" => fun i : Fin f.roots.size => NativeMountedCopyFibers.tree fees (tape (rt i))
local notation "ordinary" => fun i : Fin f.roots.size => NativeOrdinaryGraftedService.mounted (rt i)
local notation "bin" => NativeAssignedMountedCopyEndpoints.ordinary fees f eps
local notation "missing" => NativeFiberJobs.source q 0
local notation "G" => NativeGroupedSolve.geometry q P
local notation "registers" => NativeAssignedRegularBank.withOrigins D missing G (ε:ℝ) P.guard good ε.coe_nonneg guard
local notation "addr" => fun a : H => NativeAssignedRegularRegistration.key (count:=(D).count) (D).names (NativeMemoryCopies.drop a)

structure Book (A : Type) (count : Nat) where
  roots : Vector (Array Nat) count
  source : A→Nat×Nat

def Book.read (book : Book A count) (a : A) : Nat×Nat :=
  let p := book.source a
  if h : p.1<count then (p.1,((book.roots.get ⟨p.1,h⟩)[p.2]?).getD 0) else (0,0)

def pages := Vector.ofFn fun i : Fin f.roots.size => table (ordinary i) ((D).trees i.val)

def build : Book (NativeMemoryJobs.Handle q (NativeMountedCopyMemory.forest fees f eps)) f.roots.size :=
  let physical := NativeAssignedRegistrationBook.build (D).count (D).names (D).fallback
  let coordinates := Vector.ofFn fun i : Fin (8*N*NativeMarkedFiberJobs.slots (D).count (D).names) =>
    physical.point (NativeCopiedRows.Copy.decode missing i.val)
  let source := NativeAssignedRegularBank.sourceAddress coordinates physical.roots (NativeAssignedRegularForest.indices D)
  ⟨pages fees f eps,fun a => source (addr a)⟩

theorem division (i : Fin f.roots.size) : Division (ordinary i) ((D).trees i.val) := by
  rw [NativeAssignedMountedSeamUnits.root fees f eps i]
  exact NativeAssignedGraftBinIndex.aligned (NativeAssignedGraftBinIndex.grafted (ordinary i) _) (payment i)

private theorem cast_rank {t u : NativeCappedForest.ClockTree} (eq : t=u) (a : Site t) : rank (eq ▸ a)=rank a := by
  cases eq
  rfl

theorem back_rank (i : Fin f.roots.size) (x : Site ((D).trees i.val)) : rank (back i x)=rank x := by
  let e := NativeAssignedMountedSeamUnits.root fees f eps i
  let y := e ▸ x
  exact (NativeRetimePayment.ordinal (payment i) (back i x)).symm.trans
    ((congrArg rank (NativeRetimePayment.onto (payment i) y)).trans (cast_rank e x))

theorem placed (i : Fin f.roots.size) (a : H) (on : live a=true) (home : (atOld a).tree=i.val) :
    ∃j : Fin (NativeMountedCopyFibers.cell fees (tape (rt i)) (bin i a)).ports.size,
      NativeMountedCopyFibers.place fees (tape (rt i)) (bin i a) j=back i (slot i a) := by
  obtain ⟨v,read,_⟩ := NativeAssignedMountedOrigins.found fees f eps a on
  have named := (NativeAssignedMountedCopyEndpoints.named fees f eps i a home).trans read
  obtain ⟨y,j,found,_⟩ := NativeMountedCopyUniqueness.issued (rt i) fees (tape (rt i)) (back i (slot i a)) v named
  have eq : bin i a=y := (congrArg (NativeMountedCopyFibers.outer fees (tape (rt i))) found.symm).trans
    (NativeMountedCopyFibers.original fees (tape (rt i)) y j).1
  subst y
  exact ⟨j,found⟩

theorem page (i : Fin f.roots.size) (a : H) (on : live a=true) (home : (atOld a).tree=i.val) :
    (((pages fees f eps).get i)[rank (slot i a)]?)=some (rank (bin i a)) := by
  let r := rt i
  let t := tape r
  let u := back i (slot i a)
  let fill := NativeFiberRefinement.localTree (fun z => (NativeMountedCopyFibers.cell fees t z).marks)
    (fun z => (NativeMountedCopyFibers.cell fees t z).price)
  let y := bin i a
  obtain ⟨j,found⟩ := placed fees f eps i a on home
  have same : NativeAssignedGraftBinIndex.rows (ordinary i) ((D).trees i.val) 0=
      NativeAssignedGraftBinIndex.rows (ordinary i) (prior i) 0 := by
    rw [NativeAssignedMountedSeamUnits.root fees f eps i]
    exact NativeAssignedGraftBinIndex.timed (ordinary i) (payment i) 0
  rw [show (pages fees f eps).get i=table (ordinary i) ((D).trees i.val) from Vector.getElem_ofFn _,
    NativeAssignedGraftBinIndex.stored (division fees f eps i),List.getElem?_toArray,same,←back_rank fees f eps i (slot i a)]
  change (NativeAssignedGraftBinIndex.rows (ordinary i) (prior i) 0)[rank u]?=some (rank (bin i a))
  rw [←found]
  simpa only [Nat.zero_add] using NativeAssignedGraftBinIndex.injected (ordinary i) fill y
    (NativeFiberRefinement.port (NativeMountedCopyFibers.cell fees t y).price
      (NativeFiberRefinement.depth (NativeMountedCopyFibers.cell fees t y).marks.length)
      ⟨j.val,(j.isLt.trans_eq (NativeMountedCopyFibers.count fees t y)).trans_le (NativeFiberRefinement.depth_size _).1⟩) 0

theorem read (i : Fin f.roots.size) (a : H) (on : live a=true) (home : (atOld a).tree=i.val) :
    (build fees f eps).read a=(i.val,rank (bin i a)) := by
  have source : (build fees f eps).source a=(i.val,rank (slot i a)) :=
    (NativeAssignedRegularBank.source_key D missing G (ε:ℝ) P.guard good ε.coe_nonneg guard _
      (Bool.and_eq_true_iff.mp on).1).trans (NativeAssignedMountedSeamUnits.homeSlot fees f eps i a home)
  unfold Book.read
  rw [source,dite_eq_left i.isLt]
  change (i.val,(((pages fees f eps).get i)[rank (slot i a)]?).getD 0)=_
  rw [page fees f eps i a on home]
  rfl

private theorem volume {t u : NativeCappedForest.ClockTree} (d : Division t u) : rank.lpack t≤rank.lpack u := by
  induction d with
  | bin => exact NativeClockVolume.positive _
  | fork _ _ _ _ il ir => exact Nat.add_le_add il ir

def work (i : Fin f.roots.size) := (walk (ordinary i) ((D).trees i.val) 0 []).steps+
  2*((pages fees f eps).get i).size+1

theorem construction : ((List.finRange f.roots.size).map (work fees f eps)).sum≤7780*N := by
  let size := fun i : Fin f.roots.size => rank.lpack ((D).trees i.val)
  have each (i : Fin f.roots.size) : work fees f eps i≤5*size i := by
    have one := NativeAssignedGraftBinIndex.work (division fees f eps i)
    have two := volume (division fees f eps i)
    unfold work
    rw [show (pages fees f eps).get i=table (ordinary i) ((D).trees i.val) from Vector.getElem_ofFn _]
    change _≤5*rank.lpack ((D).trees i.val)
    omega
  have add (xs : List (Fin f.roots.size)) : (xs.map (work fees f eps)).sum≤5*(xs.map size).sum := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      simp only [List.map_cons,List.sum_cons]
      have head := each a
      omega
  have pop := NativeMountedCopyVolume.forest fees f eps
  unfold NativeMemoryCallbackVolume.population at pop
  change ((List.range f.roots.size).map (fun i => rank.lpack ((D).trees i))).sum≤_ at pop
  rw [←NativeGraftInventory.range_indices,List.map_map] at pop
  have sized : ((List.finRange f.roots.size).map size).sum≤1556*N := pop
  have bound := add (List.finRange f.roots.size)
  omega

end UndirectedSSSP.NativeAssignedMountedBinTable
