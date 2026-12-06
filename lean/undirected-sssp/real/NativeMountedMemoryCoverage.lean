import NativeMountedCopyMemory
import NativeMountedCopySeats

/-! The actual copy-refined memory input contains every original role.
Its live per-base chronological slots recover every legal ordinary row
with both original physical endpoint names and the tested original fee. -/
noncomputable section
namespace UndirectedSSSP.NativeMountedMemoryCoverage
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Bank)
open NativeGraftedClocks (Root Forest Zone)
open NativeMemoryGraft (Fees)
open NativeMountedCopyMemory (Piece atRoot pieces piece)
open NativeWideDefining (Vertex role)
open NativeZeroGraft (plain item)
open NativeOrdinaryGraftedService (field address)
open NativeOldRegistration (base)
open MarkTree (Site)
open OrderedCuts (Location rank permits)
set_option maxHeartbeats 1150000
set_option quotPrecheck false

variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : Prepared q (seed q limit) (back q limit)} {index : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} {bank : Bank q limit p index ε}
variable (fees : Fees q ε) (f : Forest bank) (eps : 0<ε)
local notation "D" => NativeMountedCopyMemory.forest fees f eps
local notation "G" => NativeGroupedSolve.geometry q (NativeRadialCompiler.parameters q.addresses.size)
local notation "P" => (NativeRadialCompiler.parameters q.addresses.size).guard
local notation "F" => NativeMarkedFiberJobs.table (D).count (D).names (D).fallback
local notation "T" => NativeMountedExteriorInstall.install f eps
local notation "roots" => atRoot (pieces fees f eps)
local notation "raw" => NativeMountedCopyFibers.tree fees
local notation "mark" => NativeMountedCopyFibers.named fees

theorem native (z : Zone bank) (v : Vertex q) : (0:Fin 4)∈(field z).digits v := by
  unfold field
  split
  · simp
  · split
    next e cp =>
      split
      · apply List.mem_filter.mpr
        exact ⟨List.mem_finRange _,decide_eq_true (.inl rfl)⟩
      · simp
    next => simp

theorem mode (v : Vertex q) :
    ∃(r : Fin (D).count) (x : Site ((D).trees r.val)),(D).names r.val x=some (role q v) ∧
      (D).source r.val x=(NativeShadowGroups.embed q v).castSucc := by
  obtain ⟨i,z,inside⟩ := f.find v
  let root := f.roots[i]
  let bin := address root z v 0
  have mem := NativeOrdinaryGraftedMetric.contains root z v 0 ((NativeGraftedNames.label _ _).mpr inside) (native _ _)
  have stored : (v,0)∈((T) root).bins.get ⟨rank bin,OrderedCuts.rank_lt _⟩ := ((T) root).emitted ▸ mem
  obtain ⟨k,atK⟩ := NativeMountedCopySeats.seat fees f eps root bin v 0 stored
  let physical := NativeMountedCopyFibers.place fees ((T) root) bin k
  have tag : mark ((T) root) physical=some (v,0) :=
    (NativeMountedCopyFibers.original fees ((T) root) bin k).2.trans (congrArg some atK)
  let test := fun out : Piece q => ∃u : Site out.tree,out.mark (rank u)=some (v,0)
  have issued : test (piece fees f eps root (f.member i)) :=
    ⟨_,(NativeMountedCopyMemory.placed fees f eps root (f.member i) physical).trans tag⟩
  obtain ⟨x,named⟩ := (congrArg test (NativeMountedCopyMemory.root fees f eps i)).mpr issued
  refine ⟨i,x,?_,?_⟩
  · change ((roots i.val).mark (rank x)).map _=_
    rw [named]
    rfl
  · change NativeMountedCopyMemory.sourceId ((roots i.val).mark (rank x))=_
    rw [named]
    rfl

theorem role_covered (a : NativeRoles.Address q.addresses.size) :
    ∃(r : Fin (D).count) (x : Site ((D).trees r.val)),(D).names r.val x=some a := by
  let v := NativeWideBlocks.index (LocalCopies.native a.index .inward)
  have role_ : role q v=a := by simp only [v,role,NativeWideBlocks.decode_index,LocalCopies.native,NativeRoles.Address.decode_index]
  obtain ⟨i,x,named,_⟩ := mode fees f eps v
  exact ⟨i,x,named.trans (congrArg some role_)⟩

theorem slot {n : Nat} (data : NativeMemoryJobs.Forest n) (i : Fin data.count) (x : Site (data.trees i.val))
    (a : NativeRoles.Address n) (found : data.names i.val x=some a) :
    ∃j : Fin (NativeMarkedFiberJobs.slots data.count data.names),
      NativeMarkedFiberJobs.live data.count data.names ⟨a,j⟩=true ∧
      NativeMarkedFiberJobs.location data.count data.names data.fallback ⟨a,j⟩=⟨i.val,x⟩ := by
  let list := NativeMarkedFiberJobs.marks data.names
  apply (NativeOldFibers.location_iff data.count list data.fallback _ (NativeOldFibers.capacity_bound data.count list) (fun _ => 0) a _).mpr
  exact ⟨i.val,i.isLt,x,a,by simp [list,NativeMarkedFiberJobs.marks,found],rfl,rfl⟩

structure Routed (op : NativeOldRegistration.Demand (HardeningPipeline.edges q.numerical)) where
  left : Fin (NativeMarkedFiberJobs.slots (D).count (D).names)
  right : Fin (NativeMarkedFiberJobs.slots (D).count (D).names)
  warm : NativeMarkedFiberJobs.live (D).count (D).names ⟨op.tail,left⟩=true
  resident : NativeMarkedFiberJobs.live (D).count (D).names ⟨op.head,right⟩=true
  paid : NativeOldRegistration.test (op.fee ε P (NativeRoles.table G))
    (NativeMarkedFiberJobs.location (D).count (D).names (D).fallback ⟨op.tail,left⟩)
    (NativeMarkedFiberJobs.location (D).count (D).names (D).fallback ⟨op.head,right⟩)=true

theorem route (i : Fin f.roots.size) {u v : Vertex q × Fin 4}
    (op : NativeOldRegistration.Demand (HardeningPipeline.edges q.numerical))
    (left : role q u.1=op.tail) (right : role q v.1=op.head)
    (moved : NativeMountedCopySeats.Fired fees f eps f.roots[i] u v op (f.member i)) :
    Nonempty (Routed fees f eps op) := by
  let test := fun out : Piece q => ∃x y : Site out.tree,out.mark (rank x)=some u ∧ out.mark (rank y)=some v ∧
    permits (op.fee ε P (NativeRoles.table G)) x y
  let norm := NativeMountedCopyCalendar.normalize fees f eps f.roots[i] (f.member i)
  have reflect (x : Site (raw ((T) f.roots[i]))) :
      (piece fees f eps f.roots[i] (f.member i)).mark (rank (norm x))=mark ((T) f.roots[i]) x :=
    NativeMountedCopyMemory.placed fees f eps f.roots[i] (f.member i) x
  have issued : test (piece fees f eps f.roots[i] (f.member i)) :=
    ⟨norm moved.from_,norm moved.target,(reflect _).trans moved.left,(reflect _).trans moved.right,moved.normalized⟩
  obtain ⟨x,y,lx,ry,ok⟩ := (congrArg test (NativeMountedCopyMemory.root fees f eps i)).mpr issued
  have a : (D).names i.val x=some op.tail := by
    change ((roots i.val).mark (rank x)).map _=_
    rw [lx]
    exact congrArg some left
  have b : (D).names i.val y=some op.head := by
    change ((roots i.val).mark (rank y)).map _=_
    rw [ry]
    exact congrArg some right
  obtain ⟨j,lj,place⟩ := slot D i x op.tail a
  obtain ⟨k,rk,dest⟩ := slot D i y op.head b
  refine ⟨⟨j,k,lj,rk,?_⟩⟩
  rw [place,dest]
  unfold NativeOldRegistration.test
  rw [dite_eq_left rfl]
  exact (NativeOldRegistration.localTest_exact ..).mpr ok

end UndirectedSSSP.NativeMountedMemoryCoverage
