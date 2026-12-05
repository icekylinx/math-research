import NativeMountedMemorySlotBounds
import NativeMountedMemoryDispatch

/-! Compile a bounded per-role directory of the distinct wide source and
inner digit pairs. A receiver used by two consecutive physical callbacks
gets the very same old memory slot in both registrations. -/
noncomputable section
namespace UndirectedSSSP.NativeMountedMemoryDirectory
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Bank)
open NativeGraftedClocks (Forest)
open NativeMemoryGraft (Fees)
open NativeWideDefining (Vertex role)
open NativeOldRegistration (base)
open NativeOldFibers (fiber)
open NativeMarkedFiberJobs (marks)
open NativeMountedCopyMemory (Piece atRoot pieces)
open NativeMountedMemorySlotBounds (label)
open NativeCopiedRows (Copy)
open NativeMarkedFiberJobs (location live)
open OrderedCuts (Location rank)
open MarkTree (Site)
set_option quotPrecheck false
set_option maxHeartbeats 700000

variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : Prepared q (seed q limit) (back q limit)} {index : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} {bank : Bank q limit p index ε}
variable (fees : Fees q ε) (f : Forest bank) (eps : 0<ε)
local notation "N" => q.addresses.size
local notation "D" => NativeMountedCopyMemory.forest fees f eps
local notation "Port" => Vertex q × Fin 4
local notation "roots" => atRoot (pieces fees f eps)
local notation "tapes" => NativeMountedExteriorInstall.install f eps
local notation "array_" => fiber (D).count (marks (D).names)
local notation "K" => NativeMemoryJobs.capacity q D


def book : Vector (List (Option Port)) (8*N) :=
  (NativeOldFibers.buckets (D).count (marks (D).names)).map fun xs => xs.toList.map (label fees f eps)

local notation "dir" => book fees f eps
local notation "bucket" => fun port : Port => (dir).get (base (role q port.1)).index

theorem row (a : NativeRoles.Address N) :
    (dir).get a.index=((array_ a).toList.map (label fees f eps)) :=
  Vector.getElem_map ..

theorem probes (port : Port) : (bucket port).length≤32 := by
  change ((dir).get (base (role q port.1)).index).length≤32
  rw [row,List.length_map,Array.length_toList]
  exact NativeMountedMemorySlotBounds.size fees f eps _

/-- The positional lookup reuses the directory for the complete callback
stream. The fallback is reachable only for an unissued name. -/
def locate (data : Vector (List (Option Port)) (8*N)) (port : Port) : Fin K :=
  let j := (data.get (base (role q port.1)).index).idxOf (some port)
  if bound : j<K then ⟨j,bound⟩ else 0

def copy (port : Port) : Copy N K := ⟨role q port.1,locate fees f eps dir port⟩
local notation "c" => copy fees f eps

theorem resolves (port : Port) (z : Location (D).trees) (actual : z.tree<(D).count)
    (named : label fees f eps z=some port) :
    live (D).count (D).names (c port)=true ∧ location (D).count (D).names (D).fallback (c port)=z := by
  let a := base (role q port.1)
  let xs := array_ a
  let tags := (dir).get a.index
  let pos := tags.idxOf (some port)
  have roleAt : (D).names z.tree z.site=some (role q port.1) :=
    congrArg (Option.map (fun v : Port => role q v.1)) named
  have listed : z∈xs.toList := (NativeOldFibers.fiber_exact ..).mpr
    ⟨z.tree,actual,z.site,role q port.1,by simp only [marks,roleAt,Option.toList_some,List.mem_singleton],rfl,rfl⟩
  have tagsAt : tags=xs.toList.map (label fees f eps) := row fees f eps a
  have stored : some port∈tags := by rw [tagsAt];exact named ▸ List.mem_map_of_mem listed
  have inTags : pos<tags.length := List.idxOf_lt_length_of_mem stored
  have size_ : tags.length=xs.size := by simp only [tagsAt,List.length_map,Array.length_toList]
  have within : pos<xs.size := size_ ▸ inTags
  have limit_ : pos<K := within.trans_le (NativeOldFibers.capacity_bound (D).count (marks (D).names) a)
  have index_ : (c port).slot.val=pos := by
    change (if bound : pos<K then (⟨pos,bound⟩ : Fin K) else 0).val=pos
    rw [dif_pos limit_]
  have active : live (D).count (D).names (c port)=true := by
    apply decide_eq_true
    change (c port).slot.val<xs.size
    rwa [index_]
  refine ⟨active,?_⟩
  have found : label fees f eps xs[pos]=some port := by
    have saved : tags[pos]=some port := List.getElem_idxOf inTags
    simpa only [tagsAt,List.getElem_map,Array.getElem_toList] using saved
  have rootX := (NativeMountedMemorySlotBounds.source fees f eps a xs[pos] (Array.getElem_mem_toList within)).1
  have same := NativeMountedMemorySlotBounds.unique fees f eps rootX actual found named
  rw [NativeMarkedFiberJobs.live_read _ _ _ _ active]
  exact (getElem_congr_idx index_).trans same

local notation "where_" => location (D).count (D).names (D).fallback
local notation "par" => NativeRadialCompiler.parameters N
local notation "T" => NativeRoles.table (NativeGroupedSolve.geometry q par)

/-- The same compiled directory resolves both ends, independent of which
original occurrence asked for either endpoint. -/
structure Paid (price : ℝ) (u v : Port) : Prop where
  first : live (D).count (D).names (c u)=true
  last : live (D).count (D).names (c v)=true
  transfer : NativeOldRegistration.test price (where_ (c u)) (where_ (c v))=true

theorem seated (i : Fin f.roots.size) {u v : Port}
    (x y : Site (NativeMountedCopyFibers.tree fees (tapes f.roots[i])))
    (src : NativeMountedCopyFibers.named fees (tapes f.roots[i]) x=some u)
    (dst : NativeMountedCopyFibers.named fees (tapes f.roots[i]) y=some v)
    {price : ℝ} (cost : OrderedCuts.permits price x y) : Paid fees f eps price u v := by
  let r := f.roots[i]
  let package := NativeMountedCopyMemory.piece fees f eps r (f.member i)
  let norm := NativeMountedCopyCalendar.normalize fees f eps r (f.member i)
  let test := fun p : Piece q => ∃a b : Site p.tree,p.mark (rank a)=some u ∧
    p.mark (rank b)=some v ∧ OrderedCuts.permits price a b
  have mounted : test package := ⟨norm x,norm y,(NativeMountedCopyMemory.placed fees f eps r (f.member i) x).trans src,
    (NativeMountedCopyMemory.placed fees f eps r (f.member i) y).trans dst,NativeMountedCopyCalendar.paid fees f eps r (f.member i) cost⟩
  obtain ⟨a,b,source,target,localFee⟩ := (congrArg test (NativeMountedCopyMemory.root fees f eps i)).mpr mounted
  obtain ⟨warm,left⟩ := resolves fees f eps u ⟨i.val,a⟩ i.isLt source
  obtain ⟨hot,right⟩ := resolves fees f eps v ⟨i.val,b⟩ i.isLt target
  refine ⟨warm,hot,?_⟩
  rw [left,right]
  unfold NativeOldRegistration.test
  rw [dite_eq_left rfl]
  exact (NativeOldRegistration.localTest_exact ..).mpr localFee

def Paid.route {u v : Port} (op : NativeOldRegistration.Demand (HardeningPipeline.edges q.numerical))
    (x : Paid fees f eps (op.fee ε (par).guard T) u v) (left : role q u.1=op.tail) (right : role q v.1=op.head) :
    NativeMountedMemoryCoverage.Routed fees f eps op :=
  let a := c u
  let b := c v
  have first : (⟨op.tail,a.slot⟩ : Copy N K)=a := by rw [←left];rfl
  have last : (⟨op.head,b.slot⟩ : Copy N K)=b := by rw [←right];rfl
  ⟨a.slot,b.slot,by rw [first];exact x.first,by rw [last];exact x.last,by rw [first,last];exact x.transfer⟩

end UndirectedSSSP.NativeMountedMemoryDirectory
