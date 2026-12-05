import NativeAssignedRegularExecution

/-! Recover the original leaf of any live callback in an assigned-LCA
job. Therefore every live real handle remains discoverable by the new
physical inverse directory, even when several old copies share a role. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1400000
namespace UndirectedSSSP.NativeAssignedRegularCoverage
open scoped NNReal
open NativeCappedForest (ClockTree)
open NativePhysicalExtremes (Position site)
open NativeScopedPlacements (assemble anchor)
open NativeAssignedRegularWords (Entry position)
open NativeAssignedRegularScan (State Valid)
open NativeAssignedRegularPlacement (motion)
open OrderedCuts (Location original rank)
open MarkTree (Site)
open NativeRegularExtremes (Frame Side)

private theorem original_of {trees : Nat→ClockTree} (rows : ∀i,List (Position (trees i)))
    (x y : Location trees) (a : Position (trees x.tree)) (b : Position (trees y.tree))
    (ax : anchor a=x.site) (by_ : anchor b=y.site) (inA : a∈rows x.tree) (inB : b∈rows y.tree)
    (same : (x.tree,rank (site (assemble _ (rows x.tree)) a))=(y.tree,rank (site (assemble _ (rows y.tree)) b))) :
    original x=original y := by
  obtain ⟨i,x⟩ := x
  obtain ⟨j,y⟩ := y
  obtain ⟨home,num⟩ := Prod.mk.inj same
  change i=j at home
  subst j
  have h := NativeScopedPlacements.separate (trees i) (rows i) inA inB (NativeFiberJobs.rank_injective _ num)
  change anchor a=x at ax
  change anchor b=y at by_
  rw [ax,by_] at h
  subst y
  rfl

open ExecutableFrontend (InputEdges SourceMask)
open NativeMemoryJobs (Forest)
open NativeMarkedFiberJobs (slots handles live location)
open NativeGroupedSolve (Parameters geometry)
open NativeCopiedRows (Copy)
open NativeAssignedRegularRegistration (key whereAt direction allowance)
variable {n m : Nat} {src : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es src}
  (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size)
  (ε : ℝ) (start : Fin (slots D.count D.names)) (inside : D.fallback.tree<D.count) (ep : 0≤ε) (large : 1≤p.guard)
local notation "cap" => slots D.count D.names
local notation "G" => geometry q p
local notation "T" => NativeRoles.table G
local notation "H" => Copy q.addresses.size cap
local notation "missing" => NativeFiberJobs.source q start
local notation "frames" => NativeAssignedRegularForest.frame D missing G ε p.guard inside ep large
local notation "moved" => NativeAssignedRegularPayments.actual frames D.names D.fallback missing G ε p.guard inside ep large
local notation "loc" => whereAt D.names D.fallback missing
local notation "dir" => direction D.names missing
local notation "price" => allowance D.names missing T ε
local notation "scan" => NativeAssignedRegularHooks.compile D.names D.fallback missing G ε p.guard inside ep large
local notation "valid" => NativeAssignedRegularHooks.valid D.names D.fallback missing G ε p.guard inside ep large
local notation "pos" => NativeAssignedRegularPayments.nonnegative D.names missing G ε ep
local notation "move" => motion loc price dir scan valid pos
local notation "place" => position loc price dir scan valid pos

def stream (i : Nat) : List (Position (D.trees i)) :=
  if ok : i<D.count then (NativeAssignedRegularForest.localRows D missing ⟨i,ok⟩).map place else []

theorem frame_exact (i : Nat) : frames i=assemble _ (stream q p D ε start inside ep large i) := by
  unfold NativeAssignedRegularForest.frame stream
  split <;> rfl

private theorem present (a : H) (on : live D.count D.names a=true) :
    (move (key D.names a)).position∈stream q p D ε start inside ep large (loc (key D.names a)).tree := by
  let k := key D.names a
  let i := (loc k).tree
  have good : i<D.count := by
    change (loc (key D.names a)).tree<D.count
    rw [NativeAssignedRegularRegistration.old_key]
    exact (NativeMarkedFiberJobs.actual_mark D.names D.count D.fallback a on).1
  obtain ⟨r,kept,eq⟩ := NativeAssignedRegularForest.local_present D missing ⟨i,good⟩ k
    (NativeAssignedRegularForest.listed D missing a on) rfl
  change (move k).position∈stream q p D ε start inside ep large i
  rw [stream,dite_eq_left good]
  refine List.mem_map.mpr ⟨r,kept,?_⟩
  have project (j : NativeAssignedRegularRegistration.Key (count:=D.count) D.names) (same : j=k) (h : (loc j).tree=i) :
      (h ▸ (move j).position : Position (D.trees i))=(move k).position := by cases same;rfl
  exact project r.key eq r.root_eq

theorem original_keys (a b : H) (onA : live D.count D.names a=true) (onB : live D.count D.names b=true)
    (same : original (moved a)=original (moved b)) :
    original (location D.count D.names D.fallback a)=original (location D.count D.names D.fallback b) := by
  let xs := stream q p D ε start inside ep large
  let ka := key D.names a
  let kb := key D.names b
  have coords (k : NativeAssignedRegularRegistration.Key (count:=D.count) D.names) :
      rank (site (frames (loc k).tree) (move k).position)=
        rank (site (assemble _ (xs (loc k).tree)) (move k).position) := by rw [frame_exact]
  change ((loc ka).tree,rank (site (frames (loc ka).tree) (move ka).position))=
    ((loc kb).tree,rank (site (frames (loc kb).tree) (move kb).position)) at same
  rw [coords,coords] at same
  have eq := original_of xs (loc ka) (loc kb) _ _ (NativeAssignedRegularGeometry.anchored (move ka))
    (NativeAssignedRegularGeometry.anchored (move kb)) (present q p D ε start inside ep large a onA)
    (present q p D ε start inside ep large b onB) same
  simpa only [ka,kb,NativeAssignedRegularRegistration.old_key] using eq

variable (scope : Copy q.addresses.size (slots D.count D.names)→Nat) (bottom : Copy q.addresses.size (slots D.count D.names)→ℝ)
local notation "X" => NativeAssignedRegularExecution.family q p D ε start inside ep large scope bottom
local notation "S" => NativeAssignedRegularExecution.semantic q p D ε start inside ep large scope bottom
local notation "L" => NativeAssignedRegularExecution.program q p D ε start inside ep large scope bottom

theorem covers (a : H) (on : live D.count D.names a=true) (real : NativeBaseJobs.real T a.role=true) :
    NativeCopiedAdmission.Covers L a := by
  unfold NativeAssignedRegularExecution.program
  rw [NativeAssignedRegularExecution.installed]
  let current := moved a
  have ok : current.tree<D.count := by
    change (whereAt D.names D.fallback missing (key D.names a)).tree<D.count
    rw [NativeAssignedRegularRegistration.old_key]
    exact (NativeMarkedFiberJobs.actual_mark D.names D.count D.fallback a on).1
  let root : Fin D.count := ⟨current.tree,ok⟩
  apply NativeFiberJobs.covers q p S ε start a root current.site
  apply (NativeFiberJobs.handle_iff S T root current.site a).mpr
  refine ⟨?_,on,real,rfl⟩
  apply NativeFiberNameIndex.finds
  · intro x hx y hy eq
    obtain ⟨xl,xr⟩ := (NativeMarkedFiberJobs.handles_exact T D.count D.names x).mp hx
    obtain ⟨yl,yr⟩ := (NativeMarkedFiberJobs.handles_exact T D.count D.names y).mp hy
    exact NativeMarkedFiberJobs.live_unique D.names D.count D.fallback T xl yl xr yr
      (original_keys q p D ε start inside ep large x y xl yl eq)
  · exact (NativeMarkedFiberJobs.handles_exact T D.count D.names a).mpr ⟨on,real⟩
  · rfl

end UndirectedSSSP.NativeAssignedRegularCoverage
