import NativeSoftBodyPacketNames
import NativeSoftBodyLocalCopies

/-! Every concrete named leaf in a placed packet comes from a real
request of the same root. Named physical traversal preserves the
order of those requests through both placement passes. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyMemoryPackets
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest Handle)
open NativeSoftBodyPacketSites (Packet container tick last)
open NativeSoftBodyPacketNames (scanned requested)
open NativePhysicalExtremes (Position site)
open NativeScopedPlacements (anchor)
open NativeLaneForest (Request localRows)
open NativeCappedForest (ClockTree)
open OrderedCuts (rank original)
open MarkTree (Site)
variable {n m : Nat} {source : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es source}
variable (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (δ ε ν : ℝ) (np : 0<ν)
local notation "T" => NativeRoles.table (geometry q p)
local notation "X" => NativeMemoryJobs.family q p D δ ε ν np
local notation "req" => NativeMemoryJobs.request q p D δ ε ν
local notation "pool" => NativeMemoryJobs.requests q p D δ ε ν
local notation "frame" => NativeMemoryJobs.frames q p D δ ε ν
local notation "virt" => fun x => NativePassiveForest.virtual (rank x)

private theorem witness {trees : Nat→ClockTree} (num : Nat) (ν : ℝ) (xs : List (Request trees))
    (x : Request trees) (mem : x∈xs) (i : Fin num) (z : Site (NativePassiveForest.frames ν num xs i.val).tree)
    (same : original (NativePassiveForest.physical ν num xs x)=(i.val,rank z))
    (real : NativePassiveForest.virtual (rank (anchor x.position))=false) :
    ∃p∈localRows num xs i.val,site (NativePassiveForest.frames ν num xs i.val) p=z ∧
      NativePassiveForest.virtual (rank (anchor p))=false := by
  obtain ⟨j,x⟩ := x
  obtain ⟨h,ids⟩ := Prod.mk.inj same
  change j=i.val at h
  subst j
  exact ⟨x,NativeLaneForest.localRows_mem num xs ⟨_,x⟩ mem i.isLt,NativeFiberJobs.rank_injective _ ids,real⟩

theorem issued (i : Fin D.count) (z : Site ((frame) i.val).tree) (a : Handle q D)
    (found : NativeFiberJobs.handle X T i z=some a) :
    ∃x∈localRows D.count (pool) i.val,site ((frame) i.val) x=z ∧ (virt) (anchor x)=false := by
  obtain ⟨_,on_,priced,loc⟩ := (NativeFiberJobs.handle_iff ..).mp found
  obtain ⟨real,ticket⟩ := Bool.and_eq_true_iff.mp priced
  have member := (NativeMemoryJobs.orderedRoster_members q p D a).mpr
    ((NativeMemoryJobs.roster_exact ..).mpr ⟨(NativeRoles.ticket_iff ..).mpr (List.contains_iff_mem.mp ticket),on_⟩)
  apply witness D.count ν (pool) ((req) a) (List.mem_map_of_mem member) i z loc
  have id_ := congrArg Prod.snd (NativeLaneForest.request_key ν (NativeMemoryJobs.start q p D δ)
    (NativeMemoryJobs.targets q p D δ ε) a)
  change rank (anchor ((req) a).position)=_ at id_
  rw [id_,NativePassiveForest.virtual_code,real]
  rfl

theorem actual (i : Fin D.count) (packet : Packet (NativeLaneAnchors.tree ν (NativeMemoryJobs.oldTrees q p D δ i.val))) :
    scanned ((frame) i.val) packet (NativeFiberJobs.handle X T i)=
      requested ν _ (virt) (localRows D.count (pool) i.val) packet (NativeFiberJobs.handle X T i) :=
  NativeSoftBodyPacketNames.actual ν _ _ _ packet _ (NativeSoftBodyLocalCopies.local_unique q p D δ ε ν i)
    (issued q p D δ ε ν np i)

end UndirectedSSSP.NativeSoftBodyMemoryPackets
