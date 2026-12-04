import NativeSoftBodyPacketRoster
import NativeSoftBodySubtreeTape

/-! Named handles on the actual local tape of a physical packet
form an exact subsequence of the common certificate traversal. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyPacketTraversal
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest)
open NativeSoftBodyPacketSites (Packet container tick)
open NativePhysicalReserveTable (subtree embed)
variable {n m : Nat} {source : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es source}
variable (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (δ ε ν : ℝ) (np : 0<ν)
local notation "X" => NativeMemoryJobs.family q p D δ ε ν np
local notation "T" => NativeRoles.table (geometry q p)
local notation "frame" => NativeMemoryJobs.frames q p D δ ε ν

theorem actual (i : Fin D.count)
    (packet : Packet (NativeLaneAnchors.tree ν (NativeMemoryJobs.oldTrees q p D δ i.val))) :
    let c := container ((frame) i.val) packet
    (NativeColdLeaves.listed (subtree c) (fun z => NativeFiberJobs.handle X T i (embed c z))).filterMap id=
      (((NativeMemoryJobs.physicalRoster q p D).filter (fun a => a.role.role.real)).filter
        (NativeSoftBodyPacketRoster.selected q p D δ ε ν i.val (tick packet))) :=
  (NativeSoftBodySubtreeTape.part _ (NativeFiberJobs.handle X T i)).trans
    (NativeSoftBodyPacketRoster.actual q p D δ ε ν np i packet)

end UndirectedSSSP.NativeSoftBodyPacketTraversal
