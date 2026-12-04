import NativeSoftBodyPhysicalRanks
import NativeSoftBodyPlacementIdentity
import NativeSoftBodyEulerQueries

/-! Connect the one-pass placement ordinal allocator to the actual
ordered memory roster. Distinct copy identities and all physical group
sizes are discharged on the computed placement, including virtual lanes. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyMemoryRanks
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters)
open NativeMemoryJobs (Forest Handle)
open NativeSoftBodyPhysicalRanks (Directory Input reference build lookup)
open NativeLaneForest (localRows)
open NativeSoftBodyEulerQueries (leaf)
open NativeSoftBodyEulerWords (name)
open AffordablePlacement (Container span)
open NativeCappedForest (ClockTree)
open MarkTree (Site)
open OrderedCuts (rank)
variable {n m : Nat} {source : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es source}
variable (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (δ ε ν : ℝ)
local notation "old" => NativeMemoryJobs.oldTrees q p D δ
local notation "frame" => NativeMemoryJobs.frames q p D δ ε ν
local notation "req" => NativeMemoryJobs.request q p D δ ε ν
local notation "pool" => NativeMemoryJobs.requests q p D δ ε ν
local notation "clock" => NativeMemoryJobs.clock q p D δ ε ν

def laneTree (i : Nat) := NativeLaneAnchors.tree ν ((old) i)
def virtual {i : Nat} (x : Site (laneTree q p D δ ν i)) := NativePassiveForest.virtual (rank x)

theorem actual (a : Handle q D) (listed : a∈NativeMemoryJobs.orderedRoster q p D) :
    let z := (req) a

    let xs := localRows D.count (pool) z.root
    let dir := build (NativeSoftBodyFrameRanks.table ((frame) z.root)) (xs.map (reference (virtual q p D δ ν)))
    lookup dir (reference (virtual q p D δ ν) z.position)=rank ((clock) a).site := by
  intro z xs dir
  have enabled := ((NativeMemoryJobs.roster_exact q p D a).mp ((NativeMemoryJobs.orderedRoster_members ..).mp listed)).2
  have valid := NativeMemoryJobs.root_valid q p D δ a enabled
  have mem : z.position∈xs := NativeLaneForest.localRows_mem D.count (pool) z (List.mem_map_of_mem listed) valid
  exact NativeSoftBodyPhysicalRanks.actual ν (laneTree q p D δ ν z.root) (virtual q p D δ ν) xs z.position mem
    (fun y atY eq => NativeSoftBodyPlacementIdentity.local_unique q p D δ ε ν z.root _ _ atY mem eq)

theorem word (a : Handle q D) (listed : a∈NativeMemoryJobs.orderedRoster q p D) :
    let z := (req) a
    let xs := localRows D.count (pool) z.root
    let dir := build (NativeSoftBodyFrameRanks.table ((frame) z.root)) (xs.map (reference (virtual q p D δ ν)))
    let physical := lookup dir (reference (virtual q p D δ ν) z.position)
    leaf (NativeSoftBodyEulerQueries.build ((frame) z.root).tree) physical=name 0 0 (Container.leaf ((clock) a).site) := by
  intro z xs dir physical
  have same : physical=rank ((clock) a).site := actual q p D δ ε ν a listed
  rw [same]
  exact NativeSoftBodyEulerQueries.leaf_exact _

end UndirectedSSSP.NativeSoftBodyMemoryRanks
