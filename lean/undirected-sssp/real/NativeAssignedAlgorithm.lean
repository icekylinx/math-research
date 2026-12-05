import NativeAssignedGraftSolve
import NativeSoftBodyHomeAgenda
import NativeAssignedMountedAnchorWork

/-! Construct the route family from the input's prepared certificate/MST
caches and shared root prefix sheets, then run the retained replay executor. This entry point takes no
routing oracle. Its correctness and recovery charge refer to its own
output arrays; the complete running-time theorem remains a separate goal. -/
noncomputable section
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1800000
namespace UndirectedSSSP.NativeAssignedAlgorithm
open scoped NNReal
open ExecutableFrontend (InputEdges)
open NativeGroupedSolve (geometry)
open NativeMemoryJobs (capacity)
open OriginalOutput (Valid IsDistance Reachable Walk UsesParent)
variable {n m : Nat} (es : InputEdges n m ℝ≥0) (s : Fin n) (limit : Nat)
local notation "q" => (ExecutableFrontend.sourceMask es s).quotient
local notation "P" => NativeRadialCompiler.parameters (q).addresses.size
local notation "D" => NativeAssignedGraftChoice.forest (q) limit
local notation "cfg" => NativeAssignedGraftChoice.configuration (q) limit
local notation "fees" => NativeMemoryGraft.prices (q) NativeGraftPassivePrices.delta
local notation "forest" => NativeGraftedClocks.run (q) limit NativeGraftPassivePrices.delta
local notation "positive" => NativeGraftPassivePrices.positive
local notation "epsilon" => NativeGraftPassivePrices.epsilon

def offers := NativeAssignedMountedAnchorOffers.offers (fees) (forest) positive epsilon

def routes : NativeAssignedGraftSolve.Routing es s limit :=
  NativeAssignedMountedAnchorOffers.routes (fees) (forest) positive epsilon

theorem routes_eq :
    routes es s limit=NativePreparedQuotedMixedProbes.family (q) (P) (D) (cfg)
      (NativeMemoryPhysicalRoutes.quotes (q) (P) (D)) (offers es s limit) :=
  NativeAssignedMountedAnchorOffers.routed (fees) (forest) positive epsilon

variable (compare : DecidableLE ℝ)

def run := NativeSoftBodyHomeAgenda.run (q) (P) (D) (cfg) (routes es s limit) compare

theorem archive :
    (run es s limit compare).opened=
        (NativePreparedQuotedAgenda.run (q) (P) (D) (cfg) (routes es s limit) compare).opened ∧
      (run es s limit compare).book=
        (NativePreparedQuotedAgenda.run (q) (P) (D) (cfg) (routes es s limit) compare).book :=
  NativeSoftBodyHomeAgenda.projected (q) (P) (D) (cfg) (routes es s limit) compare

def labels : Vector (Option ℝ≥0) (q).addresses.size :=
  Vector.ofFn (NativeCopiedOutput.answer (c:=2*capacity (q) (D))
    (HardeningPipeline.edges (q).numerical) (geometry (q) (P)).owner.get
    (run es s limit compare).book.physical)

def solve : OutputChecker.Arrays n m ℝ≥0 :=
  NativeQuotient.finish (q) (labels es s limit compare)

theorem output :
    solve es s limit compare=
      NativeAssignedGraftSolve.solve es s limit (routes es s limit) compare := by
  unfold solve labels
  rw [(archive es s limit compare).2]
  rfl

theorem checked : OutputChecker.check (solve es s limit compare) s=true := by
  rw [output]
  exact NativeAssignedGraftSolve.solve_checked es s limit (routes es s limit) compare

theorem input_edges : (solve es s limit compare).edges=es := rfl

theorem input_graph :
    (solve es s limit compare).graph=ExecutableFrontend.inputGraph es := rfl

theorem certificate :
    Valid (ExecutableFrontend.inputGraph es) s (solve es s limit compare).output := by
  have good := OutputChecker.sound (solve es s limit compare) s (checked es s limit compare)
  rw [input_graph] at good
  exact good

theorem distance (v : Fin n) (d : ℝ≥0) :
    (solve es s limit compare).labels.get v=some d ↔
      IsDistance (ExecutableFrontend.inputGraph es) s v d := by
  let good := certificate es s limit compare
  constructor
  · exact good.exact
  · intro metric
    obtain ⟨a,stored,lower⟩ := good.bound_every_walk metric.1
    have same : a=d := le_antisymm lower (metric.2 a (good.exact stored).1)
    exact same ▸ stored

theorem unreachable (v : Fin n) :
    (solve es s limit compare).labels.get v=none ↔
      ¬Reachable (ExecutableFrontend.inputGraph es) s v :=
  (certificate es s limit compare).unreachable_iff v

theorem parents (v : Fin n) (d : ℝ≥0)
    (stored : (solve es s limit compare).labels.get v=some d) :
    Walk (ExecutableFrontend.inputGraph es) (UsesParent (solve es s limit compare).output) s v d :=
  (certificate es s limit compare).attained_by_parents stored

theorem seed_work :
    let out := run es s limit compare
    out.carry.cursor.delivered≤
        2*(NativeCopiedReceipts.compiled (NativeAssignedGraftChoice.layout (q) limit)).tickets.length ∧
      out.carry.cursor.reads≤(D).count ∧
      out.carry.replay.delivered≤out.carry.replay.index.visits :=
  NativeSoftBodyHomeAgenda.seed_work (q) (P) (D) (cfg) (routes es s limit) compare

theorem checker_work : OutputChecker.tests (solve es s limit compare) s≤n+m :=
  OutputChecker.tests_le (solve es s limit compare) s

theorem recovery_work :
    let mask := ExecutableFrontend.sourceMask es s
    let root := mask.quotient
    let compact := NativeQuotient.liftSize root (labels es s limit compare)
    let rows := (OriginalRows.build es).get
    let restored := EndToEndOutput.liftWith mask root.addresses compact
    let out := TightTreeRecovery.treeRun es rows s restored
    n+(out.pops+TightTreeRecovery.nativeTests rows out+out.scans+out.records.length+2*n)≤6*m+4*n+1 :=
  EndToEndOutput.finishWith_charge (ExecutableFrontend.sourceMask es s) (q).addresses
    (NativeQuotient.liftSize (q) (labels es s limit compare))

end UndirectedSSSP.NativeAssignedAlgorithm
