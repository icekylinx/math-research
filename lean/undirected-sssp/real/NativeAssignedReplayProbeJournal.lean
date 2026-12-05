import NativeAssignedReplaySolve
import NativePreparedQuotedProbeJournal

/-! The root failure measure is read on the exact mounted replay used by
the output checker. Each entered occurrence supplies its actual incoming
book and its own compiled route. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2000000
namespace UndirectedSSSP.NativeAssignedReplayProbeJournal
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeMemoryJobs (Handle)
open NativeRetimeMixedService (Offer)
open OrderedCuts (rank)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (limit : Nat)
local notation "P" => NativeRadialCompiler.parameters q.addresses.size
local notation "D" => NativeAssignedGraftChoice.forest q limit
local notation "cfg" => NativeAssignedGraftChoice.configuration q limit
local notation "L" => NativeAssignedGraftChoice.layout q limit
local notation "H" => Handle q D
local notation "G" => OriginalRows.graph (HardeningPipeline.edges q.numerical)
local notation "pts" => NativeCappedMemory.anchors q P D
variable (base : ∀a b : Handle q (NativeAssignedGraftChoice.forest q limit),NativeCertificateRouter.Quote
    (OriginalRows.graph (HardeningPipeline.edges q.numerical))
    (NativeCappedMemory.anchors q (NativeRadialCompiler.parameters q.addresses.size) (NativeAssignedGraftChoice.forest q limit)) a b)
  (offers : List (Offer (OriginalRows.graph (HardeningPipeline.edges q.numerical))
    (NativeCappedMemory.anchors q (NativeRadialCompiler.parameters q.addresses.size) (NativeAssignedGraftChoice.forest q limit))))
local notation "route" => NativePreparedQuotedMixedProbes.family q P D (cfg) base offers
variable (compare : DecidableLE ℝ)
local notation "out" => NativeAssignedReplaySolve.execute q limit (route) compare

def failures := ((out).opened.map (NativePreparedQuotedProbeJournal.count q P D (cfg) (route))).sum

theorem mounted :
    (failures q limit base offers compare:ℝ)≤70*((L).jobs.map (fun j=>(rank.lpack j.original.tree:ℝ))).sum+
      48*((L).jobs.map (NativePreparedQuotedProbeJournal.gaps q P D base offers)).sum := by
  unfold failures
  rw [(NativeAssignedReplaySolve.archive q limit (route) compare).1]
  exact NativePreparedQuotedProbeJournal.opened q P D (cfg) base offers compare

theorem checked : OutputChecker.check (NativeAssignedReplaySolve.finish q limit (route) compare) s=true :=
  NativeAssignedReplaySolve.checked q limit (route) compare

end UndirectedSSSP.NativeAssignedReplayProbeJournal
