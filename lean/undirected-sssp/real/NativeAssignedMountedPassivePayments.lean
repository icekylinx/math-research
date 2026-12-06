import NativePreparedQuotedCompleted
import NativeAssignedQuotedConfiguration
import NativeAssignedMountedPassivePrice

/-! Instantiate configured predecessor payment with the actual assigned
first pass and promoted passive geometry. Selected rows use their real
advancing bands and tight original edge; no payment oracle is assumed. -/
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
namespace UndirectedSSSP.NativeAssignedMountedPassivePayments
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest Handle capacity roster)
open NativeMemoryCopies (read bottom)
open NativeCopiedBoundary (label)
open NativeMemoryOperating (currentRow)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size)
  (δ : ℝ) (seed : Fin (capacity q D)) (inside : D.fallback.tree<D.count)
  (dp : 0≤δ) (guard : 1≤p.guard) (η : ℝ)
local notation "G" => geometry q p
local notation "T" => NativeRoles.table G
local notation "M" => NativeBodyMemory.fromGeometry G
local notation "H" => Handle q D
local notation "μ" => NativeMemoryRegistration.micro q
local notation "μpos" => NativeMemoryRegistration.micro_positive q
local notation "cfg" => NativeAssignedQuotedConfiguration.configuration q p D δ seed inside dp guard η (μ) (μpos)
local notation "L" => NativePreparedQuotedLayout.raw q p D (cfg)
local notation "R" => NativeCopiedReceipts.compiled L
local notation "point" => (cfg).family.clock

theorem separate (a b : (NativeMemoryJobs.Handle q D)) (ha : a∈roster q p D) (hb : b∈roster q p D) (different : a≠b) :
    OrderedCuts.original (((NativeAssignedQuotedConfiguration.configuration q p D δ seed inside dp guard η (NativeMemoryRegistration.micro q) (NativeMemoryRegistration.micro_positive q)).family.clock) a)≠OrderedCuts.original (((NativeAssignedQuotedConfiguration.configuration q p D δ seed inside dp guard η (NativeMemoryRegistration.micro q) (NativeMemoryRegistration.micro_positive q)).family.clock) b) :=
  fun eq => different (NativeAssignedPromotedJobs.unique q p D δ seed inside dp guard η (μ) a b ha hb eq)

theorem paid (dc : δ≤1/786432) (ec : η≤1/65536) (gap : 12*δ≤η)
    {a b : (NativeMemoryJobs.Handle q D)} {w : ℝ≥0} (step : NativePreparedQuotedSelection.Step q p D ((NativeAssignedQuotedConfiguration.configuration q p D δ seed inside dp guard η (NativeMemoryRegistration.micro q) (NativeMemoryRegistration.micro_positive q))) a w b) :
    NativePreparedQuotedCompleted.Paid q p D ((NativeAssignedQuotedConfiguration.configuration q p D δ seed inside dp guard η (NativeMemoryRegistration.micro q) (NativeMemoryRegistration.micro_positive q))) a b := by
  cases step with
  | edge r enabled =>
    obtain ⟨j,oa,ob⟩ := enabled.body
    obtain ⟨v,gen,pass,tailRead,headRead⟩ := enabled.selected
    obtain ⟨past,new,tail,fresh,head⟩ :=
      NativeMemoryPassiveVariants.bands q p D r v gen pass j oa ob
    have price := NativeAssignedMountedPassivePrice.actual q p D δ seed inside dp guard η
      dc ec gap r enabled.stored j oa ob enabled.virtualTail enabled.virtualHead past new
      (tailRead.trans (congrArg some tail)) fresh
      (headRead.trans (congrArg some head)) (label q r.tail.site)
    rw [enabled.tight] at price
    obtain ⟨nonnegative,clock⟩ := price
    refine ⟨_,nonnegative,clock,?_⟩
    change NativeCopiedRows.adjust (NativeRoles.table (NativeGroupedSolve.geometry q p)) (bottom (NativeBodyMemory.fromGeometry (NativeGroupedSolve.geometry q p))) r.tail (label q r.tail.site) +
        (NativeCopiedRows.adjust (NativeRoles.table (NativeGroupedSolve.geometry q p)) (bottom (NativeBodyMemory.fromGeometry (NativeGroupedSolve.geometry q p))) r.head (label q r.head.site) -
          NativeCopiedRows.adjust (NativeRoles.table (NativeGroupedSolve.geometry q p)) (bottom (NativeBodyMemory.fromGeometry (NativeGroupedSolve.geometry q p))) r.tail (label q r.tail.site)) ≤
      NativeCopiedRows.adjust (NativeRoles.table (NativeGroupedSolve.geometry q p)) (bottom (NativeBodyMemory.fromGeometry (NativeGroupedSolve.geometry q p))) r.head (label q r.head.site)
    exact le_of_eq (by ring)

variable (routing : NativePreparedQuotedRouting.Family q p D ((NativeAssignedQuotedConfiguration.configuration q p D δ seed inside dp guard η (NativeMemoryRegistration.micro q) (NativeMemoryRegistration.micro_positive q)))) (compare : DecidableLE ℝ)

include routing compare in
theorem completed (dc : δ≤1/786432) (ec : η≤1/65536) (gap : 12*δ≤η)
    {a : (NativeMemoryJobs.Handle q D)} (x : (NativePreparedQuotedObservations.Seen q p D (NativeAssignedQuotedConfiguration.configuration q p D δ seed inside dp guard η (NativeMemoryRegistration.micro q) (NativeMemoryRegistration.micro_positive q)) routing compare) a) (t : (NativeMemoryJobs.Handle q D)) (declared : t∈((NativeCopiedReceipts.compiled (NativePreparedQuotedLayout.raw q p D (NativeAssignedQuotedConfiguration.configuration q p D δ seed inside dp guard η (NativeMemoryRegistration.micro q) (NativeMemoryRegistration.micro_positive q))))).tickets)
    (written : DirectReceipts.Written (NativeCopiedReceipts.compiled (NativePreparedQuotedLayout.raw q p D (NativeAssignedQuotedConfiguration.configuration q p D δ seed inside dp guard η (NativeMemoryRegistration.micro q) (NativeMemoryRegistration.micro_positive q)))) x.record t .receipt (label q t.site))
    (funded : NativePreparedQuotedFirstReceipt.Paid q p D ((NativeAssignedQuotedConfiguration.configuration q p D δ seed inside dp guard η (NativeMemoryRegistration.micro q) (NativeMemoryRegistration.micro_positive q))) routing compare x t)
    (body : Fin ((NativeGroupedSolve.geometry q p)).bodyCount) (belongs : ((NativeGroupedSolve.geometry q p)).owner.get t.site=some body) :
    let selected := NativePreparedQuotedSelection.closure q p D ((NativeAssignedQuotedConfiguration.configuration q p D δ seed inside dp guard η (NativeMemoryRegistration.micro q) (NativeMemoryRegistration.micro_positive q))) t declared
    ∀e∈((NativePreparedQuotedAgenda.run q p D (NativeAssignedQuotedConfiguration.configuration q p D δ seed inside dp guard η (NativeMemoryRegistration.micro q) (NativeMemoryRegistration.micro_positive q)) routing compare)).opened,∀y∈e.samples,((NativeGroupedSolve.geometry q p)).owner.get y.handle.site=some body →
      selected.Complete e.job.original.location y :=
  NativePreparedQuotedCompleted.completed q p D ((NativeAssignedQuotedConfiguration.configuration q p D δ seed inside dp guard η (NativeMemoryRegistration.micro q) (NativeMemoryRegistration.micro_positive q))) routing compare x t declared written funded body belongs
    (fun edge => paid q p D δ seed inside dp guard η dc ec gap edge)


end UndirectedSSSP.NativeAssignedMountedPassivePayments
