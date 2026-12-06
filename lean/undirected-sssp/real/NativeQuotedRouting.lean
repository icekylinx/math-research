import NativeQuotedMemoryService

/-! A prepared physical itinerary is owned by its registered root.
The quote family may therefore use a proportional per-root prefix tape
while sharing the global reverse handle directory. -/
noncomputable section
namespace UndirectedSSSP.NativeQuotedRouting
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters)
open NativeMemoryJobs (Forest capacity Handle)
variable {n m : Nat} {source : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es source}
variable (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (δ ε : ℝ) (slot : Fin (capacity q D))

abbrev Family :=
  ∀j : NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count,
    j∈(NativeMemoryRegistration.raw q p D δ ε slot).jobs→
      ∀a b : Handle q D,NativeCertificateRouter.Quote
        (OriginalRows.graph (HardeningPipeline.edges q.numerical)) (NativeCappedMemory.anchors q p D) a b

def canonical : Family q p D δ ε slot := fun _ _ => NativeMemoryPhysicalRoutes.quotes q p D

end UndirectedSSSP.NativeQuotedRouting
