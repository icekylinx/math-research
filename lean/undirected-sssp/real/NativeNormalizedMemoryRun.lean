import NativeRetimeMemoryService
import NativeMemoryRootRoutes
/-! Every registered root of the real grafted native service runs
the normalized program. No per-root ordering, triangle, directory
pricing, or child-grid assumptions are required. -/
noncomputable section
set_option quotPrecheck false
namespace UndirectedSSSP.NativeNormalizedMemoryRun
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGraftedClocks (Forest)
open NativeGraftedNames (Directory)
open NativeMemoryGraft (Fees Output)
open NativeRetimeMemoryService (compile)
variable {n m : Nat} {s : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {ε : ℝ≥0} {f : Forest (NativeGraftPhysicalRouter.canonical q limit ε)}
  {d : Directory _ f} {fees : Fees q ε}
variable (out : Output f d fees) (eps : 0<ε)
local notation "D" => out.forest eps
local notation "P" => NativeRadialCompiler.parameters q.addresses.size
local notation "Q" => NativeMemoryCertificateGroups.query out eps
variable (δ η : ℝ) (slot : Fin (NativeMemoryJobs.capacity q (out.forest eps)))
  (j : NativeCopiedForest.Job q.addresses.size (2*NativeMemoryJobs.capacity q (out.forest eps)) (out.forest eps).count)
  (listed : j∈(NativeMemoryRegistration.raw q (NativeRadialCompiler.parameters q.addresses.size) (out.forest eps) δ η slot).jobs)

theorem normal :
    let code := compile q (P) (D) δ η slot j listed
    NativeCappedGridResidency.Normal code.depth code.program none := by
  apply NativeRetimeMemoryService.normalized_at q (P) (D) δ η slot j listed (Q) (NativeMemoryInstalledRoutes.triangle out eps)
  exact fun a ha b hb => NativeMemoryRootRoutes.numerical out eps δ η slot j listed a b ha hb

theorem actual (q : mask.Quotient) (limit : Nat) (ε : ℝ≥0) (eps : 0<ε) (δ η : ℝ)
    (slot : Fin (NativeMemoryJobs.capacity q (NativeMemoryGraft.run q limit ε eps)))
    (j : NativeCopiedForest.Job q.addresses.size (2*NativeMemoryJobs.capacity q (NativeMemoryGraft.run q limit ε eps))
      (NativeMemoryGraft.run q limit ε eps).count)
    (listed : j∈(NativeMemoryRegistration.raw q (NativeRadialCompiler.parameters q.addresses.size)
      (NativeMemoryGraft.run q limit ε eps) δ η slot).jobs) :
    let code := compile q (NativeRadialCompiler.parameters q.addresses.size) (NativeMemoryGraft.run q limit ε eps) δ η slot j listed
    NativeCappedGridResidency.Normal code.depth code.program none := by
  let f := NativeGraftedClocks.run q limit ε
  exact normal (NativeMemoryGraft.compile f (NativeGraftedNames.build f) (NativeMemoryGraft.prices q ε)) eps δ η slot j listed

end UndirectedSSSP.NativeNormalizedMemoryRun
