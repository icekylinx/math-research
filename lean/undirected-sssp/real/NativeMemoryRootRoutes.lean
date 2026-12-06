import NativeMemoryRootSource

/-! The numerical quote of every real pair in an actual final job is
the common combined-certificate metric.  This discharges the local
metric premise needed to normalize the job's physical reserve table. -/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2200000
namespace UndirectedSSSP.NativeMemoryRootRoutes
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGraftedClocks (Forest)
open NativeGraftedNames (Directory)
open NativeMemoryGraft (Fees)
open NativeCappedForest (ClockTree)
open NativeReserveMetricBounds (names)
open MarkTree (Site)
open AffordablePlacement (Container)
open NativePhysicalReserveTable (subtree embed)

theorem named {A : Type*} (t : ClockTree) (name : Site t → Option A) (a : A) (mem : a∈names t name) :
    ∃u,name u=some a := by
  induction t with
  | vertex b => exact ⟨.vertex b,by simpa [names,NativeColdLeaves.listed,eq_comm] using mem⟩
  | join l w r il ir =>
    have split : names (.join l w r) name=names l (name ∘ Site.left)++names r (name ∘ Site.right) := by
      simp only [names,NativeColdLeaves.listed,List.filterMap_append]
    rw [split] at mem
    rcases List.mem_append.mp mem with left|right
    · obtain ⟨u,read⟩ := il (name ∘ Site.left) left;exact ⟨.left u,read⟩
    · obtain ⟨u,read⟩ := ir (name ∘ Site.right) right;exact ⟨.right u,read⟩

variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {ε : ℝ≥0} {f : Forest (NativeGraftPhysicalRouter.canonical q limit ε)}
  {d : Directory _ f} {fees : Fees q ε}
variable (out : NativeMemoryGraft.Output f d fees) (eps : 0<ε)
local notation "D" => out.forest eps
local notation "P" => NativeRadialCompiler.parameters q.addresses.size
local notation "H" => NativeMemoryJobs.Handle q (D)
local notation "roads" => NativeMemoryPhysicalRoutes.roads q (P) (D)
local notation "fallback" => NativeMemoryPhysicalRoutes.fallback q (P) (D)
local notation "Q" => NativeMemoryCertificateGroups.query out eps

variable (δ η : ℝ) (slot : Fin (NativeMemoryJobs.capacity q (out.forest eps)))
  (j : NativeCopiedForest.Job q.addresses.size (2*NativeMemoryJobs.capacity q (out.forest eps)) (out.forest eps).count)
  (listed : j∈(NativeMemoryRegistration.raw q (NativeRadialCompiler.parameters q.addresses.size)
    (out.forest eps) δ η slot).jobs)

include listed in
theorem priced_at (u v : Site j.original.tree) (a c : H)
    (left : j.original.location.handle u=some a) (right : j.original.location.handle v=some c) :
    (roads a c).cost=(Q a c:ℝ) := by
  obtain ⟨root,t,stored,all⟩ := NativeMemoryRootSource.job out eps δ η slot j listed
  have activeA := (NativeMemoryRootSource.handle out eps δ η slot j listed u a left).1
  have activeC := (NativeMemoryRootSource.handle out eps δ η slot j listed v c right).1
  rw [NativeMemoryInstalledRoutes.actual]
  change (NativeGraftPhysicalRouter.quote q (P) (D) (NativeGraftPhysicalRouter.canonical q limit ε)
    eps (fallback) a c).leg.cost=_
  rw [NativeCertificateRouter.Quote.priced]
  exact_mod_cast NativeGraftPhysicalRouter.select q (P) (D) (NativeGraftPhysicalRouter.canonical q limit ε)
    eps (fallback) a c (NativeMemoryCertificateLocal.decoded out eps a activeA)
    (NativeMemoryCertificateLocal.decoded out eps c activeC) (NativeMemoryCertificateLocal.fits out eps a activeA)
    (NativeMemoryCertificateLocal.fits out eps c activeC) stored (all u a left) (all v c right)

include listed in
theorem priced (a c : H) (left : a∈names j.original.tree j.original.location.handle)
    (right : c∈names j.original.tree j.original.location.handle) :
    (roads a c).cost=(Q a c:ℝ) := by
  obtain ⟨u,readA⟩ := named _ _ a left
  obtain ⟨v,readC⟩ := named _ _ c right
  exact priced_at out eps δ η slot j listed u v a c readA readC

include listed in
theorem numerical (a c : H) (left : a∈names j.original.tree j.original.location.handle)
    (right : c∈names j.original.tree j.original.location.handle) :
    NativeMemoryPhysicalRoutes.prices q (P) (D) a c=Q a c := by
  apply NNReal.coe_injective
  exact (NativeMemoryPhysicalRoutes.priced q (P) (D) a c).symm.trans
    (priced out eps δ η slot j listed a c left right)

include listed in
theorem subtree_priced (node : Container j.original.tree) (a c : H)
    (left : a∈names (subtree node) (j.original.location.handle ∘ embed node))
    (right : c∈names (subtree node) (j.original.location.handle ∘ embed node)) :
    NativePhysicalReserveTree.bill (roads a c)=Q a c := by
  obtain ⟨u,readA⟩ := named _ _ a left
  obtain ⟨v,readC⟩ := named _ _ c right
  apply NNReal.coe_injective
  change (roads a c).cost=(Q a c:ℝ)
  exact priced_at out eps δ η slot j listed (embed node u) (embed node v) a c readA readC

include listed in
theorem radius (node : Container j.original.tree) :
    (NativePhysicalReserveTree.data (roads) (subtree node)
      (j.original.location.handle ∘ embed node)).radius≤
      NativeReserveMetricBounds.span (Q) (names (subtree node) (j.original.location.handle ∘ embed node)) :=
  NativeReserveMetricBounds.radius (Q) (NativeMemoryInstalledRoutes.triangle out eps) (roads) _ _
    (fun a left c right => subtree_priced out eps δ η slot j listed node a c left right)

end UndirectedSSSP.NativeMemoryRootRoutes
