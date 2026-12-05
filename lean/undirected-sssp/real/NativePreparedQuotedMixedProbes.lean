import NativePreparedQuotedProbeBound
import NativePreparedQuotedRouting
import NativeAssignedMixedRouting
import NativeMixedRootIncome

/-! Buy one prefix sheet per configured root once. The same route reader
is supplied to the actual prepared root compiler and to its normalized
failure meter. Each entered job pays for its own physical adjacent gaps. -/
noncomputable section
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 2000000
namespace UndirectedSSSP.NativePreparedQuotedMixedProbes
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest Handle capacity)
open NativeRetimeMixedService (Offer adjacent buckets)
open NativeCappedRecursiveCredit (budget)
open OrderedCuts (rank)
variable {n m : Nat} {src : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es src}
  (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (cfg : NativePreparedQuotedLayout.Configuration q p D)
local notation "T" => NativeRoles.table (geometry q p)
local notation "H" => Handle q D
local notation "L" => NativePreparedQuotedLayout.raw q p D cfg
local notation "G" => OriginalRows.graph (HardeningPipeline.edges q.numerical)
local notation "pts" => NativeCappedMemory.anchors q p D
local notation "J" => NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count
variable (base : ∀a b : Handle q D,NativeCertificateRouter.Quote
    (OriginalRows.graph (HardeningPipeline.edges q.numerical)) (NativeCappedMemory.anchors q p D) a b)
  (offers : List (Offer (OriginalRows.graph (HardeningPipeline.edges q.numerical)) (NativeCappedMemory.anchors q p D)))
local notation "X" => cfg.family
local notation "start" => (L).source
local notation "stock" => NativeAssignedMixedRouting.build X T start base offers
local notation "cost" => fun a b=>(adjacent base (buckets offers) a b).amount

def family : NativePreparedQuotedRouting.Family q p D cfg :=
  let shared := NativeAssignedMixedRouting.build cfg.family (NativeRoles.table (geometry q p))
    (NativePreparedQuotedLayout.raw q p D cfg).source base offers
  let ordinal := fun a : H => shared.slots.get a.index
  fun j _ => NativeRetimeMixedService.reader (shared.sheets.get j.root) ordinal base

local notation "routing" => family q p D cfg base offers
variable (j : NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count)
  (listed : j∈(NativePreparedQuotedLayout.raw q p D cfg).jobs)
local notation "code" => NativePreparedQuotedService.compile q p D cfg (family q p D cfg base offers j listed) j listed
local notation "dist" => NativeAssignedMixedRouting.metric X T start base offers j.root
local notation "fee" => (fun a b : Handle q D => (family q p D cfg base offers j listed a b).amount)
local notation "names" => j.original.location.handle
local notation "shape" => NativePreparedQuotedLayout.hierarchy q p D cfg j listed
local notation "positive" => NativePreparedQuotedLayout.positive q p D cfg j listed

theorem agrees : NativeAdjacentPhysicalPlan.Agrees
    (fun a b : Handle q D => (family q p D cfg base offers j listed a b).amount)
    (NativeAssignedMixedRouting.metric cfg.family (NativeRoles.table (geometry q p))
      (NativePreparedQuotedLayout.raw q p D cfg).source base offers j.root)
    j.original.tree j.original.location.handle := by
  obtain ⟨i,_,hit⟩ := List.mem_filterMap.mp listed
  obtain ⟨stops,have_,rfl⟩ := (NativeFiberJobs.shape ..).mp hit
  exact NativeAssignedMixedRouting.agrees X T start base offers i

theorem normalized : NativeCappedGridResidency.Normal (code).depth (code).program none :=
  NativePreparedQuotedService.normalized_at q p D cfg (routing j listed) j listed dist
    (NativeRetimeMixedService.triangle _ _) (agrees q p D cfg base offers j listed)

def debit : ℝ := 70*(rank.lpack j.original.tree:ℝ)+
  48*NativeAdjacentAllowance.bill (fun a b : Handle q D => (adjacent base (buckets offers) a b).amount)
    j.original.tree j.original.location.handle

theorem budgeted : budget (code).depth (code).program≤debit q p D base offers j := by
  let src := NativeAdjacentRetime.metric fee j.original.tree positive names
  let plan := NativeScaleClocks.allowance none (NativeScaleMass.native 2 (by decide) src)
  have initial : budget (code).depth (code).program≤4*rank.lpack j.original.tree+6*plan :=
    NativeMixedRootIncome.program (routing j listed) dist (NativeRetimeMixedService.triangle _ _) j.original.tree
      positive shape names start (agrees q p D cfg base offers j listed) (code) (Option.some_get _).symm
  have buy := NativeAdjacentAllowance.actual fee j.original.tree positive shape names
  have numerical : NativeAdjacentAllowance.bill fee j.original.tree names=NativeAdjacentAllowance.bill cost j.original.tree names := by
    obtain ⟨i,_,hit⟩ := List.mem_filterMap.mp listed
    obtain ⟨stops,have_,rfl⟩ := (NativeFiberJobs.shape ..).mp hit
    exact NativeAssignedMixedRouting.bill X T start base offers i
  change plan≤11*(rank.lpack j.original.tree:ℝ)+8*NativeAdjacentAllowance.bill fee j.original.tree names at buy
  rw [numerical] at buy
  unfold debit
  linarith only [initial,buy]

theorem failed (before : ClosedPhysicalRoot.Book H H) :
    (NativePreparedQuotedProbeBound.failed q p D cfg (routing j listed) j listed before:ℝ)≤debit q p D base offers j :=
  (NativePreparedQuotedProbeBound.root q p D cfg (routing j listed) j listed before
    (normalized q p D cfg base offers j listed)).trans (budgeted q p D cfg base offers j listed)

end UndirectedSSSP.NativePreparedQuotedMixedProbes
