import NativeCertificateRouter
import NativeMemoryGraft
import NativeCappedMemory

/-! Select original-certificate routes for actual memory addresses.
The source directory is read before either relocation. One component
vector and one LCA metric cache are shared by every query in the forest.
The total fallback supplies only addresses whose source check fails. -/

noncomputable section
set_option maxHeartbeats 2300000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeMemoryCertificateRouter
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters)
open NativeMemoryJobs (Forest Handle)
open NativeClockGaps (Leg)
variable {n m : Nat} {s : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es s}
variable (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size)
local notation "G" => OriginalRows.graph (HardeningPipeline.edges q.numerical)
local notation "H" => Handle q D
local notation "pts" => NativeCappedMemory.anchors q p D

def source (a : H) : Option (Fin (NativeMemoryGraft.sourceCount q)) :=
  let value := (NativeMemoryJobs.copySource q D a).val
  if bound : value<NativeMemoryGraft.sourceCount q then some ⟨value,bound⟩ else none

def fee (e : NativeMergeHierarchy.Link (NativeMemoryGraft.sourceCount q) (NativeShadowMerge.Id q) Nat) : ℝ≥0 :=
  NativeRecordLegs.cost q e.id

theorem paid (limit : Nat) (root : Fin (NativeMemoryGraft.sourceCount q)) (t : NativeRecordLegs.Outer q)
    (stored : (NativeIntegerRouting.state (NativeShadowMerge.records q limit)).trees.get root=some t)
    (e : NativeMergeHierarchy.Link (NativeMemoryGraft.sourceCount q) (NativeShadowMerge.Id q) Nat) (inside : e∈t.links) :
    (NativeRecordLegs.edges q limit root t stored e inside).cost≤(fee q e:ℝ) :=
  (Classical.choose_spec (NativeRecordLegs.link q limit root t stored e inside)).le

variable (limit : Nat) (fallback : ∀a b : Handle q D,
  Leg (OriginalRows.graph (HardeningPipeline.edges q.numerical)) (NativeCappedMemory.anchors q p D) a b)

def quotes : (a b : H)→NativeCertificateRouter.Quote G (pts) a b :=
  NativeCertificateRouter.build (NativeIntegerRouting.state (NativeShadowMerge.records q limit))
    (NativeIntegerRouting.good (NativeShadowMerge.records q limit)) (fee q)
    (NativeRecordLegs.edges q limit) (paid q limit) (source q D) fallback

def prices : H→H→ℝ≥0 :=
  let table := quotes q p D limit fallback
  fun a b => (table a b).amount

def roads : ∀a b : H,Leg G (pts) a b :=
  let table := quotes q p D limit fallback
  fun a b => (table a b).leg

theorem priced (a b : H) : (roads q p D limit fallback a b).cost=(prices q p D limit fallback a b:ℝ) :=
  NativeCertificateRouter.Quote.priced _

theorem local_price (a b : H) (x y : Fin (NativeMemoryGraft.sourceCount q))
    (left : source q D a=some x) (right : source q D b=some y)
    (matchA : NativeCertificateRouter.Fits (source:=NativePlanningLegs.points q) (points:=pts) a x)
    (matchB : NativeCertificateRouter.Fits (source:=NativePlanningLegs.points q) (points:=pts) b y)
    (t : NativeRecordLegs.Outer q) (r : Fin (NativeMemoryGraft.sourceCount q))
    (stored : (NativeIntegerRouting.state (NativeShadowMerge.records q limit)).trees.get r=some t)
    (inA : x∈t.leaves) (inB : y∈t.leaves) :
    prices q p D limit fallback a b=
      NativeCertificateMetricCache.query (NativeIntegerRouting.state (NativeShadowMerge.records q limit))
        (NativeIntegerRouting.good (NativeShadowMerge.records q limit)) (fee q) x y :=
  NativeCertificateRouter.local_price _ _ _ _ _ _ _ a b x y left right matchA matchB t r stored inA inB

theorem local_road (a b : H) (x y : Fin (NativeMemoryGraft.sourceCount q))
    (left : source q D a=some x) (right : source q D b=some y)
    (matchA : NativeCertificateRouter.Fits (source:=NativePlanningLegs.points q) (points:=pts) a x)
    (matchB : NativeCertificateRouter.Fits (source:=NativePlanningLegs.points q) (points:=pts) b y)
    (t : NativeRecordLegs.Outer q) (r : Fin (NativeMemoryGraft.sourceCount q))
    (stored : (NativeIntegerRouting.state (NativeShadowMerge.records q limit)).trees.get r=some t)
    (inA : x∈t.leaves) (inB : y∈t.leaves) :
    (roads q p D limit fallback a b).cost=
      (NativeCertificateMetricCache.query (NativeIntegerRouting.state (NativeShadowMerge.records q limit))
        (NativeIntegerRouting.good (NativeShadowMerge.records q limit)) (fee q) x y:ℝ) := by
  rw [priced,local_price q p D limit fallback a b x y left right matchA matchB t r stored inA inB]

end UndirectedSSSP.NativeMemoryCertificateRouter
