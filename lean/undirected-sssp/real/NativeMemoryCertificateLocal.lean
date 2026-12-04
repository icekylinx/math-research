import NativeMemoryCertificateRouter
import NativeMemoryCertificateGroups

/-! The certificate router selects its cached local branch on genuine
memory copies in an old certificate subtree. Its actual route bills
inherit the proved twice-subtree-mass bound, with every source and
physical endpoint check discharged from the compiled graft. -/

noncomputable section
set_option maxHeartbeats 2400000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeMemoryCertificateLocal
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Bank)
open NativeGraftedClocks (Forest)
open NativeGraftedNames (Directory)
open NativeMemoryGraft (Fees)
open NativeCertificateRestrictions (Node)
open NativeClockGaps (Leg)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : Prepared q (seed q limit) (back q limit)} {index : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} {b : Bank q limit p index ε}
  {f : Forest b} {d : Directory b f} {fees : Fees q ε}
variable (out : NativeMemoryGraft.Output f d fees) (eps : 0<ε)
local notation "D" => out.forest eps
local notation "P" => NativeRadialCompiler.parameters q.addresses.size
local notation "H" => NativeMemoryJobs.Handle q (D)
local notation "src" => NativeMemoryCertificateOrigins.origin out eps

theorem decoded (a : H) (live : NativeMemoryJobs.enabled q (P) (D) a=true) :
    NativeMemoryCertificateRouter.source q (D) a=some (src a) := by
  unfold NativeMemoryCertificateRouter.source
  rw [NativeMemoryCertificateOrder.key out eps a live]
  simp only [Fin.val_castSucc,dite_eq_left (src a).isLt]

theorem fits (a : H) (live : NativeMemoryJobs.enabled q (P) (D) a=true) :
    NativeCertificateRouter.Fits (source:=NativePlanningLegs.points q)
      (points:=NativeCappedMemory.anchors q (P) (D)) a (src a) :=
  NativeMemoryCertificateOrigins.projection out eps a live

variable (fallback : ∀a c : NativeMemoryJobs.Handle q (out.forest eps),
  Leg (OriginalRows.graph (HardeningPipeline.edges q.numerical))
    (NativeCappedMemory.anchors q (NativeRadialCompiler.parameters q.addresses.size) (out.forest eps)) a c)

def roads := NativeMemoryCertificateRouter.roads q (P) (D) limit fallback

def bill (xs : List H) : ℝ := ((xs.zip xs.tail).map (fun pair => (roads out eps fallback pair.1 pair.2).cost)).sum

variable (root : Fin (NativeMemoryGraft.sourceCount q)) (t : NativeRecordLegs.Outer q)
  (stored : (NativeIntegerRouting.state (NativeShadowMerge.records q limit)).trees.get root=some t)

include stored in
theorem priced (u : Node t) (keep : H→Bool) (a c : H)
    (left : a∈NativeMemoryCertificateGroups.group out eps t u keep)
    (right : c∈NativeMemoryCertificateGroups.group out eps t u keep) :
    (roads out eps fallback a c).cost=(NativeMemoryCertificateGroups.query out eps a c:ℝ) := by
  have activeA := NativeMemoryCertificateGroups.live out eps t u keep a left
  have activeC := NativeMemoryCertificateGroups.live out eps t u keep c right
  have inA : src a∈t.leaves := u.subset (of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp left).1).2)
  have inC : src c∈t.leaves := u.subset (of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp right).1).2)
  exact NativeMemoryCertificateRouter.local_road q (P) (D) limit fallback a c (src a) (src c)
    (decoded out eps a activeA) (decoded out eps c activeC) (fits out eps a activeA) (fits out eps c activeC)
    t root stored inA inC

include stored in
theorem budget (u : Node t) (keep : H→Bool) :
    bill out eps fallback (NativeMemoryCertificateGroups.group out eps t u keep)≤
      2*(u.tree.links.map (fun e => (NativeRecordLegs.cost q e.id:ℝ))).sum := by
  have exact_ : bill out eps fallback (NativeMemoryCertificateGroups.group out eps t u keep)=
      NativeMemoryCertificateGroups.bill out eps (NativeMemoryCertificateGroups.group out eps t u keep) := by
    apply congrArg List.sum
    apply List.map_congr_left
    rintro ⟨a,c⟩ member
    obtain ⟨left,right⟩ := List.of_mem_zip member
    exact priced out eps fallback root t stored u keep a c left (List.mem_of_mem_tail right)
  rw [exact_]
  exact NativeMemoryCertificateGroups.budget out eps root t stored u keep

end UndirectedSSSP.NativeMemoryCertificateLocal
