import NativeCertificateRouter
import NativeMemoryCertificateOrder
import NativeGraftCombinedBills

/-! Local physical bills for the actual reordered memory callbacks.
Every selected real group in an old native certificate subtree uses
the shared LCA cache, pays at most twice that subtree's real link fees,
and has actual original-graph legs of exactly the cached costs. -/

noncomputable section
set_option maxHeartbeats 2400000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeMemoryCertificateGroups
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
local notation "originKey" => fun a : H => NativeGraftInnerSources.old q (NativeMemoryCertificateOrigins.origin out eps a)
local notation "state" => NativeGraftCombinedRoster.state b
local notation "valid" => NativeGraftCombinedRoster.valid b eps
local notation "cost" => fun e : NativeMergeHierarchy.Link (NativeGraftCombinedNames.Count q) ℝ≥0 ℝ => e.id
local notation "input" => (NativeMemoryJobs.roster q (P) (D)).filter (fun a => a.role.role.real)

def group (t : NativeGraftInnerSources.Shape q) (u : Node t) (keep : H→Bool) : List H :=
  (((NativeMemoryJobs.orderedRoster q (P) (D)).filter (fun a => a.role.role.real)).filter
    (fun a => decide (originKey a∈u.tree.leaves))).filter keep

theorem actual (t : NativeGraftInnerSources.Shape q) (u : Node t) (keep : H→Bool) :
    group out eps t u keep=NativeCertificateCachedBills.selected (state) t (originKey) (input) keep u := by
  unfold group
  rw [NativeMemoryCertificateOrder.real]
  rfl

theorem live (t : NativeGraftInnerSources.Shape q) (u : Node t) (keep : H→Bool) (a : H)
    (member : a∈group out eps t u keep) : NativeMemoryJobs.enabled q (P) (D) a=true := by
  have listed := (List.mem_filter.mp (List.mem_filter.mp (List.mem_filter.mp member).1).1).1
  exact ((NativeMemoryJobs.roster_exact q (P) (D) a).mp
    ((NativeMemoryJobs.orderedRoster_members q (P) (D) a).mp listed)).2

def query : H→H→ℝ≥0 :=
  let cached := NativeCertificateMetricCache.query (state) (valid) (cost)
  fun a c => cached (originKey a) (originKey c)

def bill (xs : List H) : ℝ :=
  let cached := query out eps
  ((xs.zip xs.tail).map (fun pair => (cached pair.1 pair.2:ℝ))).sum

variable (root : Fin (NativeGraftCombinedNames.Count q)) (t : NativeGraftInnerSources.Shape q)
  (read : (NativeGraftCombinedRoster.state b).trees.get root=some t)

include read in
theorem budget (u : Node t) (keep : H→Bool) :
    bill out eps (group out eps t u keep)≤2*(u.tree.links.map (fun e => (e.id:ℝ))).sum := by
  rw [actual]
  exact NativeCertificateCachedBills.local_budget (state) (valid) (cost) root t read (originKey) (input) keep u

include read in
theorem realized (u : Node t) (keep : H→Bool) (a c : H)
    (left : a∈group out eps t u keep) (right : c∈group out eps t u keep) :
    ∃path : Leg (NativeSelectedPaths.graph q.numerical) (NativeCappedMemory.anchors q (P) (D)) a c,
      path.cost=(query out eps a c:ℝ) := by
  obtain ⟨path,quoted⟩ := NativeGraftCombinedBills.path b eps (originKey) (input) keep read u a c
    ((actual out eps t u keep) ▸ left) ((actual out eps t u keep) ▸ right)
  have fit (x : H) (live : NativeMemoryJobs.enabled q (P) (D) x=true) :
      NativeCertificateRouter.Fits (source:=NativeGraftCombinedNames.points q)
        (points:=NativeCappedMemory.anchors q (P) (D)) x (originKey x) :=
    let old := NativeGraftCombinedPockets.origin (NativeMemoryCertificateOrigins.origin out eps x)
    let point := NativeMemoryCertificateOrigins.projection out eps x live
    ⟨old.1.trans point.1,old.2.trans point.2⟩
  exact ⟨NativeCertificateRouter.transfer (show NativeClockGaps.Leg _ _ (originKey a) (originKey c) from
      ⟨path.horizontal,path.path,path.vertical,path.shift⟩)
    (fit a (live out eps t u keep a left)) (fit c (live out eps t u keep c right)),quoted⟩

end UndirectedSSSP.NativeMemoryCertificateGroups
