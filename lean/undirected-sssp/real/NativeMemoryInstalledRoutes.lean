import NativeMemoryPhysicalRoutes
import NativeMemoryCertificateLocal
import NativeCertificateMetricLaws
import NativeReserveMetricBounds

/-! The installed physical program uses the checked local certificate
branch. Actual selected group routes and the genuine recursive physical
radius inherit its cached metric budget. No MST detour is charged to
these local groups. -/

noncomputable section
set_option maxHeartbeats 2600000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeMemoryInstalledRoutes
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
  {limit : Nat} {ε : ℝ≥0}
  {f : Forest (NativeGraftPhysicalRouter.canonical q limit ε)} {d : Directory _ f} {fees : Fees q ε}
local notation "bank" => NativeGraftPhysicalRouter.canonical q limit ε
variable (out : NativeMemoryGraft.Output f d fees) (eps : 0<ε)
local notation "D" => out.forest eps
local notation "P" => NativeRadialCompiler.parameters q.addresses.size
local notation "H" => NativeMemoryJobs.Handle q (D)
local notation "src" => fun a : H => NativeGraftInnerSources.old q (NativeMemoryCertificateOrigins.origin out eps a)
local notation "roads" => NativeMemoryPhysicalRoutes.roads q (P) (D)
local notation "fallback" => NativeMemoryPhysicalRoutes.fallback q (P) (D)


theorem actual : (roads)=NativeMemoryCertificateLocal.roads out eps (fallback) := by
  funext a c
  change (NativeGraftPhysicalRouter.run q (P) (D) (fallback) limit ε a c).leg=_
  rw [NativeGraftPhysicalRouter.installed _ _ _ _ limit ε eps]
  rfl

def bill (xs : List H) : ℝ := ((xs.zip xs.tail).map (fun pair => (roads pair.1 pair.2).cost)).sum

variable (root : Fin (NativeGraftCombinedNames.Count q)) (t : NativeGraftInnerSources.Shape q)
  (stored : (NativeGraftCombinedRoster.state (NativeGraftPhysicalRouter.canonical q limit ε)).trees.get root=some t)

include stored in
theorem priced (u : Node t) (keep : H→Bool) (a c : H)
    (left : a∈NativeMemoryCertificateGroups.group out eps t u keep)
    (right : c∈NativeMemoryCertificateGroups.group out eps t u keep) :
    (roads a c).cost=(NativeMemoryCertificateGroups.query out eps a c:ℝ) := by
  rw [actual]
  exact NativeMemoryCertificateLocal.priced out eps (fallback) root t stored u keep a c left right

include stored in
theorem budget (u : Node t) (keep : H→Bool) :
    bill out eps (NativeMemoryCertificateGroups.group out eps t u keep)≤
      2*(u.tree.links.map (fun e => (e.id:ℝ))).sum := by
  unfold bill
  rw [actual]
  exact NativeMemoryCertificateLocal.budget out eps (fallback) root t stored u keep

theorem triangle (a b c : H) :
    NativeMemoryCertificateGroups.query out eps a c≤NativeMemoryCertificateGroups.query out eps a b+
      NativeMemoryCertificateGroups.query out eps b c :=
  NativeCertificateMetricLaws.triangle _ _ _ (src a) (src b) (src c)

private theorem sum_real {A : Type*} (cost : A→ℝ≥0) (xs : List A) :
    ((xs.map cost).sum:ℝ)=(xs.map (fun x => (cost x:ℝ))).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.map_cons,List.sum_cons,NNReal.coe_add,ih]

theorem span (xs : List H) : (NativeReserveMetricBounds.span (NativeMemoryCertificateGroups.query out eps) xs:ℝ)=
    NativeMemoryCertificateGroups.bill out eps xs := by
  rw [NativeReserveMetricBounds.zipped]
  exact sum_real _ _

include stored in
theorem radius (u : Node t) (keep : H→Bool) (clock : NativeCappedForest.ClockTree)
    (name : MarkTree.Site clock→Option H)
    (order : NativeReserveMetricBounds.names clock name=NativeMemoryCertificateGroups.group out eps t u keep) :
    ((NativePhysicalReserveTree.data (roads) clock name).radius:ℝ)≤
      2*(u.tree.links.map (fun e => (e.id:ℝ))).sum := by
  have same (a : H) (atA : a∈NativeReserveMetricBounds.names clock name)
      (c : H) (atC : c∈NativeReserveMetricBounds.names clock name) :
      NativePhysicalReserveTree.bill (roads a c)=NativeMemoryCertificateGroups.query out eps a c := by
    apply NNReal.coe_injective
    change (roads a c).cost=(NativeMemoryCertificateGroups.query out eps a c:ℝ)
    exact priced out eps root t stored u keep a c (order ▸ atA) (order ▸ atC)
  have result := NativeReserveMetricBounds.radius (NativeMemoryCertificateGroups.query out eps)
    (triangle out eps) (roads) clock name same
  rw [order] at result
  have converted : ((NativePhysicalReserveTree.data (roads) clock name).radius:ℝ)≤
      (NativeReserveMetricBounds.span (NativeMemoryCertificateGroups.query out eps)
        (NativeMemoryCertificateGroups.group out eps t u keep):ℝ) := by exact_mod_cast result
  rw [span] at converted
  exact converted.trans (NativeMemoryCertificateGroups.budget out eps root t stored u keep)

end UndirectedSSSP.NativeMemoryInstalledRoutes
