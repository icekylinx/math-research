import NativeGraftCombinedSupport
import NativeGraftCombinedMetric
import NativeCertificateCachedBills

/-! The shared global quote cache bills each selected container against
its own combined subtree. Every adjacent quote (and every other pair in
the group) has an original-graph leg of exactly the cached price. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2400000
namespace UndirectedSSSP.NativeGraftCombinedBills
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Bank Entry)
open NativeCertificateRestrictions (Node)
open NativeGraftInnerSources (Shape old)
open NativeGraftCombinedNames (Count)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : Prepared q (seed q limit) (back q limit)} {index : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} (b : Bank q limit p index ε) (eps : 0<ε)
local notation "state" => NativeGraftCombinedRoster.state b
local notation "valid" => NativeGraftCombinedRoster.valid b eps
local notation "fee" => fun e : NativeMergeHierarchy.Link (Count q) ℝ≥0 ℝ => e.id
local notation "G" => NativeSelectedPaths.graph q.numerical
local notation "pts" => NativeGraftCombinedNames.points q

include eps in
theorem mass {r t} (held : (NativeGraftCombinedRoster.state b).trees.get r=some t) (u : Node t) :
    (u.tree.links.map (fun e => (e.id:ℝ))).sum≤(335/(ε:ℝ))*(u.tree.links.map (·.height)).sum := by
  have bound (xs : List (NativeMergeHierarchy.Link (Count q) ℝ≥0 ℝ)) (sub : xs⊆t.links) :
      (xs.map (fun e => (e.id:ℝ))).sum≤(335/(ε:ℝ))*(xs.map (·.height)).sum := by
    induction xs with
    | nil => simp
    | cons a as ih =>
      have price := (NativeGraftCombinedMetric.priced b eps held (sub List.mem_cons_self)).2
      simpa only [List.map_cons,List.sum_cons,mul_add] using add_le_add price (ih (fun _ h => sub (List.mem_cons_of_mem _ h)))
  exact bound _ (NativeLocalShoulders.links u)

variable {A : Type*} (source : A→Fin (Count q)) (roster : List A) (keep : A→Bool)
variable {r : Fin (Count q)} {t : Shape q} (held : (NativeGraftCombinedRoster.state b).trees.get r=some t) (u : Node t)
local notation "group" => NativeCertificateCachedBills.selected (state) t source roster keep u

include held in
theorem budget : NativeCertificateCachedBills.bill (state) (valid) (fee) source (group)≤
    2*(335/(ε:ℝ))*(u.tree.links.map (·.height)).sum := by
  have first := @NativeCertificateCachedBills.local_budget (Count q) A ℝ≥0 ℝ (state) (valid) (fee) r t held source roster keep u
  exact first.trans ((mul_le_mul_of_nonneg_left (mass b eps held u) (by norm_num : (0:ℝ)≤2)).trans_eq (mul_assoc _ _ _).symm)

include held in
theorem path (a c : A) (first : a∈group) (second : c∈group) :
    ∃leg : NativeClockGaps.Leg G (NativeCertificateCopyGaps.pointsAt source pts) a c,
      leg.cost=(NativeGraftCombinedMetric.query b eps (source a) (source c):ℝ) :=
  @NativeCertificateCachedBills.realized (Count q) A ℝ≥0 ℝ (state) (valid) (fee) r t held _ _ (NativeSelectedPaths.graph q.numerical) (NativeGraftCombinedNames.points q) (NativeGraftCombinedMetric.legs b eps)
    (fun _ _ stored _ atF => Classical.choose_spec (NativeGraftCombinedMetric.physical b eps stored atF))
    source roster keep u a c first second

end UndirectedSSSP.NativeGraftCombinedBills
