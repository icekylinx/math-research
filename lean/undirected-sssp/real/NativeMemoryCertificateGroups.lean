import NativeMemoryCertificateOrder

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
local notation "source" => NativeMemoryCertificateOrigins.origin out eps
local notation "state" => NativeIntegerRouting.state (NativeShadowMerge.records q limit)
local notation "valid" => NativeIntegerRouting.good (NativeShadowMerge.records q limit)
local notation "cost" => fun e : NativeMergeHierarchy.Link (NativeMemoryGraft.sourceCount q) (NativeShadowMerge.Id q) Nat =>
  NativeRecordLegs.cost q e.id
local notation "input" => (NativeMemoryJobs.roster q (P) (D)).filter (fun a => a.role.role.real)

def group (t : NativeRecordLegs.Outer q) (u : Node t) (keep : H→Bool) : List H :=
  (((NativeMemoryJobs.orderedRoster q (P) (D)).filter (fun a => a.role.role.real)).filter
    (fun a => decide (source a∈u.tree.leaves))).filter keep

theorem actual (t : NativeRecordLegs.Outer q) (u : Node t) (keep : H→Bool) :
    group out eps t u keep=NativeCertificateCachedBills.selected (state) t (source) (input) keep u := by
  unfold group
  rw [NativeMemoryCertificateOrder.real]
  rfl

theorem live (t : NativeRecordLegs.Outer q) (u : Node t) (keep : H→Bool) (a : H)
    (member : a∈group out eps t u keep) : NativeMemoryJobs.enabled q (P) (D) a=true := by
  have listed := (List.mem_filter.mp (List.mem_filter.mp (List.mem_filter.mp member).1).1).1
  exact ((NativeMemoryJobs.roster_exact q (P) (D) a).mp
    ((NativeMemoryJobs.orderedRoster_members q (P) (D) a).mp listed)).2

def query : H→H→ℝ≥0 :=
  let cached := NativeCertificateMetricCache.query (state) (valid) (cost)
  fun a c => cached (source a) (source c)

def bill (xs : List H) : ℝ :=
  let cached := query out eps
  ((xs.zip xs.tail).map (fun pair => (cached pair.1 pair.2:ℝ))).sum

variable (root : Fin (NativeMemoryGraft.sourceCount q)) (t : NativeRecordLegs.Outer q)
  (read : (NativeIntegerRouting.state (NativeShadowMerge.records q limit)).trees.get root=some t)

include read in
theorem budget (u : Node t) (keep : H→Bool) :
    bill out eps (group out eps t u keep)≤2*(u.tree.links.map (fun e => (NativeRecordLegs.cost q e.id:ℝ))).sum := by
  rw [actual]
  exact NativeCertificateCachedBills.local_budget (state) (valid) (cost) root t read (source) (input) keep u

include read in
theorem realized (u : Node t) (keep : H→Bool) (a c : H)
    (left : a∈group out eps t u keep) (right : c∈group out eps t u keep) :
    ∃path : Leg (NativeSelectedPaths.graph q.numerical) (NativeCappedMemory.anchors q (P) (D)) a c,
      path.cost=(query out eps a c:ℝ) := by
  have paid : ∀r tree (stored : (state).trees.get r=some tree) e (inside : e∈tree.links),
      (NativeRecordLegs.edges q limit r tree stored e inside).cost≤(NativeRecordLegs.cost q e.id:ℝ) := by
    intro r tree stored e inside
    exact (Classical.choose_spec (NativeRecordLegs.link q limit r tree stored e inside)).le
  obtain ⟨path,quoted⟩ := NativeCertificateCachedBills.realized (state) (valid) (cost) root t read
    (NativeRecordLegs.edges q limit) paid (source) (input) keep u a c
    ((actual out eps t u keep) ▸ left) ((actual out eps t u keep) ▸ right)
  exact ⟨NativeMemoryCertificateOrigins.lower out eps (live out eps t u keep a left)
    (live out eps t u keep c right) path,quoted⟩

end UndirectedSSSP.NativeMemoryCertificateGroups
