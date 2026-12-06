import NativeBaseCuts
import NativeDemandWords
import SSSP.GroupingCosts

/-! The ordinary full-support base case of the old-forest compiler. Use all
numbered operations and finite host wakes of the hardening output, with a
uniformly rescaled natural support at each merge. Isolated roles remain
singleton roots. Sorting all support rows gives an explicit comparison
bound for this base case. -/

noncomputable section

namespace UndirectedSSSP.NativeBaseForest

open scoped NNReal
open NativeRoles (Address)
open NativeDemandWords (Request)
open NativeOldRegistration (Demand Fibers Rows)
open NativeMergeHierarchy (Link)
open SSSP.OrderedGrouping.Costs (sort sort_correct sort_comparisons)

variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
    {p : OriginalMarks.Prepared es s k} (g : HardeningPipeline.Geometry es p)

def demands (factor : ℝ≥0) : List (Request es) :=
  ((NativeRoles.operations (HardeningPipeline.edges es) (NativeRoles.table g) factor).zipIdx.map
    (fun e => .original e.2 e.1)) ++ (NativeRoles.wakes (NativeRoles.table g)).map Demand.host

theorem demands_exact (factor : ℝ≥0) (e : Request es) :
    e ∈ demands g factor ↔ e.Generated factor (NativeRoles.table g) := by
  cases e <;> simp [demands,Demand.Generated,List.mem_map]

theorem demand_volume (factor : ℝ≥0) : (demands g factor).length ≤ 64*m+n := by
  simp only [demands,List.length_append,List.length_map,List.length_zipIdx]
  exact Nat.add_le_add (NativeRoles.operations_size _ _) (NativeRoles.wakes_size _)

/-- Both the merge edge ID and its old base endpoints are retained. -/
def link (ε : ℝ) (factor : ℝ≥0) (e : Request es) : Link (8*n) (Request es) ℝ :=
  ⟨e.tail.index,e.head.index,e,ε*(NativeDemandWords.support g ε factor e : ℝ)/5⟩

theorem fee (ε : ℝ) (ep : 0≤ε) (factor : ℝ≥0) (fl : 1≤factor) (e : Request es) :
    (link g ε factor e).height ≤ e.fee ε factor (NativeRoles.table g) := by
  cases e with
  | original ord op =>
    have paid := NativeDelays.geometry_support_le ep fl g op
    change ε*((NativeDelays.operation ε factor (NativeRoles.table g) op).support : ℝ)/5 ≤ _
    change _ ≤ (NativeDelays.operation ε factor (NativeRoles.table g) op).barrier
    linarith only [paid]
  | host wake =>
    have paid := NativeDelays.hook_support_le ε (NativeRoles.table g) wake
    let row := NativeDelays.hook ε (NativeRoles.table g) wake
    have nonneg : 0≤ε*(row.support:ℝ) := mul_nonneg ep row.support.coe_nonneg
    change ε*(row.support:ℝ)≤2*row.barrier at paid
    change ε*(row.support:ℝ)/5≤row.barrier
    linarith only [paid,nonneg]

private def leHeight {I : Type*} (a b : Link n I ℝ) := decide (a.height≤b.height)

def order (ε : ℝ) (factor : ℝ≥0) := sort leHeight ((demands g factor).map (link g ε factor))

theorem order_perm (ε : ℝ) (factor : ℝ≥0) : (order g ε factor).1.Perm ((demands g factor).map (link g ε factor)) := by
  rw [order,sort_correct]
  exact List.mergeSort_perm _ _

theorem ordered (ε : ℝ) (factor : ℝ≥0) : (order g ε factor).1.Pairwise (fun a b => a.height≤b.height) := by
  rw [order,sort_correct]
  have trans (a b c : Link (8*n) (Request es) ℝ) (h : leHeight a b=true) (j : leHeight b c=true) : leHeight a c=true :=
    decide_eq_true ((of_decide_eq_true h).trans (of_decide_eq_true j))
  have total (a b : Link (8*n) (Request es) ℝ) : (leHeight a b || leHeight b a)=true := by
    simpa only [leHeight,Bool.or_eq_true,decide_eq_true_eq] using le_total a.height b.height
  exact (List.pairwise_mergeSort trans total _).imp of_decide_eq_true

theorem sort_charge (ε : ℝ) (factor : ℝ≥0) :
    (order g ε factor).2 ≤ (demands g factor).length * Accounting.bits (demands g factor).length := by
  let xs := (demands g factor).map (link g ε factor)
  have fit : xs.length ≤ 2 ^ Accounting.bits (demands g factor).length := by
    rw [show xs.length=(demands g factor).length from List.length_map _]
    exact Nat.lt_log2_self.le
  simpa only [order,xs,List.length_map] using sort_comparisons leHeight _ xs fit

def build (ε : ℝ) (factor : ℝ≥0) := NativeMergeHierarchy.build (order g ε factor).1
def trees (ε : ℝ) (factor : ℝ≥0) := NativeBaseCuts.family (build g ε factor)
def fibers (ε : ℝ) (factor : ℝ≥0) : Fibers n 1 (trees g ε factor) :=
  let locations := NativeBaseCuts.table (build g ε factor)
  ⟨fun _ => 0,fun a _ => locations.get a.index,fun _ _ _ _ => .inr ⟨rfl,le_rfl⟩⟩

theorem shape (ε : ℝ) (factor : ℝ≥0) (r : Nat) : OrderedCuts.Hierarchy (trees g ε factor r) :=
  NativeBaseCuts.family_ordered _ (ordered g ε factor) r

theorem passes (ε : ℝ) (ep : 0≤ε) (factor : ℝ≥0) (fl : 1≤factor) (e : Request es)
    (gen : e.Generated factor (NativeRoles.table g)) :
    let F := fibers g ε factor
    NativeOldRegistration.test (e.fee ε factor (NativeRoles.table g)) (F.location e.tail 0) (F.location e.head 0)=true := by
  let ls := (order g ε factor).1
  have listed : link g ε factor e ∈ ls := (order_perm g ε factor).mem_iff.2
    (List.mem_map.mpr ⟨e,(demands_exact g factor e).2 gen,rfl⟩)
  have arc : NativeMergeHierarchy.Arc ls (· ≤ e.fee ε factor (NativeRoles.table g)) e.tail.index e.head.index :=
    ⟨_,listed,fee g ε ep factor fl e,.inl ⟨rfl,rfl⟩⟩
  exact NativeBaseCuts.paid ls (ordered g ε factor) (.cons arc (.nil _))

/-- Every word lifts to the actual occupied slot, for any source and
any subset of the generated operations. -/
theorem word_lift (ε : ℝ) (ep : 0≤ε) (factor : ℝ≥0) (fl : 1≤factor)
    (selected : Request es → Prop) (generated : ∀ e, selected e → e.Generated factor (NativeRoles.table g))
    {x y : Address n} (w : Addresses.Word (Rows (fibers g ε factor) ε factor (NativeRoles.table g) selected) x y) :
    Addresses.Lift 0 w 0 := by
  induction w with
  | nil => rfl
  | snoc _ _ member _ ih =>
    obtain ⟨e,sel,rfl⟩ := member
    refine ⟨0,ih,?_⟩
    apply (NativeOldRegistration.test_exact (shape g ε factor) _ _ _).1
    exact passes g ε ep factor fl e (generated _ sel)

theorem installed (ε : ℝ) (ep : 0≤ε) (factor : ℝ≥0) (fl : 1≤factor)
    (container : NativeCopiedRows.Copy n 1 → Nat) (e : Request es) (gen : e.Generated factor (NativeRoles.table g)) :
    NativeOldRegistration.Installed (fibers g ε factor) container ε factor (NativeRoles.table g) (fun _ => 0) e :=
  NativeOldRegistration.installed_of_test _ container ε factor _ _ (fun _ => le_rfl) e gen
    (passes g ε ep factor fl e gen)

end UndirectedSSSP.NativeBaseForest
