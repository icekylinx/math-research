import NativeBaseForest
import NativeCenterWords
import NativeCappedForest

/-! The physical merge subatom is built from the actual center graph.
Zero-width components (for example a hard point's shoulder) share one
clock leaf. Each original occurrence still has its own numbered row. -/

noncomputable section

namespace UndirectedSSSP.NativeAtomMerges

open scoped NNReal
open NativeLocalCenters (Occurrence Defining Link center number)
open NativeCappedForest (ClockTree)
open NativeRoles (Address)
open NativeOldRegistration (Demand)
open MarkTree (Site)
open OrderedCuts (Hierarchy Below Location permits)
open CompleteNativeGrid (PositiveWidths)
open SSSP.OrderedGrouping.Costs (sort sort_correct sort_comparisons)

structure View (t : ClockTree) where
  tree : ClockTree
  site : Site t → Site tree
  positive : PositiveWidths tree
  below : ∀ {limit}, Below limit t → Below limit tree
  ordered : Hierarchy t → Hierarchy tree
  paid : ∀ {fee} (x y : Site t), permits fee x y → permits fee (site x) (site y)

private def atJoin {l r : ClockTree} {h : ℝ} (lv : View l) (rv : View r) :
    Site (l.join h r) → Site (lv.tree.join h rv.tree)
  | .left x => .left (lv.site x)
  | .right x => .right (rv.site x)

private def positiveJoin {l r : ClockTree} {h : ℝ} (hp : 0<h) (lv : View l) (rv : View r) :
    View (l.join h r) where
  tree := lv.tree.join h rv.tree
  site := atJoin lv rv
  positive := ⟨hp,lv.positive,rv.positive⟩
  below _ := by
    rename_i limit small
    exact ⟨small.1,lv.below small.2.1,rv.below small.2.2⟩
  ordered shape := ⟨lv.below shape.1,rv.below shape.2.1,lv.ordered shape.2.2.1,rv.ordered shape.2.2.2⟩
  paid x y h := by
    cases x <;> cases y
    · exact lv.paid _ _ h
    · trivial
    · exact h
    · exact rv.paid _ _ h

/-- A zero-width joined component shares a clock site. Its input names
remain at the projections kept by the old materialized DFS table. -/
def view : (t : ClockTree) → View t
  | .vertex m => ⟨.vertex m,id,trivial,fun h => h,id,fun _ _ h => h⟩
  | .join l h r =>
    if hp : 0<h then positiveJoin hp (view l) (view r)
    else ⟨.vertex false,fun _ => .vertex false,trivial,fun _ => trivial,fun _ => trivial,fun _ _ _ => trivial⟩

abbrev contract (t : ClockTree) := (view t).tree
abbrev project {t : ClockTree} (x : Site t) := (view t).site x

theorem positive (t : ClockTree) : PositiveWidths (contract t) := (view t).positive

theorem ordered (t : ClockTree) (shape : Hierarchy t) : Hierarchy (contract t) := (view t).ordered shape

theorem project_permits {fee : ℝ} {t : ClockTree} (x y : Site t) (paid : permits fee x y) :
    permits fee (project x) (project y) := (view t).paid x y paid

variable {n m k q : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
    {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
    {ports : Fin q → Address n} {K factor : ℝ≥0}

def record (rate : ℝ≥0) (e : Link g ports K) (id : Nat) :
    NativeMergeHierarchy.Link (q+q) Nat ℝ :=
  ⟨number e.tail,number e.head,id,((rate*e.cost:ℝ≥0):ℝ)⟩

private def cmp (a b : NativeMergeHierarchy.Link (q+q) Nat ℝ) := decide (a.height≤b.height)

def stream (rate : ℝ≥0) (rows : List (Link g ports K)) :=
  sort (cmp (q := q)) (rows.zipIdx.map fun e => record rate e.1 e.2)

theorem sort_order (rate : ℝ≥0) (rows : List (Link g ports K)) :
    (stream rate rows).1.Pairwise (fun a b => a.height≤b.height) := by
  rw [stream,sort_correct]
  have tr (a b c : NativeMergeHierarchy.Link (q+q) Nat ℝ) (h : cmp a b=true) (k : cmp b c=true) :
      cmp a c=true := decide_eq_true ((of_decide_eq_true h).trans (of_decide_eq_true k))
  have total (a b : NativeMergeHierarchy.Link (q+q) Nat ℝ) : (cmp a b || cmp b a)=true := by
    simpa only [cmp,Bool.or_eq_true,decide_eq_true_eq] using le_total a.height b.height
  exact (List.pairwise_mergeSort tr total _).imp of_decide_eq_true

private theorem recorded (rate : ℝ≥0) (rows : List (Link g ports K)) (i : Fin rows.length) :
    record rate rows[i] i.val ∈ (stream rate rows).1 := by
  rw [stream,sort_correct,List.mem_mergeSort]
  apply List.mem_map.mpr
  exact ⟨(rows[i],i.val),by rw [List.mk_mem_zipIdx_iff_getElem?,List.getElem?_eq_getElem i.isLt]; rfl,rfl⟩

def build (rate : ℝ≥0) (rows : List (Link g ports K)) := NativeMergeHierarchy.build (stream rate rows).1
def roots (rate : ℝ≥0) (rows : List (Link g ports K)) (r : Nat) := contract (NativeBaseCuts.family (build rate rows) r)

def loc (rate : ℝ≥0) (rows : List (Link g ports K)) (i : Fin (q+q)) : Location (roots rate rows) :=
  let old := (NativeBaseCuts.table (build rate rows)).get i
  ⟨old.tree,project old.site⟩

theorem shape (rate : ℝ≥0) (rows : List (Link g ports K)) (r : Nat) : Hierarchy (roots rate rows r) :=
  ordered _ (NativeBaseCuts.family_ordered _ (sort_order rate rows) r)

private theorem test_project (ts : Nat → ClockTree) {fee : ℝ} (x y : Location ts)
    (paid : NativeOldRegistration.test fee x y=true) :
    NativeOldRegistration.test fee (⟨x.tree,project x.site⟩ : Location (fun r => contract (ts r)))
      ⟨y.tree,project y.site⟩=true := by
  obtain ⟨i,x⟩ := x
  obtain ⟨j,y⟩ := y
  by_cases same : i=j
  · subst j
    unfold NativeOldRegistration.test at paid ⊢
    rw [dite_eq_left rfl] at paid ⊢
    exact (NativeOldRegistration.localTest_exact fee _ _).2
      (project_permits _ _ ((NativeOldRegistration.localTest_exact fee _ _).1 paid))
  · change (if h : i=j then _ else decide (i<j))=true at paid ⊢
    simpa only [dite_eq_right same] using paid

/-- The actual two local endpoints lie in one component and pass the
same-root test at any budget covering this particular numbered row. -/
theorem physical_row (rate : ℝ≥0) (rows : List (Link g ports K)) (i : Fin rows.length)
    {fee : ℝ} (budget : ((rate*rows[i].cost : ℝ≥0):ℝ)≤fee) :
    let x := loc rate rows (number rows[i].tail)
    let y := loc rate rows (number rows[i].head)
    x.tree=y.tree ∧ NativeOldRegistration.test fee x y=true := by
  let ls := (stream rate rows).1
  let x := number rows[i].tail
  let y := number rows[i].head
  have arc : NativeMergeHierarchy.Arc ls (· ≤ fee) x y :=
    ⟨_,recorded rate rows i,budget,Or.inl ⟨rfl,rfl⟩⟩
  have path := Bottleneck.Path.cons arc (Bottleneck.Path.nil _)
  exact ⟨NativeBaseCuts.same_root ls (sort_order rate rows) _ (fun h k => h.trans k) path,
    test_project _ _ _ (NativeBaseCuts.paid ls (sort_order rate rows) path)⟩

/-- A short occurrence with real input `ε` uses exactly its physical
center-to-center link. The uniform scale `ε/5` pays its old barrier.
Neither a putative shell lift nor a per-row numerical budget is assumed. -/
theorem short_paid (one : 1≤K) (ε : ℝ≥0) (fl : 1≤factor) (rows : List (Occurrence g ports factor))
    (stubs : List (Defining g ports K)) (i : Fin rows.length) :
    let net := NativeCenterWords.plan one ε rows stubs
    let rate := ε/5
    let x := loc rate net (number (center rows[i].fromPort))
    let y := loc rate net (number (center rows[i].toPort))
    x.tree=y.tree ∧ NativeOldRegistration.test (rows[i].demand.fee ε factor (NativeRoles.table g)) x y=true := by
  let net := NativeCenterWords.plan one (ε:ℝ) rows stubs
  let j := NativeCenterWords.rowId one (ε:ℝ) rows stubs i
  have listed : net[j]=Occurrence.link one ε rows[i] := by
    change (((rows.map (Occurrence.link one (ε:ℝ)) ++ _) ++ _)[i.val])=_
    rw [List.getElem_append_left (by simp; omega),List.getElem_append_left (by simp),List.getElem_map]
    rfl
  have money := NativeBaseForest.fee g ε ε.coe_nonneg factor fl rows[i].demand
  change (ε:ℝ)*(NativeDemandWords.support g ε factor rows[i].demand:ℝ)/5≤_ at money
  have budget : (((ε/5)*net[j].cost:ℝ≥0):ℝ) ≤ rows[i].demand.fee ε factor (NativeRoles.table g) := by
    rw [listed]
    change ((ε/5:ℝ≥0):ℝ)*(NativeDemandWords.support g ε factor rows[i].demand:ℝ)≤_
    push_cast
    linarith only [money]
  simpa only [listed,Occurrence.link] using physical_row (ε/5) net j budget

theorem sort_charge (rate : ℝ≥0) (rows : List (Link g ports K)) :
    (stream rate rows).2 ≤ rows.length*Accounting.bits rows.length := by
  let xs := rows.zipIdx.map (fun e => record rate e.1 e.2)
  have size : xs.length=rows.length := by simp [xs]
  have fit : xs.length ≤ 2^Accounting.bits rows.length := size ▸ Nat.lt_log2_self.le
  simpa only [stream,xs,List.length_map,List.length_zipIdx] using sort_comparisons (cmp (q := q)) _ xs fit

end UndirectedSSSP.NativeAtomMerges
