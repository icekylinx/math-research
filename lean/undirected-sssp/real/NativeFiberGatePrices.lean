import NativeFiberRefinement
import NativeBaseWidths

/-! Every generated native row has a strictly positive fee, including
host wakes and all original-edge directions. Bucket the fees once by
their physical sending base. A zero-class replacement uses the minimum
over its own named bases and an arbitrary positive ceiling. Therefore
every actual row within that old leaf pays in both directions. -/

noncomputable section
namespace UndirectedSSSP.NativeFiberGatePrices
open scoped NNReal
open NativeRoles (Address)
open NativeDemandWords (Request)
open NativeOldRegistration (base test)
open MarkTree (Site)
open OrderedCuts (Location)
open NativeCappedForest (ClockTree)
open NativeFiberRefinement (tree address)
variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m} {p : OriginalMarks.Prepared es s k}
  (g : HardeningPipeline.Geometry es p) (ε : ℝ) (factor : ℝ≥0)

theorem fee_positive (pos : ∀ i, 0<(es i).cost) (ep : 0<ε) (large : 1≤factor) {e : Request es}
    (real : e.Generated factor (NativeRoles.table g)) : 0<e.fee ε factor (NativeRoles.table g) :=
  (NativeBaseWidths.link_positive g pos ε ep factor e real).trans_le (NativeBaseForest.fee g ε ep.le factor large e)

private def minimum {A : Type*} (maxPrice : ℝ) (cost : A → ℝ) (items : List A) :=
  items.foldr (fun a rest => min (cost a) rest) maxPrice

private theorem min_positive {A : Type*} {ceiling : ℝ} (good : 0<ceiling) (cost : A → ℝ)
    (items : List A) (paid : ∀ a∈items, 0<cost a) : 0<minimum ceiling cost items := by
  induction items with
  | nil => exact good
  | cons x xs ih => exact lt_min (paid x List.mem_cons_self) (ih (fun a h => paid a (List.mem_cons_of_mem _ h)))

private theorem min_member {A : Type*} (ceiling : ℝ) (cost : A → ℝ) {items : List A} {a : A} (contains : a∈items) :
    minimum ceiling cost items≤cost a := by
  induction items with
  | nil => contradiction
  | cons x xs ih =>
    rcases List.mem_cons.mp contains with rfl | later
    · exact min_le_left ..
    · exact (min_le_right ..).trans (ih later)

def table (ceiling : ℝ) : Vector ℝ (8*n) :=
  let byBase := BusinessIndex.bucketed (fun e : Request es => some e.tail.index) (NativeBaseForest.demands g factor)
  byBase.map (minimum ceiling (fun e => e.fee ε factor (NativeRoles.table g)))

private theorem table_cell (ceiling : ℝ) (a : Address n) :
    (table g ε factor ceiling).get a.index = minimum ceiling (fun e => e.fee ε factor (NativeRoles.table g))
      ((NativeBaseForest.demands g factor).filter fun e => decide (e.tail.index = a.index)) := by
  let byBase := BusinessIndex.bucketed (fun e : Request es => some e.tail.index) (NativeBaseForest.demands g factor)
  have read : (table g ε factor ceiling).get a.index = minimum ceiling (fun e => e.fee ε factor (NativeRoles.table g))
      (byBase.get a.index) := Vector.getElem_map ..
  rw [read]
  unfold byBase
  rw [BusinessIndex.bucketed_at]
  simp

theorem table_positive (ceiling : ℝ) (cp : 0<ceiling) (pos : ∀ i,0<(es i).cost) (ep : 0<ε) (large : 1≤factor) (a : Address n) :
    0<(table g ε factor ceiling).get a.index := by
  rw [table_cell]
  apply min_positive cp
  intro e h
  exact fee_positive g ε factor pos ep large ((NativeBaseForest.demands_exact g factor e).mp (List.mem_filter.mp h).1)

theorem table_le (ceiling : ℝ) {e : Request es} (real : e.Generated factor (NativeRoles.table g)) :
    (table g ε factor ceiling).get e.tail.index ≤ e.fee ε factor (NativeRoles.table g) := by
  rw [table_cell]
  exact min_member _ _ (List.mem_filter.mpr ⟨(NativeBaseForest.demands_exact g factor e).mpr real,by simp⟩)

def price (ceiling : ℝ) (names : List (Address n)) := minimum ceiling (fun a => (table g ε factor ceiling).get (base a).index) names

theorem positive (ceiling : ℝ) (cp : 0<ceiling) (pos : ∀ i,0<(es i).cost) (ep : 0<ε) (large : 1≤factor) (names : List (Address n)) :
    0<price g ε factor ceiling names := min_positive cp _ _ (fun a _ => table_positive g ε factor ceiling cp pos ep large (base a))

theorem pays (ceiling : ℝ) {e : Request es} (real : e.Generated factor (NativeRoles.table g))
    (names : List (Address n)) (i : Fin names.length) (atTail : base (names.get i)=e.tail) :
    price g ε factor ceiling names ≤ e.fee ε factor (NativeRoles.table g) := by
  have small := min_member ceiling (fun a => (table g ε factor ceiling).get (base a).index) (List.get_mem names i)
  rw [atTail] at small
  exact small.trans (table_le g ε factor ceiling real)

variable {outer : Nat → ClockTree}
variable (marks : NativeOldFibers.Marks n outer) (ceiling : ℝ)
abbrev rate (r : Nat) (x : Site (outer r)) := price g ε factor ceiling (marks r x)
abbrev forest (r : Nat) := tree (marks r) (rate g ε factor marks ceiling r)
def point (r : Nat) (x : Site (outer r)) (i : Fin (marks r x).length) : Location (forest g ε factor marks ceiling) :=
  ⟨r,address (marks r) (rate g ε factor marks ceiling r) x i⟩

/-- Every actual old test lifts to its distinct physical callback
positions, including both directions between any co-located names.
There is no per-row zero-order premise for the real execution rows. -/
theorem transport {e : Request es} (real : e.Generated factor (NativeRoles.table g))
    (l r : Nat) (x : Site (outer l)) (y : Site (outer r)) (i : Fin (marks l x).length) (j : Fin (marks r y).length)
    (atTail : base ((marks l x).get i) = e.tail)
    (old : test (e.fee ε factor (NativeRoles.table g)) (⟨l,x⟩ : Location outer) ⟨r,y⟩ = true) :
    test (e.fee ε factor (NativeRoles.table g)) (point g ε factor marks ceiling l x i) (point g ε factor marks ceiling r y j) = true := by
  by_cases same : l=r
  · subst r
    change (if h : l=l then _ else _) = true at old
    rw [dite_eq_left rfl] at old
    change (if h : l=l then _ else _) = true
    rw [dite_eq_left rfl]
    apply (NativeOldRegistration.localTest_exact ..).mpr
    by_cases equal : x=y
    · subst y
      exact NativeFiberRefinement.inside _ _ x i j (.inr (pays g ε factor ceiling real _ i atTail))
    · exact NativeFiberRefinement.outside _ _ x y equal ((NativeOldRegistration.localTest_exact ..).mp old) i j
  · change (if h : l=r then _ else _) = true at old ⊢
    rw [dite_eq_right same] at old ⊢
    exact old

end UndirectedSSSP.NativeFiberGatePrices
