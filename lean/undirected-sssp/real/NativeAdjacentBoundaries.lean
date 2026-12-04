import NativeReserveMetricBounds

/-! Adjacent real endpoints partition every binary callback tree.
Silent leaves contribute no edge. A join contributes only the last
real name on its left and the first real name on its right; each
adjacent pair is therefore billed exactly once, even in skew wrappers. -/

noncomputable section
namespace UndirectedSSSP.NativeAdjacentBoundaries
open NativeCappedForest (ClockTree)
open NativeReserveMetricBounds (names span)
open MarkTree (Site)
open scoped NNReal
variable {A : Type*}

def boundary (xs ys : List A) : List (A × A) :=
  match xs.getLast?,ys.head? with
  | some a,some b => [(a,b)]
  | _,_ => []

theorem append (xs ys : List A) :
    (xs++ys).zip (xs++ys).tail=xs.zip xs.tail++boundary xs ys++ys.zip ys.tail := by
  induction xs with
  | nil => simp [boundary]
  | cons a xs ih =>
    cases xs with
    | nil => cases ys <;> simp [boundary]
    | cons b xs =>
      simpa only [List.cons_append,List.tail_cons,List.zip_cons_cons,List.getLast?_cons_cons,
        boundary,List.head?_cons] using congrArg ((a,b)::·) ih

def edges : (t : ClockTree) → (Site t → Option A) → List (ℝ × (A × A))
  | .vertex _,_ => []
  | .join l w r,name =>
    edges l (name ∘ Site.left)++
      (boundary (names l (name ∘ Site.left)) (names r (name ∘ Site.right))).map (fun ab => (w,ab))++
      edges r (name ∘ Site.right)

theorem partition (t : ClockTree) (name : Site t → Option A) :
    (edges t name).map Prod.snd=(names t name).zip (names t name).tail := by
  induction t with
  | vertex b => cases h : name (.vertex b) <;> simp [edges,names,NativeColdLeaves.listed,h]
  | join l w r il ir =>
    have split : names (.join l w r) name=names l (name ∘ Site.left)++names r (name ∘ Site.right) := by
      simp only [names,NativeColdLeaves.listed,List.filterMap_append]
    simp only [edges,List.map_append,List.map_map,Function.comp_def,il,ir,split,append,List.map_id_fun',id_eq]

theorem total (quote : A → A → ℝ≥0) (t : ClockTree) (name : Site t → Option A) :
    ((edges t name).map (fun e => quote e.2.1 e.2.2)).sum=span quote (names t name) := by
  rw [NativeReserveMetricBounds.zipped,←partition]
  simp only [List.map_map,Function.comp_def]

theorem count (t : ClockTree) (name : Site t → Option A) :
    (edges t name).length=(names t name).length-1 := by
  have same := congrArg List.length (partition t name)
  simpa only [List.length_map,List.length_zip,List.length_tail,Nat.min_eq_right (Nat.sub_le _ _)] using same

theorem uniform (quote : A → A → ℝ≥0) (t : ClockTree) (name : Site t → Option A)
    (unit : ℝ) (positive : 0<unit) (lower : ∀e∈edges t name,unit≤e.1) :
    ((edges t name).map (fun e => (quote e.2.1 e.2.2:ℝ)/e.1)).sum≤
      (span quote (names t name):ℝ)/unit := by
  have each (e) (mem : e∈edges t name) : (quote e.2.1 e.2.2:ℝ)/e.1≤(quote e.2.1 e.2.2:ℝ)/unit :=
    div_le_div_of_nonneg_left (by positivity) positive (lower e mem)
  have sum : ((edges t name).map (fun e => (quote e.2.1 e.2.2:ℝ)/e.1)).sum≤
      ((edges t name).map (fun e => (quote e.2.1 e.2.2:ℝ)/unit)).sum := List.sum_le_sum each
  have cast_sum (xs : List (ℝ × (A × A))) (f : (ℝ × (A × A)) → ℝ≥0) :
      ((xs.map f).sum:ℝ)=(xs.map (fun x => (f x:ℝ))).sum := by
    induction xs with
    | nil => rfl
    | cons a xs ih => simp only [List.map_cons,List.sum_cons,NNReal.coe_add,ih]
  have sum_div (xs : List (ℝ × (A × A))) (f : (ℝ × (A × A)) → ℝ) :
      (xs.map (fun x => f x/unit)).sum=(xs.map f).sum/unit := by
    induction xs with
    | nil => simp
    | cons a xs ih => simp only [List.map_cons,List.sum_cons,ih,add_div]
  rw [sum_div (edges t name) (fun e => (quote e.2.1 e.2.2:ℝ)),
    ←cast_sum (edges t name) (fun e => quote e.2.1 e.2.2),total] at sum
  exact sum

end UndirectedSSSP.NativeAdjacentBoundaries
