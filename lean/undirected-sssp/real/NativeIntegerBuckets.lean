import NativeBucketQueries

/-! Stable direct-address integer passes. A constant number of passes
groups tuple keys without allocating their Cartesian product. -/
noncomputable section
namespace UndirectedSSSP.NativeIntegerBuckets
open scoped BigOperators
variable {A : Type*} {n m : Nat}

def order (key : A → Fin n) (xs : List A) : List A :=
  let buckets := BusinessIndex.bucketed (fun x => some (key x)) xs
  (List.finRange n).flatMap buckets.get

theorem view (key : A → Fin n) (xs : List A) :
    order key xs=(List.finRange n).flatMap (fun i => xs.filter (fun x => decide (key x=i))) := by
  unfold order
  apply congrArg (List.flatMap · (List.finRange n))
  funext i
  simp only [BusinessIndex.bucketed_at,Option.some.injEq]

theorem perm (key : A → Fin n) (xs : List A) : (order key xs).Perm xs := by
  classical
  apply List.perm_iff_count.mpr
  intro x
  rw [view,List.count_flatMap]
  have each (i : Fin n) : List.count x (xs.filter (fun a => decide (key a=i)))=
      if key x=i then List.count x xs else 0 := by
    by_cases same : key x=i
    · simp [same]
    · rw [ite_eq_right same,List.count_eq_zero]
      intro present
      have atX := (List.mem_filter.mp present).2
      exact same (of_decide_eq_true atX)
  simp only [Function.comp_def,each]
  rw [←List.sum_toFinset _ (List.nodup_finRange n),List.toFinset_finRange]
  simp

theorem sorted (key : A → Fin n) (xs : List A) :
    (order key xs).Pairwise (fun a b => key a≤key b) := by
  rw [view]
  apply List.pairwise_flatMap.mpr
  refine ⟨?_,?_⟩
  · intro i _
    apply List.pairwise_iff_forall_sublist.mpr
    intro a b two
    have ha : key a=i := of_decide_eq_true (List.mem_filter.mp (two.subset (by simp))).2
    have hb : key b=i := of_decide_eq_true (List.mem_filter.mp (two.subset (by simp))).2
    rw [ha,hb]
  · apply (List.pairwise_lt_finRange n).imp
    intro i j less a ha b hb
    rw [of_decide_eq_true (List.mem_filter.mp ha).2,of_decide_eq_true (List.mem_filter.mp hb).2]
    exact less.le

theorem stable (key : A → Fin n) (xs : List A) (i : Fin n) :
    (order key xs).filter (fun x => decide (key x=i))=xs.filter (fun x => decide (key x=i)) := by
  rw [view,List.filter_flatMap]
  have each (j : Fin n) :
      (xs.filter (fun x => decide (key x=j))).filter (fun x => decide (key x=i))=
        if j=i then xs.filter (fun x => decide (key x=i)) else [] := by
    by_cases eq : j=i
    · subst j; simp
    · rw [ite_eq_right eq,List.filter_eq_nil_iff]
      intro x atJ
      have jx := of_decide_eq_true (List.mem_filter.mp atJ).2
      simpa only [jx,decide_eq_true_eq] using eq
  simp only [each]
  have flat (is : List (Fin n)) (unique : is.Nodup) :
      is.flatMap (fun j => if j=i then xs.filter (fun x => decide (key x=i)) else [])=
        if i∈is then xs.filter (fun x => decide (key x=i)) else [] := by
    induction is with
    | nil => simp
    | cons j is ih =>
      obtain ⟨fresh,uniq⟩ := List.nodup_cons.mp unique
      by_cases same : j=i
      · subst j
        rw [List.flatMap_cons,ite_eq_left rfl,ih uniq,ite_eq_right fresh]
        simp
      · simp [List.flatMap_cons,same,ih uniq,Ne.symm same]
  simpa using flat (List.finRange n) (List.nodup_finRange n)

def pair (first : A → Fin n) (second : A → Fin m) (xs : List A) := order first (order second xs)

theorem pair_perm (first : A → Fin n) (second : A → Fin m) (xs : List A) :
    (pair first second xs).Perm xs := (perm first _).trans (perm second xs)

theorem pair_sorted (first : A → Fin n) (second : A → Fin m) (xs : List A) :
    (pair first second xs).Pairwise (fun a b => first a<first b ∨ first a=first b ∧ second a≤second b) := by
  unfold pair
  rw [view]
  apply List.pairwise_flatMap.mpr
  refine ⟨?_,?_⟩
  · intro i _
    apply (sorted second xs).filter (fun x => decide (first x=i)) |>.imp_of_mem
    intro a b ha hb le
    have left := of_decide_eq_true (List.mem_filter.mp ha).2
    have right := of_decide_eq_true (List.mem_filter.mp hb).2
    exact .inr ⟨left.trans right.symm,le⟩
  · apply (List.pairwise_lt_finRange n).imp
    intro i j less a ha b hb
    left
    rw [of_decide_eq_true (List.mem_filter.mp ha).2,of_decide_eq_true (List.mem_filter.mp hb).2]
    exact less

/-- Each pass initializes only its own key range and visits every input
once on insertion and once on emission. -/
def cells (key : A → Fin n) (xs : List A) := n+xs.length+(order key xs).length

theorem pair_cells (first : A → Fin n) (second : A → Fin m) (xs : List A) :
    cells second xs+cells first (order second xs)=n+m+4*xs.length := by
  simp only [cells,(perm second xs).length_eq,(perm first (order second xs)).length_eq]
  omega

end UndirectedSSSP.NativeIntegerBuckets
