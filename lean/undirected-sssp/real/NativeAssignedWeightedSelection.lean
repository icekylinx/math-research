import NativeAssignedWeightedShortcut
import NativeGraftRanks

/-! A monotone stream may repeat the same original site. Erasing adjacent
duplicates does not change a zero-self weighted bill. The surviving
strictly ordered sites form a sublist of the occupied physical tape. -/
noncomputable section
namespace UndirectedSSSP.NativeAssignedWeightedSelection
open scoped NNReal
open NativeCappedForest (ClockTree)
open NativeReserveMetricBounds (span)
open NativeVirtualRosters (lca)
open MarkTree (Site)
open OrderedCuts (rank)

def later [DecidableEq A] (last : A) : List A→List A
  | [] => []
  | x::xs => if last=x then later x xs else x::later x xs

def compact [DecidableEq A] : List A→List A
  | [] => []
  | a::xs => a::later a xs

theorem subset [DecidableEq A] (a : A) (xs : List A) : (later a xs).Sublist xs := by
  induction xs generalizing a with
  | nil => exact .slnil
  | cons b xs ih =>
    by_cases eq : a=b
    · rw [later,if_pos eq];exact .cons _ (ih b)
    · rw [later,if_neg eq];exact .cons_cons _ (ih b)

theorem saved [DecidableEq A] (price : A→A→ℝ≥0) (free : ∀x,price x x=0) (a : A) (xs : List A) :
    span price (a::later a xs)=span price (a::xs) := by
  induction xs generalizing a with
  | nil => rfl
  | cons b xs ih =>
    by_cases eq : a=b
    · subst a
      rw [later,if_pos rfl,ih]
      change _=price b b+span price (b::xs)
      rw [free,zero_add]
    · rw [later,if_neg eq]
      change price a b+span price (b::later b xs)=price a b+span price (b::xs)
      rw [ih]

theorem strict [DecidableEq A] (key : A→Nat) (inj : Function.Injective key) (a : A) (xs : List A)
    (sorted : (a::xs).Pairwise (fun p q => key p≤key q)) :
    (a::later a xs).Pairwise (fun p q => key p<key q) := by
  induction xs generalizing a with
  | nil => simp [later]
  | cons b xs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp sorted
    by_cases eq : a=b
    · subst a
      rw [later,if_pos rfl]
      exact ih b tail
    · have less : key a<key b := lt_of_le_of_ne (head b List.mem_cons_self) (fun h => eq (inj h))
      rw [later,if_neg eq]
      apply List.pairwise_cons.mpr
      refine ⟨?_,ih b tail⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl|rest
      · exact less
      · exact less.trans_le ((List.pairwise_cons.mp tail).1 u ((subset b xs).subset rest))

theorem subsequence (key : A→Nat) (xs ys : List A)
    (left : xs.Pairwise (fun a b => key a<key b)) (right : ys.Pairwise (fun a b => key a<key b))
    (present : xs⊆ys) : xs.Sublist ys := by
  induction ys generalizing xs with
  | nil =>
    cases xs with
    | nil => exact .slnil
    | cons a xs => exact (List.not_mem_nil (present List.mem_cons_self)).elim
  | cons b ys ih =>
    cases xs with
    | nil => exact List.nil_sublist _
    | cons a xs =>
      obtain ⟨first,rest⟩ := List.pairwise_cons.mp left
      obtain ⟨head,tail⟩ := List.pairwise_cons.mp right
      by_cases eq : a=b
      · subst b
        apply List.Sublist.cons_cons
        apply ih xs rest tail
        intro v hv
        rcases List.mem_cons.mp (present (List.mem_cons_of_mem _ hv)) with same|holds
        · exact ((first v hv).ne (congrArg key same.symm)).elim
        · exact holds
      · have ay : a∈ys := (List.mem_cons.mp (present List.mem_cons_self)).resolve_left eq
        apply List.Sublist.cons
        apply ih (a::xs) (List.pairwise_cons.mpr ⟨first,rest⟩) tail
        intro v hv
        rcases List.mem_cons.mp (present hv) with same|holds
        · rcases List.mem_cons.mp hv with rfl|inTail
          · exact (eq same).elim
          · exact ((first v inTail).asymm (by simpa only [same] using head a ay)).elim
        · exact holds

variable {t : ClockTree} (metric : Site t→Site t→ℝ≥0)
def rate (a b : Site t) := metric a b/(lca a b).height.toNNReal

private theorem mapped (xs : List (Site t)) :
    span (NativeAssignedWeightedShortcut.normalized metric) (xs.map (fun x => (x,x)))=span (rate metric) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys => exact congrArg (fun q => rate metric x y+q) ih

theorem charged (triangle : ∀a b c,metric a c≤metric a b+metric b c) (self : ∀a,metric a a=0)
    (shape : BarrierOrder.HeightOrdered t) (widths : CompleteNativeGrid.PositiveWidths t)
    (xs ys : List (Site t)) (order : xs.Pairwise (fun a b => rank a≤rank b))
    (full : ys.Pairwise (fun a b => rank a<rank b)) (live : xs⊆ys) :
    span (rate metric) xs≤span (rate metric) ys := by
  classical
  cases xs with
  | nil => exact bot_le
  | cons a xs =>
    let word := a::later a xs
    have present : word.Sublist (a::xs) := .cons_cons _ (subset _ _)
    have keep := subsequence rank word ys (strict rank (NativeGraftRanks.injective t) a xs order) full
      (fun _ h => live (present.subset h))
    have seq : (word.map (fun x => (x,x))).Sublist (ys.map (fun x => (x,x))) := keep.map _
    have sorted : (ys.map (fun x => (x,x))).Pairwise (fun p q => rank p.1<rank q.1) := List.pairwise_map.mpr full
    have bill := NativeAssignedWeightedShortcut.ordered metric triangle shape widths seq sorted
    rw [mapped metric word,mapped metric ys] at bill
    have cost := saved (rate metric) (fun x => by simp [rate,self]) a xs
    exact cost.symm.le.trans bill

end UndirectedSSSP.NativeAssignedWeightedSelection
