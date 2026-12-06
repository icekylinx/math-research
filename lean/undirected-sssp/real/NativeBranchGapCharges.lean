import NativeBranchGapDistances

/-! Charge consecutive LCA quotes to the actual cuts in a width roster.
A descendant interval is entered and left at most once by any DFS subsequence. -/
noncomputable section
namespace UndirectedSSSP.NativeBranchGapCharges
open scoped NNReal
open NativeSmallBranchInput (Input rooted)
open NativeNamedPreorderCuts (Cut cuts Interval)
open NativeBranchGapDistances (cross quote)
open Accounting (bits)
variable {n m h : Nat}
abbrev V := Fin n

def pairs (f : Fin n→Fin n→ℝ≥0) : List (Fin n)→ℝ≥0
  | [] => 0
  | [_] => 0
  | x::y::ys => f x y+pairs f (y::ys)

theorem sum_pairs (f : Fin n→Fin n→ℝ≥0) (xs : List (Fin n)) : pairs f xs=((xs.zip xs.tail).map (fun p => f p.1 p.2)).sum := by
  induction xs using List.twoStepInduction with
  | nil => rfl
  | singleton => rfl
  | cons_cons x y ys _ ih => simpa only [pairs,List.tail_cons,List.zip_cons_cons,List.map_cons,List.sum_cons] using congrArg (f x y+·) (ih y)

private def changes (side : Fin n→Bool) : Bool→List (Fin n)→Nat
  | _,[] => 0
  | b,x::xs => (if b=side x then 0 else 1)+changes side (side x) xs

private theorem flat (side : Fin n→Bool) (v : Bool) (xs ys : List (Fin n)) (same : ∀x∈xs,side x=v) :
    changes side v (xs++ys)=changes side v ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [changes,same x List.mem_cons_self,ih (fun z h => same z (List.mem_cons_of_mem _ h))]

private theorem enter (side : Fin n→Bool) (u v : Bool) (xs ys : List (Fin n)) (same : ∀x∈xs,side x=v) :
    changes side u (xs++ys)≤1+max (changes side v ys) (changes side u ys) := by
  cases xs with
  | nil => simpa using (le_max_right (changes side v ys) (changes side u ys)).trans (Nat.le_add_left _ 1)
  | cons x xs =>
    have h := flat side v xs ys (fun z h => same z (List.mem_cons_of_mem _ h))
    rw [List.cons_append,changes,same x List.mem_cons_self,h]
    exact Nat.add_le_add (by split <;> decide) (le_max_left _ _)

private theorem interval {s : Finset (Fin n)} {xs ys : List (Fin n)} (ordered : xs.Sublist ys) (span : Interval s ys) : Interval s xs := by
  obtain ⟨a,b,c,rfl,al,bl,cl⟩ := span
  obtain ⟨ab,C,rfl,abSub,cSub⟩ := List.sublist_append_iff.mp ordered
  obtain ⟨A,B,rfl,aSub,bSub⟩ := List.sublist_append_iff.mp abSub
  exact ⟨A,B,C,rfl,fun x z => al x (aSub.subset z),fun x z => bl x (bSub.subset z),fun x z => cl x (cSub.subset z)⟩

private theorem twice {s : Finset (Fin n)} {xs : List (Fin n)} (span : Interval s xs) :
    changes (fun x => decide (x∈s)) false xs≤2 := by
  let side := fun x => decide (x∈s)
  obtain ⟨a,b,c,rfl,outA,inB,outC⟩ := span
  have A : ∀x∈a,side x=false := fun x h => decide_eq_false (outA x h)
  have B : ∀x∈b,side x=true := fun x h => decide_eq_true (inB x h)
  have C : ∀x∈c,side x=false := fun x h => decide_eq_false (outC x h)
  have lc : changes side false c=0 := by simpa [changes] using flat side false c [] C
  have rc : changes side true c≤1 := by simpa [changes] using enter side true false c [] C
  have bc := enter side false true b c B
  change changes side false ((a++b)++c)≤2
  rw [List.append_assoc,flat side false a (b++c) A]
  omega

private theorem money (es : OriginalSSSP.Edges n m) (c : Cut n m) (x : Fin n) (xs : List (Fin n)) :
    pairs (cross es c) (x::xs)=(changes (fun y => decide (y∈c.below)) (decide (x∈c.below)) xs:ℝ≥0)*(es.get c.id).weight := by
  induction xs generalizing x with
  | nil => simp [pairs,changes]
  | cons y ys ih =>
    rw [pairs,ih y,changes,Nat.cast_add,add_mul]
    by_cases eq : decide (x∈c.below)=decide (y∈c.below) <;> simp [cross,eq]

theorem cut_budget (P : Input n m h) {xs : List (Fin n)}
    (ordered : xs.Sublist (AutomaticMarkedMST.vertices (rooted P).tree)) {c : Cut n m} (known : c∈cuts (rooted P).tree) :
    pairs (cross P.edges c) xs≤2*(P.edges.get c.id).weight := by
  have span := interval ordered (NativeNamedPreorderCuts.contiguous (EulerAncestors.from_graph (rooted P).valid) known)
  have total := twice span
  cases xs with
  | nil => exact zero_le
  | cons x xs =>
    rw [money]
    rw [changes] at total
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.le_add_left _ _).trans total) zero_le

theorem all (P : Input n m h) (xs : List (Fin n)) :
    pairs (quote P) xs=((cuts (rooted P).tree).map (fun c => pairs (cross P.edges c) xs)).sum := by
  induction xs using List.twoStepInduction with
  | nil => simp [pairs]
  | singleton => simp [pairs]
  | cons_cons x y ys _ ih =>
    rw [pairs,NativeBranchGapDistances.price,ih]
    generalize cuts (rooted P).tree=ls
    induction ls with
    | nil => simp
    | cons c rest more =>
      simp only [List.map_cons,List.sum_cons,pairs]
      simp only [pairs] at more
      rw [←more];ac_rfl

end UndirectedSSSP.NativeBranchGapCharges
