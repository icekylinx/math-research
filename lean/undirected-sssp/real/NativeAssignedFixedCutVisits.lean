import NativeAssignedMountedFixedStream

/-! A numerical ordinary gap is crossed at most once by real consecutive
expanded events whose two endpoints are retained native anchors. The subset
proof preserves event multiplicity before filtering. -/
namespace UndirectedSSSP.NativeAssignedFixedCutVisits

def pairs (xs : List A) := xs.zip xs.tail
def test (key : A→Nat) (cut : Nat) (e : A×A) := decide ((key e.1≤cut ∧ cut<key e.2) ∨ (key e.2≤cut ∧ cut<key e.1))

private theorem after (key : A→Nat) (cut : Nat) (a : A) (xs : List A)
    (sorted : (a::xs).Pairwise (fun x y => key x≤key y)) (past : cut<key a) :
    (pairs (a::xs)).countP (test key cut)=0 := by
  induction xs generalizing a with
  | nil => rfl
  | cons b xs ih =>
    have rest := (List.pairwise_cons.mp sorted).2
    have bound := (List.pairwise_cons.mp sorted).1 b List.mem_cons_self
    have no : test key cut (a,b)=false := decide_eq_false (fun h => h.elim (fun e => (not_le_of_gt past) e.1) (fun e => (not_le_of_gt (past.trans_le bound)) e.1))
    change ((a,b)::pairs (b::xs)).countP _=_
    simp only [List.countP_cons,no,Bool.false_eq_true,if_false,Nat.add_zero,ih b rest (past.trans_le bound)]

theorem once (key : A→Nat) (cut : Nat) (xs : List A) (sorted : xs.Pairwise (fun x y => key x≤key y)) :
    (pairs xs).countP (test key cut)≤1 := by
  induction xs with
  | nil => decide
  | cons a ys ih =>
    cases ys with
    | nil => decide
    | cons b ys =>
      have ordered := (List.pairwise_cons.mp sorted).2
      have tail := ih ordered
      have dir := (List.pairwise_cons.mp sorted).1 b List.mem_cons_self
      change ((a,b)::pairs (b::ys)).countP _≤1
      by_cases hit : key a≤cut ∧ cut<key b
      · have yes : test key cut (a,b)=true := decide_eq_true (Or.inl hit)
        simp only [List.countP_cons,yes,if_true,after key cut b ys ordered hit.2] <;> decide
      · have no : test key cut (a,b)=false := decide_eq_false (fun h => h.elim hit (fun back => (not_lt_of_ge (dir.trans back.1)) back.2))
        simpa only [List.countP_cons,no,Bool.false_eq_true,if_false,Nat.add_zero] using tail

private theorem suffix (x : A) (xs : List A) : (pairs xs).Sublist (pairs (x::xs)) := by
  cases xs with
  | nil => exact .slnil
  | cons y ys => exact List.Sublist.cons _ (List.Sublist.refl _)

def retained (keep : A→Bool) (xs : List A) := (pairs xs).filter (fun e => keep e.1 && keep e.2)

theorem survives (keep : A→Bool) (xs : List A) : (retained keep xs).Sublist (pairs (xs.filter keep)) := by
  induction xs with
  | nil => exact .slnil
  | cons x xs ih =>
    cases xs with
    | nil => cases h : keep x <;> simp [retained,pairs,List.filter_cons,h]
    | cons y ys =>
      let tail := (y::ys).filter keep
      cases a : keep x <;> cases b : keep y
      · simpa only [retained,pairs,List.tail_cons,List.zip_cons_cons,List.filter_cons,a,b,Bool.false_and,
          Bool.false_eq_true,if_false] using ih
      · simpa only [retained,pairs,List.tail_cons,List.zip_cons_cons,List.filter_cons,a,b,Bool.false_and,
          Bool.false_eq_true,if_false,if_true] using ih
      · have sub := ih.trans (suffix x tail)
        simpa only [retained,pairs,List.tail_cons,List.zip_cons_cons,List.filter_cons,a,b,Bool.true_and,
          Bool.false_eq_true,if_false,if_true,tail] using sub
      · have sub := List.Sublist.cons_cons (x,y) ih
        simpa only [retained,pairs,List.tail_cons,List.zip_cons_cons,List.filter_cons,a,b,Bool.true_and,
          if_true] using sub

theorem counted (p : A→Bool) {xs ys : List A} (sub : xs.Sublist ys) : xs.countP p≤ys.countP p := by
  induction sub with
  | slnil => exact le_rfl
  | cons a _ ih => cases h : p a <;> simp [List.countP_cons,h] <;> omega
  | cons_cons a _ ih => cases h : p a <;> simp [List.countP_cons,h] <;> omega

open scoped NNReal
open OrderedCuts (rank)
open ExecutableFrontend (InputEdges SourceMask)
open NativeMemoryGraft (Fees)
open NativeGraftedClocks (Forest)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {ε : ℝ≥0}
variable (fees : Fees q ε) (f : Forest (NativeGraftPhysicalRouter.canonical q limit ε)) (eps : 0<ε) (η : ℝ)

def visits (i : Fin f.roots.size) (cut : Nat) :=
  let xs := NativeAssignedMountedFixedStream.word fees f eps η i
  let keep := NativeAssignedMountedFixedStream.fixed fees f eps η i
  let read := fun h => rank (NativeAssignedMountedCopyEndpoints.ordinary fees f eps i h)
  (retained keep xs).countP (test (fun a => read a.2) cut)

theorem actual (i : Fin f.roots.size) (cut : Nat) : visits fees f eps η i cut≤1 := by
  let xs := NativeAssignedMountedFixedStream.word fees f eps η i
  let keep := NativeAssignedMountedFixedStream.fixed fees f eps η i
  let read := fun h => rank (NativeAssignedMountedCopyEndpoints.ordinary fees f eps i h)
  let key := fun a : (MarkTree.Site ((NativeAssignedMountedService.configuration fees f eps η).family.trees i.val) × _) => read a.2
  apply (counted (test key cut) (survives keep xs)).trans
  exact once key cut _ (NativeAssignedMountedFixedStream.ordered fees f eps η i)

end UndirectedSSSP.NativeAssignedFixedCutVisits
