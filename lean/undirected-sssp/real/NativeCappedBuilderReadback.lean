import NativeColdBuild

/-! Read back a specific child from the successful option-valued
vector traversal performed by the physical program constructor. -/

namespace UndirectedSSSP.NativeCappedBuilderReadback

private theorem list (f : X → Option Y) (xs : List X) (ys : List Y) (run : xs.mapM f=some ys) :
    List.Forall₂ (fun x y => f x=some y) xs ys := by
  induction xs generalizing ys with
  | nil => simp at run;subst ys;exact .nil
  | cons x xs ih =>
    cases head : f x with
    | none => simp [List.mapM_cons,head] at run
    | some y =>
      cases tail : xs.mapM f with
      | none => simp [List.mapM_cons,head,tail] at run
      | some rest =>
        have equal : y::rest=ys := by simpa [List.mapM_cons,head,tail] using run
        exact equal ▸ List.Forall₂.cons head (ih rest tail)

private theorem at_ {R : X → Y → Prop} {xs : List X} {ys : List Y} (pair : List.Forall₂ R xs ys) :
    ∀i (l : i<xs.length) (r : i<ys.length),R xs[i] ys[i] := by
  induction pair with
  | nil => intro i l;cases l
  | cons h _ ih => intro i l r;cases i with
    | zero => exact h
    | succ i => exact ih i (by simpa using l) (by simpa using r)

theorem get (f : X → Option Y) (xs : Vector X n) (ys : Vector Y n) (run : xs.mapM f=some ys) (i : Fin n) :
    f (xs.get i)=some (ys.get i) := by
  have a := congrArg (fun t => Vector.toArray <$> t) run
  rw [Vector.toArray_mapM] at a
  have b := congrArg (fun t => Array.toList <$> t) a
  simp only [Array.toList_mapM] at b
  exact at_ (list f xs.toList ys.toList b) i.val (by simp) (by simp)

end UndirectedSSSP.NativeCappedBuilderReadback
