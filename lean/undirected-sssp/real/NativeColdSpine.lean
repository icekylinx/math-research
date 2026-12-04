import NativeColdDirectory

/-! Direct child-below-ancestor lookup for ordered multiway nodes.
Each child labels one node of a right comb, and the tail is the
parent's private sentinel leaf. The sole LCA with that sentinel reads
the exact child label, also beneath any enclosing combs. -/

noncomputable section
namespace UndirectedSSSP.NativeColdSpine

open NativeColdDirectory (erase tag prepare lookup)
open NativeVirtualRosters (lca)
open NativeClockLCA (offset size)
open MarkTree (Site)
abbrev Branch (A : Type*) := NativeColdDirectory.Tree A

def spine : List (A × Branch A) → Branch A
  | [] => .tip
  | (a,t)::tail => .fork a t (spine tail)

def sentinel : (xs : List (A × Branch A)) → Site (erase (spine xs))
  | [] => .vertex false
  | (_,_)::tail => .right (sentinel tail)

def placed : (xs : List (A × Branch A)) → (i : Fin xs.length) →
    Site (erase (xs.get i).2) → Site (erase (spine xs))
  | (_,_)::_,⟨0,_⟩,x => .left x
  | (_,_)::tail,⟨j+1,limit⟩,x => .right (placed tail ⟨j,by simpa using limit⟩ x)

theorem selects (xs : List (A × Branch A)) (i : Fin xs.length) (x : Site (erase (xs.get i).2)) :
    tag (spine xs) (lca (placed xs i x) (sentinel xs))=some (xs.get i).1 := by
  induction xs with
  | nil => exact Fin.elim0 i
  | cons head rest ih =>
    obtain ⟨a,t⟩ := head;rcases i with ⟨j,lim⟩;cases j with
    | zero => rfl
    | succ j => exact ih ⟨j,by simpa using lim⟩ x

inductive Position : Branch A → Branch A → Type _
  | root (t : Branch A) : Position t t
  | left {full a l r} (parent : Position full (.fork a l r)) : Position full l
  | right {full a l r} (parent : Position full (.fork a l r)) : Position full r

def Position.embed : Position full t → Site (erase t) → Site (erase full)
  | .root _,x => x
  | .left p,x => p.embed (.left x)
  | .right p,x => p.embed (.right x)

theorem Position.same (p : Position full t) (x y : Site (erase t)) :
    tag full (lca (p.embed x) (p.embed y))=tag t (lca x y) := by
  induction p with
  | root => rfl
  | left parent ih => exact ih (.left x) (.left y)
  | right parent ih => exact ih (.right x) (.right y)

/-- Both arguments of the executable lookup are cached Euler offsets. -/
theorem child (xs : List (A × Branch A)) (p : Position full (spine xs)) (i : Fin xs.length)
    (x : Site (erase (xs.get i).2)) :
    lookup (prepare full) (offset (p.embed (placed xs i x))) (offset (p.embed (sentinel xs)))=some (xs.get i).1 :=
  (NativeColdDirectory.resolves full _ _).trans ((p.same _ _).trans (selects xs i x))

theorem size_spine (xs : List (A × Branch A)) :
    size (erase (spine xs))=(xs.map (fun q => size (erase q.2))).sum+3*xs.length+1 := by
  induction xs with
  | nil => rfl
  | cons q rest ih =>
    rcases q with ⟨a,t⟩
    simp only [spine,erase,size,List.map_cons,List.sum_cons,List.length_cons,ih];omega

end UndirectedSSSP.NativeColdSpine
