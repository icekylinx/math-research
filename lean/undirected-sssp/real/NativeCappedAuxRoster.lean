import NativeColdAuxiliary

/-! Flatten equal-width wrappers into the exact auxiliary comb used by
the integer LCA lookup. Every packed child retains an embedding of its
entire own auxiliary subtree, and its parent's sentinel reads its
original child ordinal at all descendant real leaves. -/

namespace UndirectedSSSP.NativeCappedAuxRoster

open NativeColdAuxiliary (Aux Key Acc collect close root)
open NativeColdFrontier (Head Child emit children)
open NativeColdGeometry (View)
open NativeColdTerminal (Route)
open NativeColdDirectory (erase tag)
open NativeVirtualRosters (lca)
open MarkTree (Site)

def cell : Head A t → Aux
  | .real _ _ i _ => .tip (.real i)
  | .clock _ _ _ n b l r => close n b.first (collect r (collect l {}))

def row (c : Child A w t) := cell c.head

def push (xs : List Aux) (a : Acc) := xs.foldl Acc.push a

theorem collected (v : View A (some w) t) (route : Route w home t) (a : Acc) :
    collect v a=push ((emit v route []).map row) a := by
  induction t generalizing a with
  | vertex b => cases v <;> simp [collect,push,emit,row,cell]
  | join l w' r il ir =>
    cases v with
    | quiet => simp [collect,push,emit]
    | clock => simp [collect,push,emit,row,cell]
    | share w j b left right =>
      rw [collect,ir right (.right route),il left (.left route),emit,←List.nil_append (emit right (.right route) []),NativeColdFrontier.suffix]
      simp [push,List.foldl_append]

theorem kids {w : ℝ} {l r : MarkTree.Tree ℝ} (left : View A (some w) l) (right : View A (some w) r) :
    collect right (collect left {})=push ((children left right).map row) {} := by
  let head := Route.here (w:=w) (.join l w r)
  rw [collected right (.right head),collected left (.left head)]
  change _=push ((emit left (.left head) (emit right (.right head) [])).map row) {}
  rw [←List.nil_append (emit right (.right head) []),NativeColdFrontier.suffix]
  simp [push,List.foldl_append]

def spine (start : Nat) (xs : List Aux) (tail : Aux) : Aux :=
  match xs with
  | [] => tail
  | x::rest => .fork start x (spine (start+1) rest tail)

private theorem packed (xs : List Aux) (a : Acc) (tip : Aux) :
    (push xs a).reverse.foldl (fun rest q => .fork q.1 q.2 rest) tip=
      a.reverse.foldl (fun rest q => .fork q.1 q.2 rest) (spine a.next xs tip) := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => exact ih (a.push x)

theorem joined {w : ℝ} {l r : MarkTree.Tree ℝ} (pos : 0<w) (rad : ℝ) (id : Nat) (extent : NativeColdGeometry.Segment)
    (left : View A (some w) l) (right : View A (some w) r) :
    cell (.clock w pos rad id extent left right)=spine 0 ((children left right).map row) (.tip (.sentinel id extent.first)) := by
  simp only [cell,close,kids,packed];rfl

structure In (whole child : Aux) where
  place : Site (erase child.tree) → Site (erase whole.tree)
  key : ∀x,whole.key (place x)=child.key x
  tag : ∀x y,NativeColdDirectory.tag whole.tree (lca (place x) (place y))=NativeColdDirectory.tag child.tree (lca x y)

def In.here (a : Aux) : In a a := ⟨id,fun _ => rfl,fun _ _ => rfl⟩
def In.left (n : Nat) (l r : Aux) : In (.fork n l r) l := ⟨Site.left,fun _ => rfl,fun _ _ => rfl⟩
def In.right (n : Nat) (l r : Aux) : In (.fork n l r) r := ⟨Site.right,fun _ => rfl,fun _ _ => rfl⟩
def In.then {a b c : Aux} (p : In a b) (q : In b c) : In a c :=
  ⟨p.place ∘ q.place,fun x => (p.key _).trans (q.key x),fun x y => (p.tag _ _).trans (q.tag x y)⟩

theorem branch (start : Nat) (xs : List Aux) (key : Key) :
    let tree := spine start xs (.tip key)
    ∃stop : Site (erase tree.tree),tree.key stop=key ∧ ∀i : Fin xs.length,
      ∃p : In tree (xs.get i),∀x,tag tree.tree (lca (p.place x) stop)=some (start+i.val) := by
  induction xs generalizing start with
  | nil => exact ⟨.vertex false,rfl,fun i => Fin.elim0 i⟩
  | cons a xs ih =>
    let rest := spine (start+1) xs (.tip key)
    obtain ⟨stop,atStop,child⟩ := ih (start+1)
    refine ⟨.right stop,atStop,?_⟩
    rintro ⟨j,bound⟩
    cases j with
    | zero => exact ⟨In.left start a rest,fun _ => rfl⟩
    | succ j =>
      let i : Fin xs.length := ⟨j,by simpa using bound⟩
      obtain ⟨p,select⟩ := child i
      refine ⟨(In.right start a rest).then p,?_⟩
      intro x
      change tag rest.tree (lca (p.place x) stop)=some (start+(j+1))
      rw [select]
      congr 1;change start+1+j=start+(j+1);omega

end UndirectedSSSP.NativeCappedAuxRoster
