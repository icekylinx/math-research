import NativeMemoryVirtualIndex

/-! Sparse virtual lookup uses the same retained old leaves regardless
of the input roster order. These facts connect cached integer entries
with the reference view without constructing a view during a query. -/

noncomputable section
set_option maxHeartbeats 1600000
namespace UndirectedSSSP.NativeMemoryVirtualRoster
open AffordablePlacement (Container front rear)
open NativeVirtualTree (View build)
open MarkTree (Site)
open BarrierOrder (HeightOrdered)
variable {g : MarkTree.Tree ℝ}

theorem front_injective : Function.Injective (@front g) := by
  intro c d eq
  by_contra ne
  rcases AffordablePlacement.laminar c d with cd | dc | before | after
  · exact (AffordablePlacement.nested_strict cd ne).1.ne eq.symm
  · exact (AffordablePlacement.nested_strict dc (Ne.symm ne)).1.ne eq
  · have := (AffordablePlacement.slots c).1
    omega
  · have := (AffordablePlacement.slots d).1
    omega

theorem leaf_holds (x y : Site g) : (Container.leaf x).Holds y ↔ y=x := by
  induction x with
  | vertex b => cases y;simp [Container.leaf,Container.Holds]
  | left x ih =>
    cases y with
    | left y => simpa only [Container.leaf,Container.Holds,Site.left.injEq] using ih y
    | right y => simp [Container.leaf,Container.Holds]
  | right x ih =>
    cases y with
    | left y => simp [Container.leaf,Container.Holds]
    | right y => simpa only [Container.leaf,Container.Holds,Site.right.injEq] using ih y

theorem contains (c : Container g) : ∃x : Site g,c.Holds x := by
  induction c with
  | @here tree => exact ⟨MarkTree.root tree,trivial⟩
  | left c ih => obtain ⟨x,hx⟩ := ih;exact ⟨.left x,hx⟩
  | right c ih => obtain ⟨x,hx⟩ := ih;exact ⟨.right x,hx⟩

theorem node_leaf (v : View g) (c : Container v.tree) (x : Site g)
    (atLeaf : v.node c=Container.leaf x) : ∃y,v.site y=x := by
  obtain ⟨y,inside⟩ := contains c
  have held := (v.holds c y).mpr inside
  rw [atLeaf] at held
  exact ⟨y,(leaf_holds x (v.site y)).mp held⟩

theorem build_perm (g : MarkTree.Tree ℝ) (xs ys : List (Site g)) (perm : xs.Perm ys) :
    build g xs=build g ys := by
  induction g with
  | vertex b =>
    cases xs with
    | nil => have empty : ys=[] := (List.Perm.nil_eq perm).symm;subst ys;rfl
    | cons x xs =>
      cases ys with
      | nil => have := perm.length_eq;simp at this
      | cons y ys => rfl
  | join l w r il ir =>
    cases xs with
    | nil => have empty : ys=[] := (List.Perm.nil_eq perm).symm;subst ys;rfl
    | cons x xs =>
      cases ys with
      | nil => have := perm.length_eq;simp at this
      | cons y ys =>
        rw [build,build]
        congr 1
        · exact il _ _ (perm.filterMap _)
        · exact ir _ _ (perm.filterMap _)

theorem highest_negative (order : HeightOrdered g) (budget : ℝ) (negative : budget<0) (x : Site g) :
    AffordablePlacement.highest budget x=Container.leaf x := by
  induction x with
  | vertex => rfl
  | @left l r w x ih =>
    have nonnegative : 0≤w := (BarrierOrder.nonnegative order).1
    rw [AffordablePlacement.highest_left,ite_eq_right (by linarith)]
    exact congrArg Container.left (ih order.2.2.1)
  | @right l r w x ih =>
    have nonnegative : 0≤w := (BarrierOrder.nonnegative order).1
    rw [AffordablePlacement.highest_right,ite_eq_right (by linarith)]
    exact congrArg Container.right (ih order.2.2.2)

end UndirectedSSSP.NativeMemoryVirtualRoster
