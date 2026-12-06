import NativeOldRegistration
import CompleteNativeGrid

/-! Graft each local atom below its actual old leaf with its own cap.
The replacement preserves inter-atom moves, legal intra-atom moves and
long resets from arbitrary local tails. These properties compose at
successive physical levels of the execution hierarchy (§§6–8). -/

noncomputable section

namespace UndirectedSSSP.NativeCappedForest

open MarkTree (Site)
open OrderedCuts (Location Hierarchy Below permits)
open CompleteNativeGrid (PositiveWidths)

abbrev ClockTree := MarkTree.Tree ℝ

noncomputable def cap (height : ℝ) : ClockTree → ClockTree
  | .vertex m => .vertex m
  | .join l h r => .join (cap height l) (min height h) (cap height r)

def capSite (height : ℝ) : {tree : ClockTree} → Site tree → Site (cap height tree)
  | .vertex _, .vertex m => .vertex m
  | .join _ _ _, .left x => .left (capSite height x)
  | .join _ _ _, .right x => .right (capSite height x)

theorem cap_below (height : ℝ) (tree : ClockTree) : Below height (cap height tree) := by
  induction tree with
  | vertex => trivial
  | join l h r il ir => exact ⟨min_le_left _ _,il,ir⟩

private theorem cap_below_min (height limit : ℝ) (tree : ClockTree) (small : Below limit tree) :
    Below (min height limit) (cap height tree) := by
  induction tree with
  | vertex => trivial
  | join l h r il ir => exact ⟨min_le_min_left _ small.1,il small.2.1,ir small.2.2⟩

theorem cap_ordered (height : ℝ) (tree : ClockTree) (shape : Hierarchy tree) : Hierarchy (cap height tree) := by
  induction tree with
  | vertex => trivial
  | join l h r il ir =>
    exact ⟨cap_below_min height h l shape.1,cap_below_min height h r shape.2.1,il shape.2.2.1,ir shape.2.2.2⟩

theorem cap_positive {height : ℝ} (pos : 0<height) (tree : ClockTree) (widths : PositiveWidths tree) :
    PositiveWidths (cap height tree) := by
  induction tree with
  | vertex => trivial
  | join l h r il ir => exact ⟨lt_min pos widths.1,il widths.2.1,ir widths.2.2⟩

theorem cap_permits {fee : ℝ} (height : ℝ) {tree : ClockTree} (x y : Site tree) (paid : permits fee x y) :
    permits fee (capSite height x) (capSite height y) := by
  induction tree with
  | vertex => cases x; cases y; trivial
  | join l h r il ir =>
    cases x <;> cases y
    · exact il _ _ paid
    · trivial
    · exact (min_le_right ..).trans paid
    · exact ir _ _ paid

/-- A parent caps its replacement child at its own height. Thus a child
with any internal numeric range coexists with the actual surrounding tree. -/
noncomputable def graft : (old : ClockTree) → (Site old → ClockTree) → ClockTree
  | .vertex m, inside => inside (.vertex m)
  | .join l h r, inside =>
    .join (cap h (graft l (fun x => inside (.left x)))) h (cap h (graft r (fun y => inside (.right y))))

def inject : {old : ClockTree} → (inside : Site old → ClockTree) → (x : Site old) →
    Site (inside x) → Site (graft old inside)
  | .vertex _, _, .vertex _, u => u
  | .join _ h _, inside, .left x, u => .left (capSite h (inject (fun i => inside (.left i)) x u))
  | .join _ h _, inside, .right y, u => .right (capSite h (inject (fun i => inside (.right i)) y u))

theorem graft_ordered (old : ClockTree) (inside : Site old → ClockTree) (shape : ∀ x, Hierarchy (inside x)) :
    Hierarchy (graft old inside) := by
  induction old with
  | vertex m => exact shape (.vertex m)
  | join l h r il ir =>
    exact ⟨cap_below _ _,cap_below _ _,cap_ordered _ _ (il _ (fun x => shape (.left x))),
      cap_ordered _ _ (ir _ (fun x => shape (.right x)))⟩

theorem graft_positive (old : ClockTree) (inside : Site old → ClockTree) (width : PositiveWidths old)
    (positive : ∀ x, PositiveWidths (inside x)) : PositiveWidths (graft old inside) := by
  induction old with
  | vertex m => exact positive (.vertex m)
  | join l h r il ir =>
    exact ⟨width.1,cap_positive width.1 _ (il _ width.2.1 (fun x => positive (.left x))),
      cap_positive width.1 _ (ir _ width.2.2 (fun x => positive (.right x)))⟩

theorem intra {old : ClockTree} (inside : Site old → ClockTree) (x : Site old) (u v : Site (inside x))
    {fee : ℝ} (paid : permits fee u v) : permits fee (inject inside x u) (inject inside x v) := by
  induction x with
  | vertex => exact paid
  | @left l r h x ih => exact cap_permits h _ _ (ih (fun i => inside (.left i)) u v paid)
  | @right l r h x ih => exact cap_permits h _ _ (ih (fun i => inside (.right i)) u v paid)

theorem inter {old : ClockTree} (inside : Site old → ClockTree) (x y : Site old)
    (u : Site (inside x)) (v : Site (inside y)) {fee : ℝ} (different : x≠y) (paid : permits fee x y) :
    permits fee (inject inside x u) (inject inside y v) := by
  induction old with
  | vertex m => cases x; cases y; exact (different rfl).elim
  | join l h r il ir =>
    cases x with
    | left x =>
      cases y with
      | left y => exact cap_permits h _ _ (il (fun i => inside (.left i)) x y u v (fun eq => different (congrArg Site.left eq)) paid)
      | right y => trivial
    | right x =>
      cases y with
      | left y => exact paid
      | right y => exact cap_permits h _ _ (ir (fun i => inside (.right i)) x y u v (fun eq => different (congrArg Site.right eq)) paid)

variable (upper : Nat → ClockTree) (inside : (r : Nat) → Site (upper r) → ClockTree)
    (ceiling : (r : Nat) → Site (upper r) → ℝ)

noncomputable def family (r : Nat) := graft (upper r) fun x => cap (ceiling r x) (inside r x)

/-- Every copy of a local atom retains its parent port and its literal
local address. Distinct old roots keep their separate numeric names. -/
structure Port where
  outer : Location upper
  localSite : Site (inside outer.tree outer.site)

def Port.location (x : Port upper inside) : Location (family upper inside ceiling) :=
  ⟨x.outer.tree,inject (fun i => cap (ceiling x.outer.tree i) (inside x.outer.tree i)) x.outer.site
    (capSite (ceiling x.outer.tree x.outer.site) x.localSite)⟩

theorem shape (localShape : ∀ r x, Hierarchy (inside r x)) (r : Nat) : Hierarchy (family upper inside ceiling r) :=
  graft_ordered _ _ (fun x => cap_ordered _ _ (localShape r x))

theorem positive (top : ∀ r, PositiveWidths (upper r)) (caps : ∀ r x, 0<ceiling r x)
    (localWidths : ∀ r x, PositiveWidths (inside r x)) (r : Nat) : PositiveWidths (family upper inside ceiling r) :=
  graft_positive _ _ (top r) (fun x => cap_positive (caps r x) _ (localWidths r x))

/-- A short row remains in the local atom. A long row can start at any
copy of the source port. An exterior row uses the actual old order and
can enter its head at the chosen native subaddress. -/
inductive Move (fee : ℝ) : Port upper inside → Port upper inside → Prop
  | short (a : Location upper) (u v : Site (inside a.tree a.site)) (paid : permits fee u v) :
      Move fee ⟨a,u⟩ ⟨a,v⟩
  | reset (a : Location upper) (u v : Site (inside a.tree a.site)) (paid : ceiling a.tree a.site≤fee) :
      Move fee ⟨a,u⟩ ⟨a,v⟩
  | exterior (u v : Port upper inside) (different : u.outer≠v.outer)
      (paid : NativeOldRegistration.test fee u.outer v.outer=true) : Move fee u v

private theorem same_test {F : Nat → ClockTree} (r : Nat) {fee : ℝ} (x y : Site (F r)) :
    NativeOldRegistration.test fee (⟨r,x⟩ : Location F) ⟨r,y⟩=true ↔ permits fee x y := by
  unfold NativeOldRegistration.test
  rw [dite_eq_left rfl]
  exact NativeOldRegistration.localTest_exact fee x y

theorem move_paid {fee : ℝ} {x y : Port upper inside} (move : Move upper inside ceiling fee x y) :
    NativeOldRegistration.test fee (x.location upper inside ceiling) (y.location upper inside ceiling)=true := by
  cases move with
  | short a u v paid => exact (same_test ..).2 (intra _ _ _ _ (cap_permits _ _ _ paid))
  | reset a u v paid =>
    apply (same_test ..).2
    apply intra
    apply OrderedCuts.permits_below (OrderedCuts.below_mono paid _ (cap_below _ _))
  | exterior x y different paid =>
    obtain ⟨⟨r,x⟩,u⟩ := x
    obtain ⟨⟨j,y⟩,v⟩ := y
    by_cases eq : r=j
    · subst j
      exact (same_test ..).2 (inter _ x y _ _ (fun h => different (congrArg (Location.mk r) h)) ((same_test ..).1 paid))
    · change (if same : r=j then _ else decide (r<j))=true at paid ⊢
      simpa only [dite_eq_right eq] using paid

end UndirectedSSSP.NativeCappedForest
