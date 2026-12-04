import NativeColdRegistration

/-! Enumerate only a multiway clock's actual direct children. A shared
binary wrapper extends its existing path and keeps enumerating, a silent
subtree terminates immediately, and an independent clock is emitted
once without inspecting its descendants. Continuation lists avoid
recopying the child roster along a long equal-unit chain. -/

noncomputable section
namespace UndirectedSSSP.NativeColdFrontier

open NativeColdGeometry (Tree Segment View)
open NativeColdTerminal (Route)

inductive Head (A : Type*) : Tree → Type _
  | real (b : Bool) (slot row : Nat) (name : A) : Head A (.vertex b)
  | clock {l r : Tree} (w : ℝ) (positive : 0<w) (reserve : ℝ) (id : Nat) (band : Segment)
      (left : View A (some w) l) (right : View A (some w) r) : Head A (.join l w r)

def Head.view : Head A t → View A p t
  | .real b id i a => .real b id i a
  | .clock w pos span id band l r => .clock w pos span id band l r

def Head.segment : Head A t → Segment
  | .real _ _ i _ => ⟨i,i⟩
  | .clock _ _ _ _ band _ _ => band

def Head.id : Head A t → Nat
  | .real _ id _ _ => id
  | .clock _ _ _ id _ _ _ => id

structure Child (A : Type*) (w : ℝ) (parent : Tree) where
  tree : Tree
  route : Route w parent tree
  head : Head A tree

def emit {w : ℝ} {parent : Tree} : {t : Tree} → View A (some w) t → Route w parent t →
    List (Child A w parent) → List (Child A w parent)
  | _,.quiet _,_,tail => tail
  | _,.real b id i a,route,tail => ⟨_,route,.real b id i a⟩::tail
  | _,.clock v pos span id band l r,route,tail => ⟨_,route,.clock v pos span id band l r⟩::tail
  | _,.share _ _ _ l r,route,tail => emit l (.left route) (emit r (.right route) tail)
termination_by _ view _ _ => sizeOf view
decreasing_by all_goals decreasing_tactic

def children {l r : Tree} {w : ℝ} (left : View A (some w) l) (right : View A (some w) r) :
    List (Child A w (.join l w r)) :=
  let base := Route.here (.join l w r)
  emit left (.left base) (emit right (.right base) [])

theorem suffix {w : ℝ} {parent : Tree} {t : Tree} (view : View A (some w) t) (route : Route w parent t)
    (xs ys : List (Child A w parent)) : emit view route (xs++ys)=emit view route xs++ys := by
  induction t generalizing xs with
  | vertex b =>
    cases view with
    | quiet => rw [emit,emit]
    | real => rw [emit,emit,List.cons_append]
  | join l u r il ir =>
    cases view with
    | quiet => rw [emit,emit]
    | clock => rw [emit,emit,List.cons_append]
    | share v id band a b =>
      rw [emit,emit,ir b (.right route) xs,il a (.left route) _]

def probes {w : ℝ} {t : Tree} (view : View A (some w) t) : Nat :=
  match view with
  | .quiet _ | .real .. | .clock .. => 1
  | .share _ _ _ l r => 1+probes l+probes r
termination_by sizeOf view
decreasing_by all_goals decreasing_tactic

def allCells {p : Option ℝ} {t : Tree} (view : View A p t) : Nat :=
  match view with
  | .quiet _ | .real .. => 1
  | .clock _ _ _ _ _ l r | .share _ _ _ l r => 1+allCells l+allCells r

private theorem big (t : Tree) : 0<NativeClockBlueprint.size t := by
  cases t with
  | vertex => exact Nat.zero_lt_one
  | join l w r => change 0<1+NativeClockBlueprint.size l+NativeClockBlueprint.size r;omega

theorem size (view : View A p t) : allCells view≤NativeClockBlueprint.size t := by
  induction view with
  | quiet t => exact big t
  | real => exact le_rfl
  | clock _ _ _ _ _ left right il ir => exact Nat.add_le_add (Nat.add_le_add_left il 1) ir
  | share _ _ _ left right il ir => exact Nat.add_le_add (Nat.add_le_add_left il 1) ir

end UndirectedSSSP.NativeColdFrontier
