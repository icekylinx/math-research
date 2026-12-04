import NativeFiberRefinement
import NativeDelays

/-! The first regular adjustment on a physical positive-width clock tree.
At each old branch there is an actual first group, the two original
children in their own order, and an actual last group. An endpoint uses
the first affordable ancestor on its original path. A legal pair of
numbered endpoints then pays the working delay in the physical tree. -/

noncomputable section
namespace UndirectedSSSP.NativeRegularExtremes
open scoped NNReal
open MarkTree (Site)
open NativeCappedForest (ClockTree)
open OrderedCuts (Below Hierarchy permits)
open CompleteNativeGrid (PositiveWidths)

inductive Side where
  | front | fixed | rear
  deriving DecidableEq, Repr

def side : NativeRoles.Role → Side
  | .receipt | .sentinel | .early | .earlyClone => .front
  | .entry | .late | .lateClone => .rear
  | .hard => .fixed

def stop (w allowance : ℝ) (direction : Side) : Side :=
  if w ≤ allowance then direction else .fixed

private theorem first_or_lower {w work a : ℝ} {dir : Side} (above : ¬w≤work)
    (guard : dir≠.front → a≤work) :
    stop w a dir=.front ∨ (stop w a dir=.fixed ∧ ¬w≤a) := by
  by_cases fits : w≤a
  · left
    have actual : dir=.front := by by_contra other; exact above (fits.trans (guard other))
    simp [stop,fits,actual]
  · exact .inr ⟨by simp [stop,fits],fits⟩

private theorem last_or_lower {w work a : ℝ} {dir : Side} (above : ¬w≤work)
    (guard : dir≠.rear → a≤work) :
    stop w a dir=.rear ∨ (stop w a dir=.fixed ∧ ¬w≤a) := by
  by_cases fits : w≤a
  · left
    have actual : dir=.rear := by by_contra other; exact above (fits.trans (guard other))
    simp [stop,fits,actual]
  · exact .inr ⟨by simp [stop,fits],fits⟩

/-- Physical leaves in a single group. Unused source addresses may have
a default value in `slot`; the arguments of all placement proofs only
read the group actually selected by the endpoint. -/
structure Group (old : ClockTree) (w : ℝ) where
  tree : ClockTree
  slot : Site old → Site tree
  below : Below w tree
  ordered : Hierarchy tree
  positive : 0<w → PositiveWidths tree

inductive Frame : ClockTree → Type
  | leaf (mark : Bool) : Frame (.vertex mark)
  | fork {l r : ClockTree} (w : ℝ) (first last : Group (.join l w r) w)
      (left : Frame l) (right : Frame r) : Frame (.join l w r)

def Frame.tree : {old : ClockTree} → Frame old → ClockTree
  | _, .leaf mark => .vertex mark
  | _, .fork w first last left right =>
    .join first.tree w (.join (.join left.tree w right.tree) w last.tree)

theorem Frame.bounded {old : ClockTree} (f : Frame old) (ceiling : ℝ) (oldBound : Below ceiling old) :
    Below ceiling f.tree := by
  induction f with
  | leaf => trivial
  | fork w first last left right il ir =>
    exact ⟨oldBound.1,OrderedCuts.below_mono oldBound.1 _ first.below,oldBound.1,
      ⟨oldBound.1,il oldBound.2.1,ir oldBound.2.2⟩,OrderedCuts.below_mono oldBound.1 _ last.below⟩

theorem Frame.ordered {old : ClockTree} (f : Frame old) (shape : Hierarchy old) : Hierarchy f.tree := by
  induction f with
  | leaf => trivial
  | fork w first last left right il ir =>
    have l := left.bounded w shape.1
    have r := right.bounded w shape.2.1
    have middle : Hierarchy (.join left.tree w right.tree) := ⟨l,r,il shape.2.2.1,ir shape.2.2.2⟩
    have cores : Below w (.join left.tree w right.tree) := ⟨le_rfl,l,r⟩
    exact ⟨first.below,⟨le_rfl,cores,last.below⟩,first.ordered,cores,last.below,middle,last.ordered⟩

theorem Frame.positive {old : ClockTree} (f : Frame old) (positive : PositiveWidths old) :
    PositiveWidths f.tree := by
  induction f with
  | leaf => trivial
  | fork w first last left right il ir =>
    exact ⟨positive.1,first.positive positive.1,positive.1,
      ⟨positive.1,il positive.2.1,ir positive.2.2⟩,last.positive positive.1⟩

private def branches {l r L R : ClockTree} {w : ℝ} (left : Site l → Site L) (right : Site r → Site R) :
    Site (.join l w r) → Site (.join L w R)
  | .left u => .left (left u)
  | .right u => .right (right u)

/-- The algorithm keeps each old anchor and installs an additional
position at its prescribed extremum whenever the node is affordable. -/
def Frame.place : {old : ClockTree} → (f : Frame old) → Side → ℝ → Site old → Site f.tree
  | _, .leaf v, _, _, _ => .vertex v
  | _, .fork w first last left right, dir, a, u =>
    match stop w a dir with
    | .front => .left (first.slot u)
    | .fixed => .right (.left (branches (left.place dir a) (right.place dir a) u))
    | .rear => .right (.right (last.slot u))

/-- A pair at threshold max(work, allowances) in the original tree
passes the smaller working-delay test at its two physical endpoints.
The result includes zero working delays. -/
theorem Frame.adjust {old : ClockTree} (f : Frame old) (shape : Hierarchy old)
    (tail head : Side) (a b work : ℝ) (tailSafe : tail≠.front → a≤work)
    (headSafe : head≠.rear → b≤work) (x y : Site old)
    (legal : permits (max work (max a b)) x y) :
    permits work (f.place tail a x) (f.place head b y) := by
  induction f with
  | leaf => trivial
  | fork w first last left right il ir =>
    by_cases small : w≤work
    · apply OrderedCuts.permits_below
      apply OrderedCuts.below_mono small
      exact (Frame.fork w first last left right).bounded w ⟨le_rfl,shape.1,shape.2.1⟩
    rcases first_or_lower small tailSafe with lead | ⟨holdTail,noTail⟩
    · rcases last_or_lower small headSafe with endAt | ⟨holdHead,_⟩
      · simp only [Frame.place,lead,endAt]
        trivial
      · simp only [Frame.place,lead,holdHead]
        trivial
    rcases last_or_lower small headSafe with endAt | ⟨holdHead,noHead⟩
    · simp only [Frame.place,holdTail,endAt]
      trivial
    simp only [Frame.place,holdTail,holdHead]
    cases x with
    | left x =>
      cases y with
      | left y => exact il shape.2.2.1 x y legal
      | right y => trivial
    | right x =>
      cases y with
      | left y =>
        change w≤max work (max a b) at legal
        exact ((le_max_iff.mp ((le_max_iff.mp legal).resolve_left small)).elim noTail noHead).elim
      | right y => exact ir shape.2.2.2 x y legal

private theorem tail_rule (r : NativeRoles.Role) (h : side r≠.front) : NativeDelays.front r=false := by
  cases r <;> simp_all [side,NativeDelays.front]

private theorem head_rule (r : NativeRoles.Role) (h : side r≠.rear) : NativeDelays.rear r=false := by
  cases r <;> simp_all [side,NativeDelays.rear]

/-- Use the endpoint protections established from membership of the
numbered original operation in the actual compiled role table. -/
theorem operation {n m k : Nat} {es : OriginalMarks.Original n m} {s : Fin n} {p : OriginalMarks.Prepared es s k}
    (g : HardeningPipeline.Geometry es p) {op : NativeRoles.Operation (HardeningPipeline.edges es)}
    (ε : ℝ) (ep : 0≤ε) (factor : ℝ≥0) (large : 1≤factor)
    (generated : op∈NativeRoles.operations (HardeningPipeline.edges es) (NativeRoles.table g) factor)
    {old : ClockTree} (f : Frame old) (shape : Hierarchy old) (x y : Site old)
    (legal : permits (NativeDelays.operation ε factor (NativeRoles.table g) op).barrier x y) :
    let profile := NativeDelays.operation ε factor (NativeRoles.table g) op
    permits profile.work (f.place (side op.tail.role) profile.tailAllowance x)
      (f.place (side op.head.role) profile.headAllowance y) := by
  have rules := NativeDelays.operation_protected ep large g generated
  exact f.adjust shape _ _ _ _ _ (fun h => rules.1 (tail_rule _ h)) (fun h => rules.2 (head_rule _ h)) x y legal

/-- The genuine hard-to-late wake is paid by εβ in the physical tree,
even when its original accepted backward unit was as large as εr. -/
theorem hook {n m k : Nat} {es : OriginalMarks.Original n m} {s : Fin n} {p : OriginalMarks.Prepared es s k}
    (g : HardeningPipeline.Geometry es p) {wake : NativeRoles.Wake n} (ε : ℝ) (ep : 0≤ε)
    (generated : wake∈NativeRoles.wakes (NativeRoles.table g))
    {old : ClockTree} (f : Frame old) (shape : Hierarchy old) (x y : Site old)
    (legal : permits (NativeDelays.hook ε (NativeRoles.table g) wake).barrier x y) :
    permits (NativeDelays.hook ε (NativeRoles.table g) wake).work (f.place .fixed 0 x)
      (f.place .rear (ε*((NativeRoles.table g).get wake.guest).radius) y) :=
  f.adjust shape _ _ _ _ _ (fun _ => NativeDelays.hook_work_nonneg ep g generated)
    (fun h => (h rfl).elim) x y legal

end UndirectedSSSP.NativeRegularExtremes
