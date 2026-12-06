import BarrierOrder

/-! Highest affordable containers in a height-ordered old address tree.
Front and rear slots bracket the original sites of a container. The barrier
here measures the inherited old-tree unit; within-group virtual work can use
its separate virtual unit. -/

namespace UndirectedSSSP.AffordablePlacement

open MarkTree (Site)
open BarrierOrder (HeightOrdered unit)
open ProxyCalendar.ObservedForest (barrier)

inductive Container : MarkTree.Tree ℝ → Type where
  | here {tree} : Container tree
  | left {l w r} : Container l → Container (.join l w r)
  | right {l w r} : Container r → Container (.join l w r)

namespace Container

def height : {tree : MarkTree.Tree ℝ} → Container tree → ℝ
  | tree, .here => unit tree
  | _, .left c => c.height
  | _, .right c => c.height

def Holds : {tree : MarkTree.Tree ℝ} → Container tree → Site tree → Prop
  | _, .here, _ => True
  | _, .left c, .left x => c.Holds x
  | _, .right c, .right x => c.Holds x
  | _, _, _ => False

def Nested : {tree : MarkTree.Tree ℝ} → Container tree → Container tree → Prop
  | _, _, .here => True
  | _, .left c, .left d => c.Nested d
  | _, .right c, .right d => c.Nested d
  | _, _, _ => False

def leaf : {tree : MarkTree.Tree ℝ} → Site tree → Container tree
  | _, .vertex _ => .here
  | _, .left x => .left (leaf x)
  | _, .right x => .right (leaf x)

theorem leaf_holds {tree : MarkTree.Tree ℝ} (x : Site tree) : (leaf x).Holds x := by
  induction x <;> simp_all [leaf, Holds]

theorem height_nonneg {tree : MarkTree.Tree ℝ} (good : HeightOrdered tree) (c : Container tree) :
    0 ≤ c.height := by
  induction c with
  | here => exact (BarrierOrder.nonnegative good).1
  | left c ih => exact ih good.2.2.1
  | right c ih => exact ih good.2.2.2

theorem height_le {tree : MarkTree.Tree ℝ} (good : HeightOrdered tree) (c : Container tree) :
    c.height ≤ unit tree := by
  induction c with
  | here => exact le_rfl
  | left c ih => exact (ih good.2.2.1).trans good.1
  | right c ih => exact (ih good.2.2.2).trans good.2.1

end Container

variable {tree : MarkTree.Tree ℝ}

section Algorithm

variable [DecidableLE ℝ]

/-- Follow the endpoint's old-tree path, stopping at the first affordable
container. The visited old nodes are counted in the second return value. -/
def locate (budget : ℝ) : {tree : MarkTree.Tree ℝ} → Site tree → Container tree × Nat
  | .vertex _, .vertex _ => (.here,1)
  | .join _ w _, .left x =>
    if w ≤ budget then (.here,1) else
      let child := locate budget x
      (.left child.1, child.2 + 1)
  | .join _ w _, .right x =>
    if w ≤ budget then (.here,1) else
      let child := locate budget x
      (.right child.1, child.2 + 1)

def highest (budget : ℝ) (x : Site tree) : Container tree :=
  (locate budget x).1

@[simp] theorem highest_left {l r : MarkTree.Tree ℝ} {w : ℝ} (budget : ℝ) (x : Site l) :
    highest budget (.left (w := w) (r := r) x) =
      if w ≤ budget then .here else .left (highest budget x) := by
  unfold highest
  simp only [locate]
  split <;> rfl

@[simp] theorem highest_right {l r : MarkTree.Tree ℝ} {w : ℝ} (budget : ℝ) (x : Site r) :
    highest budget (.right (w := w) (l := l) x) =
      if w ≤ budget then .here else .right (highest budget x) := by
  unfold highest
  simp only [locate]
  split <;> rfl

theorem highest_holds (budget : ℝ) (x : Site tree) : (highest budget x).Holds x := by
  induction x with
  | vertex => trivial
  | left x ih => rw [highest_left]; split <;> first | exact ih | trivial
  | right x ih => rw [highest_right]; split <;> first | exact ih | trivial

theorem highest_fits (budget : ℝ) (nonneg : 0 ≤ budget) (x : Site tree) :
    (highest budget x).height ≤ budget := by
  induction x with
  | vertex => exact nonneg
  | left x ih => rw [highest_left]; split <;> assumption
  | right x ih => rw [highest_right]; split <;> assumption

/-- Every affordable old container of the endpoint is nested in the chosen
container. This certifies maximality without a separate placement oracle. -/
theorem highest_contains (budget : ℝ) (x : Site tree) (c : Container tree)
    (holds : c.Holds x) (affordable : c.height ≤ budget) : c.Nested (highest budget x) := by
  induction x with
  | vertex => cases c; trivial
  | left x ih =>
    rw [highest_left]
    split
    · cases c <;> trivial
    · rename_i outside
      cases c with
      | here => exact (outside affordable).elim
      | left c => exact ih c holds affordable
      | right c => exact False.elim holds
  | right x ih =>
    rw [highest_right]
    split
    · cases c <;> trivial
    · rename_i outside
      cases c with
      | here => exact (outside affordable).elim
      | left c => exact False.elim holds
      | right c => exact ih c holds affordable

theorem highest_monotone {a b : ℝ} (ha : 0 ≤ a) (ab : a ≤ b) (x : Site tree) :
    (highest a x).Nested (highest b x) :=
  highest_contains b x _ (highest_holds a x) ((highest_fits a ha x).trans ab)

def pathLength : {tree : MarkTree.Tree ℝ} → Site tree → Nat
  | _, .vertex _ => 1
  | _, .left x => pathLength x + 1
  | _, .right x => pathLength x + 1

theorem locate_visits (budget : ℝ) (x : Site tree) :
    (locate budget x).2 ≤ pathLength x := by
  induction x <;> simp only [locate, pathLength]
  case vertex => exact le_rfl
  all_goals split <;> omega

end Algorithm

/-- Numbering by depth-first events, with a front and a rear slot at every
old node and an original site slot at every leaf. -/
def span : MarkTree.Tree ℝ → Nat
  | .vertex _ => 2
  | .join l _ r => span l + span r + 3

def front : {tree : MarkTree.Tree ℝ} → Container tree → Nat
  | _, .here => 0
  | _, .left c => front c + 1
  | .join l _ _, .right c => front c + span l + 2

def rear : {tree : MarkTree.Tree ℝ} → Container tree → Nat
  | tree, .here => span tree
  | _, .left c => rear c + 1
  | .join l _ _, .right c => rear c + span l + 2

def oldSlot : {tree : MarkTree.Tree ℝ} → Site tree → Nat
  | _, .vertex _ => 1
  | _, .left x => oldSlot x + 1
  | .join l _ _, .right x => oldSlot x + span l + 2

theorem span_pos (tree : MarkTree.Tree ℝ) : 0 < span tree := by
  cases tree <;> simp [span]

theorem slots {tree : MarkTree.Tree ℝ} (c : Container tree) : front c < rear c ∧ rear c ≤ span tree := by
  induction c with
  | here => exact ⟨span_pos _,le_rfl⟩
  | left c ih => simp only [front, rear, span]; omega
  | right c ih => simp only [front, rear, span]; omega

theorem old_between {tree : MarkTree.Tree ℝ} {c : Container tree} {x : Site tree} (h : c.Holds x) :
    front c < oldSlot x ∧ oldSlot x < rear c := by
  induction x with
  | vertex =>
    cases c
    simp [front, rear, oldSlot, span]
  | left x ih =>
    cases c with
    | here =>
      have bounds := ih (c := .here) trivial
      simp only [front, rear, oldSlot, span] at bounds ⊢
      omega
    | left c =>
      have bounds := ih h
      simp only [front, rear, oldSlot]
      omega
    | right c => exact False.elim h
  | right x ih =>
    cases c with
    | here =>
      have bounds := ih (c := .here) trivial
      simp only [front, rear, oldSlot, span] at bounds ⊢
      omega
    | left c => exact False.elim h
    | right c =>
      have bounds := ih h
      simp only [front, rear, oldSlot]
      omega

theorem nested_strict {tree : MarkTree.Tree ℝ} {c d : Container tree}
    (inside : c.Nested d) (different : c ≠ d) :
    front d < front c ∧ rear c < rear d := by
  induction tree with
  | vertex => cases c; cases d; exact (different rfl).elim
  | join l w r il ir =>
    cases d with
    | here =>
      cases c with
      | here => exact (different rfl).elim
      | left c => have bounds := slots c; simp only [front, rear, span]; omega
      | right c => have bounds := slots c; simp only [front, rear, span]; omega
    | left d =>
      cases c with
      | here => exact False.elim inside
      | left c =>
        have h := il inside (fun eq => different (congrArg Container.left eq))
        simp only [front, rear]
        omega
      | right c => exact False.elim inside
    | right d =>
      cases c with
      | here => exact False.elim inside
      | left c => exact False.elim inside
      | right c =>
        have h := ir inside (fun eq => different (congrArg Container.right eq))
        simp only [front, rear]
        omega

theorem original_order {tree : MarkTree.Tree ℝ} (x y : Site tree) :
    BarrierOrder.Before x y ↔ oldSlot x ≤ oldSlot y := by
  induction tree with
  | vertex => cases x; cases y; simp [BarrierOrder.Before,oldSlot]
  | join l w r il ir =>
    cases x <;> cases y
    · simpa only [BarrierOrder.Before, oldSlot, Nat.add_le_add_iff_right] using il _ _
    · have left := old_between (c := Container.here) (x := ‹Site l›) trivial
      simp only [BarrierOrder.Before, oldSlot, rear, true_iff] at left ⊢
      omega
    · have left := old_between (c := Container.here) (x := ‹Site l›) trivial
      simp only [BarrierOrder.Before, oldSlot, rear, false_iff] at left ⊢
      omega
    · simp only [BarrierOrder.Before, oldSlot, Nat.add_le_add_iff_right]
      exact ir _ _

/-- Two containers are nested, or their complete address intervals are
disjoint and ordered. -/
theorem laminar {tree : MarkTree.Tree ℝ} (c d : Container tree) :
    c.Nested d ∨ d.Nested c ∨ rear c < front d ∨ rear d < front c := by
  induction tree with
  | vertex => cases c; cases d; exact Or.inl trivial
  | join l w r il ir =>
    cases c with
    | here => cases d <;> exact Or.inr (Or.inl trivial)
    | left c =>
      cases d with
      | here => exact Or.inl trivial
      | left d =>
        simpa only [Container.Nested, front, rear, Nat.add_lt_add_iff_right] using il c d
      | right d =>
        have h := (slots c).2
        exact Or.inr (Or.inr (Or.inl (by simp only [front,rear]; omega)))
    | right c =>
      cases d with
      | here => exact Or.inl trivial
      | left d =>
        have h := (slots d).2
        exact Or.inr (Or.inr (Or.inr (by simp only [front,rear]; omega)))
      | right d =>
        simpa only [Container.Nested, front, rear, Nat.add_lt_add_iff_right] using ir c d

/-- Original sites of disjoint address intervals have the same forward order. -/
theorem disjoint_old {tree : MarkTree.Tree ℝ} {c d : Container tree} {x y : Site tree}
    (hx : c.Holds x) (hy : d.Holds y) (disjoint : rear c < front d) :
    BarrierOrder.Before x y := by
  have h := old_between hx
  have k := old_between hy
  exact (original_order x y).mpr (by omega)

structure Address (tree : MarkTree.Tree ℝ) where
  container : Container tree
  slot : Nat
  rank : Nat
  bounds : front container ≤ slot ∧ slot ≤ rear container

namespace Address

def first (c : Container tree) (rank : Nat) : Address tree :=
  ⟨c,front c,rank,⟨le_rfl,(slots c).1.le⟩⟩

def last (c : Container tree) (rank : Nat) : Address tree :=
  ⟨c,rear c,rank,⟨(slots c).1.le,le_rfl⟩⟩

def old (x : Site tree) : Address tree :=
  let h := old_between (Container.leaf_holds x)
  ⟨Container.leaf x,oldSlot x,0,⟨h.1.le,h.2.le⟩⟩

def Before (x y : Address tree) : Prop :=
  x.slot < y.slot ∨ x.slot = y.slot ∧ x.rank ≤ y.rank

instance (x y : Address tree) : Decidable (x.Before y) := inferInstanceAs (Decidable (_ ∨ _))

theorem of_disjoint {x y : Address tree} (h : rear x.container < front y.container) :
    x.Before y :=
  Or.inl (x.bounds.2.trans_lt (h.trans_le y.bounds.1))

end Address

def joiningUnit : {tree : MarkTree.Tree ℝ} → Container tree → Container tree → ℝ
  | _, .left c, .left d => joiningUnit c d
  | _, .right c, .right d => joiningUnit c d
  | tree, _, _ => unit tree

/-- Forward pairs pay zero; a reversed pair pays the inherited unit of its
least common old container. -/
def movedBarrier (x y : Address tree) : ℝ :=
  if x.Before y then 0 else joiningUnit x.container y.container

private theorem joining_bound {tree : MarkTree.Tree ℝ} (height : HeightOrdered tree)
    (x y : Site tree) (c d : Container tree) (hx : c.Holds x) (hy : d.Holds y)
    (notForward : ¬ rear c < front d) :
    joiningUnit c d ≤ max (barrier x y) (max c.height d.height) := by
  induction tree with
  | vertex => cases x; cases y; cases c; cases d; simp [joiningUnit, unit, barrier, Container.height]
  | join l w r il ir =>
    cases c with
    | here =>
      cases d <;> exact (le_max_left w _).trans (le_max_right _ _)
    | left c =>
      cases d with
      | here => exact (le_max_right _ w).trans (le_max_right _ _)
      | left d =>
        cases x with
        | right x => exact False.elim hx
        | left x =>
          cases y with
          | right y => exact False.elim hy
          | left y =>
            exact il height.2.2.1 x y c d hx hy fun h => notForward (by simp [rear, front, h])
      | right d =>
        have bound := (slots c).2
        exact (notForward (by simp only [rear,front]; omega)).elim
    | right c =>
      cases d with
      | here => exact (le_max_right _ w).trans (le_max_right _ _)
      | left d =>
        cases x with
        | left x => exact False.elim hx
        | right x =>
          cases y with
          | left y => exact le_max_left _ _
          | right y => exact False.elim hy
      | right d =>
        cases x with
        | left x => exact False.elim hx
        | right x =>
          cases y with
          | left y => exact False.elim hy
          | right y =>
            exact ir height.2.2.2 x y c d hx hy fun h => notForward (by
              simp only [rear, front]
              omega)

/-- Moving both endpoints into their chosen containers costs at most the
maximum of the old directed obstacle and the two endpoint container units. -/
theorem moved_bound (height : HeightOrdered tree) (x y : Site tree) (a b : Address tree)
    (hx : a.container.Holds x) (hy : b.container.Holds y) :
    movedBarrier a b ≤ max (barrier x y) (max a.container.height b.container.height) := by
  unfold movedBarrier
  split
  · exact (a.container.height_nonneg height).trans ((le_max_left _ _).trans (le_max_right _ _))
  · rename_i notForward
    exact joining_bound height x y a.container b.container hx hy
      (fun h => notForward (Address.of_disjoint h))

private theorem old_address_order (x y : Site tree) :
    (Address.old x).Before (Address.old y) ↔ BarrierOrder.Before x y := by
  rw [original_order]
  simp only [Address.Before, Address.old, Nat.zero_le, and_true]
  omega

/-- The new address order and charge restrict to the old ones at original
sites. -/
theorem original_barrier (x y : Site tree) :
    movedBarrier (Address.old x) (Address.old y) = barrier x y := by
  classical
  have spec : (if BarrierOrder.Before x y then 0 else
      joiningUnit (Container.leaf x) (Container.leaf y)) = barrier x y := by
    induction tree with
    | vertex => cases x; cases y; simp [BarrierOrder.Before, barrier]
    | join l w r il ir =>
      cases x <;> cases y
      · exact il _ _
      · simp [BarrierOrder.Before, barrier]
      · simp [BarrierOrder.Before, barrier, Container.leaf, joiningUnit, unit]
      · exact ir _ _
  unfold movedBarrier
  by_cases order : BarrierOrder.Before x y
  · rw [ite_eq_left ((old_address_order x y).mpr order)]
    simpa only [ite_eq_left order] using spec
  · rw [ite_eq_right (fun h => order ((old_address_order x y).mp h))]
    simpa only [ite_eq_right order, Address.old] using spec

private theorem joining_outward {tree : MarkTree.Tree ℝ}
    (x y : Site tree) (c d : Container tree) (hx : c.Holds x) (hy : d.Holds y)
    (reversed : ¬ front c < rear d) : joiningUnit c d ≤ barrier x y := by
  induction tree with
  | vertex => cases x; cases y; cases c; cases d; exact le_rfl
  | join l w r il ir =>
    cases c with
    | here =>
      have positive : 0 < rear d := Nat.zero_le (front d) |>.trans_lt (slots d).1
      exact (reversed positive).elim
    | left c =>
      cases d with
      | here =>
        have h := slots (Container.left (w := w) (r := r) c)
        exact (reversed (h.1.trans_le h.2)).elim
      | left d =>
        cases x with
        | right x => exact False.elim hx
        | left x =>
          cases y with
          | right y => exact False.elim hy
          | left y =>
            exact il x y c d hx hy fun h => reversed (by simpa only [front,rear,Nat.add_lt_add_iff_right])
      | right d =>
        have h := slots c
        exact (reversed (by simp only [front,rear]; omega)).elim
    | right c =>
      cases d with
      | here =>
        have h := slots (Container.right (w := w) (l := l) c)
        exact (reversed (h.1.trans_le h.2)).elim
      | left d =>
        cases x with
        | left x => exact False.elim hx
        | right x =>
          cases y with
          | left y => exact le_rfl
          | right y => exact False.elim hy
      | right d =>
        cases x with
        | left x => exact False.elim hx
        | right x =>
          cases y with
          | left y => exact False.elim hy
          | right y =>
            exact ir x y c d hx hy fun h => reversed (by
              simp only [front,rear]
              omega)

/-- Moving the tail to its front group and the head to its rear group
can only decrease the inherited obstacle. -/
theorem outward_bound (height : HeightOrdered tree) (x y : Site tree) (c d : Container tree)
    (hx : c.Holds x) (hy : d.Holds y) (i j : Nat) :
    movedBarrier (Address.first c i) (Address.last d j) ≤ barrier x y := by
  unfold movedBarrier
  split
  · exact ProxyCalendar.ObservedForest.barrier_nonneg (BarrierOrder.nonnegative height).2 _ _
  · rename_i backwards
    exact joining_outward x y c d hx hy (fun h => backwards (Or.inl h))

section Selection

variable [DecidableLE ℝ]

/-- The passive layout for a paid step with a nondecreasing memory budget. -/
theorem passive_layout (x y : Site tree) {a b : ℝ} (monotone : a ≤ b)
    (paid : barrier x y ≤ b) :
    highest a x = highest b y ∨ (highest a x).Nested (highest b y) ∨
      rear (highest a x) < front (highest b y) := by
  induction tree with
  | vertex => cases x; cases y; exact Or.inl rfl
  | join l w r il ir =>
    by_cases head : w ≤ b
    · right; left
      have destination : highest b y = Container.here := by cases y <;> simp [head]
      rw [destination]
      cases highest a x <;> trivial
    · have tail : ¬ w ≤ a := fun h => head (h.trans monotone)
      cases x <;> cases y
      · simpa only [highest_left, ite_eq_right head, ite_eq_right tail, Container.left.injEq, Container.Nested,
          rear, front, Nat.add_lt_add_iff_right] using il _ _ paid
      · have h := (slots (highest a ‹Site l›)).2
        exact Or.inr (Or.inr (by
          simp only [highest_left, highest_right, ite_eq_right head, ite_eq_right tail, rear, front]
          omega))
      · exact (head paid).elim
      · simpa only [highest_right, ite_eq_right head, ite_eq_right tail, Container.right.injEq, Container.Nested,
          rear, front, Nat.add_lt_add_iff_right] using ir _ _ paid

/-- The active layout for a paid step with a nonincreasing memory budget. -/
theorem active_layout (x y : Site tree) {a b : ℝ} (monotone : b ≤ a)
    (paid : barrier x y ≤ a) :
    highest a x = highest b y ∨ (highest b y).Nested (highest a x) ∨
      rear (highest a x) < front (highest b y) := by
  induction tree with
  | vertex => cases x; cases y; exact Or.inl rfl
  | join l w r il ir =>
    by_cases tail : w ≤ a
    · right; left
      have source : highest a x = Container.here := by cases x <;> simp [tail]
      rw [source]
      cases highest b y <;> trivial
    · have head : ¬ w ≤ b := fun h => tail (h.trans monotone)
      cases x <;> cases y
      · simpa only [highest_left, ite_eq_right head, ite_eq_right tail, Container.left.injEq, Container.Nested,
          rear, front, Nat.add_lt_add_iff_right] using il _ _ paid
      · have h := (slots (highest a ‹Site l›)).2
        exact Or.inr (Or.inr (by
          simp only [highest_left, highest_right, ite_eq_right head, ite_eq_right tail, rear, front]
          omega))
      · exact (tail paid).elim
      · simpa only [highest_right, ite_eq_right head, ite_eq_right tail, Container.right.injEq, Container.Nested,
          rear, front, Nat.add_lt_add_iff_right] using ir _ _ paid

/-- A passive non-reset step between distinct containers is strictly forward
between rear groups, irrespective of the ranks within those groups. -/
theorem passive_forward (x y : Site tree) {a b : ℝ} (monotone : a ≤ b)
    (paid : barrier x y ≤ b) (distinct : highest a x ≠ highest b y) (i j : Nat) :
    (Address.last (highest a x) i).Before (Address.last (highest b y) j) := by
  rcases passive_layout x y monotone paid with same | nested | disjoint
  · exact (distinct same).elim
  · exact Or.inl (nested_strict nested distinct).2
  · exact Address.of_disjoint disjoint

/-- An active non-reset step between distinct containers is strictly forward
from the source front group to the target front group. -/
theorem active_forward (x y : Site tree) {a b : ℝ} (monotone : b ≤ a)
    (paid : barrier x y ≤ a) (distinct : highest a x ≠ highest b y) (i j : Nat) :
    (Address.first (highest a x) i).Before (Address.first (highest b y) j) := by
  rcases active_layout x y monotone paid with same | nested | disjoint
  · exact (distinct same).elim
  · exact Or.inl (nested_strict nested (Ne.symm distinct)).1
  · exact Address.of_disjoint disjoint

/-- The same active source precedes the old fixed destination and any rear
terminal group containing that old destination. -/
theorem active_fixed_or_terminal (x y : Site tree) {a b : ℝ} (monotone : b ≤ a)
    (paid : barrier x y ≤ a) (distinct : highest a x ≠ highest b y)
    (terminal : Container tree) (holds : terminal.Holds y) (i j : Nat) :
    (Address.first (highest a x) i).Before (Address.old y) ∧
      (Address.first (highest a x) i).Before (Address.last terminal j) := by
  have hy := old_between (highest_holds b y)
  have strict : front (highest a x) < oldSlot y := by
    rcases active_layout x y monotone paid with same | nested | disjoint
    · exact (distinct same).elim
    · exact ((nested_strict nested (Ne.symm distinct)).1).trans hy.1
    · exact ((slots _).1.trans disjoint).trans hy.1
  exact ⟨Or.inl strict,Or.inl (strict.trans (old_between holds).2)⟩

structure Role (tree : MarkTree.Tree ℝ) where
  anchor : Site tree
  budget : ℝ
  atFront : Bool
  rank : Nat

/-- Place a role using the anchor, budget, and within-group rank already
stored in its row. -/
def place (role : Role tree) : Address tree :=
  let c := highest role.budget role.anchor
  if role.atFront then Address.first c role.rank else Address.last c role.rank

@[simp] theorem place_container (role : Role tree) :
    (place role).container = highest role.budget role.anchor := by
  unfold place
  split <;> rfl

theorem place_holds (role : Role tree) : (place role).container.Holds role.anchor := by
  rw [place_container]
  exact highest_holds _ _

/-- The inherited charge after placing both roles fits the maximum of their
stored budgets and the original directed obstacle. -/
theorem place_bound (height : HeightOrdered tree) (x y : Role tree)
    (hx : 0 ≤ x.budget) (hy : 0 ≤ y.budget) :
    movedBarrier (place x) (place y) ≤
      max (barrier x.anchor y.anchor) (max x.budget y.budget) := by
  refine (moved_bound height _ _ _ _ (place_holds x) (place_holds y)).trans ?_
  simp only [place_container]
  exact max_le_max le_rfl (max_le_max (highest_fits _ hx _) (highest_fits _ hy _))

/-- Compute one address at each cached role index, keeping the supplied
within-group ranks. -/
def indexed {n : Nat} (roles : Vector (Role tree) n) : Vector (Address tree) n :=
  Vector.ofFn fun i => place (roles.get i)

@[simp] theorem indexed_get {n : Nat} (roles : Vector (Role tree) n) (i : Fin n) :
    (indexed roles).get i = place (roles.get i) :=
  Vector.getElem_ofFn i.isLt

end Selection

end UndirectedSSSP.AffordablePlacement
