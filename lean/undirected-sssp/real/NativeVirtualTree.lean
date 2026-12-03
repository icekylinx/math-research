import IndexedAffordablePlacement
import OrderedCuts
import SSSP.LocalCosts

/-! The virtual tree of the old clock addresses used by one body in one root.
An occupied fork keeps its original clock unit; a path with just one occupied
child contributes no fork. Distinct role records may name the same old site.
-/
namespace UndirectedSSSP.NativeVirtualTree

open MarkTree (Site)
open BarrierOrder (HeightOrdered unit Before)
open AffordablePlacement (Container Address Role)
open ProxyCalendar.ObservedForest (barrier)

variable {g : MarkTree.Tree ℝ}

/-- A nonempty restriction of an old clock tree, retaining the provenance
of each compressed edge and each branching node. -/
inductive View : MarkTree.Tree ℝ → Type
  | leaf (mark : Bool) : View (.vertex mark)
  | left {l r w} : View l → View (.join l w r)
  | right {l r w} : View r → View (.join l w r)
  | fork {l r w} : View l → View r → View (.join l w r)

namespace View

def tree : {g : MarkTree.Tree ℝ} → View g → MarkTree.Tree ℝ
  | _, .leaf m => .vertex m
  | _, .left v => v.tree
  | _, .right v => v.tree
  | .join _ w _, .fork a b => .join a.tree w b.tree

private def forkSite {a b l r : MarkTree.Tree ℝ} {w : ℝ}
    (left : Site a → Site l) (right : Site b → Site r) :
    Site (.join a w b) → Site (.join l w r)
  | .left x => .left (left x)
  | .right x => .right (right x)

/-- Lift a retained old base, including its position on any suppressed chain. -/
def site : {g : MarkTree.Tree ℝ} → (v : View g) → Site v.tree → Site g
  | _, .leaf _ => id
  | _, .left v => fun x => .left (v.site x)
  | _, .right v => fun x => .right (v.site x)
  | _, .fork a b => forkSite a.site b.site

private def forkNode {a b l r : MarkTree.Tree ℝ} {w : ℝ}
    (left : Container a → Container l) (right : Container b → Container r) :
    Container (.join a w b) → Container (.join l w r)
  | .here => .here
  | .left c => .left (left c)
  | .right c => .right (right c)

/-- Each retained container is an actual old leaf or branching node. -/
def node : {g : MarkTree.Tree ℝ} → (v : View g) → Container v.tree → Container g
  | _, .leaf _ => id
  | _, .left v => fun c => .left (v.node c)
  | _, .right v => fun c => .right (v.node c)
  | _, .fork a b => forkNode a.node b.node

theorem injective (v : View g) : Function.Injective v.site := by
  induction v with
  | leaf => exact fun _ _ eq => eq
  | left _ ih => exact fun _ _ eq => ih (Site.left.inj eq)
  | right _ ih => exact fun _ _ eq => ih (Site.right.inj eq)
  | fork a b ia ib =>
    intro x y eq
    cases x <;> cases y <;> simp_all [site, forkSite, Function.Injective.eq_iff] <;> rfl

theorem before (v : View g) (x y : Site v.tree) :
    Before (v.site x) (v.site y) ↔ Before x y := by
  induction v with
  | leaf => rfl
  | left _ ih => exact ih x y
  | right _ ih => exact ih x y
  | fork a b ia ib => cases x <;> cases y <;> first | exact ia _ _ | exact ib _ _ | rfl

/-- Both forward order and the price of each backward pair restrict exactly. -/
theorem barrier_eq (v : View g) (x y : Site v.tree) :
    barrier (v.site x) (v.site y) = barrier x y := by
  induction v with
  | leaf => rfl
  | left _ ih => exact ih x y
  | right _ ih => exact ih x y
  | fork a b ia ib => cases x <;> cases y <;> first | exact ia _ _ | exact ib _ _ | rfl

theorem node_height (v : View g) (c : Container v.tree) :
    (v.node c).height = c.height := by
  induction v with
  | leaf => rfl
  | left _ ih => exact ih c
  | right _ ih => exact ih c
  | fork a b ia ib => cases c <;> first | exact ia _ | exact ib _ | rfl

theorem holds (v : View g) (c : Container v.tree) (x : Site v.tree) :
    (v.node c).Holds (v.site x) ↔ c.Holds x := by
  induction v with
  | leaf => rfl
  | left _ ih => exact ih c x
  | right _ ih => exact ih c x
  | fork a b ia ib => cases c <;> cases x <;> first | exact ia _ _ | exact ib _ _ | rfl

theorem nested (v : View g) (c d : Container v.tree) :
    (v.node c).Nested (v.node d) ↔ c.Nested d := by
  induction v with
  | leaf => rfl
  | left _ ih => exact ih c d
  | right _ ih => exact ih c d
  | fork a b ia ib => cases c <;> cases d <;> first | exact ia _ _ | exact ib _ _ | rfl

theorem joining_unit (v : View g) (c d : Container v.tree) :
    AffordablePlacement.joiningUnit (v.node c) (v.node d) =
      AffordablePlacement.joiningUnit c d := by
  induction v with
  | leaf => rfl
  | left _ ih => exact ih c d
  | right _ ih => exact ih c d
  | fork a b ia ib => cases c <;> cases d <;> first | exact ia _ _ | exact ib _ _ | rfl

theorem ordered (v : View g) (old : HeightOrdered g) :
    HeightOrdered v.tree ∧ unit v.tree ≤ unit g := by
  induction v with
  | leaf => exact ⟨trivial,le_rfl⟩
  | left _ ih =>
    obtain ⟨sub,price⟩ := ih old.2.2.1
    exact ⟨sub,price.trans old.1⟩
  | right _ ih =>
    obtain ⟨sub,price⟩ := ih old.2.2.2
    exact ⟨sub,price.trans old.2.1⟩
  | fork a b ia ib =>
    obtain ⟨left,lo⟩ := ia old.2.2.1
    obtain ⟨right,hi⟩ := ib old.2.2.2
    exact ⟨⟨lo.trans old.1,hi.trans old.2.1,left,right⟩,le_rfl⟩

/-- Embed the compressed depth-first slot numbers into the old traversal.
The front and rear of a retained fork span its full old subtree. -/
private def splice (localLeft localRight oldLeft oldRight : Nat) (left right : Nat → Nat)
    (i : Nat) : Nat :=
  if i = 0 then 0
  else if i ≤ localLeft + 1 then left (i - 1) + 1
  else if i ≤ localLeft + localRight + 2 then right (i - (localLeft + 2)) + oldLeft + 2
  else oldLeft + oldRight + 3

def slot : {g : MarkTree.Tree ℝ} → (v : View g) → Nat → Nat
  | _, .leaf _ => id
  | _, .left v => fun i => v.slot i + 1
  | .join l _ _, .right v => fun i => v.slot i + AffordablePlacement.span l + 2
  | .join l _ r, .fork a b => splice (AffordablePlacement.span a.tree) (AffordablePlacement.span b.tree)
      (AffordablePlacement.span l) (AffordablePlacement.span r) a.slot b.slot

private theorem splice_left (l r L R : Nat) (f h : Nat → Nat) (i : Nat) (hi : i ≤ l) :
    splice l r L R f h (i+1) = f i + 1 := by
  simp [splice,hi]

private theorem splice_right (l r L R : Nat) (f h : Nat → Nat) (i : Nat) (hi : i ≤ r) :
    splice l r L R f h (i+l+2) = h i + L + 2 := by
  have beyond : ¬ i+l+2 ≤ l+1 := by omega
  have inside : i+l+2 ≤ l+r+2 := by omega
  simp [splice,beyond,inside]

private theorem splice_end (l r L R : Nat) (f h : Nat → Nat) :
    splice l r L R f h (l+r+3) = L+R+3 := by
  have past : ¬ l+r+3 ≤ l+1 := by omega
  simp [splice,past]

private theorem splice_bound (l r L R : Nat) (f h : Nat → Nat)
    (left : ∀ i ≤ l, f i ≤ L) (right : ∀ i ≤ r, h i ≤ R) (i : Nat) :
    splice l r L R f h i ≤ L+R+3 := by
  unfold splice
  split
  · omega
  split
  · have := left (i-1) (by omega)
    omega
  split
  · have := right (i-(l+2)) (by omega)
    omega
  · exact le_rfl

theorem slot_bound (v : View g) (i : Nat) (hi : i ≤ AffordablePlacement.span v.tree) :
    v.slot i ≤ AffordablePlacement.span g := by
  induction v generalizing i with
  | leaf => exact hi
  | left a ia =>
    have bound := ia i hi
    simp only [slot,AffordablePlacement.span]
    omega
  | right b ib =>
    have bound := ib i hi
    simp only [slot,AffordablePlacement.span]
    omega
  | fork a b ia ib => exact splice_bound _ _ _ _ _ _ ia ib i

private theorem splice_increases (l r L R : Nat) (f h : Nat → Nat)
    (left : ∀ i ≤ l, f i ≤ L) (right : ∀ i ≤ r, h i ≤ R)
    (lf : ∀ i j, i < j → j ≤ l → f i < f j) (rh : ∀ i j, i < j → j ≤ r → h i < h j)
    (i j : Nat) (ij : i < j) (end_ : j ≤ l+r+3) :
    splice l r L R f h i < splice l r L R f h j := by
  have lo (t : Nat) (inLeft : t ≤ l+1) := left (t-1) (by omega)
  have hi (t : Nat) (inRight : t ≤ l+r+2) := right (t-(l+2)) (by omega)
  unfold splice
  split_ifs with iz il ir jz jl jr <;> first
    | omega
    | exact Nat.add_lt_add_right (lf _ _ (by omega) (by omega)) _
    | have := rh (i-(l+2)) (j-(l+2)) (by omega) (by omega); omega
    | have := lo i (by omega); omega
    | have := hi i (by omega); omega

theorem slot_increases (v : View g) (i j : Nat) (ij : i < j) (bound : j ≤ AffordablePlacement.span v.tree) :
    v.slot i < v.slot j := by
  induction v generalizing i j with
  | leaf => exact ij
  | left a ia => exact Nat.add_lt_add_right (ia i j ij bound) _
  | right b ib => exact Nat.add_lt_add_right (Nat.add_lt_add_right (ib i j ij bound) _) _
  | fork a b ia ib => exact splice_increases _ _ _ _ _ _ a.slot_bound b.slot_bound ia ib i j ij bound

theorem slot_front (v : View g) (c : Container v.tree) :
    v.slot (AffordablePlacement.front c) = AffordablePlacement.front (v.node c) := by
  induction v with
  | leaf => rfl
  | left _ ih => exact congrArg (·+1) (ih c)
  | right _ ih => exact congrArg (fun i => i+_+2) (ih c)
  | fork a b ia ib =>
    cases c with
    | here => rfl
    | left c =>
      simp only [slot, node, forkNode, AffordablePlacement.front]
      rw [splice_left _ _ _ _ _ _ _ ((AffordablePlacement.slots c).1.le.trans (AffordablePlacement.slots c).2),ia]
    | right c =>
      simp only [slot, node, forkNode, AffordablePlacement.front]
      rw [splice_right _ _ _ _ _ _ _ ((AffordablePlacement.slots c).1.le.trans (AffordablePlacement.slots c).2),ib]

theorem slot_rear (v : View g) (c : Container v.tree) :
    v.slot (AffordablePlacement.rear c) = AffordablePlacement.rear (v.node c) := by
  induction v with
  | leaf => rfl
  | left _ ih => exact congrArg (·+1) (ih c)
  | right _ ih => exact congrArg (fun i => i+_+2) (ih c)
  | fork a b ia ib =>
    cases c with
    | here => exact splice_end _ _ _ _ _ _
    | left c =>
      simp only [slot, node, forkNode, AffordablePlacement.rear]
      rw [splice_left _ _ _ _ _ _ _ (AffordablePlacement.slots c).2,ia]
    | right c =>
      simp only [slot, node, forkNode, AffordablePlacement.rear]
      rw [splice_right _ _ _ _ _ _ _ (AffordablePlacement.slots c).2,ib]

private theorem slot_mono (v : View g) {i j : Nat} (le : i ≤ j) (bound : j ≤ AffordablePlacement.span v.tree) :
    v.slot i ≤ v.slot j := by
  rcases le.lt_or_eq with h | rfl
  · exact (v.slot_increases i j h bound).le
  · rfl

/-- Place a local front, rear, or interior slot back in the physical old
address order, keeping the separate role rank within a shared slot. -/
def address (v : View g) (a : Address v.tree) : Address g where
  container := v.node a.container
  slot := v.slot a.slot
  rank := a.rank
  bounds := by
    rw [← v.slot_front,← v.slot_rear]
    have bound := (AffordablePlacement.slots a.container).2
    exact ⟨v.slot_mono a.bounds.1 (a.bounds.2.trans bound),v.slot_mono a.bounds.2 bound⟩

theorem address_before (v : View g) (a b : Address v.tree) :
    (v.address a).Before (v.address b) ↔ a.Before b := by
  have ax := a.bounds.2.trans (AffordablePlacement.slots a.container).2
  have bx := b.bounds.2.trans (AffordablePlacement.slots b.container).2
  rcases lt_trichotomy a.slot b.slot with h | h | h
  · exact ⟨fun _ => Or.inl h,fun _ => Or.inl (v.slot_increases _ _ h bx)⟩
  · change (v.slot a.slot < v.slot b.slot ∨ v.slot a.slot = v.slot b.slot ∧ _) ↔
      (a.slot < b.slot ∨ a.slot = b.slot ∧ _)
    simp [h,address]
  · have reversed := v.slot_increases _ _ h ax
    exact ⟨fun h' => (not_le_of_gt reversed (h'.elim le_of_lt (fun e => e.1.le))).elim,
      fun h' => (not_le_of_gt h (h'.elim le_of_lt (fun e => e.1.le))).elim⟩

/-- Moving and ranking the tickets can be computed locally. Once lifted,
every physical pair has exactly the local moved barrier. -/
theorem moved_barrier (v : View g) (a b : Address v.tree) :
    AffordablePlacement.movedBarrier (v.address a) (v.address b) =
      AffordablePlacement.movedBarrier a b := by
  simp only [AffordablePlacement.movedBarrier,v.address_before]
  split
  · rfl
  · exact v.joining_unit a.container b.container

end View

/-- Discard an empty side and retain the old join exactly when both sides
contain a registered base. -/
def combine {l r : MarkTree.Tree ℝ} (w : ℝ) : Option (View l) → Option (View r) → Option (View (.join l w r))
  | none, none => none
  | some a, none => some (.left a)
  | none, some b => some (.right b)
  | some a, some b => some (.fork a b)

private def toLeft {l r : MarkTree.Tree ℝ} {w : ℝ} : Site (.join l w r) → Option (Site l)
  | .left x => some x
  | .right _ => none

private def toRight {l r : MarkTree.Tree ℝ} {w : ℝ} : Site (.join l w r) → Option (Site r)
  | .left _ => none
  | .right x => some x

/-- A reference construction on a roster of occupied addresses. An empty
child stops immediately. Repetitions retain one base at the leaf. -/
def build : (g : MarkTree.Tree ℝ) → List (Site g) → Option (View g)
  | _, [] => none
  | .vertex m, _ :: _ => some (.leaf m)
  | .join l w r, x :: xs =>
    combine w (build l ((x :: xs).filterMap toLeft)) (build r ((x :: xs).filterMap toRight))

def Contains (result : Option (View g)) (x : Site g) : Prop :=
  result.elim False (fun v => ∃ i, v.site i = x)

private theorem combine_left {l r : MarkTree.Tree ℝ} {w : ℝ} (a : Option (View l)) (b : Option (View r))
    (x : Site l) : Contains (combine w a b) (.left x) ↔ Contains a x := by
  cases a with
  | none => cases b <;> simp [Contains,combine,View.site]
  | some a =>
    cases b with
    | none => simp [Contains,combine,View.site]; rfl
    | some b =>
      change (∃ i, (View.fork (w := w) a b).site i = .left x) ↔ ∃ i, a.site i = x
      constructor
      · rintro ⟨i,h⟩
        cases i with
        | left i => exact ⟨i,Site.left.inj h⟩
        | right i => cases h
      · rintro ⟨i,rfl⟩
        exact ⟨.left i,rfl⟩

private theorem combine_right {l r : MarkTree.Tree ℝ} {w : ℝ} (a : Option (View l)) (b : Option (View r))
    (x : Site r) : Contains (combine w a b) (.right x) ↔ Contains b x := by
  cases b with
  | none => cases a <;> simp [Contains,combine,View.site]
  | some b =>
    cases a with
    | none => simp [Contains,combine,View.site]; rfl
    | some a =>
      change (∃ i, (View.fork (w := w) a b).site i = .right x) ↔ ∃ i, b.site i = x
      constructor
      · rintro ⟨i,h⟩
        cases i with
        | left i => cases h
        | right i => exact ⟨i,Site.right.inj h⟩
      · rintro ⟨i,rfl⟩
        exact ⟨.right i,rfl⟩

private theorem left_mem {l r : MarkTree.Tree ℝ} {w : ℝ} (xs : List (Site (.join l w r))) (x : Site l) :
    x ∈ xs.filterMap toLeft ↔ Site.left x ∈ xs := by
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨i,hi,eq⟩
    cases i with
    | left i => cases Option.some.inj eq; exact hi
    | right i => cases eq
  · intro hi
    exact ⟨.left x,hi,rfl⟩

private theorem right_mem {l r : MarkTree.Tree ℝ} {w : ℝ} (xs : List (Site (.join l w r))) (x : Site r) :
    x ∈ xs.filterMap toRight ↔ Site.right x ∈ xs := by
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨i,hi,eq⟩
    cases i with
    | left i => cases eq
    | right i => cases Option.some.inj eq; exact hi
  · intro hi
    exact ⟨.right x,hi,rfl⟩

theorem build_exact (g : MarkTree.Tree ℝ) (xs : List (Site g)) (x : Site g) :
    Contains (build g xs) x ↔ x ∈ xs := by
  induction g with
  | vertex m =>
    cases xs with
    | nil => simp [Contains,build]
    | cons y ys =>
      cases x; cases y
      exact ⟨fun _ => List.mem_cons_self,fun _ => ⟨.vertex m,rfl⟩⟩
  | join l w r il ir =>
    cases xs with
    | nil => simp [Contains,build]
    | cons y ys =>
      cases x with
      | left x => rw [build,combine_left,il,left_mem]
      | right x => rw [build,combine_right,ir,right_mem]

/-- Read the local address of a physical base. A search into a suppressed
empty child returns no address. -/
def View.project : {g : MarkTree.Tree ℝ} → (v : View g) → Site g → Option (Site v.tree)
  | _, .leaf _ => some
  | _, .left a => fun x => (toLeft x).bind a.project
  | _, .right b => fun x => (toRight x).bind b.project
  | _, .fork a b => fun x => match x with
    | .left y => (a.project y).map Site.left
    | .right y => (b.project y).map Site.right

theorem View.project_site (v : View g) (x : Site v.tree) :
    v.project (v.site x) = some x := by
  induction v with
  | leaf => rfl
  | left a ia => exact ia x
  | right b ib => exact ib x
  | fork a b ia ib =>
    cases x with
    | left x => exact congrArg (Option.map Site.left) (ia x)
    | right y => exact congrArg (Option.map Site.right) (ib y)

theorem View.project_exact (v : View g) (x : Site g) (y : Site v.tree) :
    v.project x = some y ↔ v.site y = x := by
  constructor
  · induction v with
    | leaf => exact fun eq => (Option.some.inj eq).symm
    | left a ia =>
      cases x with
      | left x => exact fun eq => congrArg Site.left (ia x y eq)
      | right x => intro eq; cases eq
    | right b ib =>
      cases x with
      | left x => intro eq; cases eq
      | right x => exact fun eq => congrArg Site.right (ib x y eq)
    | fork a b ia ib =>
      cases x with
      | left x =>
        intro eq
        obtain ⟨i,hit,rfl⟩ := Option.map_eq_some_iff.mp eq
        exact congrArg Site.left (ia x i hit)
      | right x =>
        intro eq
        obtain ⟨i,hit,rfl⟩ := Option.map_eq_some_iff.mp eq
        exact congrArg Site.right (ib x i hit)
  · rintro rfl
    exact v.project_site y

/-- Every registered role has a unique compressed address, including when
several input rows share the same base. -/
theorem unique_site (xs : List (Site g)) {v : View g} (built : build g xs = some v)
    (x : Site g) (mem : x ∈ xs) : ∃! i, v.site i = x := by
  have hit := (build_exact g xs x).2 mem
  rw [built] at hit
  obtain ⟨i,hi⟩ := hit
  exact ⟨i,hi,fun j hj => v.injective (hj.trans hi.symm)⟩

private theorem split_length {l r : MarkTree.Tree ℝ} {w : ℝ} (xs : List (Site (.join l w r))) :
    (xs.filterMap toLeft).length + (xs.filterMap toRight).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [toLeft,toRight,ih,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

/-- Number of occupied bases in the output. -/
def population (v : Option (View g)) : Nat := v.elim 0 (fun a => OrderedCuts.rank.lpack a.tree)

private theorem combine_population {l r : MarkTree.Tree ℝ} {w : ℝ} (a : Option (View l)) (b : Option (View r)) :
    population (combine w a b) = population a + population b := by
  cases a <;> cases b <;> simp [population,combine,View.tree,OrderedCuts.rank.lpack]

theorem population_le (g : MarkTree.Tree ℝ) (xs : List (Site g)) :
    population (build g xs) ≤ xs.length := by
  induction g with
  | vertex m => cases xs <;> simp [population,build,View.tree,OrderedCuts.rank.lpack]
  | join l w r il ir =>
    cases xs with
    | nil => exact le_rfl
    | cons x xs =>
      rw [build,combine_population,← split_length (x :: xs)]
      exact Nat.add_le_add (il _) (ir _)

private theorem leaves_positive (g : MarkTree.Tree ℝ) : 0 < OrderedCuts.rank.lpack g := by
  induction g <;> simp only [OrderedCuts.rank.lpack] <;> omega

private theorem path_le (x : Site g) : AffordablePlacement.pathLength x ≤ OrderedCuts.rank.lpack g := by
  induction x with
  | vertex => exact le_rfl
  | @left l r w x ih =>
    have := leaves_positive r
    simp only [AffordablePlacement.pathLength,OrderedCuts.rank.lpack]
    omega
  | @right l r w x ih =>
    have := leaves_positive l
    simp only [AffordablePlacement.pathLength,OrderedCuts.rank.lpack]
    omega

/-- The searched ancestor path fits the occupied roster even if the old
root has many irrelevant branches above the endpoint. -/
theorem place_comparisons [DecidableLE ℝ] (xs : List (Site g)) {v : View g}
    (built : build g xs = some v) (role : Role v.tree)
    (cache : IndexedAffordablePlacement.Cache role.anchor) :
    (IndexedAffordablePlacement.place role cache).2 ≤ xs.length.log2 + 1 := by
  have size := population_le g xs
  rw [built] at size
  exact (IndexedAffordablePlacement.place_comparisons role cache).trans
    (LocalCosts.bits_mono ((path_le role.anchor).trans size))

/-- Run the indexed local search and output its actual physical slot and
within-group rank in the old root. -/
def View.place [DecidableLE ℝ] (v : View g) (role : Role v.tree)
    (cache : IndexedAffordablePlacement.Cache role.anchor) : Address g × Nat :=
  let result := IndexedAffordablePlacement.place role cache
  (v.address result.1, result.2)

theorem View.place_correct [DecidableLE ℝ] (v : View g) (old : HeightOrdered g) (role : Role v.tree)
    (cache : IndexedAffordablePlacement.Cache role.anchor) :
    (v.place role cache).1 = v.address (AffordablePlacement.place role) :=
  congrArg v.address (IndexedAffordablePlacement.place_correct role cache (v.ordered old).1)

/-- The physical relocated pair pays the maximum of its old directed
barrier and its two role budgets, even when many old nodes were suppressed. -/
theorem placed_pair [DecidableLE ℝ] (v : View g) (old : HeightOrdered g) (x y : Role v.tree)
    (cx : IndexedAffordablePlacement.Cache x.anchor) (cy : IndexedAffordablePlacement.Cache y.anchor)
    (px : 0 ≤ x.budget) (py : 0 ≤ y.budget) :
    AffordablePlacement.movedBarrier (v.place x cx).1 (v.place y cy).1 ≤
      max (barrier (v.site x.anchor) (v.site y.anchor)) (max x.budget y.budget) := by
  rw [v.place_correct old,v.place_correct old,v.moved_barrier,v.barrier_eq]
  exact AffordablePlacement.place_bound (v.ordered old).1 x y px py

end UndirectedSSSP.NativeVirtualTree
