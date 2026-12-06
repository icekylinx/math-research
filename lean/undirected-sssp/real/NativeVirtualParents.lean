import NativeVirtualRosters

/-! Assemble the sparse old-node roster into a parent table. Each record
caches its old DFS interval. In increasing entry order an expired interval
is popped once, and the first remaining interval is the nearest retained
ancestor. -/
namespace UndirectedSSSP.NativeVirtualParents

open AffordablePlacement (Container front rear)
open BodyRootVolume (Run)
open SSSP.OrderedGrouping.Costs (sort sort_correct sort_comparisons)

variable {g : MarkTree.Tree ℝ}

structure Node (g : MarkTree.Tree ℝ) where
  old : Container g
  enter : Nat
  leave : Nat
  enters : enter = front old
  leaves : leave = rear old

def Node.encloses (p x : Node g) : Prop := p.enter < x.enter ∧ x.enter < p.leave

private theorem span_nonempty (x : Node g) : x.enter < x.leave := by
  rw [x.enters,x.leaves]
  exact (AffordablePlacement.slots x.old).1

private theorem enters_injective {x y : Node g} (same : x.enter = y.enter) : x = y := by
  have eq : x.old = y.old := by
    by_contra different
    rcases AffordablePlacement.laminar x.old y.old with h | h | h | h
    · have := (AffordablePlacement.nested_strict h different).1
      rw [←x.enters,←y.enters] at this
      omega
    · have := (AffordablePlacement.nested_strict h (Ne.symm different)).1
      rw [←x.enters,←y.enters] at this
      omega
    · have lower := (AffordablePlacement.slots x.old).1
      rw [x.enters,y.enters] at same
      omega
    · have lower := (AffordablePlacement.slots y.old).1
      rw [x.enters,y.enters] at same
      omega
  cases x with
  | mk xo xe xl he hl =>
    cases y with
    | mk yo ye yl ke kl =>
      cases eq
      cases same
      cases hl.trans kl.symm
      rfl

/-- An interval encloses a later entry precisely for a strict old
ancestor. The two DFS comparisons are sufficient. -/
theorem encloses_iff (p x : Node g) :
    p.encloses x ↔ x.old.Nested p.old ∧ x.old ≠ p.old := by
  constructor
  · rintro ⟨prior,open_⟩
    rw [p.enters,x.enters] at prior
    rw [x.enters,p.leaves] at open_
    have diff : x.old ≠ p.old := fun h => (ne_of_lt prior) (congrArg front h.symm)
    refine ⟨?_,diff⟩
    rcases AffordablePlacement.laminar x.old p.old with h | h | h | h
    · exact h
    · have := (AffordablePlacement.nested_strict h (Ne.symm diff)).1
      omega
    · have := (AffordablePlacement.slots x.old).1
      omega
    · omega
  · rintro ⟨h,diff⟩
    obtain ⟨early,late⟩ := AffordablePlacement.nested_strict h diff
    exact ⟨by simpa only [p.enters,x.enters] using early,by
      rw [x.enters,p.leaves]
      exact (AffordablePlacement.slots x.old).1.trans late⟩

private theorem enclosing_leave {p x : Node g} (contains : p.encloses x) : x.leave < p.leave := by
  obtain ⟨within,different⟩ := (encloses_iff p x).mp contains
  rw [x.leaves,p.leaves]
  exact (AffordablePlacement.nested_strict within different).2

private def opens (x p : Node g) : Bool := decide (x.enter < p.leave)

/-- Return the live suffix of the ancestor stack and the number of exit
comparisons. The nearest ancestor is at the head of the returned list. -/
def trim (x : Node g) : List (Node g) → List (Node g) × Nat
  | [] => ([],0)
  | p :: stack =>
    if opens x p then (p :: stack,1) else
      let rest := trim x stack
      (rest.1,rest.2+1)

private theorem trim_read (x : Node g) (stack : List (Node g))
    (order : stack.Pairwise (fun p q => p.leave ≤ q.leave)) :
    (trim x stack).1 = stack.filter (opens x) := by
  induction stack with
  | nil => rfl
  | cons p stack ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp order
    by_cases hit : x.enter < p.leave
    · have all : stack.filter (opens x) = stack :=
        List.filter_eq_self.mpr (fun q hq => decide_eq_true (hit.trans_le (head q hq)))
      have yes : opens x p = true := decide_eq_true hit
      simp only [trim,yes,ite_true,List.filter_cons,all]
    · simp only [trim,opens,hit,decide_false,Bool.false_eq_true,ite_false,List.filter_cons]
      exact ih tail

private theorem trim_work (x : Node g) (stack : List (Node g)) :
    (trim x stack).2 + (trim x stack).1.length ≤ stack.length+1 := by
  induction stack with
  | nil => simp [trim]
  | cons p stack ih =>
    unfold trim
    split <;> simp only [List.length_cons] <;> omega

structure Table (g : MarkTree.Tree ℝ) where
  rows : List (Node g × Option (Node g))
  comparisons : Nat

def run (stack : List (Node g)) : List (Node g) → Table g
  | [] => ⟨[],0⟩
  | x :: xs =>
    let live := trim x stack
    let rest := run (x::live.1) xs
    ⟨(x,live.1.head?)::rest.rows,live.2+rest.comparisons⟩

theorem run_rows (stack xs : List (Node g)) : (run stack xs).rows.map Prod.fst = xs := by
  induction xs generalizing stack with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons x) (ih _)

theorem run_work (stack xs : List (Node g)) : (run stack xs).comparisons ≤ 2*xs.length+stack.length := by
  induction xs generalizing stack with
  | nil => simp [run]
  | cons x xs ih =>
    have localWork := trim_work x stack
    have remaining := ih (x::(trim x stack).1)
    simp only [run,List.length_cons] at remaining ⊢
    omega

private def scan (past : List (Node g)) : List (Node g) → List (Node g × Option (Node g))
  | [] => []
  | x::xs => (x,(past.filter (opens x)).head?) :: scan (x::past) xs

private structure Valid (past stack : List (Node g)) : Prop where
  fromPast : stack ⊆ past
  nested : stack.Pairwise (fun p q => p.leave ≤ q.leave)
  future : ∀ x, (∀ y ∈ past, y.enter < x.enter) →
    stack.filter (opens x) = past.filter (opens x)

private theorem keep_later (stack : List (Node g)) {x z : Node g} (before : x.enter < z.enter) :
    (stack.filter (opens x)).filter (opens z) = stack.filter (opens z) := by
  induction stack with
  | nil => rfl
  | cons p stack ih =>
    by_cases young : z.enter < p.leave
    · have older := before.trans young
      simpa only [List.filter_cons,opens,young,older,decide_true,ite_true] using congrArg (List.cons p) ih
    · by_cases older : x.enter < p.leave <;> simp [opens,young,older,opens] at ih ⊢ <;> exact ih

private theorem push_valid {past stack : List (Node g)} (ok : Valid past stack) (x : Node g)
    (beyond : ∀ p ∈ past, p.enter < x.enter) : Valid (x::past) (x::(trim x stack).1) := by
  rw [trim_read x stack ok.nested]
  refine ⟨?_,List.pairwise_cons.mpr ⟨?_,List.Pairwise.filter _ ok.nested⟩,?_⟩
  · intro y hy
    rcases List.mem_cons.mp hy with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ok.fromPast (List.mem_filter.mp h).1)
  · intro p hp
    obtain ⟨present,open_⟩ := List.mem_filter.mp hp
    exact (enclosing_leave (p := p) (x := x) ⟨beyond p (ok.fromPast present),of_decide_eq_true open_⟩).le
  · intro z later
    simp only [List.filter_cons,keep_later _ (later x List.mem_cons_self),
      ok.future z (fun p hp => later p (List.mem_cons_of_mem _ hp))]

private theorem run_scan (past stack xs : List (Node g)) (ok : Valid past stack)
    (later : ∀ p ∈ past, ∀ x ∈ xs, p.enter < x.enter)
    (ordered : xs.Pairwise (fun a b => a.enter < b.enter)) :
    (run stack xs).rows = scan past xs := by
  induction xs generalizing past stack with
  | nil => rfl
  | cons x xs ih =>
    have prev := fun p hp => later p hp x List.mem_cons_self
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp ordered
    have remaining : ∀ p ∈ x::past, ∀ y ∈ xs, p.enter < y.enter := by
      intro p hp y hy
      rcases List.mem_cons.mp hp with rfl | old
      · exact first y hy
      · exact later p old y (List.mem_cons_of_mem _ hy)
    simp only [run,scan,ih (x::past) _ (push_valid ok x prev) remaining tail]
    rw [trim_read x stack ok.nested,ok.future x prev]

private theorem initial_scan (xs : List (Node g)) (ordered : xs.Pairwise (fun a b => a.enter < b.enter)) :
    (run [] xs).rows = scan [] xs := by
  exact run_scan [] [] xs ⟨fun _ h => h,.nil,fun _ _ => rfl⟩ (by simp) ordered

private theorem scan_at (past pre : List (Node g)) (x : Node g) (tail : List (Node g)) :
    (scan past (pre ++ x::tail))[pre.length]? =
      some (x,((pre.reverse++past).filter (opens x)).head?) := by
  induction pre generalizing past with
  | nil => rfl
  | cons p pre ih =>
    simpa only [List.cons_append,List.length_cons,scan,List.getElem?_cons_succ,List.reverse_cons,
      List.append_assoc,List.singleton_append,List.nil_append] using ih (p::past)

/-- A root has no enclosing retained node. A returned parent is a strict
old ancestor of the child, enclosed by every other retained strict ancestor. -/
def Correct (nodes : List (Node g)) (x : Node g) : Option (Node g) → Prop
  | none => ∀ p ∈ nodes, ¬ p.encloses x
  | some p => p ∈ nodes ∧ p.encloses x ∧
      ∀ d ∈ nodes, d.encloses x → d = p ∨ d.encloses p

theorem parent_at (pre : List (Node g)) (x : Node g) (tail : List (Node g))
    (sorted : (pre ++ x::tail).Pairwise (fun a b => a.enter < b.enter)) :
    ∃ parent, (run [] (pre ++ x::tail)).rows[pre.length]? = some (x,parent) ∧
      Correct (pre ++ x::tail) x parent := by
  obtain ⟨priorOrder,rest,both⟩ := List.pairwise_append.mp sorted
  let active := pre.reverse.filter (opens x)
  have hits (p : Node g) : p ∈ active ↔ p ∈ pre++x::tail ∧ p.encloses x := by
    constructor
    · intro hit
      obtain ⟨seen,alive⟩ := List.mem_filter.mp hit
      have earlier := List.mem_reverse.mp seen
      exact ⟨List.mem_append_left _ earlier,both p earlier x List.mem_cons_self,of_decide_eq_true alive⟩
    · rintro ⟨known,prior,alive⟩
      have earlier : p ∈ pre := by
        rcases List.mem_append.mp known with old | later
        · exact old
        rcases List.mem_cons.mp later with rfl | after
        · exact (lt_irrefl _ prior).elim
        · exact (lt_asymm prior ((List.pairwise_cons.mp rest).1 _ after)).elim
      exact List.mem_filter.mpr ⟨List.mem_reverse.mpr earlier,decide_eq_true alive⟩
  have order : active.Pairwise (fun a b => b.enter < a.enter) :=
    List.Pairwise.filter _ (List.pairwise_reverse.mpr priorOrder)
  refine ⟨active.head?,?_,?_⟩
  · rw [initial_scan _ sorted,scan_at]
    simp [active]
  · cases eq : active with
    | nil =>
      intro p hp outside
      have present := (hits p).mpr ⟨hp,outside⟩
      rw [eq] at present
      cases present
    | cons p ps =>
      obtain ⟨present,contains⟩ := (hits p).mp (eq ▸ List.mem_cons_self)
      refine ⟨present,contains,?_⟩
      intro d hd above
      have seen := (hits d).mpr ⟨hd,above⟩
      rw [eq] at seen order
      rcases List.mem_cons.mp seen with same | behind
      · exact Or.inl same
      · exact Or.inr ⟨(List.pairwise_cons.mp order).1 d behind,contains.1.trans above.2⟩

/-- Cache one pair of old DFS coordinates per emitted candidate. -/
structure Times (g : MarkTree.Tree ℝ) where
  read : Container g → Nat × Nat
  exact : ∀ c, read c = (front c,rear c)

def Times.record (times : Times g) (c : Container g) : Node g :=
  let interval := times.read c
  ⟨c,interval.1,interval.2,congrArg Prod.fst (times.exact c),congrArg Prod.snd (times.exact c)⟩

private def nodeLE (x y : Node g) : Bool := decide (x.enter ≤ y.enter)

private def sortedRows (times : Times g) (sites : List (Container g)) :
    List (Node g) × Nat :=
  sort nodeLE (sites.map times.record)

private theorem sorted_perm (times : Times g) (sites : List (Container g)) :
    (sortedRows times sites).1.Perm (sites.map times.record) := by
  rw [sortedRows,sort_correct]
  exact List.mergeSort_perm _ _

private theorem sorted_order (times : Times g) (sites : List (Container g)) :
    (sortedRows times sites).1.Pairwise (fun a b => a.enter ≤ b.enter) := by
  rw [sortedRows,sort_correct]
  have trans (a b c : Node g) (h : nodeLE a b = true) (k : nodeLE b c = true) : nodeLE a c = true :=
    decide_eq_true ((of_decide_eq_true h).trans (of_decide_eq_true k))
  have total (a b : Node g) : (nodeLE a b || nodeLE b a) = true := by
    simpa only [nodeLE,Bool.or_eq_true,decide_eq_true_eq] using le_total a.enter b.enter
  exact (List.pairwise_mergeSort trans total _).imp of_decide_eq_true

/-- Suppress adjacent repetitions of the cached node ID. The merge sort
has already placed all equal entry numbers next to one another. -/
private def following (last : Node g) : List (Node g) → List (Node g) × Nat
  | [] => ([],0)
  | next :: tail =>
    let run := following next tail
    (if last.enter = next.enter then run.1 else next :: run.1, run.2+1)

private def distinct : List (Node g) → List (Node g) × Nat
  | [] => ([],0)
  | x::xs =>
    let rest := following x xs
    (x::rest.1,rest.2)

private theorem following_work (first : Node g) (xs : List (Node g)) :
    (following first xs).2 = xs.length ∧ (following first xs).1.length ≤ xs.length := by
  induction xs generalizing first with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons x xs ih =>
    obtain ⟨cost,size⟩ := ih x
    refine ⟨congrArg Nat.succ cost,?_⟩
    change (if first.enter = x.enter then (following x xs).1 else x::(following x xs).1).length ≤ xs.length+1
    split
    · exact size.trans (Nat.le_succ _)
    · exact Nat.succ_le_succ size

private theorem following_exact (first : Node g) (xs : List (Node g)) (p : Node g) :
    p ∈ first :: (following first xs).1 ↔ p ∈ first :: xs := by
  induction xs generalizing first with
  | nil => rfl
  | cons next rest ih =>
    by_cases same : first.enter = next.enter
    · have equal := enters_injective same
      subst next
      simpa only [following,ite_true,List.mem_cons,or_self_left] using ih first
    · simp only [following,ite_eq_right same,List.mem_cons]
      have h := ih next
      simp only [List.mem_cons] at h
      exact or_congr Iff.rfl h

private theorem following_order (first : Node g) (xs : List (Node g))
    (order : (first::xs).Pairwise (fun a b => a.enter ≤ b.enter)) :
    (first::(following first xs).1).Pairwise (fun a b => a.enter < b.enter) := by
  induction xs generalizing first with
  | nil => simp [following]
  | cons next rest ih =>
    obtain ⟨fromFirst,tail⟩ := List.pairwise_cons.mp order
    by_cases same : first.enter = next.enter
    · have equal := enters_injective same
      subst next
      simpa only [following,ite_true] using ih first tail
    · have ahead := lt_of_le_of_ne (fromFirst _ List.mem_cons_self) same
      have kept := ih next tail
      simp only [following,ite_eq_right same]
      refine List.pairwise_cons.mpr ⟨?_,kept⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | later
      · exact ahead
      · exact ahead.trans ((List.pairwise_cons.mp kept).1 p later)

private theorem distinct_exact (xs : List (Node g)) (p : Node g) :
    p ∈ (distinct xs).1 ↔ p ∈ xs := by
  cases xs with
  | nil => rfl
  | cons x xs => exact following_exact x xs p

private theorem distinct_order (xs : List (Node g)) (order : xs.Pairwise (fun a b => a.enter ≤ b.enter)) :
    (distinct xs).1.Pairwise (fun a b => a.enter < b.enter) := by
  cases xs with
  | nil => exact .nil
  | cons x xs => exact following_order x xs order

private theorem distinct_work (xs : List (Node g)) :
    (distinct xs).2 = xs.length-1 ∧ (distinct xs).1.length ≤ xs.length := by
  cases xs with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons x xs =>
    obtain ⟨cost,size⟩ := following_work x xs
    exact ⟨cost,Nat.succ_le_succ size⟩

structure Assembly (g : MarkTree.Tree ℝ) where
  nodes : List (Node g)
  parents : Table g
  sortComparisons : Nat
  duplicateTests : Nat

/-- Materialize parents for the sparse candidates in the original root.
Every comparison in the sort, deduplication, and stack uses a cached integer. -/
def assemble (times : Times g) (sites : List (Container g)) : Assembly g :=
  let sorted := sortedRows times sites
  let kept := distinct sorted.1
  ⟨kept.1,run [] kept.1,sorted.2,kept.2⟩

theorem assemble_order (times : Times g) (sites : List (Container g)) :
    (assemble times sites).nodes.Pairwise (fun a b => a.enter<b.enter) :=
  distinct_order _ (sorted_order times sites)

theorem assemble_rows (times : Times g) (sites : List (Container g)) :
    (assemble times sites).parents.rows.map Prod.fst=(assemble times sites).nodes :=
  run_rows [] _

theorem assemble_sites (times : Times g) (sites : List (Container g)) (c : Container g) :
    c ∈ (assemble times sites).nodes.map Node.old ↔ c ∈ sites := by
  simp only [assemble,List.mem_map]
  constructor
  · rintro ⟨p,found,rfl⟩
    have sorted := (distinct_exact _ p).mp found
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ((sorted_perm times sites).mem_iff.mp sorted)
    exact hc
  · intro hc
    exact ⟨times.record c,(distinct_exact _ _).mpr ((sorted_perm times sites).mem_iff.mpr
      (List.mem_map_of_mem hc)),rfl⟩

theorem assemble_distinct (times : Times g) (sites : List (Container g)) :
    ((assemble times sites).parents.rows.map (fun r => r.1.old)).Nodup := by
  let nodes := (assemble times sites).nodes
  have order := distinct_order _ (sorted_order times sites)
  have oldUnique : (nodes.map Node.old).Nodup := by
    apply List.pairwise_map.mpr
    apply order.imp
    intro a b ahead eq
    exact (ne_of_lt ahead) (a.enters.trans ((congrArg front eq).trans b.enters.symm))
  have shape := run_rows [] nodes
  rw [←shape,List.map_map] at oldUnique
  exact oldUnique

/-- Every retained node has its own row with its nearest strict old
ancestor in the same retained set, or an empty parent at the root. -/
theorem assemble_parent (times : Times g) (sites : List (Container g)) (x : Node g)
    (present : x ∈ (assemble times sites).nodes) :
    ∃ p, (x,p) ∈ (assemble times sites).parents.rows ∧ Correct (assemble times sites).nodes x p := by
  let nodes := (assemble times sites).nodes
  have order : nodes.Pairwise (fun a b => a.enter < b.enter) := distinct_order _ (sorted_order times sites)
  obtain ⟨pre,tail,split⟩ := List.append_of_mem (show x ∈ nodes from present)
  obtain ⟨p,atX,valid⟩ := parent_at pre x tail (split ▸ order)
  change ∃ p, (x,p) ∈ (run [] nodes).rows ∧ Correct nodes x p
  rw [split]
  exact ⟨p,List.mem_of_getElem? atX,valid⟩

/-- For k emitted candidates, at most k·bits(k) sorting comparisons,
k−1 duplicate tests and 2k stack tests. There is one output per distinct
node. The bounds include the empty and singleton cases. -/
theorem assemble_work (times : Times g) (sites : List (Container g)) :
    let result := assemble times sites
    result.sortComparisons ≤ sites.length * Accounting.bits sites.length ∧
    result.duplicateTests = sites.length - 1 ∧
    result.parents.comparisons ≤ 2 * result.nodes.length ∧ result.nodes.length ≤ sites.length := by
  dsimp only [assemble]
  have size := (sorted_perm times sites).length_eq.trans (List.length_map _)
  obtain ⟨tests,kept⟩ := distinct_work (sortedRows times sites).1
  have enough : (sites.map times.record).length ≤ 2 ^ Accounting.bits sites.length := by
    rw [List.length_map]
    exact Nat.lt_log2_self.le
  have sorted := sort_comparisons nodeLE (Accounting.bits sites.length) (sites.map times.record) enough
  rw [List.length_map] at sorted
  refine ⟨sorted,tests.trans (congrArg (·-1) size),?_,kept.trans_eq size⟩
  exact (run_work [] _).trans_eq (Nat.add_zero _)

def Parent (table : Table g) (x p : Node g) : Prop := (x,some p) ∈ table.rows

private theorem parent_correct (times : Times g) (sites : List (Container g)) {x y : Node g}
    (edge : Parent (assemble times sites).parents x y) : Correct (assemble times sites).nodes x (some y) := by
  have present : x ∈ (assemble times sites).nodes := by
    rw [←run_rows [] (assemble times sites).nodes]
    exact List.mem_map.mpr ⟨(x,some y),edge,rfl⟩
  obtain ⟨p,listed,valid⟩ := assemble_parent times sites x present
  have same := List.inj_on_of_nodup_map (assemble_distinct times sites) edge listed rfl
  rw [(Prod.mk.inj same).2]
  exact valid

private theorem trace_up (times : Times g) (sites : List (Container g)) {x y : Node g}
    (trace : Relation.ReflTransGen (Parent (assemble times sites).parents) x y) :
    x = y ∨ y.encloses x := by
  induction trace with
  | refl => exact Or.inl rfl
  | tail _ edge ih =>
    obtain ⟨_,parent,_⟩ := parent_correct times sites edge
    rcases ih with rfl | child
    · exact Or.inr parent
    · exact Or.inr ⟨parent.1.trans child.1,child.2.trans (enclosing_leave parent)⟩

private theorem nested_self (c : Container g) : c.Nested c := by
  induction c with
  | here => trivial
  | left _ ih => exact ih
  | right _ ih => exact ih

/-- Following the emitted parent pointers recovers exactly the old ancestry
between retained containers, including a zero-length path at a node. -/
theorem ancestry (times : Times g) (sites : List (Container g)) (x y : Node g)
    (source : x ∈ (assemble times sites).nodes) (target : y ∈ (assemble times sites).nodes) :
    Relation.ReflTransGen (Parent (assemble times sites).parents) x y ↔ x.old.Nested y.old := by
  constructor
  · intro trace
    rcases trace_up times sites trace with rfl | up
    · exact nested_self x.old
    · exact ((encloses_iff y x).mp up).1
  · intro nested
    have reach (k : Nat) : ∀ a : Node g, a.enter = k → a ∈ (assemble times sites).nodes →
        a.old.Nested y.old → Relation.ReflTransGen (Parent (assemble times sites).parents) a y := by
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro a sum occurs inside
        by_cases same : a.old = y.old
        · have eq := enters_injective (a.enters.trans ((congrArg front same).trans y.enters.symm))
          exact eq ▸ Relation.ReflTransGen.refl
        · have above := (encloses_iff y a).mpr ⟨inside,same⟩
          obtain ⟨p,edge,valid⟩ := assemble_parent times sites a occurs
          cases p with
          | none => exact (valid y target above).elim
          | some p =>
            obtain ⟨present,prior,nearest⟩ := valid
            rcases nearest y target above with rfl | higher
            · exact Relation.ReflTransGen.single edge
            · exact Relation.ReflTransGen.head edge (ih p.enter (sum ▸ prior.1) p rfl present
                ((encloses_iff y p).mp higher).1)
    exact reach x.enter x rfl source nested

/-- The sparse input from adjacent LCAs builds precisely the named parent
rows of the compressed old tree. -/
theorem virtual_nodes (times : Times g) (xs : List (MarkTree.Site g))
    {v : NativeVirtualTree.View g} (built : NativeVirtualTree.build g xs = some v)
    (ordered : xs.Pairwise BarrierOrder.Before) (query : MarkTree.Site g → MarkTree.Site g → Container g)
    (reads : ∀ x y, query x y = NativeVirtualRosters.lca x y) (c : Container g) :
    c ∈ (assemble times (NativeVirtualRosters.nodeRoster query xs)).nodes.map Node.old ↔
      ∃ d, v.node d = c :=
  (assemble_sites _ _ _).trans (NativeVirtualRosters.nodeRoster_exact _ built ordered query reads _)

/-- The graph actually emitted by interval sorting and the stack has the
same ancestor relation as the reference virtual tree. The theorem applies
to any globally indexed DFS and LCA reads satisfying their specifications. -/
theorem virtual_ancestry (times : Times g) (xs : List (MarkTree.Site g))
    {v : NativeVirtualTree.View g} (built : NativeVirtualTree.build g xs = some v)
    (ordered : xs.Pairwise BarrierOrder.Before) (query : MarkTree.Site g → MarkTree.Site g → Container g)
    (reads : ∀ x y, query x y = NativeVirtualRosters.lca x y)
    (c d : Container v.tree) :
    let table := assemble times (NativeVirtualRosters.nodeRoster query xs)
    Relation.ReflTransGen (Parent table.parents) (times.record (v.node c)) (times.record (v.node d)) ↔
      c.Nested d := by
  intro table
  have found (a : Container v.tree) : times.record (v.node a) ∈ table.nodes := by
    obtain ⟨row,member,id⟩ := List.mem_map.mp ((virtual_nodes times xs built ordered query reads _).mpr ⟨a,rfl⟩)
    have eq : row = times.record (v.node a) := enters_injective
      (row.enters.trans ((congrArg front id).trans (times.record (v.node a)).enters.symm))
    exact eq ▸ member
  exact (ancestry times (NativeVirtualRosters.nodeRoster query xs) _ _ (found c) (found d)).trans (v.nested c d)

section Occupied

open BodyRootVolume (RoleId Ticket fromOwners)
open NativeVirtualRosters (bases ordered nodeRoster)

variable {n c b r : Nat} (owner : Vector (Option (Fin b)) n) (root : RoleId n c → Option (Fin r))
  {trees : Fin r → MarkTree.Tree ℝ} (base : ∀ id j, root id = some j → MarkTree.Site (trees j))
  (ranks : ∀ j, MarkTree.Site (trees j) → Nat)
  (query : ∀ j, MarkTree.Site (trees j) → MarkTree.Site (trees j) → Container (trees j))
  (intervals : ∀ j, Times (trees j))

structure Group (n c : Nat) (g : MarkTree.Tree ℝ) where
  roles : List (RoleId n c × MarkTree.Site g)
  parents : Assembly g
  roleComparisons : Nat

def Group.comparisons (group : Group n c g) : Nat :=
  group.roleComparisons + group.parents.sortComparisons +
    group.parents.duplicateTests + group.parents.parents.comparisons

/-- Build one physical parent table for an occupied group. The independently
named roles share an old base exactly when their stored site is equal. -/
def group (part : Run (Ticket n c b r)) (occupied : part ∈ (fromOwners owner root).groups) :
    Group n c (trees part.first.root) :=
  let sorted := ordered (ranks part.first.root) (bases owner root base part occupied)
  let sites := nodeRoster (query part.first.root) (sorted.1.map Prod.snd)
  ⟨sorted.1,assemble (intervals part.first.root) sites,sorted.2⟩

theorem group_ids (part : Run (Ticket n c b r)) (occupied : part ∈ (fromOwners owner root).groups) :
    ((group owner root base ranks query intervals part occupied).roles.map Prod.fst).Perm
      (part.members.map Ticket.id) := by
  rw [←NativeVirtualRosters.bases_ids owner root base part occupied]
  exact (NativeVirtualRosters.ordered_perm _ _).map Prod.fst

theorem group_ancestry (part : Run (Ticket n c b r)) (occupied : part ∈ (fromOwners owner root).groups)
    (dfs : ∀ x, ranks part.first.root x = AffordablePlacement.oldSlot x)
    (reads : ∀ x y, query part.first.root x y = NativeVirtualRosters.lca x y)
    {v : NativeVirtualTree.View (trees part.first.root)}
    (built : NativeVirtualTree.build _ ((group owner root base ranks query intervals part occupied).roles.map Prod.snd) = some v)
    (a b : Container v.tree) :
    Relation.ReflTransGen (Parent (group owner root base ranks query intervals part occupied).parents.parents)
      ((intervals part.first.root).record (v.node a)) ((intervals part.first.root).record (v.node b)) ↔
      a.Nested b := by
  apply virtual_ancestry (intervals part.first.root) _ built _ _ reads
  exact NativeVirtualRosters.ordered_dfs _ dfs _

theorem group_work (part : Run (Ticket n c b r)) (occupied : part ∈ (fromOwners owner root).groups)
    (cap : Nat) (fits : part.members.length ≤ cap) :
    (group owner root base ranks query intervals part occupied).comparisons ≤
      part.members.length * (3*Accounting.bits (2*cap)+6) := by
  let members := part.members.length
  let emitted := NativeVirtualRosters.candidates owner root base part occupied (ranks part.first.root) (query part.first.root)
  let asm := assemble (intervals part.first.root) emitted
  let depth := Accounting.bits (2*cap)
  have count := NativeVirtualRosters.candidates_size owner root base part occupied (ranks part.first.root) (query part.first.root)
  change emitted.length+1 = 2*members at count
  have limit : emitted.length ≤ 2*members := by omega
  have scale : emitted.length ≤ 2*cap := limit.trans (Nat.mul_le_mul_left 2 fits)
  have first := NativeVirtualRosters.group_sort_work owner root base part occupied (ranks part.first.root)
  have firstBound := first.trans (Nat.mul_le_mul_left members
    (LocalCosts.bits_mono (show members ≤ 2*cap by dsimp [members]; omega)))
  obtain ⟨sortN,duplicates,pops,kept⟩ := assemble_work (intervals part.first.root) emitted
  have sortBound : asm.sortComparisons ≤ (2*members)*depth :=
    sortN.trans (Nat.mul_le_mul limit (LocalCosts.bits_mono scale))
  have duplicateBound : asm.duplicateTests ≤ 2*members := duplicates.le.trans ((Nat.sub_le _ _).trans limit)
  have stackBound : asm.parents.comparisons ≤ 2*(2*members) := pops.trans (Nat.mul_le_mul_left _ (kept.trans limit))
  change (ordered (ranks part.first.root) (bases owner root base part occupied)).2 +
    asm.sortComparisons + asm.duplicateTests + asm.parents.comparisons ≤ members*(3*depth+6)
  calc
    _ ≤ members*depth + (2*members)*depth + 2*members + 2*(2*members) :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add firstBound sortBound) duplicateBound) stackBound
    _ = members*(3*depth+6) := by ring

/-- Both sorts, duplicate removal, and parent-stack probes across the
occupied body/root tables, assuming the verified bound on each dense body. -/
theorem forest_work (d : Nat) (bodyCap : ∀ i, (BodyRootVolume.vertices owner i).length < 2*d) :
    ((fromOwners owner root).groups.attach.map (fun p =>
      (group owner root base ranks query intervals p.val p.property).comparisons)).sum ≤
       (c*n)*(3*Accounting.bits (2*(c*(2*d)))+6) := by
  let groups := (fromOwners owner root).groups
  let cap := c*(2*d)
  let charge := 3*Accounting.bits (2*cap)+6
  have measured (xs : List {p // p ∈ groups}) :
      (xs.map (fun p => (group owner root base ranks query intervals p.val p.property).comparisons)).sum ≤
        (xs.map (fun p => p.val.members.length)).sum * charge := by
    induction xs with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons,List.sum_cons,Nat.add_mul]
      exact Nat.add_le_add (group_work owner root base ranks query intervals p.val p.property cap
        (BodyRootVolume.occupied_pair_cap owner root d bodyCap p.property).le) ih
  apply (measured groups.attach).trans
  have mass : (groups.attach.map (fun p => p.val.members.length)).sum ≤ c*n := by
    simpa [groups] using BodyRootVolume.volume_sum owner root
  exact Nat.mul_le_mul_right charge mass

/-- At the paper's block size, the measured virtual-tree construction
comparisons over all occupied groups have the fourth-iterated-log bound. -/
theorem forest_fourth_log (d : Nat) (bodyCap : ∀ i, (BodyRootVolume.vertices owner i).length < 2*d)
    (width : 2*d = Accounting.blockSize n) :
    ((fromOwners owner root).groups.attach.map (fun p =>
      (group owner root base ranks query intervals p.val p.property).comparisons)).sum ≤
      c*(9+3*Accounting.bits (2*c+2))*(n*Accounting.L n) := by
  let extra := Accounting.bits (2*c+2)
  have log : Accounting.bits (2*(c*(2*d))) ≤ Accounting.L n+extra := by
    rw [width,←Nat.mul_assoc]
    exact (LocalCosts.bits_mono (Nat.le_add_left _ 2)).trans
      (SSSP.OrderedGrouping.Costs.multiplicity_bits n (2*c))
  have positive : 1 ≤ Accounting.L n := Accounting.iter_pos 4 n
  have scaled : 6+3*extra ≤ (6+3*extra)*Accounting.L n := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (6+3*extra) positive
  have factor : 3*Accounting.bits (2*(c*(2*d)))+6 ≤ (9+3*extra)*Accounting.L n := by
    calc
      _ ≤ 3*Accounting.L n+(6+3*extra) := by omega
      _ ≤ 3*Accounting.L n+(6+3*extra)*Accounting.L n := Nat.add_le_add_left scaled _
      _ = (9+3*extra)*Accounting.L n := by ring
  exact (forest_work owner root base ranks query intervals d bodyCap).trans
    ((Nat.mul_le_mul_left (c*n) factor).trans_eq (by dsimp only [extra]; ac_rfl))

end Occupied

end UndirectedSSSP.NativeVirtualParents
