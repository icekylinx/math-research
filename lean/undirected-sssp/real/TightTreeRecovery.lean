import Discovery
import OriginalRows
import SSSP.OutputSpecification
import SSSP.ZeroContraction
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card

/-! Direct-address recovery of shortest-path tree edges from final distance labels. -/

namespace UndirectedSSSP.TightTreeRecovery
open Discovery (Record)

structure RunResult (n : Nat) (I : Type v) where
  records : List (Record (Fin n) I)
  pops : Nat
  scans : Nat

variable {n m : Nat} {I : Type v}

/-- Each pending record costs one pop. A newly visited vertex scans its
adjacency row and tags every child with the original edge ID. -/
def runFor (adj : Fin n → List (Fin n × I)) :
    Nat → Vector Bool n → List (Record (Fin n) I) → RunResult n I
  | 0, _, _ => ⟨[],0,0⟩
  | _+1, _, [] => ⟨[],0,0⟩
  | fuel+1, seen, p::ps =>
    if seen.get p.site then
      let r := runFor adj fuel seen ps
      ⟨r.records,r.pops+1,r.scans⟩
    else
      let children := Discovery.children adj p
      let r := runFor adj fuel (seen.set p.site.val true p.site.isLt) (children ++ ps)
      ⟨p::r.records,r.pops+1,children.length+r.scans⟩

/-- The pending tasks plus the unscanned rows bound the required fuel. -/
def pendingWork (adj : Fin n → List (Fin n × I)) (unseen : Finset (Fin n))
    (todo : List (Record (Fin n) I)) : Nat :=
  todo.length + ∑ x ∈ unseen, (adj x).length

private theorem erase_agrees (seen : Vector Bool n) (unseen : Finset (Fin n))
    (agree : ∀ x, seen.get x = false ↔ x ∈ unseen) (p : Fin n) :
    ∀ x, (seen.set p.val true p.isLt).get x = false ↔ x ∈ unseen.erase p := by
  intro x
  by_cases same : x = p
  · subst x
    have read : (seen.set p.val true p.isLt).get p = true := Vector.getElem_set_self _
    simp [read]
  · have diff : p.val ≠ x.val := fun eq => same (Fin.ext eq.symm)
    have read : (seen.set p.val true p.isLt).get x = seen.get x :=
      Vector.getElem_set_ne _ _ diff
    rw [read, agree]
    simp [same]

theorem runFor_spec (adj : Fin n → List (Fin n × I)) (fuel : Nat)
    (seen : Vector Bool n) (unseen : Finset (Fin n)) (todo : List (Record (Fin n) I))
    (agree : ∀ x, seen.get x = false ↔ x ∈ unseen)
    (enough : pendingWork adj unseen todo ≤ fuel) :
    (runFor adj fuel seen todo).records = Discovery.run adj unseen todo ∧
    (runFor adj fuel seen todo).scans = Discovery.scans adj unseen todo := by
  induction fuel generalizing seen unseen todo with
  | zero =>
    cases todo with
    | nil => simp [runFor, Discovery.run, Discovery.scans]
    | cons p ps => simp [pendingWork] at enough
  | succ fuel ih =>
    cases todo with
    | nil => simp [runFor, Discovery.run, Discovery.scans]
    | cons p ps =>
      cases marked : seen.get p.site with
      | true =>
        have outside : p.site ∉ unseen := by
          intro inside
          have impossible := (agree p.site).2 inside
          simp [marked] at impossible
        have remaining : pendingWork adj unseen ps ≤ fuel := by
          unfold pendingWork at enough ⊢
          simp only [List.length_cons] at enough
          omega
        obtain ⟨records,scans⟩ := ih seen unseen ps agree remaining
        simpa only [runFor, marked, ite_true, Discovery.run, Discovery.scans,
          dite_eq_right outside] using And.intro records scans
      | false =>
        have inside := (agree p.site).1 marked
        have remaining : pendingWork adj (unseen.erase p.site)
            (Discovery.children adj p ++ ps) ≤ fuel := by
          have fee := Finset.add_sum_erase unseen (fun x => (adj x).length) inside
          unfold pendingWork at enough ⊢
          simp only [List.length_cons] at enough
          simp only [List.length_append, Discovery.children, List.length_map]
          omega
        obtain ⟨records,scans⟩ := ih _ _ _ (erase_agrees seen unseen agree p.site) remaining
        have childrenLength : (Discovery.children adj p).length = (adj p.site).length := by
          simp [Discovery.children]
        simp only [runFor, marked, Bool.false_eq_true, ite_false, Discovery.run,
          Discovery.scans, dite_eq_left inside, records, scans, childrenLength, and_self]

theorem pops_le (adj : Fin n → List (Fin n × I)) (fuel : Nat)
    (seen : Vector Bool n) (todo : List (Record (Fin n) I)) :
    (runFor adj fuel seen todo).pops ≤ fuel := by
  induction fuel generalizing seen todo with
  | zero => simp [runFor]
  | succ fuel ih =>
    cases todo with
    | nil => simp [runFor]
    | cons p ps =>
      simp only [runFor]
      split <;> exact Nat.succ_le_succ (ih _ _)

private theorem sum_length_le (adj : Fin n → List (Fin n × I))
    (xs : List (Fin n)) (nodup : xs.Nodup) :
    (xs.map (fun x => (adj x).length)).sum ≤ ∑ x : Fin n, (adj x).length := by
  rw [← List.sum_toFinset _ nodup]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)

theorem scans_le (adj : Fin n → List (Fin n × I)) (fuel : Nat)
    (seen : Vector Bool n) (unseen : Finset (Fin n)) (todo : List (Record (Fin n) I))
    (agree : ∀ x, seen.get x = false ↔ x ∈ unseen)
    (enough : pendingWork adj unseen todo ≤ fuel) :
    (runFor adj fuel seen todo).scans ≤ ∑ x : Fin n, (adj x).length := by
  rw [(runFor_spec adj fuel seen unseen todo agree enough).2, Discovery.exact_scans]
  exact sum_length_le adj _ (Discovery.unique adj unseen todo)


/-- One direct-address write per discovery record. -/
def table (rs : List (Record (Fin n) I)) : Vector (Option (Record (Fin n) I)) n :=
  rs.foldr (fun r a => a.set r.site.val (some r) r.site.isLt) (Vector.replicate n none)

private theorem table_head (r : Record (Fin n) I) (rs : List (Record (Fin n) I)) :
    (table (r::rs)).get r.site = some r := Vector.getElem_set_self _

private theorem table_tail (r : Record (Fin n) I) (rs : List (Record (Fin n) I))
    {v : Fin n} (diff : r.site ≠ v) :
    (table (r::rs)).get v = (table rs).get v :=
  Vector.getElem_set_ne r.site.isLt v.isLt (fun eq => diff (Fin.ext eq))

theorem table_sound {rs : List (Record (Fin n) I)} {v : Fin n} {r : Record (Fin n) I}
    (h : (table rs).get v = some r) : r ∈ rs ∧ r.site = v := by
  induction rs with
  | nil =>
    have empty : (table ([] : List (Record (Fin n) I))).get v = none :=
      Vector.getElem_replicate _
    rw [empty] at h
    contradiction
  | cons head tail ih =>
    by_cases same : head.site = v
    · have found : (table (head::tail)).get v = some head := same ▸ table_head head tail
      have eq := Option.some.inj (found.symm.trans h)
      subst r
      exact ⟨List.mem_cons_self,same⟩
    · rw [table_tail head tail same] at h
      exact ⟨List.mem_cons_of_mem _ (ih h).1,(ih h).2⟩

theorem table_complete {rs : List (Record (Fin n) I)}
    (unique : (Discovery.sites rs).Nodup) {r : Record (Fin n) I} (hr : r ∈ rs) :
    (table rs).get r.site = some r := by
  induction rs with
  | nil => cases hr
  | cons head tail ih =>
    obtain ⟨separate,uniqueTail⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp hr with rfl | later
    · exact table_head _ _
    · have diff : head.site ≠ r.site := by
        intro eq
        exact separate (eq ▸ List.mem_map.mpr ⟨r,later,rfl⟩)
      rw [table_tail head tail diff]
      exact ih uniqueTail later

section OriginalGraph

open OriginalOutput (Edge Incident Graph OriginalWalk Walk Valid)
open Hardening (Length)

variable {D : Type u}

abbrev Edges (n m : Nat) (D : Type u) := Vector (Edge (Fin n) D) m
abbrev Rows (n m : Nat) := Fin n → List (Fin n × Fin m)

def graph (edges : Edges n m D) : Graph (Fin n) D (Fin m) :=
  fun id => some (edges.get id)

def RowsCorrect (edges : Edges n m D) (rows : Rows n m) : Prop :=
  ∀ x y i, (y,i) ∈ rows x ↔ Incident (graph edges) i x (edges.get i).weight y

def RowsSmall (rows : Rows n m) : Prop :=
  (∑ x : Fin n, (rows x).length) ≤ 2*m

def rootRecord (s : Fin n) : Record (Fin n) (Fin m) := ⟨s,none,0⟩

private theorem none_seen (v : Fin n) :
    (Vector.replicate n false).get v = false ↔ v ∈ (Finset.univ : Finset (Fin n)) := by
  have read : (Vector.replicate n false).get v = false := Vector.getElem_replicate _
  simp [read]


/-- Run the same direct-address traversal without filtering for tightness. -/
def reachRun (edges : Edges n m D) (s : Fin n) : RunResult n (Fin m) :=
  let rows := OriginalRows.build edges
  runFor rows.get (2*m+1) (Vector.replicate n false) [rootRecord s]

theorem reachRun_spec (edges : Edges n m D) (s : Fin n) :
    let adj := (OriginalRows.build edges).get
    (reachRun edges s).records = Discovery.run adj Finset.univ [rootRecord s] ∧
    (reachRun edges s).scans = Discovery.scans adj Finset.univ [rootRecord s] := by
  intro adj
  have budget : pendingWork adj Finset.univ [rootRecord s] ≤ 2*m+1 := by
    change 1 + (∑ x : Fin n, ((OriginalRows.build edges).get x).length) ≤ 2*m+1
    rw [OriginalRows.row_mass]
    omega
  exact runFor_spec _ _ _ _ _ none_seen budget

/-- Mark just the vertices reached from the original source. -/
def sourceMask (edges : Edges n m D) (s : Fin n) : Vector Bool n :=
  let slots := table (reachRun edges s).records
  Vector.ofFn fun v => (slots.get v).isSome

theorem sourceMask_read (edges : Edges n m D) (s v : Fin n) :
    (sourceMask edges s).get v = ((table (reachRun edges s).records).get v).isSome :=
  Vector.getElem_ofFn v.isLt

theorem reach_work_counts (edges : Edges n m D) (s : Fin n) :
    let r := reachRun edges s
    r.pops ≤ 2*m+1 ∧ r.scans ≤ 2*m ∧ r.records.length ≤ n := by
  intro r
  have same := reachRun_spec edges s
  have nodup : (Discovery.sites r.records).Nodup := by
    dsimp [r]
    rw [same.1]
    exact Discovery.unique _ _ _
  have count := Finset.card_le_card (Finset.subset_univ (Discovery.sites r.records).toFinset)
  rw [List.toFinset_card_of_nodup nodup] at count
  have records : r.records.length ≤ n := by simpa [Discovery.sites] using count
  refine ⟨pops_le _ _ _ _,?_,records⟩
  change (reachRun edges s).scans ≤ 2*m
  rw [same.2,Discovery.exact_scans]
  have unique := Discovery.unique (OriginalRows.build edges).get Finset.univ [rootRecord s]
  exact (sum_length_le _ _ unique).trans (OriginalRows.row_mass edges).le

/-- Charge the source traversal, including the visited bitmap, record slots,
and final source bitmap. The native rows use a separate input scan. -/
theorem sourceMask_charge (edges : Edges n m D) (s : Fin n) :
    let r := reachRun edges s
    r.pops + r.scans + r.records.length + 3*n ≤ 4*m+4*n+1 := by
  obtain ⟨pops,scans,records⟩ := reach_work_counts edges s
  omega

variable [Length D]

/-- Distance data from the preceding graph algorithm. Finite entries have
attained minimum cost, and every reachable vertex has a finite entry. -/
structure LabelsCorrect (edges : Edges n m D) (s : Fin n) (labels : Vector (Option D) n) : Prop where
  exact : ∀ {v d}, labels.get v = some d → OriginalOutput.IsDistance (graph edges) s v d
  reachable : ∀ {v d}, OriginalWalk (graph edges) s v d → ∃ a, labels.get v = some a

variable {edges : Edges n m D} {s : Fin n} {labels : Vector (Option D) n}

theorem LabelsCorrect.source_zero (h : LabelsCorrect edges s labels)
    (antisymm : ∀ {a b : D}, a ≤ b → b ≤ a → a = b) : labels.get s = some 0 := by
  obtain ⟨a,atRoot⟩ := h.reachable (.nil : OriginalWalk (graph edges) s s 0)
  have eq := antisymm ((h.exact atRoot).2 _ .nil) (Length.nonneg a)
  simpa only [eq] using atRoot

theorem LabelsCorrect.bellman (h : LabelsCorrect edges s labels)
    {p v : Fin n} {i : Fin m} {w d : D}
    (e : Incident (graph edges) i p w v) (atParent : labels.get p = some d) :
    ∃ a, labels.get v = some a ∧ a ≤ d+w := by
  have path : OriginalWalk (graph edges) s v (d+w) :=
    .snoc (h.exact atParent).1 e trivial
  obtain ⟨a,atChild⟩ := h.reachable path
  exact ⟨a,atChild,(h.exact atChild).2 _ path⟩

omit [Length D] in
private theorem incidence_weight {i : Fin m} {x y : Fin n} {w : D}
    (hit : Incident (graph edges) i x w y) : (edges.get i).weight = w := by
  obtain ⟨e,found,weight,_⟩ := hit
  change some (edges.get i) = some e at found
  exact Option.some.inj found ▸ weight

private theorem reach_sound (edges : Edges n m D) (s : Fin n) {r : Record (Fin n) (Fin m)}
    (hr : r ∈ (reachRun edges s).records) : OriginalOutput.Reachable (graph edges) s r.site := by
  let records := (reachRun edges s).records
  have spec := (reachRun_spec edges s).1
  have byDepth : ∀ k q, q ∈ records → q.depth < k →
      OriginalOutput.Reachable (graph edges) s q.site := by
    intro k
    induction k with
    | zero => intro q _ impossible; omega
    | succ k ih =>
      intro q found depth
      have discovered : q ∈ Discovery.run (OriginalRows.build edges).get Finset.univ [rootRecord s] :=
        spec ▸ found
      rcases Discovery.provenance _ _ _ q discovered with initial | ⟨p,hp,child⟩
      · have source : q = rootRecord s := List.mem_singleton.mp initial
        subst q
        exact ⟨0,.nil⟩
      · obtain ⟨⟨v,id⟩,inc,eq⟩ := List.mem_map.mp child
        subst q
        have earlier : p.depth < k := by
          change p.depth+1 < k+1 at depth
          omega
        have prior : p ∈ records := by
          change p ∈ (reachRun edges s).records
          rwa [spec]
        obtain ⟨d,path⟩ := ih p prior earlier
        have edge := (OriginalRows.incidence edges p.site v id).1 inc
        exact ⟨d+(edges.get id).weight,.snoc path edge trivial⟩
  exact byDepth (r.depth+1) r hr (Nat.lt_succ_self _)

private theorem reach_complete (edges : Edges n m D) (s : Fin n) {v : Fin n}
    (reachable : OriginalOutput.Reachable (graph edges) s v) :
    v ∈ Discovery.sites (reachRun edges s).records := by
  obtain ⟨_,walk⟩ := reachable
  rw [(reachRun_spec edges s).1]
  induction walk with
  | nil =>
    rw [Discovery.run,dite_eq_left (Finset.mem_univ _)]
    exact List.mem_cons_self
  | @snoc x y d w i _ inc _ ih =>
    obtain ⟨p,hp,eq⟩ := List.mem_map.mp ih
    subst x
    have step := (OriginalRows.incidence edges p.site y i).2
      ((incidence_weight inc).symm ▸ inc)
    exact Discovery.closed _ _ _ p hp y i step (Finset.mem_univ _)

theorem sourceMask_correct (edges : Edges n m D) (s v : Fin n) :
    (sourceMask edges s).get v = true ↔ OriginalOutput.Reachable (graph edges) s v := by
  rw [sourceMask_read]
  constructor
  · intro marked
    cases h : (table (reachRun edges s).records).get v with
    | none => simp [h] at marked
    | some q =>
      obtain ⟨found,site⟩ := table_sound h
      exact site ▸ reach_sound edges s found
  · intro walk
    obtain ⟨q,found,site⟩ := List.mem_map.mp (reach_complete edges s walk)
    have nodup : (Discovery.sites (reachRun edges s).records).Nodup := by
      rw [(reachRun_spec edges s).1]
      exact Discovery.unique _ _ _
    rw [← site,table_complete nodup found]
    rfl

variable [DecidableEq D]

/-- Test tightness directly on the supplied final labels and native rows. -/
def tight (edges : Edges n m D) (rows : Rows n m) (labels : Vector (Option D) n) :
    Rows n m := fun x =>
  (rows x).filter fun z => match labels.get x, labels.get z.1 with
    | some a, some b => decide (b = a+(edges.get z.2).weight)
    | _,_ => false

theorem tight_iff (edges : Edges n m D) (rows : Rows n m)
    (labels : Vector (Option D) n) (x y : Fin n) (i : Fin m) :
    (y,i) ∈ tight edges rows labels x ↔
      (y,i) ∈ rows x ∧ ∃ p, labels.get x = some p ∧
        labels.get y = some (p+(edges.get i).weight) := by
  unfold tight
  cases hx : labels.get x <;> cases hy : labels.get y <;> simp [hy]

theorem shortest_tight (h : LabelsCorrect edges s labels)
    (antisymm : ∀ {a b : D}, a ≤ b → b ≤ a → a = b)
    {rows : Rows n m} (correct : RowsCorrect edges rows)
    {v : Fin n} {d : D} (w : OriginalWalk (graph edges) s v d) (atEnd : labels.get v = some d) :
    Walk (graph edges) (fun x i y => (y,i) ∈ tight edges rows labels x) s v d := by
  induction w with
  | nil => exact .nil
  | @snoc x y d e i prev inc _ ih =>
    obtain ⟨a,atX⟩ := h.reachable prev
    obtain ⟨b,atY,localBound⟩ := h.bellman inc atX
    have lower := (h.exact atX).2 _ prev
    have eq := Option.some.inj (atY.symm.trans atEnd)
    have upper : d ≤ a := Length.cancel (eq ▸ localBound)
    have same := antisymm lower upper
    subst a
    have weight := incidence_weight inc
    refine .snoc (ih atX) inc ((tight_iff _ _ _ _ _ _).2 ⟨?_,d,atX,?_⟩)
    · exact (correct _ _ _).2 (weight.symm ▸ inc)
    · simpa only [weight] using atEnd


/-- Two tasks per original edge plus the source suffice, including loops and parallel edges. -/
def treeRun (edges : Edges n m D) (rows : Rows n m) (s : Fin n) (labels : Vector (Option D) n) :
    RunResult n (Fin m) :=
  runFor (tight edges rows labels) (2*m+1) (Vector.replicate n false) [rootRecord s]

private theorem tree_fuel (edges : Edges n m D) (rows : Rows n m) (s : Fin n)
    (labels : Vector (Option D) n) (small : RowsSmall rows) :
    pendingWork (tight edges rows labels) Finset.univ [rootRecord s] ≤ 2*m+1 := by
  have length_le : ∀ x, (tight edges rows labels x).length ≤ (rows x).length := by
    intro x
    exact List.length_filter_le _ _
  have total : (∑ x : Fin n, (tight edges rows labels x).length) ≤
      ∑ x : Fin n, (rows x).length := Finset.sum_le_sum (fun x _ => length_le x)
  change 1 + (∑ x : Fin n, (tight edges rows labels x).length) ≤ _
  unfold RowsSmall at small
  omega


theorem tree_records (edges : Edges n m D) (rows : Rows n m)
    (s : Fin n) (labels : Vector (Option D) n) (small : RowsSmall rows) :
    (treeRun edges rows s labels).records =
      Discovery.run (tight edges rows labels) Finset.univ [rootRecord s] :=
  (runFor_spec _ _ _ _ _ none_seen (tree_fuel _ _ _ _ small)).1

def output (edges : Edges n m D) (rows : Rows n m) (s : Fin n) (labels : Vector (Option D) n) :
    OutputChecker.Arrays n m D :=
  let slots := table (treeRun edges rows s labels).records
  ⟨edges,labels,Vector.ofFn (fun x => (slots.get x).bind Record.parent),
    Vector.ofFn (fun x => ((slots.get x).map Record.depth).getD 0)⟩


private theorem output_object (edges : Edges n m D) (rows : Rows n m) (s : Fin n)
    (labels : Vector (Option D) n) :
    let slots := table (treeRun edges rows s labels).records
    (output edges rows s labels).output =
      ⟨labels.get,fun x => (slots.get x).bind Record.parent,
        fun x => ((slots.get x).map Record.depth).getD 0⟩ := by
  unfold output OutputChecker.Arrays.output
  congr <;> funext x <;> exact Vector.getElem_ofFn x.isLt

private theorem root_found (edges : Edges n m D) (rows : Rows n m) (s : Fin n)
    (labels : Vector (Option D) n) (small : RowsSmall rows) :
    rootRecord s ∈ (treeRun edges rows s labels).records := by
  rw [tree_records edges rows s labels small]
  rw [Discovery.run,dite_eq_left (Finset.mem_univ _)]
  exact List.mem_cons_self

private theorem advance (edges : Edges n m D) (rows : Rows n m) (s : Fin n)
    (labels : Vector (Option D) n) (small : RowsSmall rows) {x y : Fin n} {i : Fin m}
    (here : x ∈ Discovery.sites (treeRun edges rows s labels).records)
    (step : (y,i) ∈ tight edges rows labels x) :
    y ∈ Discovery.sites (treeRun edges rows s labels).records := by
  rw [tree_records edges rows s labels small] at here ⊢
  obtain ⟨p,hp,eq⟩ := List.mem_map.mp here
  subst x
  exact Discovery.closed _ _ _ p hp y i step (Finset.mem_univ _)

private theorem discovered (h : LabelsCorrect edges s labels)
    (antisymm : ∀ {a b : D}, a ≤ b → b ≤ a → a = b)
    {rows : Rows n m} (correct : RowsCorrect edges rows) (small : RowsSmall rows)
    {v : Fin n} {d : D} (finite : labels.get v = some d) :
    v ∈ Discovery.sites (treeRun edges rows s labels).records := by
  have path := shortest_tight h antisymm correct (h.exact finite).1 finite
  clear finite
  induction path with
  | nil => exact List.mem_map.mpr ⟨rootRecord s,root_found edges rows s labels small,rfl⟩
  | snoc _ _ step ih => exact advance edges rows s labels small ih step

private theorem provenance (edges : Edges n m D) (rows : Rows n m) (s : Fin n)
    (labels : Vector (Option D) n) (small : RowsSmall rows) {r : Record (Fin n) (Fin m)}
    (found : r ∈ (treeRun edges rows s labels).records) :
    r = rootRecord s ∨
      ∃ p ∈ (treeRun edges rows s labels).records, ∃ i,
        (r.site,i) ∈ tight edges rows labels p.site ∧
        r.parent = some (p.site,i) ∧ r.depth = p.depth+1 := by
  rw [tree_records edges rows s labels small] at found ⊢
  rcases Discovery.provenance _ _ _ r found with first | ⟨p,hp,h⟩
  · exact .inl (List.mem_singleton.mp first)
  · obtain ⟨⟨v,i⟩,hv,eq⟩ := List.mem_map.mp h
    subst r
    exact .inr ⟨p,hp,i,hv,rfl,rfl⟩

theorem output_valid (h : LabelsCorrect edges s labels)
    (antisymm : ∀ {a b : D}, a ≤ b → b ≤ a → a = b)
    {rows : Rows n m} (correct : RowsCorrect edges rows) (small : RowsSmall rows) :
    Valid (output edges rows s labels).graph s (output edges rows s labels).output := by
  change Valid (graph edges) s (output edges rows s labels).output
  rw [output_object]
  have rootLabel := h.source_zero antisymm
  let rs := (treeRun edges rows s labels).records
  have nodup : (Discovery.sites rs).Nodup := by
    unfold rs
    rw [tree_records edges rows s labels small]
    exact Discovery.unique _ _ _
  refine ⟨rootLabel,?_,?_,fun e a => h.bellman e a,?_⟩
  · change ((table rs).get (rootRecord (m := m) s).site).bind Record.parent = none
    rw [table_complete nodup (root_found edges rows s labels small)]
    rfl
  · intro v empty
    change labels.get v = none at empty
    change ((table rs).get v).bind Record.parent = none
    cases slot : (table rs).get v with
    | none => rfl
    | some r =>
      obtain ⟨found,site⟩ := table_sound slot
      rcases provenance edges rows s labels small found with root | ⟨p,_,i,step,_,_⟩
      · subst r
        change s = v at site
        rw [← site,rootLabel] at empty
        contradiction
      · obtain ⟨_,d,_,value⟩ := (tight_iff _ _ _ _ _ _).1 step
        rw [site,empty] at value
        contradiction
  · intro v dv nonroot finite
    obtain ⟨r,found,site⟩ := List.mem_map.mp (discovered h antisymm correct small finite)
    subst v
    rcases provenance edges rows s labels small found with rfl | ⟨p,hp,i,step,parentEq,depthEq⟩
    · exact (nonroot rfl).elim
    · obtain ⟨edge,d,atParent,atChild⟩ := (tight_iff _ _ _ _ _ _).1 step
      refine ⟨p.site,i,d,(edges.get i).weight,?_,(correct _ _ _).1 edge,atParent,
        Option.some.inj (finite.symm.trans atChild),?_⟩
      · change ((table rs).get r.site).bind Record.parent = some (p.site,i)
        rw [table_complete nodup found]
        exact parentEq
      · change (((table rs).get p.site).map Record.depth).getD 0 <
          (((table rs).get r.site).map Record.depth).getD 0
        rw [table_complete nodup found,table_complete nodup hp]
        simp [depthEq]

theorem output_checked [DecidableRel (fun (a b : D) => a ≤ b)]
    (h : LabelsCorrect edges s labels)
    (antisymm : ∀ {a b : D}, a ≤ b → b ≤ a → a = b)
    {rows : Rows n m} (correct : RowsCorrect edges rows) (small : RowsSmall rows) :
    OutputChecker.check (output edges rows s labels) s = true :=
  OutputChecker.complete _ _ (output_valid h antisymm correct small)

def nativeTests (rows : Rows n m) (r : RunResult n (Fin m)) : Nat :=
  (r.records.map (fun q => (rows q.site).length)).sum

/-- The discovery trace has at most one table write per vertex. Across the
entire trace, the native incidence tests and the tight-row scans each use
at most two entries per original edge. -/
theorem work_counts (edges : Edges n m D) (rows : Rows n m) (s : Fin n)
    (labels : Vector (Option D) n) (small : RowsSmall rows) :
    let r := treeRun edges rows s labels
    r.pops ≤ 2*m+1 ∧ nativeTests rows r ≤ 2*m ∧ r.scans ≤ 2*m ∧ r.records.length ≤ n := by
  let r := treeRun edges rows s labels
  have nodup : (Discovery.sites r.records).Nodup := by
    unfold r
    rw [tree_records edges rows s labels small]
    exact Discovery.unique _ _ _
  have tests : nativeTests rows r ≤ 2*m := by
    unfold nativeTests
    have same : (r.records.map (fun q => (rows q.site).length)).sum =
        ((Discovery.sites r.records).map (fun x => (rows x).length)).sum := by
      unfold Discovery.sites
      rw [List.map_map]
      rfl
    rw [same]
    exact (sum_length_le rows _ nodup).trans small
  have scans : r.scans ≤ 2*m := by
    have bound : (∑ x : Fin n, (tight edges rows labels x).length) ≤ 2*m :=
      (Finset.sum_le_sum fun x _ => List.length_filter_le _ _).trans small
    exact (scans_le _ _ _ _ _ none_seen (tree_fuel _ _ _ _ small)).trans bound
  have count := Finset.card_le_card (Finset.subset_univ (Discovery.sites r.records).toFinset)
  have records : r.records.length ≤ n := by
    rw [List.toFinset_card_of_nodup nodup] at count
    simpa [Discovery.sites] using count
  exact ⟨pops_le _ _ _ _,tests,scans,records⟩

/-- Recover an original-edge shortest-path tree directly from the input
edge vector, source, and computed labels. -/
def finish (edges : Edges n m D) (s : Fin n) (labels : Vector (Option D) n) :
    OutputChecker.Arrays n m D :=
  let rows := OriginalRows.build edges
  output edges rows.get s labels

theorem finish_checked [DecidableRel (fun (a b : D) => a ≤ b)]
    (h : LabelsCorrect edges s labels)
    (antisymm : ∀ {a b : D}, a ≤ b → b ≤ a → a = b) :
    OutputChecker.check (finish edges s labels) s = true :=
  output_checked h antisymm (OriginalRows.incidence edges) (OriginalRows.row_mass edges).le

theorem finish_labels (edges : Edges n m D) (s : Fin n) (labels : Vector (Option D) n) :
    (finish edges s labels).labels = labels := rfl

theorem finish_work_counts (edges : Edges n m D) (s : Fin n) (labels : Vector (Option D) n) :
    let rows := (OriginalRows.build edges).get
    let r := treeRun edges rows s labels
    r.pops ≤ 2*m+1 ∧ nativeTests rows r ≤ 2*m ∧ r.scans ≤ 2*m ∧ r.records.length ≤ n :=
  work_counts edges _ s labels (OriginalRows.row_mass edges).le

/-- Combined charge for the recovery trace, including two passes to produce
the parent and rank vectors. The native dart rows use a separate input scan. -/
theorem finish_recovery_charge (edges : Edges n m D) (s : Fin n) (labels : Vector (Option D) n) :
    let rows := (OriginalRows.build edges).get
    let r := treeRun edges rows s labels
    r.pops + nativeTests rows r + r.scans + r.records.length + 2*n ≤ 6*m+3*n+1 := by
  intro rows r
  obtain ⟨pops, tests, scans, records⟩ := finish_work_counts edges s labels
  change r.pops ≤ 2*m+1 at pops
  change nativeTests rows r ≤ 2*m at tests
  change r.scans ≤ 2*m at scans
  change r.records.length ≤ n at records
  omega


/-- Lift a compact quotient's distances with one indexed read per vertex. -/
def liftLabels {k : Nat} (representative : Fin n → Fin k)
    (quotientLabels : Vector (Option D) k) : Vector (Option D) n :=
  Vector.ofFn fun v => quotientLabels.get (representative v)

omit [Length D] [DecidableEq D] in
theorem liftLabels_get {k : Nat} (representative : Fin n → Fin k)
    (quotientLabels : Vector (Option D) k) (v : Fin n) :
    (liftLabels representative quotientLabels).get v = quotientLabels.get (representative v) :=
  Vector.getElem_ofFn v.isLt

omit [DecidableEq D] in
/-- Removing projected loops and then lifting exact quotient labels
preserves the exact-label contract on the original edges. -/
theorem liftLabels_correct {k : Nat} (representative : Fin n → Fin k)
    (edges : Edges n m D) (s : Fin n) (quotientLabels : Vector (Option D) k)
    (fiber : ∀ x y, representative x = representative y → OriginalWalk (graph edges) x y 0)
    (exactLabel : ∀ {v d}, quotientLabels.get v = some d →
      OriginalOutput.IsDistance
        (ZeroContraction.withoutLoops (ZeroContraction.projected representative (graph edges)))
        (representative s) v d)
    (covers : ∀ {v d}, OriginalWalk
        (ZeroContraction.withoutLoops (ZeroContraction.projected representative (graph edges)))
        (representative s) v d → ∃ a, quotientLabels.get v = some a)
    (antisymm : ∀ {a b : D}, a ≤ b → b ≤ a → a = b) :
    LabelsCorrect edges s (liftLabels representative quotientLabels) := by
  constructor
  · intro v d hv
    rw [liftLabels_get] at hv
    exact (ZeroContraction.exact_iff representative (graph edges) fiber s v d).1
      ((ZeroContraction.withoutLoops_exact_iff _ antisymm _ _ _).1 (exactLabel hv))
  · intro v d walk
    obtain ⟨_,_,pruned⟩ := ZeroContraction.drop_loops
      (ZeroContraction.project_walk representative walk)
    obtain ⟨a,ha⟩ := covers pruned
    exact ⟨a,(liftLabels_get representative quotientLabels v).trans ha⟩

/-- Finish directly on the original edge IDs after the quotient algorithm
returns labels on a loop-free zero-contracted graph. -/
def finishQuotient {k : Nat} (representative : Fin n → Fin k)
    (edges : Edges n m D) (s : Fin n) (quotientLabels : Vector (Option D) k) :
    OutputChecker.Arrays n m D :=
  finish edges s (liftLabels representative quotientLabels)

theorem finishQuotient_checked [DecidableRel (fun (a b : D) => a ≤ b)]
    {k : Nat} (representative : Fin n → Fin k) (edges : Edges n m D)
    (s : Fin n) (quotientLabels : Vector (Option D) k)
    (fiber : ∀ x y, representative x = representative y → OriginalWalk (graph edges) x y 0)
    (exactLabel : ∀ {v d}, quotientLabels.get v = some d →
      OriginalOutput.IsDistance
        (ZeroContraction.withoutLoops (ZeroContraction.projected representative (graph edges)))
        (representative s) v d)
    (covers : ∀ {v d}, OriginalWalk
        (ZeroContraction.withoutLoops (ZeroContraction.projected representative (graph edges)))
        (representative s) v d → ∃ a, quotientLabels.get v = some a)
    (antisymm : ∀ {a b : D}, a ≤ b → b ≤ a → a = b) :
    OutputChecker.check (finishQuotient representative edges s quotientLabels) s = true :=
  finish_checked (liftLabels_correct representative edges s quotientLabels fiber
    exactLabel covers antisymm) antisymm

end OriginalGraph

end UndirectedSSSP.TightTreeRecovery
