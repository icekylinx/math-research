import Bottleneck
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-! Dense DFS with a shared owner vector and a reverse finishing-order accumulator. -/
namespace UndirectedSSSP.NativeSCCDFS

open Bottleneck (Path)
open scoped BigOperators

abbrev Rows (n : Nat) := Vector (List (Fin n)) n
abbrev Edge (rows : Rows n) (a b : Fin n) : Prop := b ∈ rows.get a

variable {n : Nat}

structure State (n : Nat) where
  owner : Vector (Option Nat) n
  finished : List (Fin n)

def empty (n : Nat) : State n := ⟨Vector.replicate n none, []⟩
def Seen (s : State n) (x : Fin n) : Prop := s.owner.get x ≠ none

def enter (s : State n) (x : Fin n) (tag : Nat) : State n :=
  { s with owner := s.owner.set x.val (some tag) x.isLt }

def leave (s : State n) (x : Fin n) : State n :=
  { s with finished := x :: s.finished }

@[simp] theorem empty_owner (x : Fin n) : (empty n).owner.get x = none :=
  Vector.getElem_replicate _

@[simp] theorem enter_owner (s : State n) (x y : Fin n) (tag : Nat) :
    (enter s x tag).owner.get y = if x = y then some tag else s.owner.get y := by
  change (s.owner.set x.val (some tag) x.isLt)[y.val] = _
  simp only [Vector.getElem_set, Fin.val_inj]
  rfl

@[simp] theorem leave_owner (s : State n) (x y : Fin n) :
    (leave s x).owner.get y = s.owner.get y := rfl

theorem seen_enter (s : State n) (x y : Fin n) (tag : Nat) :
    Seen (enter s x tag) y ↔ x = y ∨ Seen s y := by
  by_cases h : x = y <;> simp [Seen, h]

def scan (rows : Rows n) (tag : Nat) : Nat → State n → List (Fin n) → State n
  | 0, s, _ => s
  | _ + 1, s, [] => s
  | fuel + 1, s, x :: xs =>
    if s.owner.get x = none then
      let mid := scan rows tag fuel (enter s x tag) (rows.get x)
      scan rows tag fuel (leave mid x) xs
    else scan rows tag fuel s xs

def budget (rows : Rows n) : Nat :=
  (List.finRange n).foldl (fun b x => b + (rows.get x).length + 1) (n + 1)

inductive Trace (rows : Rows n) (tag : Nat) :
    State n → List (Fin n) → State n → List (Fin n) → Prop
  | nil (s) : Trace rows tag s [] s []
  | skip {s r x xs post} (old : Seen s x) (rest : Trace rows tag s xs r post) :
      Trace rows tag s (x :: xs) r post
  | visit {s mid r x xs childPost restPost} (fresh : s.owner.get x = none)
      (child : Trace rows tag (enter s x tag) (rows.get x) mid childPost)
      (rest : Trace rows tag (leave mid x) xs r restPost) :
      Trace rows tag s (x :: xs) r (restPost ++ x :: childPost)

namespace Trace

variable {rows : Rows n} {tag : Nat} {s r : State n} {todo post : List (Fin n)}

theorem retain (t : Trace rows tag s todo r post) {x : Fin n} {k : Nat}
    (h : s.owner.get x = some k) : r.owner.get x = some k := by
  induction t with
  | nil => exact h
  | skip _ _ ih => exact ih h
  | @visit s middle _ v _ _ _ new _ _ ihc ihr =>
    have diff : v ≠ x := by intro eq; rw [eq, h] at new; contradiction
    exact ihr (ihc (by simpa [diff] using h))

theorem seen_mono (t : Trace rows tag s todo r post) {x : Fin n}
    (h : Seen s x) : Seen r x := by
  cases hx : s.owner.get x with
  | none => exact (h hx).elim
  | some k => exact fun none => by rw [t.retain hx] at none; contradiction

theorem finished (t : Trace rows tag s todo r post) : r.finished = post ++ s.finished := by
  induction t with
  | nil => rfl
  | skip _ _ ih => exact ih
  | visit _ _ _ ihc ihr => rw [ihr, leave, ihc]; simp [enter]

theorem post_mem (t : Trace rows tag s todo r post) (x : Fin n) :
    x ∈ post ↔ Seen r x ∧ ¬ Seen s x := by
  induction t with
  | nil => simp
  | skip _ _ ih => exact ih
  | @visit s mid r v _ cp rp new child rest ihc ihr =>
    rw [List.mem_append, List.mem_cons, ihc, ihr]
    change (Seen r x ∧ ¬ Seen mid x) ∨ x = v ∨
      (Seen mid x ∧ ¬ Seen (enter s v tag) x) ↔ Seen r x ∧ ¬ Seen s x
    have increasing : Seen s x → Seen mid x :=
      fun old => child.seen_mono ((seen_enter s v x tag).2 (.inr old))
    have finish : Seen mid x → Seen r x := rest.seen_mono
    rw [seen_enter, eq_comm (a := v)]
    have visitSeen : x = v → Seen mid x :=
      fun eq => child.seen_mono ((seen_enter s v x tag).2 (.inl eq.symm))
    have visitNew : x = v → ¬ Seen s x := fun eq old => old (eq.symm ▸ new)
    tauto

theorem tasks (t : Trace rows tag s todo r post) {x : Fin n} (h : x ∈ todo) :
    Seen r x := by
  induction t with
  | nil => simp at h
  | skip old rest ih =>
    rcases List.mem_cons.mp h with rfl | tail
    · exact rest.seen_mono old
    · exact ih tail
  | @visit s mid r v _ _ _ _ child rest _ ihr =>
    rcases List.mem_cons.mp h with rfl | tail
    · exact rest.seen_mono (child.seen_mono ((seen_enter _ _ _ _).2 (.inl rfl)))
    · exact ihr tail

theorem tagged (t : Trace rows tag s todo r post) {x : Fin n} (h : x ∈ post) :
    r.owner.get x = some tag := by
  induction t with
  | nil => simp at h
  | skip _ _ ih => exact ih h
  | @visit s mid r v _ _ _ _ child rest ihc ihr =>
    rcases List.mem_append.mp h with tail | early
    · exact ihr tail
    rcases List.mem_cons.mp early with rfl | inside
    · exact rest.retain (child.retain (by simp))
    · exact rest.retain (ihc inside)

theorem new_closed (t : Trace rows tag s todo r post) {x y : Fin n}
    (h : x ∈ post) (edge : Edge rows x y) : Seen r y := by
  induction t with
  | nil => simp at h
  | skip _ _ ih => exact ih h
  | @visit s mid r v _ _ _ _ child rest ihc ihr =>
    rcases List.mem_append.mp h with tail | early
    · exact ihr tail
    rcases List.mem_cons.mp early with rfl | inside
    · exact rest.seen_mono (child.tasks edge)
    · exact rest.seen_mono (ihc inside)

theorem reachable (t : Trace rows tag s todo r post) {x : Fin n} (h : x ∈ post) :
    ∃ root ∈ todo, Path (Edge rows) root x := by
  induction t with
  | nil => simp at h
  | skip _ _ ih =>
    obtain ⟨root, mem, path⟩ := ih h
    exact ⟨root, List.mem_cons_of_mem _ mem, path⟩
  | @visit s mid r v _ _ _ _ child rest ihc ihr =>
    rcases List.mem_append.mp h with tail | early
    · obtain ⟨root, mem, path⟩ := ihr tail
      exact ⟨root, List.mem_cons_of_mem _ mem, path⟩
    rcases List.mem_cons.mp early with rfl | inside
    · exact ⟨x, List.mem_cons_self, .nil _⟩
    · obtain ⟨j, mem, path⟩ := ihc inside
      exact ⟨v, List.mem_cons_self, .cons mem path⟩

end Trace

def mass (rows : Rows n) (s : State n) : Nat :=
  ∑ x : Fin n, if s.owner.get x = none then (rows.get x).length + 1 else 0

@[simp] private theorem mass_leave (rows : Rows n) (s : State n) (x : Fin n) :
    mass rows (leave s x) = mass rows s := rfl

private theorem mass_enter (rows : Rows n) (s : State n) (x : Fin n) (tag : Nat)
    (fresh : s.owner.get x = none) :
    mass rows (enter s x tag) + ((rows.get x).length + 1) = mass rows s := by
  unfold mass
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ x)]
  have equal : (∑ y ∈ (Finset.univ : Finset (Fin n)).erase x,
      if (enter s x tag).owner.get y = none then (rows.get y).length + 1 else 0) =
      ∑ y ∈ (Finset.univ : Finset (Fin n)).erase x,
      if s.owner.get y = none then (rows.get y).length + 1 else 0 := by
    apply Finset.sum_congr rfl
    intro y hy
    simp [Ne.symm (Finset.ne_of_mem_erase hy)]
  rw [equal]
  simp [fresh]

private theorem mass_mono {rows : Rows n} {s r : State n}
    (mono : ∀ x, Seen s x → Seen r x) : mass rows r ≤ mass rows s := by
  unfold mass
  apply Finset.sum_le_sum
  intro x _
  by_cases h : s.owner.get x = none
  · simp only [ite_eq_left h]
    split <;> omega
  · have later := mono x h
    exact Nat.le_of_eq (by rw [ite_eq_right (show r.owner.get x ≠ none from later), ite_eq_right h])

theorem scan_trace (rows : Rows n) (tag fuel : Nat) (s : State n) (todo : List (Fin n))
    (fits : mass rows s + todo.length ≤ fuel) :
    ∃ post, Trace rows tag s todo (scan rows tag fuel s todo) post := by
  induction fuel generalizing s todo with
  | zero =>
    cases todo with
    | nil => exact ⟨[], .nil s⟩
    | cons => simp at fits
  | succ fuel ih =>
    cases todo with
    | nil => exact ⟨[], .nil s⟩
    | cons x xs =>
      by_cases fresh : s.owner.get x = none
      · have decrease := mass_enter rows s x tag fresh
        simp only [List.length_cons] at fits
        obtain ⟨cp, child⟩ := ih (enter s x tag) (rows.get x) (by omega)
        have mono := mass_mono (rows := rows) (fun _ h => child.seen_mono h)
        let middle := scan rows tag fuel (enter s x tag) (rows.get x)
        have tailFits : mass rows (leave middle x) + xs.length ≤ fuel := by
          rw [mass_leave]
          change mass rows middle ≤ mass rows (enter s x tag) at mono
          omega
        obtain ⟨rp, rest⟩ := ih (leave middle x) xs tailFits
        refine ⟨rp ++ x :: cp, ?_⟩
        simpa only [scan, ite_eq_left fresh] using Trace.visit fresh child rest
      · have tailFits : mass rows s + xs.length ≤ fuel := by
          simp only [List.length_cons] at fits
          omega
        obtain ⟨rp, rest⟩ := ih s xs tailFits
        exact ⟨rp, by simpa only [scan, ite_eq_right fresh] using Trace.skip fresh rest⟩

private theorem budget_eq (rows : Rows n) : budget rows = n + 1 + mass rows (empty n) := by
  have fold (xs : List (Fin n)) (k : Nat) :
      xs.foldl (fun b x => b + (rows.get x).length + 1) k =
        k + (xs.map (fun x => (rows.get x).length + 1)).sum := by
    induction xs generalizing k with
    | nil => simp
    | cons x xs ih => simp [ih]; omega
  rw [budget, fold, mass]
  simp only [empty_owner]
  rw [← List.sum_toFinset _ (List.nodup_finRange n), List.toFinset_finRange]
  simp

theorem budget_trace (rows : Rows n) (tag : Nat) (s : State n) (todo : List (Fin n))
    (short : todo.length ≤ n + 1) :
    ∃ post, Trace rows tag s todo (scan rows tag (budget rows) s todo) post := by
  apply scan_trace
  rw [budget_eq]
  have mono : mass rows s ≤ mass rows (empty n) :=
    mass_mono (fun x old => by simp [Seen] at old)
  omega

def firstOrder (rows : Rows n) : List (Fin n) :=
  (scan rows 0 (budget rows) (empty n) (List.finRange n)).finished

theorem order_trace (rows : Rows n) :
    Trace rows 0 (empty n) (List.finRange n)
      (scan rows 0 (budget rows) (empty n) (List.finRange n)) (firstOrder rows) := by
  obtain ⟨p, t⟩ := budget_trace rows 0 (empty n) (List.finRange n) (by simp)
  have eq : firstOrder rows = p := by simpa [firstOrder, empty] using t.finished
  rw [eq]
  exact t

theorem mem_firstOrder (rows : Rows n) (x : Fin n) : x ∈ firstOrder rows := by
  have t := order_trace rows
  exact (t.post_mem x).2 ⟨t.tasks (List.mem_finRange x), by simp [Seen]⟩

/-- Counts each popped row or start-list entry, and each fresh owner assignment.
The child call uses the same intermediate state as the executable DFS. -/
def scanWork (rows : Rows n) (tag : Nat) : Nat → State n → List (Fin n) → Nat
  | 0, _, _ => 0
  | _ + 1, _, [] => 0
  | fuel + 1, s, x :: xs =>
    if s.owner.get x = none then
      let child := scan rows tag fuel (enter s x tag) (rows.get x)
      2 + scanWork rows tag fuel (enter s x tag) (rows.get x) +
        scanWork rows tag fuel (leave child x) xs
    else 1 + scanWork rows tag fuel s xs

theorem scanWork_balance (rows : Rows n) (tag fuel : Nat) (s : State n) (todo : List (Fin n))
    (fits : mass rows s + todo.length ≤ fuel) :
    mass rows (scan rows tag fuel s todo) + scanWork rows tag fuel s todo =
      mass rows s + todo.length := by
  induction fuel generalizing s todo with
  | zero =>
    cases todo with
    | nil => simp [scan, scanWork]
    | cons => simp at fits
  | succ fuel ih =>
    cases todo with
    | nil => simp [scan, scanWork]
    | cons x xs =>
      simp only [List.length_cons] at fits ⊢
      by_cases new : s.owner.get x = none
      · let child := scan rows tag fuel (enter s x tag) (rows.get x)
        have debit := mass_enter rows s x tag new
        have childBalance := ih (enter s x tag) (rows.get x) (by omega)
        change mass rows child + scanWork rows tag fuel (enter s x tag) (rows.get x) = _ at childBalance
        have fitsTail : mass rows (leave child x) + xs.length ≤ fuel := by
          rw [mass_leave]
          omega
        have tailBalance := ih (leave child x) xs fitsTail
        simp only [scan, scanWork, ite_eq_left new]
        change mass rows (scan rows tag fuel (leave child x) xs) +
          (2 + scanWork rows tag fuel (enter s x tag) (rows.get x) +
            scanWork rows tag fuel (leave child x) xs) = _
        rw [mass_leave] at tailBalance
        omega
      · have tailBalance := ih s xs (by omega)
        simp only [scan, scanWork, ite_eq_right new]
        omega

theorem budget_work_balance (rows : Rows n) (tag : Nat) (s : State n) (todo : List (Fin n))
    (short : todo.length ≤ n + 1) :
    mass rows (scan rows tag (budget rows) s todo) + scanWork rows tag (budget rows) s todo =
      mass rows s + todo.length := by
  apply scanWork_balance
  rw [budget_eq]
  have mono : mass rows s ≤ mass rows (empty n) :=
    mass_mono (fun x old => by simp [Seen] at old)
  omega

theorem empty_mass (rows : Rows n) :
    mass rows (empty n) = (∑ x : Fin n, (rows.get x).length) + n := by
  simp [mass, Finset.sum_add_distrib]

private theorem Trace.post_nodup {rows : Rows n} {tag : Nat}
    {s out : State n} {todo post : List (Fin n)}
    (t : Trace rows tag s todo out post) : post.Nodup := by
  induction t with
  | nil => simp
  | skip _ _ ih => exact ih
  | @visit s mid out x xs cp rp fresh child rest ihc ihr =>
    have xSeen : Seen mid x := child.seen_mono ((seen_enter _ _ _ _).2 (.inl rfl))
    have childSeen {y} (mem : y ∈ x :: cp) : Seen mid y := by
      rcases List.mem_cons.mp mem with rfl | h
      · exact xSeen
      · exact ((child.post_mem y).1 h).1
    have xNot : x ∉ cp := by
      intro mem
      exact ((child.post_mem x).1 mem).2 ((seen_enter _ _ _ _).2 (.inl rfl))
    refine List.nodup_append.mpr ⟨ihr, List.nodup_cons.mpr ⟨xNot, ihc⟩, ?_⟩
    intro y later z first equal
    subst z
    exact ((rest.post_mem y).1 later).2 (childSeen first)

theorem firstOrder_length (rows : Rows n) : (firstOrder rows).length = n := by
  have eq : (firstOrder rows).toFinset = Finset.univ := by
    ext x
    simp [mem_firstOrder]
  have h := congrArg Finset.card eq
  simpa [List.toFinset_card_of_nodup (order_trace rows).post_nodup] using h

end UndirectedSSSP.NativeSCCDFS
