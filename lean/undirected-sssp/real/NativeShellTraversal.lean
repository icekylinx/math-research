import TightTreeRecovery

/-! A direct-address multi-root depth-first traversal with an integer at
each discovered vertex. Children carry the integer of their discovered
parent. Repeated frontier tasks are discarded before any numerical lookup. -/
namespace UndirectedSSSP.NativeShellTraversal

open scoped BigOperators
open Discovery (Record)
variable {n : Nat}
abbrev Rows (n : Nat) := Fin n → List (Fin n × Unit)

structure Task (n : Nat) where
  record : Record (Fin n) Unit
  hint : Option Nat

structure Result (n : Nat) where
  entries : List (Record (Fin n) Unit × Nat)
  pops : Nat
  scans : Nat
  comparisons : Nat

def children (adj : Rows n) (u : Task n) (j : Nat) : List (Task n) :=
  (Discovery.children adj u.record).map (fun p => ⟨p,some j⟩)

def read (query : Fin n → Nat → Nat × Nat) (u : Task n) : Nat × Nat :=
  match u.hint with
  | none => (0,0)
  | some j => query u.record.site j

def run (adj : Rows n) (query : Fin n → Nat → Nat × Nat) : Nat → Vector Bool n → List (Task n) → Result n
  | 0,_,_ => ⟨[],0,0,0⟩
  | _+1,_,[] => ⟨[],0,0,0⟩
  | f+1,seen,u::us =>
    if seen.get u.record.site then
      let rest := run adj query f seen us
      {rest with pops := rest.pops+1}
    else
      let j := read query u
      let row := children adj u j.1
      let rest := run adj query f (seen.set u.record.site.val true u.record.site.isLt) (row++us)
      ⟨(u.record,j.1)::rest.entries,rest.pops+1,row.length+rest.scans,j.2+rest.comparisons⟩

theorem project (adj : Rows n) (query : Fin n → Nat → Nat × Nat) (f : Nat) (seen : Vector Bool n) (todo : List (Task n)) :
    let r := run adj query f seen todo
    let d := TightTreeRecovery.runFor adj f seen (todo.map Task.record)
    r.entries.map Prod.fst=d.records ∧ r.pops=d.pops ∧ r.scans=d.scans := by
  induction f generalizing seen todo with
  | zero => simp [run,TightTreeRecovery.runFor]
  | succ f ih =>
    cases todo with
    | nil => simp [run,TightTreeRecovery.runFor]
    | cons u us =>
      cases old : seen.get u.record.site
      · let row := children adj u (read query u).1
        have childmap : row.map Task.record=Discovery.children adj u.record := by simp [row,children,List.map_map,Function.comp_def]
        have len : row.length=(Discovery.children adj u.record).length := by simp [row,children]
        have h := ih (seen.set u.record.site.val true u.record.site.isLt) (row++us)
        simp only [List.map_append,childmap] at h
        simpa only [run,TightTreeRecovery.runFor,List.map_cons,old,Bool.false_eq_true,ite_false,
          List.cons.injEq,true_and,add_left_inj,add_right_inj,row,len] using h
      · simp [run,TightTreeRecovery.runFor,old,ih]

theorem comparison_count (adj : Rows n) (query : Fin n → Nat → Nat × Nat) (bound : ∀ x j,(query x j).2≤3)
    (f : Nat) (seen : Vector Bool n) (todo : List (Task n)) :
    (run adj query f seen todo).comparisons≤3*(run adj query f seen todo).entries.length := by
  induction f generalizing seen todo with
  | zero => simp [run]
  | succ f ih =>
    cases todo with
    | nil => simp [run]
    | cons u us =>
      cases old : seen.get u.record.site
      · have rest := ih (seen.set u.record.site.val true u.record.site.isLt) (children adj u (read query u).1++us)
        have one : (read query u).2≤3 := by cases eq : u.hint <;> simp [read,eq,bound]
        simp only [run,old,Bool.false_eq_true,ite_false,List.length_cons]
        omega
      · simpa [run,old] using ih seen us

def Good (adj : Rows n) (level : Fin n → Nat) (u : Task n) : Prop :=
  match u.hint with
  | none => level u.record.site=0
  | some j => ∃ x,(u.record.site,())∈adj x ∧ level x=j

theorem sound (adj : Rows n) (query : Fin n → Nat → Nat × Nat) (level : Fin n → Nat)
    (along : ∀ x y,(y,())∈adj x → (query y (level x)).1=level y)
    (f : Nat) (seen : Vector Bool n) (todo : List (Task n)) (valid : ∀u∈todo,Good adj level u) :
    ∀row∈(run adj query f seen todo).entries,row.2=level row.1.site := by
  induction f generalizing seen todo with
  | zero => simp [run]
  | succ f ih =>
    cases todo with
    | nil => simp [run]
    | cons u us =>
      have tailOk (v) (h : v∈us) := valid v (List.mem_cons_of_mem _ h)
      cases old : seen.get u.record.site
      · have ready := valid u List.mem_cons_self
        have val : (read query u).1=level u.record.site := by
          cases rule : u.hint with
          | none => simpa [read,rule] using (show level u.record.site=0 by simpa [Good,rule] using ready).symm
          | some j =>
            obtain ⟨x,edge,before⟩ : ∃x,(u.record.site,())∈adj x ∧ level x=j := by simpa only [Good,rule] using ready
            simpa only [read,rule,←before] using along x u.record.site edge
        have nextOk (v) (h : v∈children adj u (read query u).1) : Good adj level v := by
          obtain ⟨w,inRow,rfl⟩ := List.mem_map.mp h
          obtain ⟨⟨x,tag⟩,edge,rfl⟩ := List.mem_map.mp inRow
          exact ⟨_,edge,val.symm⟩
        intro row mem
        simp only [run,old,Bool.false_eq_true,ite_false,List.mem_cons] at mem
        rcases mem with rfl | later
        · exact val
        · exact ih _ _ (fun v h => (List.mem_append.mp h).elim (nextOk v) (tailOk v)) row later
      · simpa only [run,old,ite_true] using ih seen us tailOk

end UndirectedSSSP.NativeShellTraversal
