import NativeDonorBank

/-! Assign the index of a request in its stable placement bank while
reading the original shared row stream once. Every occurrence advances
its bank cursor. A repeated request retains the first assigned ordinal. -/
namespace UndirectedSSSP.NativeSoftBodyPortOrdinals
open NativeDonorBank (set read_set)
abbrev Row (n k : Nat) := Fin n × Fin k

structure State (n k : Nat) where
  counts : Vector Nat k
  slots : Vector (Option Nat) n

def empty : State n k := ⟨Vector.replicate k 0,Vector.replicate n none⟩

def step (s : State n k) (r : Row n k) : State n k :=
  let j := s.counts.get r.2
  ⟨set s.counts r.2 (j+1),if (s.slots.get r.1).isSome then s.slots else set s.slots r.1 (some j)⟩

def build (rows : List (Row n k)) := rows.foldl step empty

def localCount (xs : List (Row n k)) (g : Fin k) := (xs.filter (fun r => decide (r.2=g))).length

theorem counts (xs : List (Row n k)) (s : State n k) (g : Fin k) :
    (xs.foldl step s).counts.get g=s.counts.get g+localCount xs g := by
  induction xs generalizing s with
  | nil => simp [localCount]
  | cons r xs ih =>
    rw [List.foldl_cons,ih]
    by_cases same : r.2=g <;> simp [step,read_set,localCount,same,Ne.symm]; omega

private theorem present (xs : List (Row n k)) (s : State n k) (i : Fin n) (v : Nat)
    (atI : s.slots.get i=some v) : (xs.foldl step s).slots.get i=some v := by
  induction xs generalizing s with
  | nil => exact atI
  | cons r xs ih =>
    apply ih
    by_cases on : i=r.1
    · simp [step,←on,atI]
    · simp only [step]
      split <;> simp [atI,read_set,on]

private theorem fresh (xs : List (Row n k)) (s : State n k) (i : Fin n) (miss : i∉xs.map Prod.fst) :
    (xs.foldl step s).slots.get i=s.slots.get i := by
  induction xs generalizing s with
  | nil => rfl
  | cons r xs ih =>
    have apart : i≠r.1 := fun h => miss (List.mem_cons.mpr (.inl h))
    have rest : i∉xs.map Prod.fst := fun h => miss (List.mem_cons_of_mem _ h)
    rw [List.foldl_cons,ih _ rest]
    simp only [step]
    split <;> simp [read_set,apart]

theorem actual (pre tail : List (Row n k)) (r : Row n k) (first : r.1∉pre.map Prod.fst) :
    (build (pre++r::tail)).slots.get r.1=some (localCount pre r.2) := by
  let before := pre.foldl step empty
  have clear : before.slots.get r.1=none := (fresh pre empty r.1 first).trans (Vector.getElem_replicate ..)
  have depth : before.counts.get r.2=localCount pre r.2 :=
    (counts pre empty r.2).trans (by change (Vector.replicate _ 0).get _+_= _; rw [show ∀i : Fin k,(Vector.replicate k 0).get i=0 from fun _ => Vector.getElem_replicate ..]; exact Nat.zero_add _)
  simp only [build,List.foldl_append,List.foldl_cons]
  apply present
  change (step before r).slots.get r.1=_
  simp [step,clear,read_set,depth]

theorem total (rows : List (Row n k)) (g : Fin k) : (build rows).counts.get g=localCount rows g :=
  (counts rows empty g).trans (by change (Vector.replicate _ 0).get _+_= _; rw [show ∀i : Fin k,(Vector.replicate k 0).get i=0 from fun _ => Vector.getElem_replicate ..]; exact Nat.zero_add _)

end UndirectedSSSP.NativeSoftBodyPortOrdinals
