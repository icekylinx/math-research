import NativeFinishSearch

/-! Iterative-register semantics of the priced discovery DFS. Shared
adjacency rows carry the actual tail and entry site. A metric query
moves between successive sites of the current sweep; a fresh arc is
crossed twice. At the return from its child the register is recorded
with that child's representative. Each list step accounts for the
owner lookup, positional quote, additions, and installed records. -/
noncomputable section
namespace UndirectedSSSP.NativePricedDiscovery
open scoped NNReal BigOperators
open NativeSCCDFS (Rows enter leave)
variable {d : Nat} {A : Type*}

structure Arc (d : Nat) (A : Type*) where
  tail : A
  target : Fin d
  head : A
  price : ℝ≥0

structure State (d : Nat) (A : Type*) where
  search : NativeSCCDFS.State d
  clock : ℝ≥0
  marks : List (Fin d × A × ℝ≥0)
  ops : Nat

def move (dist : A→A→ℝ≥0) (s : State d A) (x y : A) : State d A :=
  {s with clock:=s.clock+dist x y, ops:=s.ops+2}

def arrive (s : State d A) (a : Arc d A) : State d A :=
  {s with search:=enter s.search a.target 0,clock:=s.clock+a.price,ops:=s.ops+3}

def finish (s : State d A) (a : Arc d A) : State d A :=
  ⟨leave s.search a.target,s.clock+a.price,(a.target,a.head,s.clock)::s.marks,s.ops+3⟩

def skip (s : State d A) : State d A := {s with ops:=s.ops+1}

variable (rows : Vector (List (Arc d A)) d) (dist : A→A→ℝ≥0)

def scan : Nat → State d A → A → A → List (Arc d A) → State d A
  | 0,s,x,y,_ => move dist s x y
  | _+1,s,x,y,[] => move dist s x y
  | fuel+1,s,x,y,a::todo =>
    let atTail := move dist s x a.tail
    if s.search.owner.get a.target=none then
      let below := scan fuel (arrive atTail a) a.head a.head (rows.get a.target)
      scan fuel (finish below a) a.tail y todo
    else scan fuel (skip atTail) a.tail y todo

def ids : Rows d := rows.map (List.map Arc.target)

theorem ids_at (i : Fin d) : (ids rows).get i=(rows.get i).map Arc.target := by
  change (rows.map _)[i.val]=_
  simp only [Vector.getElem_map]
  rfl

theorem agrees (fuel : Nat) (s : State d A) (x y : A) (todo : List (Arc d A)) :
    (scan rows dist fuel s x y todo).search=NativeSCCDFS.scan (ids rows) 0 fuel s.search (todo.map Arc.target) := by
  induction fuel generalizing s x y todo with
  | zero => rfl
  | succ fuel ih =>
    cases todo with
    | nil => rfl
    | cons a todo =>
      by_cases new : s.search.owner.get a.target=none
      · simp only [scan,List.map_cons,NativeSCCDFS.scan,ite_eq_left new,ih,finish,arrive,move,ids_at]
      · simp only [scan,List.map_cons,NativeSCCDFS.scan,ite_eq_right new,ih,skip,move]

theorem charged (fuel : Nat) (s : State d A) (x y : A) (todo : List (Arc d A)) :
    (scan rows dist fuel s x y todo).ops≤s.ops+6*NativeSCCDFS.scanWork (ids rows) 0 fuel s.search (todo.map Arc.target)+2 := by
  induction fuel generalizing s x y todo with
  | zero => simp [scan,move,NativeSCCDFS.scanWork]
  | succ fuel ih =>
    cases todo with
    | nil => simp [scan,move,NativeSCCDFS.scanWork]
    | cons a todo =>
      let atTail := move dist s x a.tail
      by_cases new : s.search.owner.get a.target=none
      · let first := arrive atTail a
        let inner := scan rows dist fuel first a.head a.head (rows.get a.target)
        have cost₁ := ih first a.head a.head (rows.get a.target)
        have cost₂ := ih (finish inner a) a.tail y todo
        have active := agrees rows dist fuel first a.head a.head (rows.get a.target)
        change inner.search=NativeSCCDFS.scan _ _ _ (enter s.search a.target 0) _ at active
        change inner.ops≤s.ops+2+3+6*NativeSCCDFS.scanWork _ _ _ (enter s.search a.target 0) _+2 at cost₁
        change _≤inner.ops+3+6*NativeSCCDFS.scanWork _ _ _ (leave inner.search a.target) _+2 at cost₂
        rw [active] at cost₂
        simp only [scan,List.map_cons,NativeSCCDFS.scanWork,ite_eq_left new,ids_at]
        change (scan rows dist fuel (finish inner a) a.tail y todo).ops≤_
        omega
      · have cost := ih (skip atTail) a.tail y todo
        simp only [scan,List.map_cons,NativeSCCDFS.scanWork,ite_eq_right new]
        change (scan rows dist fuel (skip atTail) a.tail y todo).ops≤_
        change _≤s.ops+2+1+6*NativeSCCDFS.scanWork _ _ _ s.search _+2 at cost
        omega

def empty : State d A := ⟨NativeSCCDFS.empty d,0,[],0⟩

def run (start : A) (roots : List (Arc d A)) :=
  scan rows dist (NativeSCCDFS.budget (ids rows)) empty start start roots

theorem work (start : A) (roots : List (Arc d A)) (small : roots.length≤d+1) :
    (run rows dist start roots).ops≤6*((∑i,(rows.get i).length)+d+roots.length)+2 := by
  have got := charged rows dist (NativeSCCDFS.budget (ids rows)) empty start start roots
  have budget := NativeSCCDFS.budget_work_balance (ids rows) 0 (NativeSCCDFS.empty d) (roots.map Arc.target) (by simpa using small)
  rw [NativeSCCDFS.empty_mass] at budget
  simp only [ids_at,List.length_map] at budget
  change (run rows dist start roots).ops≤0+6*NativeSCCDFS.scanWork _ _ _ (NativeSCCDFS.empty d) _+2 at got
  omega

end UndirectedSSSP.NativePricedDiscovery
