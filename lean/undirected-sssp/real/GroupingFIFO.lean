import SSSP.GroupingCosts

/-! Queue and fuel refinement for ordered grouping. The original incidence
budget is computed once. An admission appends its row to a two-list queue,
and each region returns the unspent budget to the next region. -/

namespace UndirectedSSSP.GroupingFIFO

open SSSP.OrderedGrouping.Comparison

variable {V : Type u}

structure Queue (α : Type u) where
  front : List α
  back : List α

def Queue.read (q : Queue V) : List V := q.front ++ q.back.reverse

def Queue.push (q : Queue V) (xs : List V) : Queue V :=
  ⟨q.front,xs.reverseAux q.back⟩

theorem Queue.read_push (q : Queue V) (xs : List V) :
    (q.push xs).read = q.read ++ xs := by
  simp [Queue.push, Queue.read, List.reverseAux_eq, List.append_assoc]

def Queue.pop (q : Queue V) : Option (V × Queue V) :=
  match q.front with
  | x :: xs => some (x,⟨xs,q.back⟩)
  | [] =>
    match q.back.reverse with
    | [] => none
    | x :: xs => some (x,⟨xs,[]⟩)

theorem Queue.pop_sound (q : Queue V) :
    match q.pop with
    | none => q.read = []
    | some (x,r) => q.read = x :: r.read := by
  rcases q with ⟨f,b⟩
  cases f with
  | nil => cases h : b.reverse <;> simp [Queue.pop,Queue.read,h]
  | cons x xs => rfl

structure Drained (V : Type u) where
  tree : Tree V
  free : List V
  fuel : Nat

def drain [DecidableEq V] (lt : Less V) (adj : V → List V) (d : Nat) :
    Nat → Tree V → List V → Queue (V × V) → Drained V
  | 0, t, free, _ => ⟨t,free,0⟩
  | q+1, t, free, todo =>
    match todo.pop with
    | none => ⟨t,free,q+1⟩
    | some ((x,y),rest) =>
      if y∈free ∧ (t.atKey lt x none none).inside lt y then
        drain lt adj d q (t.admit lt d y) (free.erase y) (rest.push (row adj y))
      else drain lt adj d q t free rest

theorem drain_eq [DecidableEq V] (lt : Less V) (adj : V → List V) (d fuel : Nat)
    (t : Tree V) (free : List V) (todo : Queue (V × V)) :
    let r := drain lt adj d fuel t free todo
    (r.tree,r.free) = SSSP.OrderedGrouping.Comparison.drain lt adj d fuel t free todo.read := by
  induction fuel generalizing t free todo with
  | zero => rfl
  | succ fuel ih =>
    have h := todo.pop_sound
    cases s : todo.pop with
    | none =>
      rw [s] at h
      simp [drain,SSSP.OrderedGrouping.Comparison.drain,s,h]
    | some e =>
      obtain ⟨⟨x,y⟩,rest⟩ := e
      rw [s] at h
      by_cases test : y ∈ free ∧ (t.atKey lt x none none).inside lt y
      · simpa [drain,SSSP.OrderedGrouping.Comparison.drain,s,h,test,Queue.read_push] using
          ih (t.admit lt d y) (free.erase y) (rest.push (row adj y))
      · simpa [drain,SSSP.OrderedGrouping.Comparison.drain,s,h,test] using ih t free rest

private theorem rowMass_erase [DecidableEq V] (adj : V → List V) (xs : List V)
    (y : V) (hy : y ∈ xs) :
    rowMass adj (xs.erase y) + (adj y).length = rowMass adj xs := by
  induction xs with
  | nil => simp at hy
  | cons x xs ih =>
    by_cases h : x = y
    · subst x
      simp [rowMass,Nat.add_comm]
    · obtain hx | hx := List.mem_cons.mp hy
      · exact False.elim (h hx.symm)
      · rw [List.erase_cons_tail (by simpa only [beq_iff_eq] using h)]
        simp only [rowMass]
        have paid := ih hx
        omega

theorem drain_budget [DecidableEq V] (lt : Less V) (adj : V → List V) (d fuel : Nat)
    (t : Tree V) (free : List V) (todo : Queue (V × V))
    (covers : todo.read.length + rowMass adj free ≤ fuel) :
    let r := drain lt adj d fuel t free todo
    rowMass adj r.free ≤ r.fuel ∧ r.fuel ≤ fuel := by
  induction fuel generalizing t free todo with
  | zero =>
    change rowMass adj free ≤ 0 ∧ 0 ≤ 0
    omega
  | succ fuel ih =>
    have h := todo.pop_sound
    cases s : todo.pop with
    | none =>
      rw [s] at h
      simp [drain,s]
      omega
    | some e =>
      obtain ⟨⟨x,y⟩,rest⟩ := e
      rw [s] at h
      change todo.read = (x,y) :: rest.read at h
      have restBudget : rest.read.length + rowMass adj free ≤ fuel := by
        rw [h,List.length_cons] at covers
        omega
      by_cases test : y ∈ free ∧ (t.atKey lt x none none).inside lt y
      · have shift := rowMass_erase adj free y test.1
        have next : (rest.push (row adj y)).read.length + rowMass adj (free.erase y) ≤ fuel := by
          rw [Queue.read_push,List.length_append]
          simp only [row,List.length_map]
          omega
        have bound := ih (t.admit lt d y) (free.erase y) (rest.push (row adj y)) next
        simp only [drain,s,ite_eq_left test]
        exact ⟨bound.1,Nat.le_trans bound.2 (Nat.le_succ _)⟩
      · have bound := ih t free rest restBudget
        simp only [drain,s,ite_eq_right test]
        exact ⟨bound.1,Nat.le_trans bound.2 (Nat.le_succ _)⟩

/-- Any two sufficient budgets produce precisely the same finished region. -/
theorem drain_enough [DecidableEq V] (lt : Less V) (adj : V → List V) (d f g : Nat)
    (t : Tree V) (free : List V) (todo : Queue (V × V))
    (hf : todo.read.length + rowMass adj free ≤ f)
    (hg : todo.read.length + rowMass adj free ≤ g) :
    let a := drain lt adj d f t free todo
    let b := drain lt adj d g t free todo
    (a.tree,a.free) = (b.tree,b.free) := by
  induction f generalizing g t free todo with
  | zero =>
    have none : todo.pop = none := by
      have h := todo.pop_sound
      cases hq : todo.pop with
      | none => rfl
      | some z =>
        rw [hq] at h
        obtain ⟨e,r⟩ := z
        change todo.read = e :: r.read at h
        rw [h,List.length_cons] at hf
        omega
    cases g <;> simp [drain,none]
  | succ f ih =>
    have h := todo.pop_sound
    cases hq : todo.pop with
    | none => cases g <;> simp [drain,hq]
    | some z =>
      obtain ⟨⟨x,y⟩,rest⟩ := z
      rw [hq] at h
      change todo.read = (x,y) :: rest.read at h
      rw [h,List.length_cons] at hf hg
      cases g with
      | zero => omega
      | succ g =>
        by_cases test : y ∈ free ∧ (t.atKey lt x none none).inside lt y
        · have shift := rowMass_erase adj free y test.1
          have enough (b : Nat) (h : rest.read.length + 1 + rowMass adj free ≤ b+1) :
              (rest.push (row adj y)).read.length + rowMass adj (free.erase y) ≤ b := by
            rw [Queue.read_push,List.length_append]
            simp only [row,List.length_map]
            omega
          simpa [drain,hq,test] using ih g (t.admit lt d y) (free.erase y)
            (rest.push (row adj y)) (enough f hf) (enough g hg)
        · simpa [drain,hq,test] using ih g t free rest (by omega) (by omega)

/-- Start each region with the budget left by the preceding one. -/
def regions [DecidableEq V] (lt : Less V) (adj : V → List V) (d : Nat) :
    Nat → Nat → List V → List (Tree V)
  | 0, _, _ => []
  | _+1, _, [] => []
  | k+1, fuel, s::xs =>
    let a := drain lt adj d fuel (.leaf [s]) xs ⟨row adj s,[]⟩
    a.tree :: regions lt adj d k a.fuel a.free

theorem regions_eq [DecidableEq V] (lt : Less V) (adj : V → List V) (d k f : Nat)
    (seeds : List V) (enough : rowMass adj seeds ≤ f) :
    regions lt adj d k f seeds = SSSP.OrderedGrouping.Comparison.regions lt adj d k seeds := by
  induction k generalizing seeds f with
  | zero => rfl
  | succ k ih =>
    cases seeds with
    | nil => rfl
    | cons s xs =>
      let q : Queue (V × V) := ⟨row adj s,[]⟩
      have mass : q.read.length + rowMass adj xs = rowMass adj (s::xs) := by
        simp [q,Queue.read,row,rowMass]
      let a := drain lt adj d f (.leaf [s]) xs q
      have ample := (drain_budget lt adj d f (.leaf [s]) xs q (by rw [mass]; exact enough)).1
      have same := drain_enough lt adj d f (rowMass adj (s::xs)) (.leaf [s]) xs q
        (by rw [mass]; exact enough) (by rw [mass]; exact Nat.le_refl _)
      have equals := same.trans (drain_eq lt adj d _ (.leaf [s]) xs q)
      change (a.tree,a.free) = _ at equals
      have trees := congrArg Prod.fst equals
      have frees := congrArg Prod.snd equals
      change a.tree = _ at trees
      change a.free = _ at frees
      change a.tree :: regions lt adj d k a.fuel a.free = _
      change rowMass adj a.free ≤ a.fuel at ample
      rw [ih _ _ ample,trees,frees]
      simp [q,Queue.read,SSSP.OrderedGrouping.Comparison.regions]

def forest [DecidableEq V] (lt : Less V) (adj : V → List V) (d : Nat)
    (seeds : List V) : List (Tree V) :=
  regions lt adj d seeds.length (rowMass adj seeds) seeds

theorem forest_eq [DecidableEq V] (lt : Less V) (adj : V → List V) (d : Nat)
    (seeds : List V) :
    forest lt adj d seeds = SSSP.OrderedGrouping.Comparison.regions lt adj d seeds.length seeds :=
  regions_eq lt adj d _ _ seeds (Nat.le_refl _)

end UndirectedSSSP.GroupingFIFO
