import TightTreeRecovery

/-! Integer-rank propagation on named input rows. The search keeps a
parent's integer as a hint next to each pending physical incidence. A
numerical query is issued only after finding that the child is fresh. -/
namespace UndirectedSSSP.NativeParentRanks
open scoped BigOperators
open Discovery (Record)
variable {n : Nat} {I : Type*}
abbrev Rows (n : Nat) (I : Type*) := Fin n → List (Fin n × I)
structure Task (n : Nat) (I : Type*) where
  record : Record (Fin n) I
  hint : Nat
structure Result (n : Nat) (I : Type*) where
  entries : List (Record (Fin n) I × Nat)
  pops : Nat
  scans : Nat
  comparisons : Nat

def children (adj : Rows n I) (u : Task n I) (j : Nat) : List (Task n I) :=
  (Discovery.children adj u.record).map (fun v => ⟨v,j⟩)

def read (query : Fin n → I → Nat → Nat × Nat) (u : Task n I) : Nat × Nat :=
  u.record.parent.elim (0,0) (fun p => query u.record.site p.2 u.hint)

def run (adj : Rows n I) (query : Fin n → I → Nat → Nat × Nat) : Nat → Vector Bool n → List (Task n I) → Result n I
  | 0,_,_ => ⟨[],0,0,0⟩
  | _+1,_,[] => ⟨[],0,0,0⟩
  | fuel+1,seen,u::us =>
    if seen.get u.record.site then
      let rest := run adj query fuel seen us
      {rest with pops := rest.pops+1}
    else
      let next := read query u
      let row := children adj u next.1
      let rest := run adj query fuel (seen.set u.record.site.val true u.record.site.isLt) (row++us)
      ⟨(u.record,next.1)::rest.entries,rest.pops+1,row.length+rest.scans,next.2+rest.comparisons⟩

theorem project (adj : Rows n I) (query : Fin n → I → Nat → Nat × Nat) (f : Nat) (seen : Vector Bool n) (todo : List (Task n I)) :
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

def Good (adj : Rows n I) (level : Fin n → Nat) (u : Task n I) : Prop :=
  match u.record.parent with
  | none => level u.record.site=0
  | some (v,id) => (u.record.site,id)∈adj v ∧ level v=u.hint

theorem sound (adj : Rows n I) (query : Fin n → I → Nat → Nat × Nat) (level : Fin n → Nat)
    (along : ∀x y i,(y,i)∈adj x → (query y i (level x)).1=level y)
    (f : Nat) (seen : Vector Bool n) (todo : List (Task n I)) (valid : ∀u∈todo,Good adj level u) :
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
          cases rule : u.record.parent with
          | none => simpa [read,rule] using (show level u.record.site=0 by simpa [Good,rule] using ready).symm
          | some p =>
            obtain ⟨v,i⟩ := p
            obtain ⟨edge,before⟩ : (u.record.site,i)∈adj v ∧ level v=u.hint := by simpa only [Good,rule] using ready
            simpa only [read,rule,Option.elim_some,←before] using along v u.record.site i edge
        have nextOk (v) (h : v∈children adj u (read query u).1) : Good adj level v := by
          obtain ⟨w,inRow,rfl⟩ := List.mem_map.mp h
          obtain ⟨⟨x,tag⟩,edge,rfl⟩ := List.mem_map.mp inRow
          exact ⟨edge,val.symm⟩
        intro row mem
        simp only [run,old,Bool.false_eq_true,ite_false,List.mem_cons] at mem
        rcases mem with rfl | later
        · exact val
        · exact ih _ _ (fun v h => (List.mem_append.mp h).elim (nextOk v) (tailOk v)) row later
      · simpa only [run,old,ite_true] using ih seen us tailOk

def selected (es : List (Record (Fin n) I × Nat)) : List (Fin n × I) := es.filterMap (fun e => e.1.parent.map (fun p => (e.1.site,p.2)))

theorem comparisons (adj : Rows n I) (query : Fin n → I → Nat → Nat × Nat) (cap : Nat) (bound : ∀x i j,(query x i j).2≤cap)
    (f : Nat) (seen : Vector Bool n) (todo : List (Task n I)) :
    (run adj query f seen todo).comparisons≤cap*(selected (run adj query f seen todo).entries).length := by
  induction f generalizing seen todo with
  | zero => simp [run,selected]
  | succ f ih =>
    cases todo with
    | nil => simp [run,selected]
    | cons u us =>
      cases old : seen.get u.record.site
      · have rest := ih (seen.set u.record.site.val true u.record.site.isLt) (children adj u (read query u).1++us)
        cases parent : u.record.parent with
        | none => simpa only [run,old,Bool.false_eq_true,ite_false,read,parent,Option.elim_none,selected,List.filterMap_cons,Option.map_none,Nat.zero_add] using rest
        | some p =>
          have charge := bound u.record.site p.2 u.hint
          simp only [run,old,Bool.false_eq_true,ite_false,read,parent,Option.elim_some,selected,List.filterMap_cons,Option.map_some,List.length_cons,Nat.mul_succ] at *
          omega
      · simpa only [run,old,ite_true] using ih seen us

theorem links_le (adj : Rows n I) (query : Fin n → I → Nat → Nat × Nat) (f : Nat) (todo : List (Task n I))
    (roots : ∀u∈todo,u.record.parent=none) :
    (selected (run adj query f (Vector.replicate n false) todo).entries).length≤(run adj query f (Vector.replicate n false) todo).entries.length-1 := by
  cases f with
  | zero => simp [run,selected]
  | succ f =>
    cases todo with
    | nil => simp [run,selected]
    | cons u us =>
      have first := roots u List.mem_cons_self
      have initial : (Vector.replicate n false).get u.record.site=false := Vector.getElem_replicate _
      simp only [run,initial,Bool.false_eq_true,ite_false,selected,List.filterMap_cons,first,Option.map_none,List.length_cons,Nat.add_sub_cancel]
      exact List.length_filterMap_le ..

def scatter (es : List (Record (Fin n) I × Nat)) : Vector Nat n :=
  es.foldr (fun p v => v.set p.1.site.val p.2 p.1.site.isLt) (Vector.replicate n 0)

theorem at_site {es : List (Record (Fin n) I × Nat)} (rank : Fin n → Nat) (unique : ∀p∈es,p.2=rank p.1.site)
    {x : Fin n} (found : ∃p∈es,p.1.site=x) : (scatter es).get x=rank x := by
  induction es with
  | nil => simp at found
  | cons p ps ih =>
    by_cases eq : p.1.site=x
    · subst x; exact (Vector.getElem_set_self _).trans (unique p List.mem_cons_self)
    · have skip : (scatter (p::ps)).get x=(scatter ps).get x := Vector.getElem_set_ne p.1.site.isLt x.isLt (fun h => eq (Fin.ext h))
      apply skip.trans (ih (fun q h => unique q (List.mem_cons_of_mem _ h)) _)
      obtain ⟨v,h,site⟩ := found
      exact ⟨v,(List.mem_cons.mp h).resolve_left (fun k => eq (k ▸ site)),site⟩

end UndirectedSSSP.NativeParentRanks
