import NativeCertificateMetricCache

/-! One linear scatter records the component of each certificate name.
Queries use two direct table reads; union-find paths are used only in
its correctness proof, never in the component lookup itself. -/

namespace UndirectedSSSP.NativeCertificateComponents
open NativeMergeHierarchy (State Valid Tree owns)
variable {n : Nat} {I W : Type*}

def records (state : State n I W) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun r =>
    (state.trees.get r).toList.flatMap fun t => t.leaves.map (fun x => (x,r))

def scatter (xs : List (Fin n × Fin n)) : Vector (Fin n) n :=
  xs.foldr (fun pair table => table.set pair.1.val pair.2 pair.1.isLt) (Vector.ofFn id)

def table (state : State n I W) := scatter (records state)

theorem record (state : State n I W) (x r : Fin n) : (x,r)∈records state ↔ owns state r x := by
  constructor
  · intro member
    obtain ⟨s,_,rest⟩ := List.mem_flatMap.mp member
    obtain ⟨t,held,member⟩ := List.mem_flatMap.mp rest
    obtain ⟨y,inside,eq⟩ := List.mem_map.mp member
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨t,Option.mem_toList.mp held,inside⟩
  · rintro ⟨t,held,inside⟩
    exact List.mem_flatMap.mpr ⟨r,List.mem_finRange _,List.mem_flatMap.mpr
      ⟨t,Option.mem_toList.mpr held,List.mem_map.mpr ⟨x,inside,rfl⟩⟩⟩

private theorem scatter_at (xs : List (Fin n × Fin n)) (x r : Fin n)
    (present : (x,r)∈xs) (unique : ∀s,(x,s)∈xs → s=r) : (scatter xs).get x=r := by
  induction xs with
  | nil => contradiction
  | cons pair rest ih =>
    obtain ⟨y,s⟩ := pair
    by_cases same : y=x
    · subst x
      exact (Vector.getElem_set_self y.isLt).trans (unique s List.mem_cons_self)
    · have skip : (scatter ((y,s)::rest)).get x=(scatter rest).get x :=
        Vector.getElem_set_ne y.isLt x.isLt (fun h => same (Fin.ext h))
      rw [skip]
      apply ih ((List.mem_cons.mp present).resolve_left (fun h => same (congrArg Prod.fst h).symm))
      exact fun s h => unique s (List.mem_cons_of_mem _ h)

variable (state : State n I W) (valid : Valid state)

include valid in
theorem read (r : Fin n) (t : Tree n I W) (stored : state.trees.get r=some t) (x : Fin n)
    (inside : x∈t.leaves) : (table state).get x=r := by
  have known : owns state r x := ⟨t,stored,inside⟩
  apply scatter_at _ x r ((record state x r).mpr known)
  intro s member
  exact ((valid.cells s x).mp ((record state x s).mp member)).symm.trans ((valid.cells r x).mp known)

include valid in
theorem actual (x : Fin n) : (table state).get x=NativeCertificateRetraction.owner state x := by
  obtain ⟨t,stored,inside⟩ := (valid.cells (NativeCertificateRetraction.owner state x) x).mpr rfl
  exact read state valid _ t stored x inside

include valid in
theorem shared (x y : Fin n) : (table state).get x=(table state).get y ↔
    ∃r t,state.trees.get r=some t ∧ x∈t.leaves ∧ y∈t.leaves := by
  constructor
  · intro same
    have px := actual state valid x
    have py := actual state valid y
    obtain ⟨t,stored,left⟩ := (valid.cells (table state |>.get x) x).mpr px.symm
    obtain ⟨u,held,right⟩ := (valid.cells (table state |>.get x) y).mpr (same.trans py).symm
    have eq : u=t := Option.some.inj (held.symm.trans stored)
    subst u
    exact ⟨_,t,stored,left,right⟩
  · rintro ⟨r,t,stored,left,right⟩
    exact (read state valid r t stored x left).trans (read state valid r t stored y right).symm

private theorem firsts (rs : List (Fin n)) :
    (rs.flatMap (fun r => (state.trees.get r).toList.flatMap fun t => t.leaves.map (fun x => (x,r)))).map Prod.fst=
      (rs.filterMap state.trees.get).flatMap Tree.leaves := by
  induction rs with
  | nil => rfl
  | cons r rest ih =>
    cases found : state.trees.get r <;> simp [found,List.map_append,ih,Function.comp_def]

include valid in
theorem volume : (records state).length=n := by
  have fields := firsts state (List.finRange n)
  have exact_ := congrArg List.length fields
  rw [List.length_map] at exact_
  exact exact_.trans ((NativeForestVolume.all_names state valid).length_eq.trans List.length_finRange)

structure Output (n : Nat) where
  values : Vector (Fin n) n
  reads : Nat
  writes : Nat

def run : Output n := ⟨table state,n,n+(records state).length⟩

include valid in
theorem work : (run state).reads=n ∧ (run state).writes=2*n := by
  simp only [run,volume state valid]
  constructor
  · trivial
  · omega

end UndirectedSSSP.NativeCertificateComponents
