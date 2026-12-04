import NativeBoughtForest

/-! Retain the actual budget payer while performing the original hardening
grant maximum. The common floor is represented by none. Every positive
non-floor answer points at an already purchased vertex in the sparse
old-price forest. -/
noncomputable section
namespace UndirectedSSSP.NativeGrantNames
open scoped NNReal
open HardMarks (Guard)
variable {n : Nat} {D : Type*} [LinearOrder D]
def value (u : Fin n → D) (floor : D) (o : Option (Fin n)) := o.elim floor u

def grants (hard : Vector Bool n) (links : List (Guard n)) :=
  links.filterMap (fun g => if hard.get g.low || hard.get g.high then none else some (g.high,g.pivot))

theorem listed (hard : Vector Bool n) (links : List (Guard n)) (v z : Fin n) :
    (v,z)∈grants hard links ↔ ∃g∈links,g.high=v ∧ g.pivot=z ∧ hard.get g.low=false ∧ hard.get g.high=false := by
  unfold grants
  rw [List.mem_filterMap]
  apply exists_congr
  intro g
  cases hl : hard.get g.low <;> cases hh : hard.get g.high <;> simp_all

theorem erase (u : Fin n → D) (hard : Vector Bool n) (links : List (Guard n)) :
    (grants hard links).map (fun (v,z) => (v,u z))=HardBudgets.collect u hard links := by
  rw [grants,List.map_filterMap,HardBudgets.collect]
  exact List.filterMap_congr (fun g _ => by cases hard.get g.low || hard.get g.high <;> simp)

def step (u : Fin n → D) (floor : D) (table : Vector (Option (Fin n)) n) (p : Fin n × Fin n) :=
  let kept := table.get p.1
  let best := if u p.2≤value u floor kept then kept else some p.2
  table.set p.1.val best p.1.isLt

private theorem project (u : Fin n → D) (floor : D) (rs : List (Fin n × Fin n)) (tab : Vector (Option (Fin n)) n)
    (numeric : Vector D n) (start : ∀x,value u floor (tab.get x)=numeric.get x) (x : Fin n) :
    value u floor ((rs.foldl (step u floor) tab).get x)=
      (HardBudgets.merge (rs.map (fun (v,z) => (v,u z))) numeric).get x := by
  induction rs generalizing tab numeric with
  | nil => exact start x
  | cons e rs ih =>
    rcases e with ⟨v,z⟩
    let next := numeric.set v.val (max (u z) (numeric.get v)) v.isLt
    apply ih (step u floor tab (v,z)) next
    intro y
    by_cases eq : v=y
    · subst y
      rw [show next.get v=max (u z) (numeric.get v) from Vector.getElem_set_self _]
      rw [show (step u floor tab (v,z)).get v=(if u z≤value u floor (tab.get v) then tab.get v else some z) from Vector.getElem_set_self _]
      by_cases low : u z≤value u floor (tab.get v)
      · exact (ite_eq_left low) ▸ ((start v).trans (max_eq_right (low.trans_eq (start v))).symm)
      · rw [ite_eq_right low,max_eq_left ((start v).symm.le.trans (le_of_not_ge low))]; rfl
    · rw [show next.get y=numeric.get y from Vector.getElem_set_ne v.isLt y.isLt (fun h => eq (Fin.ext h))]
      rw [show (step u floor tab (v,z)).get y=tab.get y from Vector.getElem_set_ne v.isLt y.isLt (fun h => eq (Fin.ext h))]
      exact start y

private theorem witness (u : Fin n → D) (floor : D) (rs : List (Fin n × Fin n)) (tab : Vector (Option (Fin n)) n) (x z : Fin n)
    (read : (rs.foldl (step u floor) tab).get x=some z) : tab.get x=some z ∨ (x,z)∈rs := by
  induction rs generalizing tab with
  | nil => exact .inl read
  | cons e rs ih =>
    rcases e with ⟨v,i⟩
    rcases ih _ read with changed|later
    · by_cases same : v=x
      · subst x
        have atV : (step u floor tab (v,i)).get v=(if u i≤value u floor (tab.get v) then tab.get v else some i) := Vector.getElem_set_self _
        rw [atV] at changed
        split at changed
        · exact .inl changed
        · exact .inr (List.mem_cons.mpr (.inl (congrArg (Prod.mk v) (Option.some.inj changed).symm)))
      · have before : (step u floor tab (v,i)).get x=tab.get x := Vector.getElem_set_ne v.isLt x.isLt (fun h => same (Fin.ext h))
        exact .inl (before.symm.trans changed)
    · exact .inr (List.mem_cons_of_mem _ later)

def build (u : Fin n → D) (floor : D) (hard : Vector Bool n) (links : List (Guard n)) :=
  (grants hard links).foldl (step u floor) (Vector.replicate n none)

theorem price (u : Fin n → D) (floor : D) {m : Nat} (marks : HardMarks.Prepared n m) (v : Fin n) :
    value u floor ((build u floor marks.hard marks.guards).get v)=(HardBudgets.fromPrepared u marks floor).get v := by
  rw [HardBudgets.fromPrepared,←erase]
  apply project
  intro x
  rw [show (Vector.replicate n (none : Option (Fin n))).get x=none from Vector.getElem_replicate _,
    show (Vector.replicate n floor).get x=floor from Vector.getElem_replicate _]; rfl

theorem payer (u : Fin n → D) (floor : D) (hard : Vector Bool n) (links : List (Guard n)) {v z : Fin n}
    (read : (build u floor hard links).get v=some z) : ∃g∈links,g.pivot=z := by
  rcases witness u floor (grants hard links) (Vector.replicate n none) v z read with absent|paid
  · rw [show (Vector.replicate n (none : Option (Fin n))).get v=none from Vector.getElem_replicate _] at absent
    contradiction
  · obtain ⟨g,inside,_,atG,_⟩ := (listed hard links v z).mp paid
    exact ⟨g,inside,atG⟩

section Input
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (prepared geometry positive)
open NativeRadialCompiler (parameters)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} (q : mask.Quotient)
set_option quotPrecheck false
local notation "N" => q.addresses.size
local notation "P" => parameters N
local notation "G" => geometry q P
local notation "u" => (G).stage.old.label
local notation "E" => HardeningPipeline.edges q.numerical
local notation "Q" => Vector.ofFn (OriginalMarks.selected (prepared q P))
def floorPrice := (P).floor (HardBudgets.leastWeight 0 (E))
def bank := build u (floorPrice q) (G).stage.marking.hard (G).stage.marking.guards

theorem exact_budget (x : Fin N) : value u (floorPrice q) ((bank q).get x)=(G).budget.get x :=
  price u (floorPrice q) (G).stage.marking x

theorem funded {x a : Fin N} (atX : (bank q).get x=some a) (pos : 0<(G).budget.get x) :
    a∈NativeBoughtForest.roots q ∧ u a=(G).budget.get x := by
  obtain ⟨r,real,pivot⟩ := payer u (floorPrice q) (G).stage.marking.hard (G).stage.marking.guards atX
  have cost := exact_budget q x
  rw [atX] at cost
  change u a=(G).budget.get x at cost
  have paid := NativeBoughtRoots.guard_bought (E) u (P).block (P).half (P).candidate (P).comparable (P).guard (Q) (P).halfPositive r real
  rw [pivot] at paid
  exact ⟨List.mem_filter.mpr ⟨List.mem_append_right _ paid,decide_eq_true (pos.trans_eq cost.symm)⟩,cost⟩

end Input
end UndirectedSSSP.NativeGrantNames
