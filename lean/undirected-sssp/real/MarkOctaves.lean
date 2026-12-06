import NearCalendar
import DyadicTable

/-! Construct every octave from the smallest positive actual price in its
own comparison component. Table construction only doubles nonnegative real
registers. The query uses the indexed predecessor routine on its materialized
array, then calls the actual graph/atom/port executor. -/
namespace UndirectedSSSP.MarkOctaves
open UndirectedSSSP.MarkTree
open UndirectedSSSP.TreeUpper (W)
open UndirectedSSSP.NearGraph
open UndirectedSSSP.NearCalendar (comparison Brackets)
open UndirectedSSSP.Geometry (cheapest cheapest_spec)
noncomputable section

private theorem eventually_above (start cap : W) (positive : 0<start) :
    ∃ j : Nat, cap < start*2^j := by
  obtain ⟨j,h⟩ := pow_unbounded_of_one_lt (cap/start) (show (1:W) < 2 by norm_num)
  refine ⟨j,?_⟩
  simpa only [mul_comm] using (div_lt_iff₀ positive).mp h

private def measure (start cap : W) (positive : 0<start) : Nat := Nat.find (eventually_above start cap positive)

private theorem less_measure {a cap : W} (positive : 0<a) (grow : ¬cap<a+a) :
    measure (a+a) cap (add_pos positive positive) < measure a cap positive := by
  let j := measure a cap positive
  have above : cap < a*2^j := Nat.find_spec (eventually_above a cap positive)
  have nz : j ≠ 0 := by
    intro eq
    rw [eq,pow_zero,mul_one] at above
    exact grow (above.trans_le (le_add_of_nonneg_right zero_le))
  obtain ⟨i,succ⟩ := Nat.exists_eq_succ_of_ne_zero nz
  have enough : cap < (a+a)*2^i := by
    rw [succ,pow_succ] at above
    convert above using 1; ring
  exact (Nat.find_min' (eventually_above (a+a) cap (add_pos positive positive)) enough).trans_lt
    (show i<j by omega)

/-- The termination measure is proof-only. Each executed step performs a
doubling and a comparison; neither a logarithm nor an exponent is evaluated. -/
def steps (a cap : W) (positive : 0<a) : Nat :=
  if stop : cap<a+a then 0 else steps (a+a) cap (add_pos positive positive)+1
termination_by measure a cap positive
decreasing_by exact less_measure positive stop

theorem steps_cover (a cap : W) (positive : 0<a) : cap < a*2^(steps a cap positive+1) := by
  rw [steps]
  split <;> rename_i cond
  · simpa [mul_two] using cond
  · have next := steps_cover (a+a) cap (add_pos positive positive)
    convert next using 1; rw [pow_succ (2:W) (_+1)]; ring
termination_by measure a cap positive
decreasing_by apply less_measure positive; assumption

/-- The original comparison component supplies all its positive vertices. -/
def positives {g : MarkTree.Tree W} (es : List (E g)) (k : Nat) (c : V g) :=
  (List.finRange (vertices g)).filter (fun v => decide (comparison es k v = c ∧ 0<level g v))

def smallest {g : MarkTree.Tree W} (vs : List (V g)) : W :=
  ((cheapest (fun _ => true) (level g) vs).map (level g)).getD 0

def largest {g : MarkTree.Tree W} (vs : List (V g)) : W := vs.foldr (fun v a => max (level g v) a) 0

private theorem upper_mem {g : MarkTree.Tree W} {v : V g} (vs : List (V g)) (mem : v ∈ vs) : level g v ≤ largest vs := by
  induction vs with
  | nil => cases mem
  | cons t vs ih =>
    rcases List.mem_cons.mp mem with rfl | later
    · exact le_max_left _ _
    · exact (ih later).trans (le_max_right _ _)

theorem component_span {g : MarkTree.Tree W} (es : List (E g)) (k : Nat) (v : V g) (pos : 0<level g v) :
    let vs := positives es k (comparison es k v)
    0 < smallest vs ∧ smallest vs ≤ level g v ∧ level g v ≤ largest vs := by
  let vs := positives es k (comparison es k v)
  have present : v ∈ vs := List.mem_filter.mpr ⟨CalendarIndex.fin_complete _,decide_eq_true ⟨rfl,pos⟩⟩
  have spec := cheapest_spec (fun _ : V g => true) (level g) vs
  obtain ⟨q,found,least⟩ := spec.2 v present rfl
  have mq := (spec.1 q found).1
  have qpos := (of_decide_eq_true (List.mem_filter.mp mq).2).2
  change 0 < smallest vs ∧ smallest vs ≤ level g v ∧ level g v ≤ largest vs
  simpa [smallest,found] using And.intro qpos (And.intro least (upper_mem vs present))

def entries (base : W) (n : Nat) : Array W := (DyadicTable.table base n).toArray

theorem entry_price (base : W) (n i : Nat) (hi : i≤n) :
    ((entries base n)[i]?).getD 0 = base*2^i := by
  have look : ∀ (b : W) (m j : Nat) (hj : j≤m),
      (DyadicTable.table b m)[j]'(by simp; omega) = b*2^j := by
    intro b m
    induction m generalizing b with
    | zero =>
      intro j hj
      obtain rfl : j=0 := by omega
      simp [DyadicTable.table]
    | succ m ih =>
      intro j hj
      cases j with
      | zero => simp [DyadicTable.table]
      | succ j =>
        simp only [DyadicTable.table,List.getElem_cons_succ]
        rw [ih _ _ (by omega),pow_succ]
        ring
  simp only [entries,List.getElem?_toArray,List.getElem?_eq_getElem (by simp; omega : i < (DyadicTable.table base n).length),Option.getD_some]
  exact look _ _ _ hi

/-- A single actual predecessor query on the original local doubling array,
including the first boundary and exact equality with the largest boundary. -/
def query (base q : W) (n : Nat) :=
  let a := entries base n
  let i := (DyadicTable.locate a 0 q 0 n).1
  (a[i]?).getD 0

theorem query_bracket {base cap q : W} (positive : 0<base) (first : base≤q) (last : q≤cap) :
    let h := query base q (steps base cap positive)
    h ≤ q ∧ q < 2*h := by
  let n := steps base cap positive
  let a := entries base n
  let reg := fun i : Nat => (a[i]?).getD 0
  let i := (DyadicTable.predecessor reg q 0 n).1
  have start : reg 0 ≤ q := by simpa [reg,a,entry_price base n 0 (Nat.zero_le _)] using first
  obtain ⟨_,bounded,le,edge⟩ := DyadicTable.predecessor_spec reg q 0 n start
  have inside : i ≤ n := by simpa [i] using bounded
  change reg i ≤ q ∧ q < 2*(reg i)
  refine ⟨le,?_⟩
  have atI : reg i = base*2^i := entry_price _ _ _ inside
  rw [atI]
  by_cases terminal : i=n
  · rw [terminal]
    have enough := last.trans_lt (steps_cover base cap positive)
    convert enough using 1; rw [pow_succ]; ring
  · have before : i+1≤n := by omega
    rcases edge with hit | next
    · exfalso; apply terminal; simpa [i] using hit
    · change q < reg (i+1) at next
      rw [show reg (i+1)=base*2^(i+1) from entry_price _ _ _ before,pow_succ] at next
      convert next using 1; ring

/-- Zero-price sites use the zero singleton calendar. Positive sites consult
the same local materialized array as every vertex of their component. -/
def base {g : MarkTree.Tree W} (es : List (E g)) (k : Nat) (v : V g) : W :=
  if level g v = 0 then 0 else
    let vs := positives es k (comparison es k v)
    let b := smallest vs
    if pos : 0<b then query b (level g v) (steps b (largest vs) pos) else 0

theorem actual_brackets {g : MarkTree.Tree W} (es : List (E g)) (k : Nat) : Brackets (base es k) := by
  intro v
  by_cases z : level g v =0
  · simp [base,z]
  · have pos := lt_of_le_of_ne zero_le (Ne.symm z)
    obtain ⟨bp,start,ending⟩ := component_span es k v pos
    obtain ⟨hl,hu⟩ := query_bracket bp start ending
    simpa [base,z,bp] using And.intro hl hu.le

def origin {g : MarkTree.Tree W} (es : List (E g)) (k : Nat) (c : V g) := smallest (positives es k c)

def exponent {g : MarkTree.Tree W} (es : List (E g)) (k : Nat) (v : V g) : Nat :=
  let c := comparison es k v
  let a := origin es k c
  if hp : 0<a then
    let n := steps a (largest (positives es k c)) hp
    (DyadicTable.locate (entries a n) 0 (level g v) 0 n).1
  else 0

/-- The shared numeric octave identity used to merge timed boxes. -/
theorem positive_exponent {g : MarkTree.Tree W} (es : List (E g)) (k : Nat) (v : V g) (pos : 0<level g v) :
    0 < origin es k (comparison es k v) ∧
      base es k v = origin es k (comparison es k v)*2^(exponent es k v) := by
  let vs := positives es k (comparison es k v)
  obtain ⟨bp,start,_⟩ := component_span es k v pos
  let a := smallest vs
  let n := steps a (largest vs) bp
  let reg := fun i : Nat => ((entries a n)[i]?).getD 0
  have at0 : reg 0 ≤ level g v := by simpa [reg,entry_price _ _ _ (Nat.zero_le _),a,vs] using start
  have inside := (DyadicTable.predecessor_spec reg (level g v) 0 n at0).2.1
  have origin_pos : 0 < origin es k (comparison es k v) := bp
  refine ⟨origin_pos, ?_⟩
  simp only [base, ite_eq_right pos.ne', exponent, dite_eq_left bp, dite_eq_left origin_pos]
  let i := (DyadicTable.locate (entries a n) 0 (level g v) 0 n).1
  have inRange : i ≤ n := by
    change (DyadicTable.predecessor reg (level g v) 0 n).1 ≤ n
    simpa only [Nat.zero_add] using inside
  exact entry_price a n i inRange

/-- End-to-end exact original marked labels for the actual component-octave
preprocessing, including numeric site IDs, the MST reroot, strict atoms,
local arrays, generated event handles, original edge ports and local scans. -/
theorem exact_nearest {g : MarkTree.Tree W} {es : List (E g)} {k : Nat} (mst : MSTInput g es)
    (hasMark : ∃ q : Site g, mark q) (pk : 0<k) (small : NearestMarks.BranchesSmall g k)
    (positive : NearCalendar.Positive es) (x : V g) :
    let out := NearCalendar.solve es k (base es k)
    x ∉ out.pending ∧ MarkPath es x (out.label x) ∧ ∀ p, MarkPath es x p → out.label x ≤ p :=
  NearCalendar.solve_correct mst hasMark pk small positive _ (actual_brackets es k) x

end
end UndirectedSSSP.MarkOctaves
