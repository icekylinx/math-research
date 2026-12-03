import SSSP.GroupingRefinement
import SSSP.OrderedGrouping
import SSSP.ComparisonGrouping
import SSSP.LocalCosts

/-! Counted local sorts, boundary probes, and summation on the actual median
forest. A comparison is one call of the native strict vertex-order oracle. -/
namespace SSSP.OrderedGrouping.Costs

/-- This merge executes one comparison at each nonempty head-to-head decision. -/
def merge (le : V→V→Bool) : List V → List V → List V × Nat
  | [], ys => (ys,0)
  | xs, [] => (xs,0)
  | x::xs, y::ys =>
    if le x y then
      let m := merge le xs (y::ys)
      (x::m.1,m.2+1)
    else
      let m := merge le (x::xs) ys
      (y::m.1,m.2+1)
termination_by xs ys => xs.length + ys.length

private theorem merge_correct (le : V→V→Bool) (xs ys : List V) :
    (merge le xs ys).1 = List.merge xs ys le ∧ (merge le xs ys).2 ≤ xs.length+ys.length := by
  cases xs with
  | nil => simp [merge,List.merge]
  | cons x xs =>
    cases ys with
    | nil => simp [merge,List.merge]
    | cons y ys =>
      by_cases h : le x y
      · have ih := merge_correct le xs (y::ys)
        have work := ih.2
        simp only [List.length_cons] at work
        simp [merge,List.merge,h,ih.1]
        omega
      · have ih := merge_correct le (x::xs) ys
        have work := ih.2
        simp only [List.length_cons] at work
        simp [merge,List.merge,h,ih.1]
        omega
termination_by xs.length + ys.length
decreasing_by all_goals subst_vars; simp <;> omega

/-- Counted comparison mergesort, with the same half sizes and merge order as
Lean's `List.mergeSort`. No sort runs on the full vertex universe. -/
def sort (le : V→V→Bool) : List V → List V × Nat
  | [] => ([],0)
  | [a] => ([a],0)
  | a::b::xs =>
    let vs := a::b::xs
    let half := (vs.length+1)/2
    let l := vs.take half
    let r := vs.drop half
    let left := sort le l
    let right := sort le r
    let merged := merge le left.1 right.1
    (merged.1,left.2+right.2+merged.2)
termination_by vs => vs.length
decreasing_by all_goals simp [List.length_take,List.length_drop]; omega

theorem sort_correct (le : V→V→Bool) (vs : List V) : (sort le vs).1 = vs.mergeSort le := by
  cases vs with
  | nil => simp [sort,List.mergeSort]
  | cons a xs =>
    cases xs with
    | nil => simp [sort,List.mergeSort]
    | cons b xs =>
      let vs := a::b::xs
      let h := (vs.length+1)/2
      let l := vs.take h
      let r := vs.drop h
      have ll : l.length < vs.length := by simp [l,h,vs]; omega
      have rl : r.length < vs.length := by simp [r,h,vs]; omega
      have L := sort_correct le l
      have R := sort_correct le r
      rw [sort,List.mergeSort]
      change (merge le (sort le l).1 (sort le r).1).1 = _
      rw [(merge_correct _ _ _).1,L,R]
      simp [List.MergeSort.Internal.splitInTwo,List.splitAt_eq,l,r,h,vs]
termination_by vs.length
decreasing_by all_goals subst_vars; assumption

/-- The charged sorting depth can be shared by different lists of at most
`2^height` elements. -/
theorem sort_comparisons (le : V→V→Bool) (height : Nat) (vs : List V) (bound : vs.length ≤ 2^height) :
    (sort le vs).2 ≤ vs.length*height := by
  induction height generalizing vs with
  | zero =>
    cases vs with
    | nil => simp [sort,List.mergeSort]
    | cons a xs => cases xs with
      | nil => simp [sort,List.mergeSort]
      | cons b xs => simp at bound
  | succ h ih =>
    cases vs with
    | nil => simp [sort]
    | cons a xs =>
      cases xs with
      | nil => simp [sort]
      | cons b xs =>
        let vs := a::b::xs
        let half := (vs.length+1)/2
        let l := vs.take half
        let r := vs.drop half
        have ll : l.length=half := by simp [l,half,vs]; omega
        have rl : r.length=vs.length-half := by simp [r]
        have total : l.length+r.length=vs.length := by simp [ll,rl,half,vs]; omega
        have hi : vs.length≤2^h*2 := by simpa [vs,Nat.pow_succ] using bound
        have lh : l.length ≤ 2^h := by rw [ll]; unfold half; omega
        have rh : r.length ≤ 2^h := by rw [rl]; unfold half; omega
        have L := ih l lh
        have R := ih r rh
        have M := (merge_correct le (sort le l).1 (sort le r).1).2
        have llen : (sort le l).1.length = l.length := by rw [sort_correct, List.length_mergeSort]
        have rlen : (sort le r).1.length = r.length := by rw [sort_correct, List.length_mergeSort]
        rw [llen,rlen] at M
        rw [sort]
        change (sort le l).2 + (sort le r).2 + (merge le (sort le l).1 (sort le r).1).2 ≤ vs.length*(h+1)
        have factor : l.length*h+r.length*h=vs.length*h := by rw [←Nat.add_mul,total]
        rw [Nat.mul_succ]
        omega

end SSSP.OrderedGrouping.Costs

namespace SSSP.OrderedGrouping.Costs
open UndirectedSSSP.Accounting (bits L blockSize)

/-- Count every key comparison of the local two-pointer scan, including the
last failed comparison before a nonempty remaining cut suffix. -/
def dropCount (lt : V→V→Bool) (x : V) : List V → List V × Nat
  | [] => ([],0)
  | p::ps => if lt p x then
      let rest := dropCount lt x ps
      (rest.1,rest.2+1)
    else (p::ps,1)

private theorem dropping (lt : V→V→Bool) (x : V) (cuts : List V) :
    (dropCount lt x cuts).1 = cuts.dropWhile (fun p => lt p x) ∧
    (dropCount lt x cuts).2 + (dropCount lt x cuts).1.length ≤ cuts.length+1 := by
  induction cuts with
  | nil => simp [dropCount]
  | cons p ps ih =>
    by_cases test : lt p x
    · have a := ih.2
      simp only [dropCount,test,if_true,List.dropWhile_cons,Bool.true_eq,ih.1,List.length_cons]
      rw [ih.1] at a; exact ⟨trivial,by omega⟩
    · simp [dropCount,test,List.dropWhile,Nat.add_comm]

def sweepCount (lt : V→V→Bool) : List V → List V → List (V×Option V) × Nat
  | _, [] => ([],0)
  | cuts, x::xs =>
    let rest := dropCount lt x cuts
    let tail := sweepCount lt rest.1 xs
    ((x,rest.1.head?)::tail.1,rest.2+tail.2)

theorem sweep_correct (lt : V→V→Bool) (cuts xs : List V) :
    (sweepCount lt cuts xs).1 = Comparison.sweep lt cuts xs ∧
    (sweepCount lt cuts xs).2 ≤ cuts.length+xs.length := by
  induction xs generalizing cuts with
  | nil => simp [sweepCount,Comparison.sweep]
  | cons x xs ih =>
    let rest := dropCount lt x cuts
    have a := dropping lt x cuts
    have b := ih rest.1
    constructor
    · change (x,rest.1.head?)::(sweepCount lt rest.1 xs).1 = _
      rw [b.1]; simp [Comparison.sweep,rest,a.1]
    · change rest.2+(sweepCount lt rest.1 xs).2 ≤ cuts.length+(xs.length+1)
      have paid : rest.2+rest.1.length≤cuts.length+1 := a.2
      omega

private theorem sum_rows_perm (adj : Rows) (h : xs.Perm ys) : degreeSum adj xs = degreeSum adj ys := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [degreeSum,ih]
  | swap _ _ _ => simp [degreeSum,Nat.add_left_comm]
  | trans _ _ i j => exact i.trans j

private theorem row_add (a b : Nat) (es : List Incidence) (xs : List Nat) :
    degreeSum (adjacency ((a,b)::es)) xs = degreeSum (adjacency es) xs + xs.count a + xs.count b := by
  induction xs with
  | nil => simp [degreeSum]
  | cons x xs ih =>
    simp only [degreeSum,ih,List.count_cons]
    have head : (adjacency ((a,b)::es) x).length = (if x=a then 1 else 0)+(if x=b then 1 else 0)+(adjacency es x).length := by
      change (((if x=a then [b] else []) ++ (if x=b then [a] else [])) ++ adjacency es x).length = _
      simp only [List.length_append]
      have piece (z v : Nat) : (if x=z then [v] else []).length = (if x=z then 1 else 0) := by split <;> rfl
      rw [piece,piece]
    rw [head]
    simp only [beq_iff_eq]
    split <;> split <;> omega

private theorem count_one {xs : List Nat} (nd : xs.Nodup) (hx : x∈xs) : xs.count x = 1 := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    obtain ⟨free,unq⟩ := List.nodup_cons.mp nd
    by_cases eq : x=y
    · subst x; simp [List.count_cons,List.count_eq_zero_of_not_mem free]
    · have m := (List.mem_cons.mp hx).resolve_left eq
      simp [List.count_cons,Ne.symm eq,ih unq m]

private theorem empty_degrees (vs : List Nat) : degreeSum (adjacency []) vs = 0 := by
  induction vs with
  | nil => rfl
  | cons x xs ih => change 0+degreeSum (adjacency []) xs=0; rw [ih]

/-- The exact degree sum of an undirected input with arbitrary multiplicities,
including two distinct incidences of each loop. -/
theorem rows_twice_edges (es : List Incidence) (vs : List Nat) (nd : vs.Nodup)
    (ends : ∀ e∈es, e.1∈vs ∧ e.2∈vs) : degreeSum (adjacency es) vs = 2*es.length := by
  induction es with
  | nil => exact empty_degrees vs
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    have mem := ends (a,b) (by simp)
    rw [row_add,ih (fun e he => ends e (by simp [he])),count_one nd mem.1,count_one nd mem.2]
    simp; omega

/-- Sum of input sizes of full-block sorts, one `2*d` input per actual split. -/
theorem total_split_entries (cert : Cover d n adj vs) : 2*d*cert.pivots.length ≤ 2*vs.length := by
  rcases cert.charge with empty | bound
  · simp [empty]
  · simp only [Nat.mul_add,Nat.mul_one] at bound
    have cut : d*cert.pivots.length ≤ vs.length := by omega
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 2 cut

private theorem block_mass (bs : List Block) : (bs.map (fun b => b.sites.length)).sum =
    (bs.flatMap Block.sites).length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append,ih]

private theorem map_sum_bound (xs : List V) (f g : V→Nat) (le : ∀x∈xs,f x≤g x) :
    (xs.map f).sum≤(xs.map g).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    exact Nat.add_le_add (le x (by simp)) (ih (fun z hz => le z (by simp [hz])))

private theorem sum_scale (xs : List V) (f : V→Nat) (k : Nat) :
    (xs.map (fun x => f x*k)).sum = (xs.map f).sum*k := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.add_mul]

def finishWork (cert : Cover d n adj vs) (b : Block) : Nat :=
  let members := sort natLE b.sites
  let cuts := sort natLE (cert.cuts b)
  members.2 + cuts.2 + (sweepCount (fun a b : Nat => decide (a<b)) cuts.1 members.1).2

/-- Both local sorts and the actual two-list merge, summed over the produced
partition. Work on a heavily incident vertex never enters these sort inputs. -/
theorem finish_work (cert : Cover d n adj vs) (height : Nat) (cap : 2*d≤2^height) :
    (cert.blocks.map (finishWork cert)).sum ≤ vs.length*(2*height+2) := by
  have per : ∀b∈cert.blocks,finishWork cert b≤b.sites.length*(2*height+2) := by
    intro b hb
    have bm := (cert.valid b hb).size
    have cm : (cert.cuts b).length ≤ b.sites.length := List.length_filterMap_le _ _
    have F := sort_comparisons natLE height b.sites (by omega)
    have C := sort_comparisons natLE height (cert.cuts b) (by omega)
    have scan := (sweep_correct (fun a b:Nat => decide (a<b)) (sort natLE (cert.cuts b)).1 (sort natLE b.sites).1).2
    have sl : (sort natLE b.sites).1.length=b.sites.length := by rw [sort_correct,List.length_mergeSort]
    have cl : (sort natLE (cert.cuts b)).1.length=(cert.cuts b).length := by rw [sort_correct,List.length_mergeSort]
    rw [cl,sl] at scan
    have mul := Nat.mul_le_mul_right height cm
    change (sort natLE b.sites).2 + (sort natLE (cert.cuts b)).2 + (sweepCount (fun a b:Nat => decide (a<b)) (sort natLE (cert.cuts b)).1 (sort natLE b.sites).1).2 ≤ _
    have factor : b.sites.length*(2*height+2)=2*(b.sites.length*height)+2*b.sites.length := by
      rw [Nat.mul_add,Nat.mul_left_comm b.sites.length 2 height,Nat.mul_comm b.sites.length 2]
    rw [factor]
    omega
  have h := map_sum_bound cert.blocks _ _ per
  rw [sum_scale,block_mass,cert.partition.length_eq] at h
  exact h

end SSSP.OrderedGrouping.Costs

namespace SSSP.OrderedGrouping.Costs
open Comparison

/-- The exact key lists sorted at a single original admission. -/
def splitInputs (lt : Less V) (d : Nat) (y : V) : Comparison.Tree V → List (List V)
  | .leaf vs => if (y::vs).length=2*d then [y::vs] else []
  | .fork p l r => if lt y p then splitInputs lt d y l else splitInputs lt d y r

private theorem split_inputs (lt : Less V) (d : Nat) (y : V) (t : Comparison.Tree V) :
    (∀xs∈splitInputs lt d y t,xs.length=2*d) ∧
    (t.admit lt d y).pivots.length = t.pivots.length+(splitInputs lt d y t).length := by
  induction t with
  | leaf vs =>
    by_cases full : (y::vs).length=2*d
    · have ff : vs.length+1=2*d := full
      simp only [splitInputs,Comparison.Tree.admit,if_pos full,if_pos ff,Comparison.Tree.pivots,List.nil_append,
        List.length_cons,List.length_nil,List.mem_singleton,Nat.zero_add]; exact ⟨fun xs eq => eq ▸ full,trivial⟩
    · have ff : ¬vs.length+1=2*d := full
      simp only [splitInputs,Comparison.Tree.admit,if_neg full,if_neg ff,Comparison.Tree.pivots,List.not_mem_nil,
        false_implies,implies_true,List.length_nil,Nat.zero_add,and_self]
  | fork p l r il ir =>
    by_cases side : lt y p
    · simp only [splitInputs,Comparison.Tree.admit,if_pos side,Comparison.Tree.pivots,List.length_cons,List.length_append]
      exact ⟨il.1,by rw [il.2]; omega⟩
    · simp only [splitInputs,Comparison.Tree.admit,if_neg side,Comparison.Tree.pivots,List.length_cons,List.length_append]
      exact ⟨ir.1,by rw [ir.2]; omega⟩

structure GrowthLog (V : Type) where
  pops : Nat
  admissions : Nat
  inputs : List (List V)
  deriving Repr

private def zeroLog : GrowthLog V := ⟨0,0,[]⟩
private def appendLog (a b : GrowthLog V) : GrowthLog V :=
  ⟨a.pops+b.pops,a.admissions+b.admissions,a.inputs++b.inputs⟩

/-- Instrument the same FIFO choices with pops, admissions, and real sort inputs.
No tree-search fee is charged here. Direct leaf access is treated separately. -/
def drainLog [DecidableEq V] (lt : Less V) (adj : V→List V) (d : Nat) :
    Nat → Comparison.Tree V → List V → List (V×V) → GrowthLog V
  | 0, _, _, _ => zeroLog
  | _+1, _, _, [] => zeroLog
  | q+1, t, xs, (x,y)::todo =>
    if y∈xs ∧ (t.atKey lt x none none).inside lt y then
      let tail := drainLog lt adj d q (t.admit lt d y) (xs.erase y) (todo++Comparison.row adj y)
      appendLog ⟨1,1,splitInputs lt d y t⟩ tail
    else appendLog ⟨1,0,[]⟩ (drainLog lt adj d q t xs todo)

private theorem mass_erase [DecidableEq V] (adj : V→List V) (xs : List V) (hy : y∈xs) :
    rowMass adj (xs.erase y)+(adj y).length=rowMass adj xs := by
  induction xs with
  | nil => simp at hy
  | cons x xs ih =>
    by_cases e : x=y
    · subst x; simp [rowMass,Nat.add_comm]
    · have hz := (List.mem_cons.mp hy).resolve_left (Ne.symm e)
      have h := ih hz
      rw [List.erase_cons_tail (by simpa only [beq_iff_eq] using e)]
      change (adj x).length+rowMass adj (xs.erase y)+(adj y).length=(adj x).length+rowMass adj xs
      omega

private theorem erased_length [DecidableEq V] (xs : List V) (hy : y∈xs) :
    (xs.erase y).length+1=xs.length := by
  rw [List.length_erase_of_mem hy]
  have nonempty := List.length_pos_of_mem hy
  omega

private theorem drain_logged [DecidableEq V] (lt : Less V) (adj : V→List V) (d fuel : Nat)
    (t : Comparison.Tree V) (xs : List V) (todo : List (V×V)) :
    let a := Comparison.drain lt adj d fuel t xs todo
    let log := drainLog lt adj d fuel t xs todo
    (∀z∈log.inputs,z.length=2*d) ∧ a.1.pivots.length=t.pivots.length+log.inputs.length ∧
    a.2.length+log.admissions=xs.length ∧ log.pops+rowMass adj a.2≤todo.length+rowMass adj xs := by
  induction fuel generalizing t xs todo with
  | zero => simp [Comparison.drain,drainLog,zeroLog]
  | succ fuel ih =>
    cases todo with
    | nil => simp [Comparison.drain,drainLog,zeroLog]
    | cons e todo =>
      obtain ⟨x,y⟩ := e
      by_cases take : y∈xs ∧ (t.atKey lt x none none).inside lt y
      · obtain ⟨full,piv⟩ := split_inputs lt d y t
        obtain ⟨ft,pt,at',rt⟩ := ih (t.admit lt d y) (xs.erase y) (todo++Comparison.row adj y)
        have e := erased_length xs take.1
        have m := mass_erase adj xs take.1
        have rl : (Comparison.row adj y).length=(adj y).length := List.length_map _
        rw [List.length_append,rl] at rt
        simp only [Comparison.drain,drainLog,if_pos take,appendLog,List.mem_append,List.length_append,List.length_cons]
        refine ⟨fun z hz => hz.elim (full z) (ft z),by omega,by omega,by omega⟩
      · obtain ⟨ft,pt,at',rt⟩ := ih t xs todo
        simp only [Comparison.drain,drainLog,if_neg take,appendLog,List.nil_append,List.length_cons,Nat.zero_add]
        exact ⟨ft,pt,at',by omega⟩

/-- Accumulate the actual per-region logs. Each seed's initial incidence row
is charged in precisely the region started from that seed. -/
def forestLog [DecidableEq V] (lt : Less V) (adj : V→List V) (d : Nat) : Nat → List V → GrowthLog V
  | 0, _ => zeroLog
  | _+1, [] => zeroLog
  | k+1, s::xs =>
    let fuel := rowMass adj (s::xs)
    let a := Comparison.drain lt adj d fuel (.leaf [s]) xs (Comparison.row adj s)
    appendLog (drainLog lt adj d fuel (.leaf [s]) xs (Comparison.row adj s)) (forestLog lt adj d k a.2)

/-- Every instrumented split is an actual purchase, all such sorts have the
full even width, and the FIFO pays at most one pop per input incidence. -/
theorem forest_logged [DecidableEq V] (lt : Less V) (adj : V→List V) (d fuel : Nat) (xs : List V) :
    let forest := Comparison.regions lt adj d fuel xs
    let log := forestLog lt adj d fuel xs
    (∀z∈log.inputs,z.length=2*d) ∧ (forest.flatMap Comparison.Tree.pivots).length=log.inputs.length ∧
    forest.length+log.admissions≤xs.length ∧ log.pops≤rowMass adj xs := by
  induction fuel generalizing xs with
  | zero => simp [Comparison.regions,forestLog,zeroLog]
  | succ k ih =>
    cases xs with
    | nil => simp [Comparison.regions,forestLog,zeroLog,rowMass]
    | cons s xs =>
      let fuel := rowMass adj (s::xs)
      let a := Comparison.drain lt adj d fuel (.leaf [s]) xs (Comparison.row adj s)
      let log := drainLog lt adj d fuel (.leaf [s]) xs (Comparison.row adj s)
      obtain ⟨full,piv,acc,rd⟩ := drain_logged lt adj d fuel (.leaf [s]) xs (Comparison.row adj s)
      change ∀z∈log.inputs,z.length=2*d at full
      change a.1.pivots.length = 0+log.inputs.length at piv
      change a.2.length+log.admissions=xs.length at acc
      change log.pops+rowMass adj a.2≤(Comparison.row adj s).length+rowMass adj xs at rd
      simp only [Nat.zero_add] at piv
      simp only [Comparison.row,List.length_map] at rd
      obtain ⟨ft,pt,at',rt⟩ := ih a.2
      change (∀z∈log.inputs++(forestLog lt adj d k a.2).inputs,z.length=2*d) ∧
        ((a.1::Comparison.regions lt adj d k a.2).flatMap Comparison.Tree.pivots).length=_ ∧ _ ∧ _
      simp only [forestLog,Comparison.regions,appendLog,List.flatMap_cons,List.length_append,List.length_cons,
        List.mem_append,rowMass] at ⊢
      change _ ∧ a.1.pivots.length+((Comparison.regions lt adj d k a.2).flatMap Comparison.Tree.pivots).length=
        log.inputs.length+(forestLog lt adj d k a.2).inputs.length ∧
        (Comparison.regions lt adj d k a.2).length+1+(log.admissions+(forestLog lt adj d k a.2).admissions)≤xs.length+1 ∧
        log.pops+(forestLog lt adj d k a.2).pops≤ (adj s).length+rowMass adj xs
      exact ⟨fun z hz => hz.elim (full z) (ft z),by omega,by omega,by omega⟩

end SSSP.OrderedGrouping.Costs

namespace SSSP.OrderedGrouping.Costs
open Comparison

/-- Return precisely the higher exterior neighbors and count only the calls to
`lt` made after the native-ID eligibility tests pass. -/
def candidates [DecidableEq V] (lt : Less V) (univ sites : List V) (x : V) :
    List V → List V × Nat
  | [] => ([],0)
  | y::ys =>
    let tail := candidates lt univ sites x ys
    if y∈univ ∧ y∉sites then
      (if lt x y then y::tail.1 else tail.1,tail.2+1)
    else tail

private theorem candidate_correct [DecidableEq V] (lt : Less V) (univ sites : List V) (x : V)
    (ys : List V) : let result := candidates lt univ sites x ys
    result.1=ys.filter (fun y => decide (y∈univ ∧ y∉sites) && lt x y) ∧ result.2≤ys.length := by
  induction ys with
  | nil => simp [candidates]
  | cons y ys ih =>
    obtain ⟨good,cost⟩ := ih
    by_cases valid : y∈univ ∧ y∉sites
    · by_cases test : lt x y <;> simp [candidates,valid,valid.1,valid.2,test,good] <;> omega
    · simp only [candidates,if_neg valid,List.filter_cons,decide_eq_false valid,Bool.false_and,Bool.false_eq_true,if_false,good,List.length_cons,true_and]
      exact Nat.le_trans cost (Nat.le_succ _)

/-- Count one comparison exactly when the suffix returned an existing minimum. -/
def leastCount (lt : Less V) : List V → Option V × Nat
  | [] => (none,0)
  | x::xs =>
    let tail := leastCount lt xs
    match tail.1 with
    | none => (some x,tail.2)
    | some y => (some (if lt x y then x else y),tail.2+1)

private theorem least_correct (lt : Less V) (xs : List V) :
    (leastCount lt xs).1=Comparison.least? lt xs ∧ (leastCount lt xs).2≤xs.length := by
  induction xs with
  | nil => simp [leastCount,Comparison.least?]
  | cons x xs ih =>
    obtain ⟨good,cost⟩ := ih
    cases h : (leastCount lt xs).1 <;>
      simp [leastCount,Comparison.least?,←good,h,cost,List.length_cons] <;> omega

/-- Native source-row proposal and its order comparisons. Block-owner lookup
uses native vertex IDs. A present upper endpoint uses exactly one comparison. -/
def rowProposal [DecidableEq V] (lt : Less V) (adj : V→List V) (univ : List V)
    (bs : List (Comparison.Block V)) (b : Comparison.Block V) (x : V) : Option V × Nat :=
  let ys := candidates lt univ b.members x (adj x)
  let m := leastCount lt ys.1
  let charge := ys.2+m.2
  match m.1 with
  | none => (none,charge)
  | some y => (Comparison.boundary lt bs b y,charge+(if b.upper.isSome then 1 else 0))

theorem row_proposal [DecidableEq V] (lt : Less V) (adj : V→List V) (univ : List V)
    (bs : List (Comparison.Block V)) (b : Comparison.Block V) (x : V) :
    (rowProposal lt adj univ bs b x).1=Comparison.proposal lt adj univ bs b x ∧
    (rowProposal lt adj univ bs b x).2≤2*(adj x).length+1 := by
  let ys := candidates lt univ b.members x (adj x)
  let m := leastCount lt ys.1
  obtain ⟨yc,yp⟩ := candidate_correct lt univ b.members x (adj x)
  change ys.1=_ at yc
  change ys.2≤_ at yp
  obtain ⟨mc,mp⟩ := least_correct lt ys.1
  change m.1=_ at mc
  change m.2≤ys.1.length at mp
  have lent : ys.1.length ≤ (adj x).length := by rw [yc]; exact List.length_filter_le _ _
  let reply : Option V → Option V × Nat := fun first => match first with
    | none => (none,ys.2+m.2)
    | some y => (Comparison.boundary lt bs b y,ys.2+m.2+(if b.upper.isSome then 1 else 0))
  change (reply m.1).1=_ ∧ (reply m.1).2≤_
  cases h : m.1 with
  | none =>
    have gone : Comparison.least? lt ((adj x).filter (fun y => decide (y∈univ ∧ y∉b.members) && lt x y)) = none := by rw [←yc,←mc,h]
    simp only [reply,Comparison.proposal,gone]
    exact ⟨rfl,by omega⟩
  | some y =>
    have found : Comparison.least? lt ((adj x).filter (fun y => decide (y∈univ ∧ y∉b.members) && lt x y)) = some y := by rw [←yc,←mc,h]
    simp only [reply,Comparison.proposal,found]
    exact ⟨rfl,by split <;> omega⟩

end SSSP.OrderedGrouping.Costs

namespace SSSP.OrderedGrouping.Costs
open Comparison

/-- Key comparisons in the exact sorting calls generated by growth. -/
def growthSorts (lt : Less V) (log : GrowthLog V) : Nat :=
  (log.inputs.map (fun xs => (sort (fun a b => !(lt b a)) xs).2)).sum

private theorem same_sizes (xs : List (List V)) (bound : ∀x∈xs,x.length=width) :
    (xs.map List.length).sum=width*xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have here := bound x (by simp)
    have tail := ih (fun y hy => bound y (by simp [hy]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,here,tail,Nat.mul_succ]; omega

private theorem sort_inputs_price (lt : Less V) (log : GrowthLog V) (width height : Nat)
    (widthBound : width≤2^height) (full : ∀x∈log.inputs,x.length=width) :
    growthSorts lt log≤(width*log.inputs.length)*height := by
  have m := map_sum_bound log.inputs (fun xs => (sort (fun a b => !(lt b a)) xs).2)
    (fun xs => xs.length*height) (fun xs hx => sort_comparisons _ _ _ (by rw [full xs hx]; exact widthBound))
  rw [sum_scale,same_sizes _ full] at m
  exact m

/-- Count the proposal work and the two local sorts and merge of one actual
native block. `cuts` preserves the input order of the emitted proposals. -/
def localPrice [DecidableEq V] (lt : Less V) (adj : V→List V) (xs : List V)
    (bs : List (Comparison.Block V)) (b : Comparison.Block V) : Nat :=
  let order := fun a b => !(lt b a)
  let cuts := b.members.filterMap (Comparison.proposal lt adj xs bs b)
  let members := sort order b.members
  let prices := sort order cuts
  (b.members.map (fun x => (rowProposal lt adj xs bs b x).2)).sum + members.2+prices.2+
    (sweepCount lt prices.1 members.1).2

private theorem degree_credits (adj : V→List V) (xs : List V) :
    (xs.map (fun x => 2*(adj x).length+1)).sum=2*rowMass adj xs+xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,List.length_cons,rowMass,ih,Nat.mul_add]; omega

private theorem local_price [DecidableEq V] (lt : Less V) (adj : V→List V) (xs : List V)
    (bs : List (Comparison.Block V)) (b : Comparison.Block V) (height : Nat)
    (bound : b.members.length≤2^height) :
    localPrice lt adj xs bs b ≤ 2*rowMass adj b.members+b.members.length*(2*height+3) := by
  let cut := b.members.filterMap (Comparison.proposal lt adj xs bs b)
  let le := fun a b => !(lt b a)
  let sites := b.members
  have c : cut.length ≤ sites.length := List.length_filterMap_le _ _
  have R := map_sum_bound sites (fun x => (rowProposal lt adj xs bs b x).2)
    (fun x => 2*(adj x).length+1) (fun x _ => (row_proposal lt adj xs bs b x).2)
  rw [degree_credits] at R
  have bnd : sites.length≤2^height := bound
  have fs := sort_comparisons le height sites bnd
  have fc := sort_comparisons le height cut (Nat.le_trans c bnd)
  have scan := (sweep_correct lt (sort le cut).1 (sort le sites).1).2
  have largest : cut.length*height ≤ sites.length*height := Nat.mul_le_mul_right _ c
  have len (zs : List V) : (sort le zs).1.length=zs.length := by rw [sort_correct,List.length_mergeSort]
  rw [len,len] at scan
  change (sites.map (fun x => (rowProposal lt adj xs bs b x).2)).sum+(sort le sites).2+(sort le cut).2+
    (sweepCount lt (sort le cut).1 (sort le sites).1).2 ≤ 2*rowMass adj sites+sites.length*(2*height+3)
  rw [Nat.mul_add,Nat.mul_left_comm sites.length 2 height,Nat.mul_comm sites.length 3]
  omega

private theorem row_append (adj : V→List V) (a b : List V) :
    rowMass adj (a++b) = rowMass adj a+rowMass adj b := by
  induction a with
  | nil => simp [rowMass]
  | cons x xs ih => simp [rowMass,ih,Nat.add_assoc]

private theorem sum_local [DecidableEq V] (lt : Less V) (adj : V→List V) (xs : List V)
    (all bs : List (Comparison.Block V)) (height : Nat) (cap : ∀b∈bs,b.members.length≤2^height) :
    (bs.map (localPrice lt adj xs all)).sum ≤ 2*rowMass adj (bs.flatMap Comparison.Block.members)+
      (bs.flatMap Comparison.Block.members).length*(2*height+3) := by
  induction bs with
  | nil => simp [rowMass]
  | cons b bs ih =>
    have R := local_price lt adj xs all b height (cap b (by simp))
    have S := ih (fun v hv => cap v (by simp [hv]))
    simp only [List.map_cons,List.sum_cons,List.flatMap_cons,row_append,List.length_append,Nat.mul_add,Nat.add_mul]
    simp only [Nat.mul_add] at R S
    omega

private theorem same_mass (adj : Rows) (xs : List Nat) : rowMass adj xs=degreeSum adj xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [rowMass,degreeSum,ih]

/-- Work in native key comparisons with a direct owner pointer at every resident
vertex. Two interval comparisons are reserved per popped incidence. -/
def indexedKeyWork [DecidableEq V] (lt : Less V) (adj : V→List V) (d : Nat) (xs : List V) :=
  let log := forestLog lt adj d xs.length xs
  let forest := Comparison.regions lt adj d xs.length xs
  let bs := forest.flatMap (Comparison.Tree.blocks none none)
  2*log.pops + growthSorts lt log + (bs.map (localPrice lt adj xs bs)).sum

/-- For every valid ordered instance, the actual split inputs have total length
at most `2N`, and the indexed growth and finishing phases together use at most
`4*degreeSum + N*(4*height+3)` key comparisons. -/
theorem indexed_key_bound (hd : 0<d) (adj : Rows) (symm : SymmetricRows adj)
    (vs : List Nat) (nd : vs.Nodup) (ub : ∀z∈vs,z<n) (height : Nat) (cap : 2*d≤2^height) :
    let log := forestLog Refinement.natLT adj d vs.length vs
    (log.inputs.map List.length).sum≤2*vs.length ∧
    indexedKeyWork Refinement.natLT adj d vs≤4*degreeSum adj vs + vs.length*(4*height+3) := by
  let lt := Refinement.natLT
  let forest := Comparison.regions lt adj d vs.length vs
  let bs := forest.flatMap (Comparison.Tree.blocks none none)
  let cert := terminalCover hd adj symm vs nd ub
  let log := forestLog lt adj d vs.length vs
  obtain ⟨full,paid,_,pops⟩ := forest_logged lt adj d vs.length vs
  change ∀z∈log.inputs,z.length=2*d at full
  change (forest.flatMap Comparison.Tree.pivots).length=log.inputs.length at paid
  change log.pops≤rowMass adj vs at pops
  rw [same_mass] at pops
  obtain ⟨bought,cover⟩ := Refinement.forest_same hd adj symm vs.length vs nd ub (Nat.le_refl _)
  change forest.flatMap Comparison.Tree.pivots=cert.pivots at bought
  change bs.map (Refinement.readBlock n)=cert.blocks at cover
  have lengthEq : log.inputs.length=cert.pivots.length := paid.symm.trans (congrArg List.length bought)
  have elems := total_split_entries cert
  rw [←lengthEq] at elems
  have cost := sort_inputs_price lt log (2*d) height cap full
  have S := Nat.mul_le_mul_right height elems
  have same : (bs.flatMap Comparison.Block.members).Perm vs := by
    have h := cert.partition
    rw [←cover] at h
    simpa [List.flatMap_map,Function.comp_def,Refinement.readBlock] using h
  have fits : ∀b∈bs,b.members.length≤2^height := by
    intro b hb
    have inC : Refinement.readBlock n b∈cert.blocks := cover ▸ List.mem_map.mpr ⟨b,hb,rfl⟩
    have sz := (cert.valid _ inC).size
    change b.members.length<2*d at sz
    omega
  have f := sum_local lt adj vs bs bs height fits
  rw [same_mass,sum_rows_perm adj same,same.length_eq] at f
  change (log.inputs.map List.length).sum≤_ ∧ 2*log.pops+growthSorts lt log+(bs.map (localPrice lt adj vs bs)).sum≤_
  rw [same_sizes _ full]
  refine ⟨elems,?_⟩
  have scale (a : Nat) : vs.length*(a*height) = a*(vs.length*height) := Nat.mul_left_comm _ _ _
  rw [Nat.mul_add,scale] at f ⊢
  have sortCap : growthSorts lt log ≤ 2*(vs.length*height) := by
    rw [←Nat.mul_assoc]; exact Nat.le_trans cost S
  omega

end SSSP.OrderedGrouping.Costs

namespace SSSP.OrderedGrouping.Costs
open UndirectedSSSP.Accounting
open UndirectedSSSP.LocalCosts

/-- Large near components and the grouped candidates occupy disjoint vertices.
This single occupancy argument pays for the additional large-component starts
within the same coefficient as the grouping purchases. -/
theorem starts_from_disjoint (cert : Cover d top adj vs) (hd : 0<d) (large n : Nat)
    (space : vs.length+large*(2*d)≤n) :
    1+large+cert.pivots.length ≤ 1+2*(n/(2*d)) := by
  let t := 2*d
  have pos : 0<t := by dsimp [t]; omega
  have floor := Nat.div_mul_le_self vs.length t
  have all : vs.length/t+large≤n/t := (Nat.le_div_iff_mul_le pos).2 (by
    rw [Nat.add_mul]
    change vs.length+large*t≤n at space
    omega)
  have piv := cert.purchase_bound hd
  change cert.pivots.length≤2*(vs.length/t) at piv
  change _≤1+2*(n/t)
  omega

/-- A fixed number of local records per possible group member gives a local
bit-length `L` plus an absolute constant depending only on that multiplicity. -/
theorem multiplicity_bits (n a : Nat) : bits (2+a*blockSize n)≤L n+bits (a+2) := by
  have tpos : 0<blockSize n := Nat.pow_pos (by decide)
  have ab : a+2<2^bits (a+2) := Nat.lt_log2_self
  have less := Nat.mul_lt_mul_of_pos_right ab tpos
  have fit : 2+a*blockSize n ≤ (a+2)*blockSize n := by rw [Nat.add_mul]; omega
  have upper : 2+a*blockSize n < 2^(L n+bits (a+2)) := by
    rw [Nat.pow_add,Nat.mul_comm (2^L n)]; exact Nat.lt_of_le_of_lt fit less
  have lg := (Nat.log2_lt (by omega : 2+a*blockSize n≠0)).2 upper
  change (2+a*blockSize n).log2+1≤_
  omega

/-- The grouping, the sparse body/root charge and the root starts are summed on
one physical input. The arbitrary constants are named incidence, record and
per-body multiplicities; the first controls how many offers an edge creates. -/
theorem preprocessing_and_body_roots {n d m : Nat} (hn : 0<n) (hd : 0<d)
    (width : 2*d=blockSize n) (es : List Incidence) (vs : List Nat) (nd : vs.Nodup)
    (ub : ∀x∈vs,x<n) (ends : ∀e∈es,e.1∈vs ∧ e.2∈vs) (subedges : es.length≤m)
    (large q : Nat) (space : vs.length+large*(2*d)≤n)
    (starts : q≤1+large+(terminalCover hd (adjacency es) (adjacency_symm es) vs nd ub).pivots.length)
    (work : List Work) (edgeFactor recordFactor localFactor : Nat)
    (offers : (work.map Work.offers).sum≤edgeFactor*(m+n))
    (records : (work.map size).sum≤recordFactor*n)
    (bounded : ∀w∈work,size w≤localFactor*blockSize n) :
    indexedKeyWork Refinement.natLT (adjacency es) d vs + (work.map charge).sum +
      q*(T n+blockSize n+(2+blockSize n).log2) ≤
      (47+edgeFactor+recordFactor*(1+bits (localFactor+2)))*(m+n*L n) := by
  let cert := terminalCover hd (adjacency es) (adjacency_symm es) vs nd ub
  let X := m+n*L n
  have pop := (indexed_key_bound hd (adjacency es) (adjacency_symm es) vs nd ub (L n)
    (by rw [width]; exact Nat.le_refl _)).2
  rw [rows_twice_edges es vs nd ends] at pop
  have hN : vs.length≤n := by omega
  have Lpos : 1≤L n := iter_pos 4 n
  have nL : n≤n*L n := by simpa using Nat.mul_le_mul_left n Lpos
  have vg := Nat.mul_le_mul_right (4*L n+3) hN
  have cap : indexedKeyWork Refinement.natLT (adjacency es) d vs ≤15*X := by
    have factor : n*(4*L n+3)=4*(n*L n)+3*n := by
      rw [Nat.mul_add,Nat.mul_left_comm n 4 (L n),Nat.mul_comm n 3]
    rw [factor] at vg
    dsimp [X]; omega
  have count := starts_from_disjoint cert hd large n space
  rw [width] at count
  have qs : q ≤1+2*(n/blockSize n) := Nat.le_trans starts count
  have rootFee := total_charge m n q hn qs
  have r : q*(T n+blockSize n+(2+blockSize n).log2) ≤32*X := by dsimp [X]; omega
  have unit : m+n≤X := by dsimp [X]; omega
  have e := Nat.le_trans offers (Nat.mul_le_mul_left edgeFactor unit)
  let K := bits (localFactor+2)
  have kscale : bits (2+localFactor*blockSize n) ≤ (1+K)*L n := by
    have k := multiplicity_bits n localFactor
    have p : K≤K*L n := by simpa using Nat.mul_le_mul_left K Lpos
    change bits (2+localFactor*blockSize n)≤L n+K at k
    rw [Nat.add_mul,Nat.one_mul]; omega
  have totals := summed work (localFactor*blockSize n) bounded
  have sizes := Nat.mul_le_mul records kscale
  have prod : (recordFactor*n)*((1+K)*L n) = (recordFactor*(1+K))*(n*L n) := by ac_rfl
  rw [prod] at sizes
  have right : n*L n ≤ X := by dsimp [X]; omega
  have scaled := Nat.mul_le_mul_left (recordFactor*(1+K)) right
  change _ ≤ (47+edgeFactor+recordFactor*(1+K))*X
  simp only [Nat.add_mul]
  omega

end SSSP.OrderedGrouping.Costs
