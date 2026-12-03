import ReferenceGateWindows
import SSSP.GroupingCosts

/-! One shared price array for named finite gates. Coalescing and doubling
use price comparisons and additions, while endpoint registration and later
predecessor searches use only integer addresses. -/
namespace UndirectedSSSP.NativeGatePriceIndex

open scoped NNReal BigOperators
open SSSP.OrderedGrouping

structure Family (D : Type*) where
  low : D
  high : D

structure Named (D : Type*) (n : Nat) where
  id : Fin n
  family : Family D

structure Band (D : Type*) (n : Nat) where
  low : D
  high : D
  members : List (Named D n)

variable {D : Type*} {n : Nat}

private def one (w : Named D n) : Band D n := ⟨w.family.low,w.family.high,[w]⟩

private def extend [LinearOrder D] (b : Band D n) (w : Named D n) : Band D n :=
  ⟨b.low,max b.high w.family.high,w::b.members⟩

/-- A gap exactly as wide as a doubling may keep two separate grids. -/
def coalesceFrom [LinearOrder D] [Add D] (current : Band D n) : List (Named D n) → List (Band D n)
  | [] => [current]
  | w::ws =>
    if w.family.low<current.high+current.high then coalesceFrom (extend current w) ws
    else current::coalesceFrom (one w) ws

def coalesce [LinearOrder D] [Add D] : List (Named D n) → List (Band D n)
  | [] => []
  | w::ws => coalesceFrom (one w) ws

private def ordered [LinearOrder D] (xs : List (Named D n)) : Prop :=
  xs.Pairwise (fun x y => x.family.low≤y.family.low)

private def separated [LinearOrder D] [Add D] (bs : List (Band D n)) : Prop :=
  bs.Pairwise (fun a b => a.high+a.high≤b.low)

private theorem coalesceFrom_key [LinearOrder D] [Add D] (a : Band D n) (xs : List (Named D n))
    (sort : ordered xs) (next : ∀ w∈xs,a.low≤w.family.low) : ∀ b∈coalesceFrom a xs,a.low≤b.low := by
  induction xs generalizing a with
  | nil => intro b hb; simp [coalesceFrom] at hb; subst b; rfl
  | cons w ws ih =>
    obtain ⟨first,later⟩ := List.pairwise_cons.mp sort
    intro b hb
    rw [coalesceFrom] at hb
    split at hb
    · exact ih (extend a w) later (fun v hv => next v (List.mem_cons_of_mem _ hv)) _ hb
    · rcases List.mem_cons.mp hb with rfl | rest
      · rfl
      · exact (next _ List.mem_cons_self).trans (ih (one w) later first _ rest)

private theorem coalesceFrom_sorted [LinearOrder D] [Add D] (a : Band D n) (xs : List (Named D n))
    (sort : ordered xs) : separated (coalesceFrom a xs) := by
  induction xs generalizing a with
  | nil => simp [coalesceFrom,separated]
  | cons w ws ih =>
    obtain ⟨first,later⟩ := List.pairwise_cons.mp sort
    rw [coalesceFrom]
    split
    · exact ih _ later
    · rename_i gap
      apply List.pairwise_cons.mpr
      exact ⟨fun b member => (le_of_not_gt gap).trans (coalesceFrom_key (one w) ws later first b member),ih _ later⟩

private theorem coalesce_sorted [LinearOrder D] [Add D] (xs : List (Named D n)) (sort : ordered xs) :
    separated (coalesce xs) := by
  cases xs with
  | nil => simp [coalesce,separated]
  | cons w ws => exact coalesceFrom_sorted (one w) ws (List.Pairwise.of_cons sort)

private theorem moveAcross {T : Type*} (x : T) (ys zs : List T) :
    (x::ys++zs).Perm (ys++x::zs) := by
  induction ys with
  | nil => rfl
  | cons y tail ih => exact (List.Perm.swap y x _).trans (ih.cons y)

private theorem coalesceFrom_perm [LinearOrder D] [Add D] (a : Band D n) (xs : List (Named D n)) :
    ((coalesceFrom a xs).flatMap Band.members).Perm (a.members++xs) := by
  induction xs generalizing a with
  | nil => simp [coalesceFrom]
  | cons w ws ih =>
    rw [coalesceFrom]
    split
    · exact (ih (extend a w)).trans (moveAcross w a.members ws)
    · simpa only [List.flatMap_cons,one,List.singleton_append] using (ih (one w)).append_left a.members

theorem coalesce_partition [LinearOrder D] [Add D] (xs : List (Named D n)) :
    ((coalesce xs).flatMap Band.members).Perm xs := by
  cases xs with
  | nil => rfl
  | cons w ws => exact coalesceFrom_perm (one w) ws

/-- One guard above the merged upper endpoint, using additions only. -/
def doubling [LinearOrder D] [Add D] : Nat → D → D → List D
  | 0, low, _ => [low]
  | fuel+1, low, high =>
    if high<low then [low] else low::doubling fuel (low+low) high

/-- Count each dyadic continuation test, including the final upper guard's
test, if fuel is still available. -/
def doublingTests [LinearOrder D] [Add D] : Nat → D → D → Nat
  | 0, _, _ => 0
  | fuel+1, low, high => if high<low then 1 else 1+doublingTests fuel (low+low) high

def bandPrices [LinearOrder D] [Add D] (height : Nat) (b : Band D n) : List D :=
  doubling ((height+1)*b.members.length+1) b.low b.high

def prices [LinearOrder D] [Add D] (height : Nat) (bs : List (Band D n)) : List D :=
  bs.flatMap (bandPrices height)

theorem doubling_size [LinearOrder D] [Add D] (fuel : Nat) (a u : D) :
    (doubling fuel a u).length≤fuel+1 := by
  induction fuel generalizing a with
  | zero => simp [doubling]
  | succ fuel ih =>
    unfold doubling
    split
    · simp
    · exact Nat.succ_le_succ (ih _)

theorem doubling_tests_le [LinearOrder D] [Add D] (fuel : Nat) (a u : D) :
    doublingTests fuel a u≤(doubling fuel a u).length := by
  induction fuel generalizing a with
  | zero => simp [doublingTests,doubling]
  | succ fuel ih =>
    by_cases stop : u<a
    · simp [doublingTests,doubling,stop]
    · simp only [doublingTests,doubling,ite_eq_right stop,List.length_cons]
      have more := ih (a+a)
      omega

theorem price_size [LinearOrder D] [Add D] (height : Nat) (bs : List (Band D n)) :
    (prices height bs).length≤(height+1)*(bs.flatMap Band.members).length+2*bs.length := by
  induction bs with
  | nil => simp [prices]
  | cons b bs ih =>
    have head := doubling_size ((height+1)*b.members.length+1) b.low b.high
    simp only [prices,List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_add,Nat.mul_succ,bandPrices] at *
    omega

def gridTests [LinearOrder D] [Add D] (height : Nat) (bs : List (Band D n)) : Nat :=
  (bs.map fun b => doublingTests ((height+1)*b.members.length+1) b.low b.high).sum

theorem gridTests_le [LinearOrder D] [Add D] (height : Nat) (bs : List (Band D n)) :
    gridTests height bs≤(prices height bs).length := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    simpa only [gridTests,List.map_cons,List.sum_cons,prices,List.flatMap_cons,bandPrices,List.length_append] using
      Nat.add_le_add (doubling_tests_le ((height+1)*b.members.length+1) b.low b.high) ih

def finiteRows (input : Vector (Option (Family D)) n) : List (Named D n) :=
  (List.finRange n).filterMap fun name => (input.get name).map fun w => ⟨name,w⟩

theorem finiteRows_mem (input : Vector (Option (Family D)) n) (w : Named D n) :
    w∈finiteRows input ↔ input.get w.id=some w.family := by
  constructor
  · intro mem
    obtain ⟨name,_,present⟩ := List.mem_filterMap.mp mem
    obtain ⟨a,read,rfl⟩ := Option.map_eq_some_iff.mp present
    exact read
  · intro present
    obtain ⟨name,w⟩ := w
    exact List.mem_filterMap.mpr ⟨name,List.mem_finRange _,by rw [present]; rfl⟩

def sortBy [LinearOrder D] (price : Family D → D) (xs : List (Named D n)) : List (Named D n) × Nat :=
  Costs.sort (fun x y => decide (price x.family≤price y.family)) xs

theorem sort_perm [LinearOrder D] (price : Family D → D) (xs : List (Named D n)) :
    (sortBy price xs).1.Perm xs := by
  unfold sortBy
  rw [Costs.sort_correct]
  exact List.mergeSort_perm _ _

theorem sort_order [LinearOrder D] (price : Family D → D) (xs : List (Named D n)) :
    (sortBy price xs).1.Pairwise (fun x y => price x.family≤price y.family) := by
  unfold sortBy
  rw [Costs.sort_correct]
  have good := List.pairwise_mergeSort
    (le:=fun x y : Named D n => decide (price x.family≤price y.family))
    (fun a b c ab bc => by simp only [decide_eq_true_eq] at *; exact ab.trans bc)
    (fun a b => by simp only [decide_eq_true_eq,Bool.or_eq_true]; exact le_total _ _) xs
  simpa only [decide_eq_true_eq] using good

theorem sort_work [LinearOrder D] (price : Family D → D) (xs : List (Named D n))
    (degree : Nat) (fits : xs.length≤2^degree) :
    (sortBy price xs).2≤xs.length*degree := Costs.sort_comparisons _ _ _ fits

def rank [LinearOrder D] (values : List D) (key : D) : Nat :=
  (values.filter (fun value => decide (value≤key))).length

/-- Answer the ordered endpoints with a single advancing predecessor cursor.
The rank of an endpoint is the index of its strict upper bracket. -/
def cursor [LinearOrder D] (price : Family D → D) :
    List D → List (Named D n) → Nat → List (Fin n × Nat) × Nat
  | _, [], _ => ([],0)
  | [], names, passed => (names.map fun w => (w.id,passed),0)
  | a::as, w::ws, passed =>
    if a≤price w.family then
      let out := cursor price as (w::ws) (passed+1)
      (out.1,out.2+1)
    else
      let out := cursor price (a::as) ws passed
      ((w.id,passed)::out.1,out.2+1)
termination_by values names _ => values.length+names.length

private theorem rank_none [LinearOrder D] (xs : List D) (key : D) (all : ∀ x∈xs,key<x) : rank xs key=0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have no : decide (x≤key)=false := decide_eq_false (not_le_of_gt (all x List.mem_cons_self))
    simpa only [rank,List.filter_cons,no,Bool.false_eq_true,ite_false] using
      ih (fun y mem => all y (List.mem_cons_of_mem _ mem))

theorem cursor_exact [LinearOrder D] (price : Family D → D) (values : List D) (names : List (Named D n))
    (passed : Nat) (vs : values.Pairwise (·≤·)) (ns : names.Pairwise (fun x y => price x.family≤price y.family)) :
    (cursor price values names passed).1=names.map (fun w => (w.id,passed+rank values (price w.family))) := by
  induction values,names,passed using cursor.induct price with
  | case1 => simp [cursor]
  | case2 => simp [cursor,rank]
  | case3 a as w ws passed sample ih =>
    rw [cursor,ite_eq_left sample]
    rw [ih (List.Pairwise.of_cons vs) ns]
    apply List.map_congr_left
    intro w' mem
    have le : a≤price w'.family := by
      rcases List.mem_cons.mp mem with rfl | rest
      · exact sample
      · exact sample.trans ((List.pairwise_cons.mp ns).1 _ rest)
    simp [rank,le]; omega
  | case4 a as w ws passed far ih =>
    simp only [cursor,ite_eq_right far]
    rw [ih vs (List.Pairwise.of_cons ns)]
    have past : rank (a::as) (price w.family)=0 := rank_none _ _ (by
      intro x hx; rcases List.mem_cons.mp hx with rfl | later
      · exact lt_of_not_ge far
      · exact (lt_of_not_ge far).trans_le ((List.pairwise_cons.mp vs).1 _ later))
    simp [past]

theorem cursor_steps [LinearOrder D] (price : Family D → D) (values : List D) (names : List (Named D n))
    (passed : Nat) : (cursor price values names passed).2≤values.length+names.length := by
  induction values,names,passed using cursor.induct price with
  | case1 => simp [cursor]
  | case2 => simp [cursor]
  | case3 a as w ws passed sample ih =>
    rw [cursor,ite_eq_left sample]
    simp only [List.length_cons] at ih ⊢
    omega
  | case4 a as w ws passed bad ih =>
    rw [cursor,ite_eq_right bad]
    simp only [List.length_cons] at ih ⊢
    omega

def record (m : Vector (Option Nat) n) (row : Fin n × Nat) : Vector (Option Nat) n :=
  m.set row.1.val (some row.2) row.1.isLt

def register (answers : List (Fin n × Nat)) : Vector (Option Nat) n :=
  answers.foldl record (Vector.replicate n none)

theorem register_exact (answers : List (Fin n × Nat)) (i : Fin n) (r : Nat)
    (found : (i,r)∈answers) (all : ∀ q∈answers,q.1=i → q.2=r) :
    (register answers).get i=some r := by
  have aux (answers : List (Fin n × Nat)) (table : Vector (Option Nat) n)
      (old : table.get i=some r ∨ (i,r)∈answers)
      (all : ∀ q∈answers,q.1=i → q.2=r) : (answers.foldl record table).get i=some r := by
    induction answers generalizing table with
    | nil => simpa using old
    | cons a as ih =>
      rw [List.foldl_cons]
      apply ih _ _ (fun q h => all q (List.mem_cons_of_mem _ h))
      by_cases hit : a.1=i
      · left
        have eq := all _ List.mem_cons_self hit
        obtain ⟨j,num⟩ := a
        dsimp only at hit eq
        subst j; subst num
        exact Vector.getElem_set_self _
      · have read : (record table a).get i=table.get i :=
          Vector.getElem_set_ne _ _ (fun h => hit (Fin.ext h))
        rcases old with old | later
        · exact .inl (read.trans old)
        · exact .inr ((List.mem_cons.mp later).resolve_left (fun eq => hit (congrArg Prod.fst eq).symm))
  exact aux _ _ (.inr found) all

theorem rank_bounds [LinearOrder D] (values : List D) (key : D) :
    rank values key≤values.length := List.length_filter_le _ _

theorem rank_positive [LinearOrder D] (values : List D) (key : D) (has : ∃ x∈values,x≤key) :
    0<rank values key := by
  obtain ⟨x,mem,le⟩ := has
  exact List.length_pos_iff.mpr (List.ne_nil_of_mem (List.mem_filter.mpr ⟨mem,decide_eq_true le⟩))

theorem rank_short [LinearOrder D] (values : List D) (key : D) (has : ∃ x∈values,key<x) :
    rank values key<values.length := by
  induction values with
  | nil => simp at has
  | cons a as ih =>
    obtain ⟨x,mem,lt⟩ := has
    by_cases le : a≤key
    · have rest : x∈as := (List.mem_cons.mp mem).resolve_left (fun eq => not_lt_of_ge (eq ▸ le) lt)
      simpa [rank,le] using ih ⟨x,rest,lt⟩
    · simpa [rank,le] using Nat.lt_succ_of_le (rank_bounds as key)

theorem rank_mono [LinearOrder D] (values : List D) {p q : D} (ordered : p≤q) :
    rank values p≤rank values q := by
  induction values with
  | nil => exact le_rfl
  | cons a as ih =>
    by_cases le : a≤p
    · simpa [rank,le,le.trans ordered] using Nat.succ_le_succ ih
    · by_cases hi : a≤q
      · simpa [rank,le,hi] using ih.trans (Nat.le_succ _)
      · simpa [rank,le,hi] using ih

theorem above_rank [LinearOrder D] {values : List D} {key : D}
    (ordered : values.Pairwise (·≤·)) {i : Nat} (inside : i<values.length) (hi : rank values key≤i) :
    key<values[i] := by
  induction values generalizing i with
  | nil => simp at inside
  | cons a as ih =>
    by_cases h : a≤key
    · cases i with
      | zero => simp [rank,h] at hi
      | succ i =>
        have shorter : i<as.length := by simpa using inside
        have after : rank as key≤i := by simpa [rank,h] using hi
        exact ih (List.Pairwise.of_cons ordered) shorter after
    · cases i with
      | zero => exact lt_of_not_ge h
      | succ i =>
        have closer : a≤as[i]'(by simpa using inside) :=
          (List.pairwise_cons.mp ordered).1 _ (List.getElem_mem _)
        exact (lt_of_not_ge h).trans_le closer

theorem below_rank [LinearOrder D] {values : List D} {key : D}
    (ordered : values.Pairwise (·≤·)) {i : Nat} (inside : i<values.length) (lo : i<rank values key) :
    values[i]≤key := by
  induction values generalizing i with
  | nil => simp at inside
  | cons a as ih =>
    by_cases h : a≤key
    · cases i with
      | zero => exact h
      | succ i =>
        have before : i<rank as key := by simpa [rank,h] using lo
        exact ih (List.Pairwise.of_cons ordered) (by simpa using inside) before
    · have empty : rank (a::as) key=0 := rank_none _ _ (by
        intro v mem
        rcases List.mem_cons.mp mem with rfl | later
        · exact lt_of_not_ge h
        · exact (lt_of_not_ge h).trans_le ((List.pairwise_cons.mp ordered).1 _ later))
      omega

noncomputable section

structure Spread (height : Nat) (w : Family ℝ≥0) : Prop where
  positive : 0<w.low
  increasing : w.low≤w.high
  cap : w.high≤w.low*2^height

structure Admissible (height : Nat) (b : Band ℝ≥0 n) : Prop where
  positive : 0<b.low
  increasing : b.low≤b.high
  contained : ∀ w∈b.members,b.low≤w.family.low ∧ w.family.high≤b.high
  cap : b.high≤b.low*2^((height+1)*b.members.length)

private theorem one_admissible (height : Nat) (w : Named ℝ≥0 n) (ok : Spread height w.family) :
    Admissible height (one w) := by
  refine ⟨ok.positive,ok.increasing,?_,?_⟩
  · simp [one]
  · apply ok.cap.trans
    simp only [one,List.length_singleton,Nat.mul_one]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)) zero_le

private theorem extend_admissible (height : Nat) (a : Band ℝ≥0 n) (w : Named ℝ≥0 n)
    (ok : Admissible height a) (new : Spread height w.family) (sorted : a.low≤w.family.low)
    (merge : w.family.low<a.high+a.high) : Admissible height (extend a w) := by
  refine ⟨ok.positive,ok.increasing.trans (le_max_left _ _),?_,?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | member
    · exact ⟨sorted,le_max_right _ _⟩
    · exact ⟨(ok.contained x member).1,(ok.contained x member).2.trans (le_max_left _ _)⟩
  · have charge : w.family.high ≤ a.high*(2:ℝ≥0)^(height+1) := calc
      _ ≤ w.family.low*2^height := new.cap
      _ ≤ (a.high+a.high)*2^height := mul_le_mul_of_nonneg_right merge.le zero_le
      _ = _ := by rw [pow_succ]; ring
    have old : a.high≤a.high*(2:ℝ≥0)^(height+1) :=
      le_mul_of_one_le_right zero_le (one_le_pow₀ (by norm_num))
    change max a.high w.family.high ≤ a.low*2^((height+1)*(a.members.length+1))
    rw [Nat.mul_succ,pow_add,←mul_assoc]
    exact (max_le old charge).trans (mul_le_mul_of_nonneg_right ok.cap zero_le)

private theorem coalesceFrom_admissible (height : Nat) (a : Band ℝ≥0 n) (xs : List (Named ℝ≥0 n))
    (ok : Admissible height a) (sort : ordered xs) (after : ∀ w∈xs,a.low≤w.family.low)
    (fit : ∀ w∈xs,Spread height w.family) : ∀ b∈coalesceFrom a xs,Admissible height b := by
  induction xs generalizing a with
  | nil => intro b mem; simp [coalesceFrom] at mem; exact mem.symm ▸ ok
  | cons w ws ih =>
    obtain ⟨earlier,later⟩ := List.pairwise_cons.mp sort
    have more : ∀ w∈ws,Spread height w.family := fun x h => fit x (List.mem_cons_of_mem _ h)
    intro b mem
    rw [coalesceFrom] at mem
    split at mem
    · rename_i merge
      exact ih _ (extend_admissible height a w ok (fit _ List.mem_cons_self) (after _ List.mem_cons_self) merge)
        later (fun x h => after x (List.mem_cons_of_mem _ h)) more _ mem
    · rcases List.mem_cons.mp mem with rfl | tail
      · exact ok
      · exact ih _ (one_admissible height w (fit _ List.mem_cons_self)) later earlier more _ tail

theorem coalesce_admissible (height : Nat) (xs : List (Named ℝ≥0 n))
    (sort : ordered xs) (fit : ∀ w∈xs,Spread height w.family) : ∀ b∈coalesce xs,Admissible height b := by
  cases xs with
  | nil => simp [coalesce]
  | cons w ws =>
    obtain ⟨earlier,later⟩ := List.pairwise_cons.mp sort
    exact coalesceFrom_admissible height (one w) ws (one_admissible height _ (fit _ List.mem_cons_self)) later earlier
      (fun x h => fit x (List.mem_cons_of_mem _ h))

private theorem doubling_contains_low (fuel : Nat) (a u : ℝ≥0) : a∈doubling fuel a u := by
  cases fuel with
  | zero => simp [doubling]
  | succ d => unfold doubling; split <;> simp

private theorem doubling_lower (fuel : Nat) (a u : ℝ≥0) : ∀ v∈doubling fuel a u,a≤v := by
  induction fuel generalizing a with
  | zero => simp [doubling]
  | succ fuel ih =>
    intro v member
    unfold doubling at member
    split at member
    · simp at member; subst v; rfl
    · rcases List.mem_cons.mp member with rfl | rest
      · rfl
      · exact (le_add_of_nonneg_right zero_le).trans (ih _ _ rest)

private theorem doubling_upper (fuel : Nat) (a u : ℝ≥0) : ∀ v∈doubling fuel a u,v≤max a (u+u) := by
  induction fuel generalizing a with
  | zero => simp [doubling]
  | succ fuel ih =>
    intro v member
    unfold doubling at member
    split at member
    · simp at member; subst v; exact le_max_left _ _
    · rcases List.mem_cons.mp member with rfl | rest
      · exact le_max_left _ _
      · have mono : a+a≤u+u := add_le_add (le_of_not_gt ‹_›) (le_of_not_gt ‹_›)
        exact (ih _ v rest).trans (max_le (mono.trans (le_max_right _ _)) (le_max_right _ _))

private theorem doubling_sorted (fuel : Nat) (a u : ℝ≥0) : (doubling fuel a u).Pairwise (·≤·) := by
  induction fuel generalizing a with
  | zero => simp [doubling]
  | succ fuel ih =>
    rw [doubling]
    split
    · simp
    · exact List.pairwise_cons.mpr ⟨fun v h => (le_add_of_nonneg_right zero_le).trans (doubling_lower _ _ _ v h),ih _⟩

private theorem doubling_guard (fuel : Nat) (a u : ℝ≥0) (enough : u<a*2^fuel) :
    ∃ v∈doubling fuel a u,u<v := by
  induction fuel generalizing a with
  | zero => exact ⟨a,List.mem_cons_self,by simpa using enough⟩
  | succ fuel ih =>
    rw [doubling]
    split
    · exact ⟨a,List.mem_cons_self,by assumption⟩
    · have left : u<(a+a)*(2:ℝ≥0)^fuel := by
        rw [pow_succ] at enough
        exact lt_of_lt_of_eq enough (by ring)
      obtain ⟨v,mem,hv⟩ := ih _ left
      exact ⟨v,List.mem_cons_of_mem _ mem,hv⟩

private theorem band_guard (height : Nat) (b : Band ℝ≥0 n) (ok : Admissible height b) :
    ∃ v∈bandPrices height b,b.high<v := by
  apply doubling_guard
  apply ok.cap.trans_lt
  rw [pow_succ]
  rw [←mul_assoc,mul_two]
  exact lt_add_of_pos_right _ (mul_pos ok.positive (pow_pos (by norm_num) _))

theorem prices_sorted (height : Nat) (bs : List (Band ℝ≥0 n))
    (sep : separated bs) (ok : ∀ b∈bs,Admissible height b) : (prices height bs).Pairwise (·≤·) := by
  induction bs with
  | nil => simp [prices]
  | cons b bs ih =>
    obtain ⟨first,later⟩ := List.pairwise_cons.mp sep
    unfold prices
    rw [List.flatMap_cons]
    apply List.pairwise_append.mpr
    refine ⟨doubling_sorted _ _ _,ih later (fun g mem => ok g (List.mem_cons_of_mem _ mem)),?_⟩
    intro x hx y hy
    obtain ⟨g,hg,hy⟩ := List.mem_flatMap.mp hy
    have adm := ok b List.mem_cons_self
    have h : x≤b.high+b.high := (doubling_upper _ _ _ x hx).trans
      (max_le (adm.increasing.trans (le_add_of_nonneg_right zero_le)) le_rfl)
    exact h.trans ((first g hg).trans (doubling_lower _ _ _ y hy))

theorem window_guarded (height : Nat) (xs : List (Named ℝ≥0 n)) (sort : ordered xs)
    (fit : ∀ w∈xs,Spread height w.family) {w : Named ℝ≥0 n} (has : w∈xs) :
    let ys := prices height (coalesce xs)
    (∃ a∈ys,a≤w.family.low) ∧ ∃ z∈ys,w.family.high<z := by
  obtain ⟨b,used,member⟩ := List.mem_flatMap.mp ((coalesce_partition xs).mem_iff.mpr has)
  have adm := coalesce_admissible height xs sort fit b used
  obtain ⟨z,hz,above⟩ := band_guard height b adm
  exact ⟨⟨b.low,List.mem_flatMap.mpr ⟨b,used,doubling_contains_low ..⟩,(adm.contained w member).1⟩,
    ⟨z,List.mem_flatMap.mpr ⟨b,used,hz⟩,(adm.contained w member).2.trans_lt above⟩⟩

abbrev ValidInput (height : Nat) (input : Vector (Option (Family ℝ≥0)) n) : Prop :=
  ∀ i f,input.get i=some f → Spread height f

structure Raw (n : Nat) where
  values : List ℝ≥0
  lows : Vector (Option Nat) n
  highs : Vector (Option Nat) n
  sortComparisons : Nat
  sweepComparisons : Nat

def build (height : Nat) (input : Vector (Option (Family ℝ≥0)) n) : Raw n :=
  let rows := finiteRows input
  let lows := sortBy Family.low rows
  let highs := sortBy Family.high rows
  let shared := prices height (coalesce lows.1)
  let lower := cursor Family.low shared lows.1 0
  let upper := cursor Family.high shared highs.1 0
  ⟨shared,register lower.1,register upper.1,lows.2+highs.2,lower.2+upper.2⟩

private theorem sorted_fit (height : Nat) (input : Vector (Option (Family ℝ≥0)) n) (ok : ValidInput height input)
    (price : Family ℝ≥0 → ℝ≥0) :
    ∀ w∈(sortBy price (finiteRows input)).1,Spread height w.family := by
  intro w used
  exact ok w.id w.family ((finiteRows_mem input w).mp ((sort_perm price _).mem_iff.mp used))

theorem build_sorted (height : Nat) (input : Vector (Option (Family ℝ≥0)) n) (ok : ValidInput height input) :
    (build height input).values.Pairwise (·≤·) :=
  prices_sorted height _ (coalesce_sorted _ (sort_order Family.low _))
    (coalesce_admissible height _ (sort_order Family.low _) (sorted_fit height input ok _))

private theorem cursor_window_read (height : Nat) (input : Vector (Option (Family ℝ≥0)) n)
    (ok : ValidInput height input) (price : Family ℝ≥0 → ℝ≥0)
    {i : Fin n} {w : Family ℝ≥0} (found : input.get i=some w) :
    let values := (build height input).values
    (register (cursor price values (sortBy price (finiteRows input)).1 0).1).get i =
      some (rank values (price w)) := by
  intro values
  let rows := (sortBy price (finiteRows input)).1
  have eq := cursor_exact price values rows 0 (build_sorted height input ok) (sort_order price _)
  change (register (cursor price values rows 0).1).get i=_
  rw [eq]
  apply register_exact
  · exact List.mem_map.mpr ⟨⟨i,w⟩,(sort_perm price _).mem_iff.mpr ((finiteRows_mem _ _).mpr found),by simp⟩
  · intro row member same
    obtain ⟨actual,source,rfl⟩ := List.mem_map.mp member
    have original := (finiteRows_mem input actual).mp ((sort_perm price _).mem_iff.mp source)
    change actual.id=i at same
    rw [same,found] at original
    have exactW := Option.some.inj original
    simp [←exactW]

theorem build_cuts (height : Nat) (input : Vector (Option (Family ℝ≥0)) n)
    (ok : ValidInput height input) {i : Fin n} {w : Family ℝ≥0} (found : input.get i=some w) :
    let r := build height input
    r.lows.get i=some (rank r.values w.low) ∧ r.highs.get i=some (rank r.values w.high) :=
  ⟨cursor_window_read height input ok Family.low found,cursor_window_read height input ok Family.high found⟩

theorem build_brackets (height : Nat) (input : Vector (Option (Family ℝ≥0)) n)
    (ok : ValidInput height input) {i : Fin n} {w : Family ℝ≥0} (found : input.get i=some w) :
    let vals := (build height input).values
    (∃ a∈vals,a≤w.low) ∧ ∃ b∈vals,w.high<b :=
  window_guarded height _ (sort_order Family.low _) (sorted_fit height input ok _)
    ((sort_perm Family.low _).mem_iff.mpr ((finiteRows_mem input ⟨i,w⟩).mpr found))

theorem build_size (height : Nat) (input : Vector (Option (Family ℝ≥0)) n) :
    (build height input).values.length≤(height+3)*(finiteRows input).length := by
  let rows := (sortBy Family.low (finiteRows input)).1
  let bs := coalesce rows
  have group_count (xs : List (Named ℝ≥0 n)) : (coalesce xs).length≤xs.length := by
    have aux (b : Band ℝ≥0 n) (ys : List (Named ℝ≥0 n)) :
        (coalesceFrom b ys).length≤ys.length+1 := by
      induction ys generalizing b with
      | nil => simp [coalesceFrom]
      | cons w ws ih =>
        rw [coalesceFrom]
        split
        · exact (ih _).trans (by simp)
        · simpa only [List.length_cons,Nat.add_assoc] using Nat.succ_le_succ (ih (one w))
    cases xs with
    | nil => rfl
    | cons w ws => exact aux (one w) ws
  have actual := price_size height bs
  change (prices height bs).length≤_
  have full : (bs.flatMap Band.members).length=(finiteRows input).length :=
    ((coalesce_partition rows).trans (sort_perm Family.low _)).length_eq
  have count : bs.length≤(finiteRows input).length :=
    (group_count rows).trans_eq (sort_perm Family.low _).length_eq
  rw [full] at actual
  rw [Nat.add_mul] at actual ⊢
  omega

theorem build_cost (height : Nat) (input : Vector (Option (Family ℝ≥0)) n)
    (degree : Nat) (fit : (finiteRows input).length≤2^degree) :
    let result := build height input
    result.sortComparisons≤2*(finiteRows input).length*degree ∧
      result.sweepComparisons≤2*result.values.length+2*(finiteRows input).length := by
  dsimp [build]
  have lo := sort_work Family.low (finiteRows input) degree fit
  have hi := sort_work Family.high (finiteRows input) degree fit
  have lhs := cursor_steps Family.low (prices height (coalesce (sortBy Family.low (finiteRows input)).1))
    (sortBy Family.low (finiteRows input)).1 0
  have rhs := cursor_steps Family.high (prices height (coalesce (sortBy Family.low (finiteRows input)).1))
    (sortBy Family.high (finiteRows input)).1 0
  rw [(sort_perm Family.low _).length_eq] at lhs
  rw [(sort_perm Family.high _).length_eq] at rhs
  constructor
  · rw [two_mul,Nat.add_mul]
    omega
  · omega

def buildComparisons (height : Nat) (input : Vector (Option (Family ℝ≥0)) n) : Nat :=
  let named := finiteRows input
  let out := build height input
  let bands := coalesce (sortBy Family.low named).1
  out.sortComparisons+(named.length-1)+gridTests height bands+out.sweepComparisons

theorem buildComparisons_le (height : Nat) (input : Vector (Option (Family ℝ≥0)) n)
    (degree : Nat) (fit : (finiteRows input).length≤2^degree) :
    buildComparisons height input≤(2*degree+3*height+12)*(finiteRows input).length := by
  obtain ⟨sorts,sweeps⟩ := build_cost height input degree fit
  have grids := gridTests_le height (coalesce (sortBy Family.low (finiteRows input)).1)
  change gridTests height (coalesce (sortBy Family.low (finiteRows input)).1)≤(build height input).values.length at grids
  have volume := build_size height input
  have total : buildComparisons height input≤
      2*(finiteRows input).length*degree+3*(build height input).values.length+3*(finiteRows input).length := by
    dsimp only [buildComparisons]
    omega
  apply total.trans
  have copies := Nat.mul_le_mul_left 3 volume
  calc
    _ ≤ 2*(finiteRows input).length*degree+3*((height+3)*(finiteRows input).length)+3*(finiteRows input).length := by omega
    _ = _ := by ring

def makeWindow (size low high : Nat) : Option (ReferenceGateWindows.Window size) :=
  if safe : low<high ∧ high<size then some ⟨⟨low,safe.1.trans safe.2⟩,⟨high,safe.2⟩,safe.1⟩ else none

def materialize (height : Nat) (input : Vector (Option (Family ℝ≥0)) n)
    (ok : ValidInput height input) : ReferenceGateWindows.Windows n :=
  let frozen := build height input
  let a := frozen.values.toArray
  ⟨a,Vector.ofFn (fun i => (frozen.lows.get i).bind fun lo => (frozen.highs.get i).bind fun hi =>
    makeWindow a.size (lo-1) hi),by
      intro i j le
      have ordered := List.pairwise_iff_getElem.mp (build_sorted height input ok)
      rcases lt_or_eq_of_le le with less | rfl
      · simpa only [a,List.getElem_toArray] using ordered i.val j.val (by simpa [a] using i.isLt)
          (by simpa [a] using j.isLt) less
      · rfl⟩

theorem materialize_named (height : Nat) (input : Vector (Option (Family ℝ≥0)) n)
    (ok : ValidInput height input) {i : Fin n} {w : Family ℝ≥0} (found : input.get i=some w) :
    let output := materialize height input ok
    let vals := (build height input).values
    ∃ band,output.windows.get i=some band ∧
      band.low.val=rank vals w.low-1 ∧ band.high.val=rank vals w.high ∧
      ∀ price,w.low≤price → price≤w.high → output.covers band price := by
  intro output vals
  obtain ⟨hasLow,hasHigh⟩ := build_brackets height input ok found
  obtain ⟨lo,hi⟩ := build_cuts height input ok found
  let low := rank vals w.low-1
  let high := rank vals w.high
  have pos : 0<rank vals w.low := rank_positive _ _ hasLow
  have validHigh : high<output.values.size := by
    simpa only [output,materialize,List.size_toArray] using rank_short vals w.high hasHigh
  have le : rank vals w.low≤high := rank_mono _ (ok i w found).increasing
  have below : low<high := by dsimp [low]; omega
  let band : ReferenceGateWindows.Window output.values.size :=
    ⟨⟨low,below.trans validHigh⟩,⟨high,validHigh⟩,below⟩
  refine ⟨band,?_,rfl,rfl,?_⟩
  · have eq : output.windows.get i=
        (((build height input).lows.get i).bind fun lo => ((build height input).highs.get i).bind fun hi =>
          makeWindow output.values.size (lo-1) hi) := Vector.getElem_ofFn _
    rw [eq,lo,hi]
    simp only [Option.bind_some]
    exact dite_eq_left ⟨below,validHigh⟩
  · intro x start finish
    change output.value low≤x ∧ x<output.value high
    have sorted := build_sorted height input ok
    have hiIndex : high<vals.length := by simpa only [output,materialize,List.size_toArray] using validHigh
    have loIndex : low<vals.length := below.trans hiIndex
    have strictLow : low<rank vals w.low := by dsimp only [low]; omega
    have first := below_rank (key:=w.low) sorted loIndex strictLow
    have last := above_rank (key:=w.high) sorted hiIndex (le_refl high)
    have lowRead : output.value low = vals[low] := by
      simpa only [output,materialize,List.getElem_toArray] using output.value_at band.low
    have highRead : output.value high = vals[high] := by
      simpa only [output,materialize,List.getElem_toArray] using output.value_at band.high
    rw [lowRead,highRead]
    exact ⟨first.trans start,finish.trans_lt last⟩

private def DoubleChain : List ℝ≥0 → Prop
  | a::b::tail => a+a=b ∧ DoubleChain (b::tail)
  | _ => True

/-- Every two neighboring index moves advance at least one octave. A
single cross-band transition can be flat at a shared endpoint guard. -/
def Octaves : List ℝ≥0 → Prop
  | a::b::c::tail => a+a≤c ∧ Octaves (b::c::tail)
  | _ => True

private theorem doubling_head (fuel : Nat) (a u : ℝ≥0) :
    ∃ tail,doubling fuel a u=a::tail := by
  cases fuel with
  | zero => exact ⟨[],rfl⟩
  | succ fuel =>
    rw [doubling]
    split <;> exact ⟨_,rfl⟩

private theorem doubling_chain (fuel : Nat) (a u : ℝ≥0) : DoubleChain (doubling fuel a u) := by
  induction fuel generalizing a with
  | zero => trivial
  | succ fuel ih =>
    rw [doubling]
    split
    · trivial
    · obtain ⟨tail,eq⟩ := doubling_head fuel (a+a) u
      simpa only [eq,DoubleChain,true_and] using ih (a+a)

private theorem band_two (height : Nat) (b : Band ℝ≥0 n) (ok : Admissible height b) :
    ∃ tail,bandPrices height b=b.low::(b.low+b.low)::tail := by
  unfold bandPrices
  rw [doubling,ite_eq_right (not_lt_of_ge ok.increasing)]
  obtain ⟨tail,eq⟩ := doubling_head ((height+1)*b.members.length) (b.low+b.low) b.high
  exact ⟨tail,congrArg (b.low::·) eq⟩

private theorem singleton_octaves (a : ℝ≥0) (tail : List ℝ≥0) (dense : Octaves tail)
    (earlier : ∀ x∈tail,a≤x) (headDouble : ∀ b c rest,tail=b::c::rest → b+b=c) :
    Octaves (a::tail) := by
  cases tail with
  | nil => trivial
  | cons b bs =>
    cases bs with
    | nil => trivial
    | cons c tail =>
      have lb : a≤b := earlier b List.mem_cons_self
      exact ⟨(add_le_add lb lb).trans_eq (headDouble b c tail rfl),dense⟩

private theorem chain_octaves_append (xs ys : List ℝ≥0) (chain : DoubleChain xs) (dense : Octaves ys)
    (seam : ∀ x∈xs,∀ y∈ys,x≤y) (headDouble : ∀ b c rest,ys=b::c::rest → b+b=c) : Octaves (xs++ys) := by
  induction xs with
  | nil => exact dense
  | cons a xs ih =>
    cases xs with
    | nil => exact singleton_octaves a ys dense (seam a List.mem_cons_self) headDouble
    | cons b bs =>
      have eq : a+a=b := chain.1
      have rest := ih chain.2 (fun x hx => seam x (List.mem_cons_of_mem _ hx))
      cases bs with
      | nil =>
        cases ys with
        | nil => trivial
        | cons c cs =>
          exact ⟨eq.trans_le (seam b (by simp) c List.mem_cons_self),rest⟩
      | cons c cs =>
        have bc : b+b=c := chain.2.1
        exact ⟨eq.trans_le ((le_add_of_nonneg_right zero_le).trans_eq bc),rest⟩

theorem prices_octaves (height : Nat) (bs : List (Band ℝ≥0 n))
    (sep : separated bs) (ok : ∀ b∈bs,Admissible height b) : Octaves (prices height bs) := by
  induction bs with
  | nil => trivial
  | cons b bs ih =>
    obtain ⟨first,later⟩ := List.pairwise_cons.mp sep
    unfold prices
    rw [List.flatMap_cons]
    apply chain_octaves_append _ _ (doubling_chain _ _ _) (ih later (fun q h => ok q (List.mem_cons_of_mem _ h)))
    · intro x hx y hy
      obtain ⟨here,used,found⟩ := List.mem_flatMap.mp hy
      have adm := ok b List.mem_cons_self
      have h : x≤b.high+b.high := (doubling_upper _ _ _ x hx).trans
        (max_le (adm.increasing.trans (le_add_of_nonneg_right zero_le)) le_rfl)
      exact h.trans ((first here used).trans (doubling_lower _ _ _ y found))
    · intro a z tail eq
      cases bs with
      | nil => simp [prices] at eq
      | cons b' bs =>
        obtain ⟨rest,grid⟩ := band_two height b' (ok b' (by simp))
        rw [prices,List.flatMap_cons,grid] at eq
        simp only [List.cons_append,List.cons.injEq] at eq
        rw [←eq.1,←eq.2.1]

theorem build_octaves (height : Nat) (input : Vector (Option (Family ℝ≥0)) n)
    (ok : ValidInput height input) : Octaves (build height input).values :=
  prices_octaves height _ (coalesce_sorted _ (sort_order Family.low _))
    (coalesce_admissible height _ (sort_order Family.low _) (sorted_fit height input ok _))

private theorem octave_at {xs : List ℝ≥0} (dense : Octaves xs) (i : Nat) (end_ : i+2<xs.length) :
    xs[i]'(by omega)+xs[i]'(by omega)≤xs[i+2] := by
  induction xs generalizing i with
  | nil => simp at end_
  | cons a as ih =>
    cases as with
    | nil => simp at end_
    | cons b bs =>
      cases bs with
      | nil => simp at end_
      | cons c cs =>
        cases i with
        | zero => exact dense.1
        | succ i =>
          have bounded : i+2<(b::c::cs).length := by simp only [List.length_cons] at end_ ⊢; omega
          exact ih dense.2 i bounded

theorem octave_growth {xs : List ℝ≥0} (dense : Octaves xs) (i k : Nat) (end_ : i+2*k<xs.length) :
    xs[i]'(by omega)*2^k≤xs[i+2*k] := by
  induction k with
  | zero => simp
  | succ k ih =>
    have small : i+2*k<xs.length := by omega
    have next : i+2*k+2<xs.length := by omega
    have previous := ih small
    have more := octave_at dense (i+2*k) next
    rw [pow_succ,←mul_assoc,mul_two]
    simpa only [show i+2*k+2=i+2*(k+1) by omega] using (add_le_add previous previous).trans more

/-- A ratio bound moves the cursor by at most twice its stated integer
octave bound, even through a gap between grids. -/
theorem rank_span {xs : List ℝ≥0} (asc : xs.Pairwise (·≤·)) (dense : Octaves xs)
    {p q : ℝ≥0} (height : Nat) (ratio : q≤p*2^height) : rank xs q≤rank xs p+2*height := by
  by_contra! far
  let i := rank xs p
  have later : i+2*height<xs.length := far.trans_le (rank_bounds xs q)
  have first := above_rank (key:=p) asc (i:=i) (by omega) (le_refl i)
  have last := below_rank (key:=q) asc later far
  have between := octave_growth dense i height later
  exact not_lt_of_ge last (ratio.trans_lt
    ((mul_lt_mul_of_pos_right first (pow_pos (by norm_num) _)).trans_le between))

theorem named_width (height : Nat) (input : Vector (Option (Family ℝ≥0)) n)
    (ok : ValidInput height input) {i : Fin n} {w : Family ℝ≥0} (found : input.get i=some w) :
    let table := materialize height input ok
    ∃ band,table.windows.get i=some band ∧ band.high.val-band.low.val≤2*height+1 ∧
      ∀ price,w.low≤price → price≤w.high → table.covers band price := by
  obtain ⟨band,registered,low,high,all⟩ := materialize_named height input ok found
  have steps := rank_span (build_sorted height input ok) (build_octaves height input ok) height
    (ok i w found).cap
  exact ⟨band,registered,by rw [low,high]; omega,all⟩

theorem named_predecessor (height : Nat) (input : Vector (Option (Family ℝ≥0)) n)
    (ok : ValidInput height input) {i : Fin n} {w : Family ℝ≥0} (found : input.get i=some w)
    (tag : ReferenceShadows.Stamp) (same : i.val=(ofLex tag).2)
    (lo : w.low≤(ofLex tag).1) (hi : (ofLex tag).1≤w.high) :
    let out := materialize height input ok
    ∃ band loc,out.windows.get i=some band ∧
      ReferenceGateWindows.registered out tag=some loc ∧
      ReferenceGateWindows.GlobalPred out loc.index (ofLex tag).1 ∧ band.high.val-band.low.val≤2*height+1 ∧
      loc.comparisons≤DyadicTable.bits (band.high.val-band.low.val)+2 := by
  intro out
  obtain ⟨band,atBand,width,range⟩ := named_width height input ok found
  obtain ⟨loc,atPrice⟩ := ReferenceGateWindows.locate_exists out band (ofLex tag).1 (range _ lo hi)
  have inside : (ofLex tag).2<n := same ▸ i.isLt
  have key : (⟨(ofLex tag).2,inside⟩ : Fin n)=i := Fin.ext same.symm
  have address : ReferenceGateWindows.registered out tag=some loc := by
    rw [ReferenceGateWindows.registered,dite_eq_left inside,key,atBand]
    exact atPrice
  have exact := (ReferenceGateWindows.locate_spec out band (ofLex tag).1 atPrice).2.2.2
  exact ⟨band,loc,atBand,address,exact.1,width,exact.2⟩

def clipped (table : ReferenceGateWindows.Windows n) (anchor height : Nat) :
    Option (ReferenceGateWindows.Window table.values.size) :=
  makeWindow table.values.size (anchor-2*height) (min (table.values.size-1) (anchor+2*height+1))

def lookupNear (table : ReferenceGateWindows.Windows n) (anchor height : Nat) (query : ℝ≥0) :
    Option ReferenceGateWindows.Location :=
  (clipped table anchor height).bind fun band => ReferenceGateWindows.locate table band query

private theorem lifted_value (height : Nat) (input : Vector (Option (Family ℝ≥0)) n)
    (ok : ValidInput height input) (i : Nat) (has : i<(build height input).values.length) :
    (materialize height input ok).value i=(build height input).values[i] := by
  let out := materialize height input ok
  let addr : Fin out.values.size := ⟨i,by simpa only [out,materialize,List.size_toArray] using has⟩
  simpa only [out,materialize,List.getElem_toArray] using out.value_at addr

theorem rank_predecessor (height : Nat) (input : Vector (Option (Family ℝ≥0)) n)
    (ok : ValidInput height input) (q : ℝ≥0)
    (low : ∃ x∈(build height input).values,x≤q) (high : ∃ x∈(build height input).values,q<x) :
    let out := materialize height input ok
    ReferenceGateWindows.GlobalPred out (rank (build height input).values q-1) q := by
  intro out
  let vals := (build height input).values
  let i := rank vals q-1
  have h := rank_short vals q high
  have p := rank_positive vals q low
  have later : i+1<vals.length := by dsimp [i]; omega
  have first : i<vals.length := by omega
  have ordered := build_sorted height input ok
  have next : i+1=rank vals q := by dsimp [i]; omega
  have accepted := below_rank (key:=q) ordered first (by change i<rank vals q; omega)
  have rejected := above_rank (key:=q) ordered later (by change rank vals q≤i+1; omega)
  refine ⟨by simpa only [out,materialize,List.size_toArray] using later,?_,?_,?_⟩
  · rw [lifted_value height input ok i first]
    exact accepted
  · rw [lifted_value height input ok (i+1) later]
    exact rejected
  · intro j under
    by_contra! after
    change i<j.val at after
    have inside : j.val<vals.length := by simpa only [out,materialize,List.size_toArray] using j.isLt
    rw [lifted_value height input ok j.val inside] at under
    have above : rank vals q≤j.val := by omega
    exact not_le_of_gt (above_rank ordered inside above) under

theorem predecessor_rank (height : Nat) (input : Vector (Option (Family ℝ≥0)) n)
    (ok : ValidInput height input) {q : ℝ≥0} {i : Nat}
    (pred : ReferenceGateWindows.GlobalPred (materialize height input ok) i q) :
    rank (build height input).values q=i+1 := by
  let vals := (build height input).values
  have later : i+1<vals.length := by simpa only [materialize,List.size_toArray] using pred.1
  have first : i<vals.length := by omega
  obtain ⟨_,left,right,_⟩ := pred
  rw [lifted_value height input ok i first] at left
  rw [lifted_value height input ok (i+1) later] at right
  have ordered := build_sorted height input ok
  change rank vals q=i+1
  apply le_antisymm
  · by_contra! under
    exact not_le_of_gt right (below_rank ordered later under)
  · by_contra! over
    exact not_le_of_gt (above_rank ordered first (by omega : rank vals q≤i)) left

theorem lookupNear_exact (height : Nat) (input : Vector (Option (Family ℝ≥0)) n)
    (ok : ValidInput height input) (jump : Nat) {previous query : ℝ≥0} {i j : Nat}
    (left : ReferenceGateWindows.GlobalPred (materialize height input ok) i previous)
    (right : ReferenceGateWindows.GlobalPred (materialize height input ok) j query)
    (forward : query≤previous*2^jump) (back : previous≤query*2^jump) :
    let out := materialize height input ok
    ∃ band loc,clipped out i jump=some band ∧
      band.high.val-band.low.val≤4*jump+1 ∧ lookupNear out i jump query=some loc ∧
      loc.index=j ∧ loc.comparisons≤DyadicTable.bits (band.high.val-band.low.val)+2 := by
  intro out
  let lo := i-2*jump
  let hi := min (out.values.size-1) (i+2*jump+1)
  have sorted := build_sorted height input ok
  have even := build_octaves height input ok
  have up := rank_span sorted even jump forward
  have down := rank_span sorted even jump back
  rw [predecessor_rank height input ok left,predecessor_rank height input ok right] at up down
  have r : j+1<out.values.size := right.1
  have first : lo≤j := by dsimp [lo]; omega
  have last : j+1≤hi := by
    dsimp [hi]
    exact le_min (by omega) (by omega)
  have inside : hi<out.values.size := by
    dsimp [hi]
    exact (min_le_left _ _).trans_lt (by omega)
  have order : lo<hi := by omega
  let band : ReferenceGateWindows.Window out.values.size := ⟨⟨lo,order.trans inside⟩,⟨hi,inside⟩,order⟩
  have clip : clipped out i jump=some band := dite_eq_left ⟨order,inside⟩
  have comparison (a b : Nat) (ha : a<out.values.size) (hb : b<out.values.size) (le : a≤b) :
      out.value a≤out.value b := by
    rw [out.value_at ⟨a,ha⟩,out.value_at ⟨b,hb⟩]
    exact out.ascending ⟨a,ha⟩ ⟨b,hb⟩ le
  have covered : out.covers band query :=
    ⟨(comparison lo j (order.trans inside) (by omega) first).trans right.2.1,
      right.2.2.1.trans_le (comparison (j+1) hi r inside last)⟩
  obtain ⟨loc,found⟩ := ReferenceGateWindows.locate_exists out band query covered
  have spec := (ReferenceGateWindows.locate_spec out band query found).2.2.2
  have equal : loc.index=j := by
    apply le_antisymm
    · have insideLoc : loc.index+1<out.values.size := spec.1.1
      exact right.2.2.2 ⟨loc.index,(Nat.lt_succ_self _).trans insideLoc⟩ spec.1.2.1
    · exact spec.1.2.2.2 ⟨j,(Nat.lt_succ_self _).trans r⟩ right.2.1
  refine ⟨band,loc,clip,?_,?_,equal,spec.2⟩
  · change hi-lo≤4*jump+1
    have maximum : hi≤i+2*jump+1 := min_le_right _ _
    dsimp [lo]
    omega
  · rw [lookupNear,clip]
    exact found

theorem lookupNear_exists (height : Nat) (input : Vector (Option (Family ℝ≥0)) n)
    (ok : ValidInput height input) (jump : Nat) {previous query : ℝ≥0} {i : Nat}
    (left : ReferenceGateWindows.GlobalPred (materialize height input ok) i previous)
    (low : ∃ x∈(build height input).values,x≤query)
    (high : ∃ x∈(build height input).values,query<x)
    (forward : query≤previous*2^jump) (back : previous≤query*2^jump) :
    let out := materialize height input ok
    ∃ band loc,clipped out i jump=some band ∧ band.high.val-band.low.val≤4*jump+1 ∧
      lookupNear out i jump query=some loc ∧ ReferenceGateWindows.GlobalPred out loc.index query ∧
      loc.comparisons≤DyadicTable.bits (band.high.val-band.low.val)+2 := by
  intro out
  have pred := rank_predecessor height input ok query low high
  obtain ⟨band,loc,clip,width,found,index,comparisons⟩ :=
    lookupNear_exact height input ok jump left pred forward back
  exact ⟨band,loc,clip,width,found,index.symm ▸ pred,comparisons⟩

end

end UndirectedSSSP.NativeGatePriceIndex
