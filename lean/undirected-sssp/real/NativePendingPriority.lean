import NativePassiveDeltas

/-! A persistent pending tournament indexed by native tag positions.
Cached signed, adjusted keys prune scoped cut queries; the raw
retirement tournament separately orders released tickets by raw price. -/

namespace UndirectedSSSP.NativePendingPriority

open scoped NNReal
open NativeCuts (Clock Cut)
open NativePassiveDeltas (admitted)
open IndexedPassiveRetirement (Addressing TicketOrder Storage Cursor Tournament)

local instance : Clock ℝ := ProxyCalendar.realClock

variable {T : Type*}

abbrev Entry (T : Type*) := T × ℝ
abbrev Tree (T : Type*) := Tournament T ℝ

def choose (compare : DecidableLE ℝ) : Option (Entry T) → Option (Entry T) → Option (Entry T)
  | none, r => r
  | l, none => l
  | some l, some r => if @decide _ (compare l.2 r.2) then some l else some r

def join (compare : DecidableLE ℝ) (half : Nat) (left right : Tree T) : Tree T :=
  .node half (choose compare left.best right.best) left right

def build (compare : DecidableLE ℝ) (values : Nat → Option (Entry T)) (start : Nat) : Nat → Tree T
  | 0 => .leaf (values start)
  | h+1 => join compare (2^h) (build compare values start h) (build compare values (start+2^h) h)

def write (compare : DecidableLE ℝ) (index : Nat) (value : Option (Entry T)) : Tree T → Tree T
  | .leaf _ => .leaf value
  | .node half _ left right =>
    if index<half then join compare half (write compare index value left) right
    else join compare half left (write compare (index-half) value right)

inductive Fits (compare : DecidableLE ℝ) : (Nat → Option (Entry T)) → Nat → Tree T → Prop
  | leaf {values} : Fits compare values 0 (.leaf (values 0))
  | node {values h left right} : Fits compare values h left →
      Fits compare (fun i => values (i+2^h)) h right →
      Fits compare values (h+1) (join compare (2^h) left right)

theorem Fits.congr {compare : DecidableLE ℝ} {prior next : Nat → Option (Entry T)} {h : Nat} {tree : Tree T}
    (valid : Fits compare prior h tree) (same : ∀ i, i<2^h → prior i=next i) : Fits compare next h tree := by
  induction valid generalizing next with
  | leaf =>
    rw [same 0 (by decide)]
    exact .leaf
  | @node values h left right _ _ il ir =>
    have width : 2^(h+1)=2^h+2^h := by rw [pow_succ,Nat.mul_two]
    refine .node (il (fun i hi => same i ?_)) (ir (fun i hi => same (i+2^h) ?_))
    all_goals omega

theorem build_fits (compare : DecidableLE ℝ) (values : Nat → Option (Entry T)) (start h : Nat) :
    Fits compare (fun i => values (i+start)) h (build compare values start h) := by
  induction h generalizing start with
  | zero => simpa [build] using (Fits.leaf (compare := compare) (values := fun i => values (i+start)))
  | succ h ih =>
    apply Fits.node (ih start)
    apply (ih (start+2^h)).congr
    intro i _
    congr 1
    omega

theorem write_fits {compare : DecidableLE ℝ} {values : Nat → Option (Entry T)} {h : Nat} {tree : Tree T}
    (prior : Fits compare values h tree) (index : Nat) (inside : index<2^h) (value : Option (Entry T)) :
    Fits compare (fun i => if i=index then value else values i) h (write compare index value tree) := by
  induction prior generalizing index with
  | @leaf values =>
    obtain rfl : index=0 := by omega
    simpa only [write,ite_true] using
      (Fits.leaf (compare := compare) (values := fun i => if i=0 then value else values i))
  | @node values h left right vl vr il ir =>
    have width : 2^(h+1)=2^h+2^h := by rw [pow_succ,Nat.mul_two]
    by_cases first : index<2^h
    · simp only [join,write,ite_eq_left first]
      apply Fits.node (il index first)
      apply vr.congr
      intro j _
      have ne : j+2^h ≠ index := by omega
      simp only [ite_eq_right ne]
    · simp only [join,write,ite_eq_right first]
      apply Fits.node (vl.congr (fun j bound => ?_))
        ((ir (index-2^h) (by omega)).congr (fun j bound => ?_))
      · have ne : j ≠ index := by omega
        simp only [ite_eq_right ne]
      · have eq : j = index-2^h ↔ j+2^h = index := by omega
        simp only [eq]

def passes (compare : DecidableLE ℝ) (cut : Cut ℝ) : Option (Entry T) → Bool
  | none => false
  | some x => admitted compare cut x.2

private theorem passes_choose (compare : DecidableLE ℝ) (cut : Cut ℝ) (l r : Option (Entry T)) :
    passes compare cut (choose compare l r) = (passes compare cut l || passes compare cut r) := by
  cases l with
  | none => rfl
  | some x =>
    cases r with
    | none => simp [passes,choose]
    | some y =>
      apply Bool.eq_iff_iff.mpr
      simp only [choose,decide_eq_true_eq,Bool.or_eq_true,passes,NativePassiveDeltas.admitted_iff]
      by_cases first : x.2 ≤ y.2
      · rw [ite_eq_left first]
        simp only [NativePassiveDeltas.admitted_iff]
        exact ⟨Or.inl,fun h => h.elim id (cut.downward first)⟩
      · rw [ite_eq_right first]
        simp only [NativePassiveDeltas.admitted_iff]
        exact ⟨Or.inr,fun h => h.elim (cut.downward (le_of_not_ge first)) id⟩

theorem Fits.passes_iff {compare : DecidableLE ℝ} {values : Nat → Option (Entry T)} {h : Nat} {tree : Tree T}
    (ready : Fits compare values h tree) (cut : Cut ℝ) :
    passes compare cut tree.best = true ↔ ∃ i, i<2^h ∧ passes compare cut (values i)=true := by
  induction ready with
  | leaf =>
    constructor
    · intro h
      exact ⟨0,Nat.zero_lt_one,h⟩
    · rintro ⟨i,small,hit⟩
      obtain rfl : i=0 := by omega
      exact hit
  | @node values h left right _ _ il ir =>
    change passes compare cut (choose compare left.best right.best) = true ↔ _
    rw [passes_choose,Bool.or_eq_true,il,ir]
    have width : 2^(h+1)=2^h+2^h := by rw [pow_succ,Nat.mul_two]
    constructor
    · rintro (⟨i,hi,hit⟩ | ⟨i,hi,hit⟩)
      · exact ⟨i,by omega,hit⟩
      · exact ⟨i+2^h,by omega,hit⟩
    · rintro ⟨i,hi,hit⟩
      by_cases first : i<2^h
      · exact .inl ⟨i,first,hit⟩
      · exact .inr ⟨i-2^h,by omega,by simpa only [Nat.sub_add_cancel (by omega : 2^h≤i)] using hit⟩

structure Hits (T : Type*) where
  entries : List (Nat × Entry T)
  visited : Nat

/-- Inspect a cached key once per visited node. A whole subtree whose
minimum misses the admission cut cannot have a newly due receipt. -/
def query (compare : DecidableLE ℝ) (cut : Cut ℝ) (lo hi start : Nat) : Tree T → Hits T
  | .leaf value =>
    if lo≤start ∧ start<hi ∧ passes compare cut value=true then
      ⟨value.toList.map (start, ·),1⟩
    else ⟨[],1⟩
  | .node half key left right =>
    if hi≤start ∨ start+half+half≤lo ∨ passes compare cut key=false then ⟨[],1⟩
    else
      let earlier := query compare cut lo hi start left
      let later := query compare cut lo hi (start+half) right
      ⟨earlier.entries ++ later.entries,1+earlier.visited+later.visited⟩

theorem query_positions (compare : DecidableLE ℝ) (cut : Cut ℝ) (lo hi start : Nat) (tree : Tree T)
    (entry : Nat × Entry T) (seen : entry ∈ (query compare cut lo hi start tree).entries) :
    start ≤ entry.1 := by
  induction tree generalizing start with
  | leaf value =>
    unfold query at seen
    split at seen
    · obtain ⟨_,_,equal⟩ := List.mem_map.mp seen
      exact (congrArg Prod.fst equal) ▸ le_rfl
    · simp at seen
  | node half key left right il ir =>
    unfold query at seen
    split at seen
    · simp at seen
    · rcases List.mem_append.mp seen with first | later
      · exact il start first
      · exact (Nat.le_add_right _ _).trans (ir (start+half) later)

theorem query_exact {compare : DecidableLE ℝ} {values : Nat → Option (Entry T)} {h : Nat} {tree : Tree T}
    (valid : Fits compare values h tree) (cut : Cut ℝ) (lo hi start k : Nat) (entry : Entry T) :
    (start+k,entry) ∈ (query compare cut lo hi start tree).entries ↔
      k<2^h ∧ values k=some entry ∧ lo≤start+k ∧ start+k<hi ∧ cut.Admits entry.2 := by
  induction valid generalizing start k with
  | @leaf values =>
    by_cases atZero : k=0
    · subst k
      cases read : values 0 with
      | none => simp [query,passes]
      | some found =>
        by_cases accepts : lo≤start ∧ start<hi ∧ admitted compare cut found.2=true
        · have ok : lo≤start ∧ start<hi ∧ cut.Admits found.2 := by
            simpa only [NativePassiveDeltas.admitted_iff] using accepts
          by_cases same : found=entry
          · subst found
            simp [query,passes,accepts,ok.2.2]
          · simp [query,passes,accepts,same,Ne.symm same]
        · have no : ¬ (lo≤start ∧ start<hi ∧ cut.Admits found.2) := by
            simpa only [NativePassiveDeltas.admitted_iff] using accepts
          by_cases same : found=entry
          · subst found
            simp [query,passes,accepts,no]
          · simp [query,passes,accepts,same]
    · have invalid : ¬ k<2^0 := by omega
      simp only [invalid,false_and]
      unfold query
      split
      · cases values 0 <;> simp
        intro equ
        omega
      · simp
  | @node values h left right vl vr il ir =>
    have width : 2^(h+1)=2^h+2^h := by rw [pow_succ,Nat.mul_two]
    change (start+k,entry) ∈ (query compare cut lo hi start (Tournament.node (2^h)
      (choose compare left.best right.best) left right)).entries ↔ _
    by_cases blocked : hi≤start ∨ start+2^h+2^h≤lo ∨
      passes compare cut (choose compare left.best right.best)=false
    · simp only [query,ite_eq_left blocked,List.not_mem_nil,false_iff]
      rintro ⟨small,read,first,last,due⟩
      rcases blocked with early | far | hidden
      · omega
      · omega
      · have yes := ((Fits.node vl vr).passes_iff cut).mpr
          ⟨k,small,by simp [read,passes,(NativePassiveDeltas.admitted_iff compare _ _).mpr due]⟩
        change passes compare cut (choose compare left.best right.best)=true at yes
        simp [hidden] at yes
    · simp only [query,ite_eq_right blocked,List.mem_append]
      by_cases first : k<2^h
      · have absent : (start+k,entry) ∉ (query compare cut lo hi (start+2^h) right).entries := by
          intro found
          obtain ⟨j,eq⟩ : ∃ j, start+k = start+2^h+j := by
            -- Every hit has a nonnegative position at or after the start.
            have position := query_positions compare cut lo hi (start+2^h) right _ found
            exact ⟨start+k-(start+2^h),by omega⟩
          omega
        rw [or_iff_left absent,il]
        have full : k<2^(h+1) := by omega
        simp [first,full]
      · have absent : (start+k,entry) ∉ (query compare cut lo hi start left).entries :=
          fun seen => first ((il start k).mp seen).1
        rw [or_iff_right absent]
        have pos : start+k = start+2^h+(k-2^h) := by omega
        conv_lhs => rw [pos]
        rw [ir]
        have bound : k-2^h<2^h ↔ k<2^(h+1) := by omega
        have value : k-2^h+2^h=k := by omega
        simp only [bound,value,← pos]


private def crossing (boundary start span : Nat) : Nat :=
  if start<boundary ∧ boundary<start+span then 1 else 0

def boundaries (lo hi start span : Nat) : Nat :=
  crossing lo start span + crossing hi start span

private theorem crossing_split (b start width : Nat) :
    crossing b start width + crossing b (start+width) width ≤ crossing b start (width+width) := by
  unfold crossing
  split <;> split <;> split <;> omega

private theorem boundaries_split (lo hi start width : Nat) :
    boundaries lo hi start width + boundaries lo hi (start+width) width ≤ boundaries lo hi start (width+width) := by
  have lower := crossing_split lo start width
  have upper := crossing_split hi start width
  unfold boundaries
  omega

/-- Every queried boundary can cause work on one path per level. Every
interior branch that survives pruning has an admitted descendant. -/
theorem query_count {compare : DecidableLE ℝ} {values : Nat → Option (Entry T)} {h : Nat} {tree : Tree T}
    (valid : Fits compare values h tree) (cut : Cut ℝ) (lo hi start : Nat) :
    let out := query compare cut lo hi start tree
    out.visited ≤ 1+2*h*(out.entries.length + boundaries lo hi start (2^h)) := by
  induction valid generalizing start with
  | @leaf values =>
    simp only [query,Nat.mul_zero,zero_mul,Nat.add_zero]
    split <;> exact le_rfl
  | @node values h left right vl vr il ir =>
    let half := 2^h
    let early := query compare cut lo hi start left
    let later := query compare cut lo hi (start+half) right
    let number := early.entries.length+later.entries.length
    let sides := boundaries lo hi start (2^(h+1))
    have width : 2^(h+1)=half+half := by rw [pow_succ,Nat.mul_two]
    by_cases blocked : hi≤start ∨ start+half+half≤lo ∨
      passes compare cut (choose compare left.best right.best)=false
    · dsimp only [half] at blocked
      simp only [join,query,ite_eq_left blocked]
      exact Nat.le_add_right 1 _
    · have many : 0<number+sides := by
        by_cases edge : sides=0
        · have inside : lo≤start ∧ start+half+half≤hi := by
            have lower : ¬ (start<lo ∧ lo<start+(half+half)) := by
              intro h
              simp [sides,width,boundaries,crossing,h] at edge
            have upper : ¬ (start<hi ∧ hi<start+(half+half)) := by
              intro h
              simp [sides,width,boundaries,crossing,h] at edge
            have left : ¬ hi≤start := fun h => blocked (.inl h)
            have right : ¬ start+half+half≤lo := fun h => blocked (.inr (.inl h))
            omega
          have yes : passes compare cut (choose compare left.best right.best)=true :=
            Bool.eq_true_of_not_eq_false (fun h => blocked (.inr (.inr h)))
          obtain ⟨i,small,hit⟩ := ((Fits.node vl vr).passes_iff cut).mp yes
          cases read : values i with
          | none => simp [read,passes] at hit
          | some entry =>
            have due : cut.Admits entry.2 := by simpa [read,passes,NativePassiveDeltas.admitted_iff] using hit
            have found := (query_exact (Fits.node vl vr) cut lo hi start i entry).mpr
              ⟨small,read,by omega,by omega,due⟩
            have count := List.length_pos_of_mem found
            change 0 < (query compare cut lo hi start (join compare half left right)).entries.length at count
            simp only [join,query,ite_eq_right blocked,List.length_append] at count
            exact count.trans_le (Nat.le_add_right _ _)
        · omega
      have leftBudget : early.visited ≤
          1+2*h*(early.entries.length+boundaries lo hi start half) := il start
      have rightBudget : later.visited ≤
          1+2*h*(later.entries.length+boundaries lo hi (start+half) half) := ir (start+half)
      have sumEdges : (early.entries.length+boundaries lo hi start half) +
          (later.entries.length+boundaries lo hi (start+half) half) ≤ number+sides := by
        have edges := boundaries_split lo hi start half
        rw [← width] at edges
        dsimp [number,sides]
        omega
      have cost := Nat.mul_le_mul_left (2*h) sumEdges
      rw [Nat.mul_add] at cost
      have nextDepth : 2*(h+1)*(number+sides) = 2*h*(number+sides)+2*(number+sides) := by
        rw [show 2*(h+1)=2*h+2 from Nat.mul_succ _ _,Nat.add_mul]
      dsimp only [half] at blocked
      simp only [join,query,ite_eq_right blocked,List.length_append]
      change 1+early.visited+later.visited ≤ 1+2*(h+1)*(number+sides)
      rw [nextDepth]
      omega


section AddressIndex

/-- Store the static ticket positions, independently of the signed
adjusted keys that can change at every receipt. -/
def init (compare : DecidableLE ℝ) (order : TicketOrder T) (price : T → Option ℝ) : Tree T :=
  build compare (order.query price) 0 order.height

abbrev Valid (compare : DecidableLE ℝ) (order : TicketOrder T) (price : T → Option ℝ) (tree : Tree T) :=
  Fits compare (order.query price) order.height tree

theorem init_valid (compare : DecidableLE ℝ) (order : TicketOrder T) (price : T → Option ℝ) :
    Valid compare order price (init compare order price) :=
  (build_fits compare (order.query price) 0 order.height).congr (fun _ _ => rfl)

private theorem write_positions_fits {compare : DecidableLE ℝ} {values : Nat → Option (Entry T)}
    {h : Nat} {tree : Tree T} (valid : Fits compare values h tree)
    (positions : List Nat) (inside : ∀ i ∈ positions, i < 2^h) (value : Option (Entry T)) :
    Fits compare (fun i => if i ∈ positions then value else values i) h
      (positions.foldl (fun state i => write compare i value state) tree) := by
  induction positions generalizing values tree with
  | nil => simpa using valid
  | cons first rest ih =>
    apply (ih (write_fits valid first (inside _ (List.mem_cons_self ..)) value)
      (fun i found => inside i (List.mem_cons_of_mem _ found))).congr
    intro i _
    by_cases firstHit : i=first <;> by_cases restHit : i∈rest <;> simp [firstHit,restHit]

def refresh (compare : DecidableLE ℝ) (order : TicketOrder T) (price : T → Option ℝ) (item : T)
    (tree : Tree T) : Tree T :=
  let value := (price item).map (item, ·)
  (order.positions item).foldl (fun state i => write compare i value state) tree

private theorem refresh_valid (compare : DecidableLE ℝ) (order : TicketOrder T) (item : T)
    {old next : T → Option ℝ} {tree : Tree T} (valid : Valid compare order old tree)
    (same : ∀ t, t ≠ item → old t = next t) :
    Valid compare order next (refresh compare order next item tree) := by
  have fit (i : Nat) (found : i ∈ order.positions item) : i < 2^order.height :=
    (Array.getElem?_eq_some_iff.mp ((order.positions_exact item i).mp found)).1.trans order.fits
  apply (write_positions_fits valid (order.positions item) fit _).congr
  intro i _
  unfold TicketOrder.query
  by_cases here : i ∈ order.positions item
  · simp only [ite_eq_left here,(order.positions_exact item i).mp here,Option.bind_some]
  · rw [ite_eq_right here]
    cases found : order.entries[i]? with
    | none => rfl
    | some other =>
      have diff : other ≠ item := fun eq => here ((order.positions_exact item i).mpr (eq ▸ found))
      simp only [Option.bind_some,same other diff]

def rekey (compare : DecidableLE ℝ) (order : TicketOrder T) (price : T → Option ℝ)
    (changed : List T) (tree : Tree T) : Tree T :=
  changed.foldl (fun state item => refresh compare order price item state) tree

theorem rekey_valid (compare : DecidableLE ℝ) (order : TicketOrder T) (changed : List T)
    {old next : T → Option ℝ} {tree : Tree T} (valid : Valid compare order old tree)
    (same : ∀ t, t ∉ changed → old t = next t) :
    Valid compare order next (rekey compare order next changed tree) := by
  classical
  induction changed generalizing old tree with
  | nil =>
    have eq : old = next := funext (fun t => same t (by simp))
    exact eq ▸ valid
  | cons dest rest ih =>
    let mid := fun t => if t=dest then next t else old t
    have step := refresh_valid compare order dest (next := mid) valid (fun t different => by simp [mid,different])
    have equal : refresh compare order mid dest tree = refresh compare order next dest tree := by simp [refresh,mid]
    rw [equal] at step
    apply ih step
    intro t missing
    by_cases hit : t=dest
    · simp [mid,hit]
    · exact (ite_eq_right hit).trans (same t (fun h => (List.mem_cons.mp h).elim hit missing))

/-- Group the finite ticket order by its physical tag once at placement.
Rekeys thereafter use the original direct role-to-position buckets. -/
def tagOrder {n t : Nat} (addr : Addressing T n) (tag : T → Fin t) (tickets : List T) : TicketOrder T :=
  let buckets := BusinessIndex.bucketed (fun a => some (tag a)) tickets
  IndexedPassiveRetirement.ticketOrder addr ((List.finRange t).flatMap buckets.get)

theorem tagOrder_at {n t : Nat} (addr : Addressing T n) (tag : T → Fin t) (tickets : List T) :
    (tagOrder addr tag tickets).entries.toList =
      (List.finRange t).flatMap (fun j => tickets.filter (fun a => tag a==j)) := by
  simp only [tagOrder,IndexedPassiveRetirement.ticketOrder,List.toList_toArray]
  apply List.flatMap_congr
  intro j _
  rw [BusinessIndex.bucketed_at]
  apply List.filter_congr
  intro a _
  by_cases hit : tag a=j <;> simp [hit]

structure TaggedOrder (T : Type*) (t : Nat) where
  order : TicketOrder T
  offsets : Vector Nat (t+1)

private def offsets {t : Nat} (buckets : Vector (List T) t) : Vector Nat (t+1) :=
  ⟨((List.finRange t).scanl (fun pos j => pos+(buckets.get j).length) 0).toArray,
    by simp [List.length_scanl]⟩

private theorem fold_length {U : Type*} (items : List U) (bucket : U → List T) (start : Nat) :
    items.foldl (fun i a => i+(bucket a).length) start = start+(items.flatMap bucket).length := by
  induction items generalizing start with
  | nil => simp
  | cons a rest ih => simp [ih,Nat.add_assoc]

private theorem offsets_at {t : Nat} (buckets : Vector (List T) t) (j : Fin (t+1)) :
    (offsets buckets).get j = (((List.finRange t).take j.val).flatMap buckets.get).length := by
  let counts := (List.finRange t).scanl (fun pos j => pos+(buckets.get j).length) 0
  have inside : j.val<counts.length := by simp [counts,List.length_scanl]
  change counts[j.val] = _
  rw [List.getElem_scanl,fold_length,Nat.zero_add]

/-- Compile both the static role position table and the endpoints of each
tag's contiguous block from the same bucketed roster. -/
def compileTags {n t : Nat} (addr : Addressing T n) (tag : T → Fin t) (tickets : List T) : TaggedOrder T t :=
  let buckets := BusinessIndex.bucketed (fun a => some (tag a)) tickets
  ⟨IndexedPassiveRetirement.ticketOrder addr ((List.finRange t).flatMap buckets.get),offsets buckets⟩

theorem compileTags_order {n t : Nat} (addr : Addressing T n) (tag : T → Fin t) (tickets : List T) :
    (compileTags addr tag tickets).order = tagOrder addr tag tickets := rfl

theorem compileTags_offset {n t : Nat} (addr : Addressing T n) (tag : T → Fin t) (tickets : List T)
    (j : Fin (t+1)) :
    (compileTags addr tag tickets).offsets.get j =
      (((List.finRange t).take j.val).flatMap (fun i => tickets.filter (fun a => tag a==i))).length := by
  rw [show (compileTags addr tag tickets).offsets.get j = _ from offsets_at _ j]
  congr 1
  apply List.flatMap_congr
  intro i _
  rw [BusinessIndex.bucketed_at]
  apply List.filter_congr
  intro a _
  by_cases hit : tag a=i <;> simp [hit]

/-- A native tag interval becomes two direct offset reads. -/
def TaggedOrder.window {t : Nat} (table : TaggedOrder T t) (lo hi : Fin (t+1)) : Nat × Nat :=
  (table.offsets.get lo,table.offsets.get hi)

private theorem finRange_take_tag {t k : Nat} {tag : Fin t} (found : tag ∈ (List.finRange t).take k) :
    tag.val<k := by
  obtain ⟨i,atI⟩ := List.mem_iff_getElem?.mp found
  obtain ⟨within,_⟩ := List.getElem?_eq_some_iff.mp atI
  have low : i<k := within.trans_le (by simp [List.length_take])
  rw [List.getElem?_take_of_lt low] at atI
  obtain ⟨_,stored⟩ := List.getElem?_eq_some_iff.mp atI
  have same := congrArg Fin.val stored
  rw [List.getElem_finRange] at same
  change i=tag.val at same
  exact same ▸ low

private theorem finRange_drop_tag {t k : Nat} {tag : Fin t} (found : tag ∈ (List.finRange t).drop k) :
    k≤tag.val := by
  obtain ⟨i,atI⟩ := List.mem_iff_getElem?.mp found
  rw [List.getElem?_drop] at atI
  obtain ⟨_,stored⟩ := List.getElem?_eq_some_iff.mp atI
  have same := congrArg Fin.val stored
  rw [List.getElem_finRange] at same
  change k+i=tag.val at same
  exact same ▸ Nat.le_add_right _ _

private theorem mem_physical_tag {t : Nat} (tag : T → Fin t) (tickets : List T)
    (indices : List (Fin t)) (x : T)
    (found : x ∈ indices.flatMap (fun j => tickets.filter (fun a => tag a==j))) :
    tag x ∈ indices := by
  obtain ⟨j,member,accepted⟩ := List.mem_flatMap.mp found
  have key := (List.mem_filter.mp accepted).2
  have same : tag x=j := eq_of_beq key
  exact same.symm ▸ member

theorem compileTags_prefix {n t : Nat} (addr : Addressing T n) (tag : T → Fin t) (tickets : List T)
    (j : Fin (t+1)) (k : Nat) (x : T)
    (atRank : (compileTags addr tag tickets).order.entries[k]?=some x) :
    k < (compileTags addr tag tickets).offsets.get j ↔ (tag x).val < j.val := by
  let bucket := fun i : Fin t => tickets.filter (fun a => tag a==i)
  let early := ((List.finRange t).take j.val).flatMap bucket
  let later := ((List.finRange t).drop j.val).flatMap bucket
  have prefixBound : (compileTags addr tag tickets).offsets.get j = early.length :=
    compileTags_offset addr tag tickets j
  rw [← Array.getElem?_toList,compileTags_order,tagOrder_at] at atRank
  have chunks : early++later = (List.finRange t).flatMap bucket := by
    rw [show early++later = _ from List.flatMap_append.symm,List.take_append_drop]
  rw [← chunks] at atRank
  rw [prefixBound]
  by_cases lower : k < early.length
  · have stored := (List.getElem?_append_left lower).symm.trans atRank
    have member := mem_physical_tag tag tickets _ x (List.mem_iff_getElem?.mpr ⟨k,stored⟩)
    have range := finRange_take_tag member
    simp [lower,range]
  · have stored := (List.getElem?_append_right (Nat.le_of_not_lt lower)).symm.trans atRank
    have member := mem_physical_tag tag tickets _ x (List.mem_iff_getElem?.mpr ⟨_,stored⟩)
    have range := finRange_drop_tag member
    exact ⟨fun bad => (lower bad).elim,fun bad => (Nat.not_lt_of_ge range bad).elim⟩

theorem compileTags_window {n t : Nat} (addr : Addressing T n) (tag : T → Fin t) (tickets : List T)
    (lo hi : Fin (t+1)) (k : Nat) (x : T)
    (atRank : (compileTags addr tag tickets).order.entries[k]?=some x) :
    let bounds := (compileTags addr tag tickets).window lo hi
    bounds.1≤k ∧ k<bounds.2 ↔ lo.val≤(tag x).val ∧ (tag x).val<hi.val := by
  change (compileTags addr tag tickets).offsets.get lo ≤ k ∧
    k<(compileTags addr tag tickets).offsets.get hi ↔ _
  rw [← Nat.not_lt,compileTags_prefix addr tag tickets lo k x atRank,
    compileTags_prefix addr tag tickets hi k x atRank,Nat.not_lt]

theorem compileTags_has {n t : Nat} (addr : Addressing T n) (tag : T → Fin t) (tickets : List T)
    (x : T) (listed : x ∈ tickets) : ∃ k : Nat, (compileTags addr tag tickets).order.entries[k]?=some x := by
  simp only [← Array.getElem?_toList,compileTags_order,tagOrder_at,← List.mem_iff_getElem?]
  exact List.mem_flatMap.mpr ⟨tag x,List.mem_finRange _,List.mem_filter.mpr ⟨listed,beq_self_eq_true _⟩⟩

theorem due_at {compare : DecidableLE ℝ} {order : TicketOrder T} {price : T → Option ℝ} {tree : Tree T}
    (valid : Valid compare order price tree) (cut : Cut ℝ) (lo hi k : Nat) (a : T) (p : ℝ) :
    (k,(a,p)) ∈ (query compare cut lo hi 0 tree).entries ↔
      lo≤k ∧ k<hi ∧ order.entries[k]?=some a ∧ price a=some p ∧ cut.Admits p := by
  simpa only [Nat.zero_add] using (show (0+k,(a,p)) ∈ (query compare cut lo hi 0 tree).entries ↔ _ from by
    rw [query_exact valid]
    simp only [Nat.zero_add]
    unfold TicketOrder.query
    constructor
    · rintro ⟨_,atSlot,low,high,admitted⟩
      cases found : order.entries[k]? with
      | none => simp [found] at atSlot
      | some x =>
        cases read : price x with
        | none => simp [found,read] at atSlot
        | some key =>
          simp only [found,Option.bind_some,read,Option.map_some,Option.some.injEq,Prod.mk.injEq] at atSlot
          obtain ⟨rfl,rfl⟩ := atSlot
          exact ⟨low,high,rfl,read,admitted⟩
    · rintro ⟨low,high,found,read,admitted⟩
      have within := (Array.getElem?_eq_some_iff.mp found).1.trans order.fits
      exact ⟨within,by simp [found,read],low,high,admitted⟩)

end AddressIndex

section RetirementTrace

open Hardening (Length)

variable {n : Nat} {D : Type*} [Length D] [DecidableLE D]
variable (addr : Addressing T n) (order : TicketOrder T)
variable (admit : T → D → Prop) [∀ t z, Decidable (admit t z)]

structure Retirements (T D : Type*) (n : Nat) where
  cursor : Cursor T D n
  touched : List T

private def retireRows (price : D) : List (T × D) → Retirements T D n → Retirements T D n
  | [],state => state
  | (dest,weight)::rest,state =>
    retireRows price rest ⟨Cursor.offer addr order admit state.cursor dest (price+weight),dest::state.touched⟩

private def retire (rows : T → List (T × D)) (state : Retirements T D n) (ticket : T) (value : D) :
    Retirements T D n :=
  retireRows addr order admit value (rows ticket)
    ⟨Cursor.finish addr order admit state.cursor ticket value,ticket::state.touched⟩

/-- Record the actual retired ticket and the receiving addresses while
performing the existing raw queue updates and outgoing row relaxations. -/
def runTracked (rows : T → List (T × D)) : Nat → Retirements T D n → Retirements T D n
  | 0,state => state
  | fuel+1,state =>
    match state.cursor.tournament.best with
    | none => state
    | some (ticket,price) => runTracked rows fuel (retire addr order admit rows state ticket price)

private theorem retireRows_exact (price : D) (rows : List (T × D)) (state : Retirements T D n) :
    (retireRows addr order admit price rows state).cursor = Cursor.relax addr order admit price rows state.cursor := by
  induction rows generalizing state with
  | nil => rfl
  | cons row rest ih =>
    rcases row with ⟨dest,weight⟩
    exact ih _

theorem runTracked_exact (rows : T → List (T × D)) (fuel : Nat) (state : Retirements T D n) :
    (runTracked addr order admit rows fuel state).cursor = Cursor.run addr order admit rows fuel state.cursor := by
  induction fuel generalizing state with
  | zero => rfl
  | succ fuel ih =>
    cases seen : state.cursor.tournament.best with
    | none => simp only [runTracked,Cursor.run,seen]
    | some choice =>
      rcases choice with ⟨ticket,value⟩
      simp only [runTracked,Cursor.run,seen,ih,retire,retireRows_exact,Cursor.retire]

private theorem offer_unchanged (state : Cursor T D n) (dest x : T) (price : D) (away : x≠dest) :
    let next := Cursor.offer addr order admit state dest price
    (next.store.view addr).raw x = (state.store.view addr).raw x ∧
      (next.store.view addr).done x = (state.store.view addr).done x := by
  have diff : (addr.slot dest).val ≠ (addr.slot x).val := fun eq => away (addr.slot_injective (Fin.ext eq.symm))
  exact ⟨Vector.getElem_set_ne (addr.slot dest).isLt (addr.slot x).isLt diff,rfl⟩

private theorem finish_unchanged (state : Cursor T D n) (dest x : T) (price : D) (away : x≠dest) :
    let next := Cursor.finish addr order admit state dest price
    (next.store.view addr).raw x = (state.store.view addr).raw x ∧
      (next.store.view addr).done x = (state.store.view addr).done x := by
  have diff : (addr.slot dest).val ≠ (addr.slot x).val := fun eq => away (addr.slot_injective (Fin.ext eq.symm))
  exact ⟨rfl,Vector.getElem_set_ne (addr.slot dest).isLt (addr.slot x).isLt diff⟩

def Outside (before next : Retirements T D n) : Prop :=
  ∀ x, x ∉ next.touched → x ∉ before.touched ∧
    (next.cursor.store.view addr).raw x = (before.cursor.store.view addr).raw x ∧
    (next.cursor.store.view addr).done x = (before.cursor.store.view addr).done x

omit [Length D] [DecidableLE D] in
private theorem Outside.refl (state : Retirements T D n) : Outside addr state state := fun _ away => ⟨away,rfl,rfl⟩

omit [Length D] [DecidableLE D] in
private theorem Outside.trans {a b c : Retirements T D n} (first : Outside addr a b) (last : Outside addr b c) :
    Outside addr a c := by
  intro x untouched
  obtain ⟨mid,raw,done⟩ := last x untouched
  obtain ⟨early,rawOld,doneOld⟩ := first x mid
  exact ⟨early,raw.trans rawOld,done.trans doneOld⟩

private theorem retireRows_outside (price : D) (rows : List (T × D)) (state : Retirements T D n) :
    Outside addr state (retireRows addr order admit price rows state) := by
  induction rows generalizing state with
  | nil => exact Outside.refl addr state
  | cons row rest ih =>
    rcases row with ⟨dest,weight⟩
    let middle : Retirements T D n :=
      ⟨Cursor.offer addr order admit state.cursor dest (price+weight),dest::state.touched⟩
    have first : Outside addr state middle := by
      intro x absent
      have ne : x≠dest := fun same => absent (List.mem_cons.mpr (.inl same))
      exact ⟨fun h => absent (List.mem_cons_of_mem _ h),offer_unchanged addr order admit state.cursor _ _ _ ne⟩
    exact Outside.trans addr first (ih middle)

private theorem retire_outside (rows : T → List (T × D)) (state : Retirements T D n) (ticket : T) (price : D) :
    Outside addr state (retire addr order admit rows state ticket price) := by
  let middle : Retirements T D n :=
    ⟨Cursor.finish addr order admit state.cursor ticket price,ticket::state.touched⟩
  have first : Outside addr state middle := by
    intro x absent
    have ne : x≠ticket := fun same => absent (List.mem_cons.mpr (.inl same))
    exact ⟨fun h => absent (List.mem_cons_of_mem _ h),finish_unchanged addr order admit state.cursor _ _ _ ne⟩
  exact Outside.trans addr first (retireRows_outside addr order admit price (rows ticket) middle)

theorem runTracked_untouched (rows : T → List (T × D)) (fuel : Nat) (state : Retirements T D n) :
    Outside addr state (runTracked addr order admit rows fuel state) := by
  induction fuel generalizing state with
  | zero => exact Outside.refl addr state
  | succ fuel ih =>
    cases seen : state.cursor.tournament.best with
    | none => simpa only [runTracked,seen] using Outside.refl addr state
    | some choice =>
      rcases choice with ⟨ticket,value⟩
      simp only [runTracked,seen]
      exact Outside.trans addr (retire_outside addr order admit rows state ticket value) (ih _)

end RetirementTrace


section NativeRekey

open ClosedPhysicalRoot (Ports)
open NativePassiveDeltas (Delivery)

variable {A : Type*} {n : Nat}

/-- Store only live raw prices waiting on their own root's cut.
The pending key is signed and need not equal the raw settlement key. -/
def pendingPrice (compare : DecidableLE ℝ) (ports : Ports A T) (cuts : A → Cut ℝ)
    (bank : RawRetirement.Bank T ℝ≥0) (t : T) : Option ℝ :=
  match bank.done t, bank.raw t with
  | none,some z =>
    let adjusted := ports.adjust t z
    if ports.ticketRoot t = ports.root ∧ admitted compare (cuts (ports.ticket t)) adjusted = false
      then some adjusted else none
  | _,_ => none

/-- Apply sparse repricing from literal committed receipt destinations to
a pending tournament. No other address is visited. -/
theorem rekey_delivery (compare : DecidableLE ℝ) (ports : Ports A T) (cuts : A → Cut ℝ)
    (addr : Addressing T n) (order : TicketOrder T)
    {initial delivered : Delivery T n} {reference : PhysicalBusiness.Body T × List ScalarExecution.Proposal}
    (sent : Delivery.Step addr initial delivered reference) {tree : Tree T}
    (valid : Valid compare order (pendingPrice compare ports cuts initial.physical.1.bank) tree) :
    let next := pendingPrice compare ports cuts (delivered.storage.view addr)
    Valid compare order next (rekey compare order next delivered.receipts tree) := by
  apply rekey_valid compare order _ valid
  intro t unaffected
  rw [show delivered.storage.view addr = delivered.physical.1.bank from sent.valid]
  simp only [pendingPrice,sent.done,sent.raw t unaffected]

/-- Apply sparse repricing from the actual raw retirement trace, which
contains every ticket retired and every outgoing raw receiver. -/
theorem rekey_retirements (compare : DecidableLE ℝ) (ports : Ports A T) (cuts : A → Cut ℝ)
    (addr : Addressing T n) (order rawOrder : TicketOrder T)
    (admit : T → ℝ≥0 → Prop) [∀ t z, Decidable (admit t z)] [DecidableLE ℝ≥0]
    (rows : T → List (T × ℝ≥0)) (fuel : Nat) (state : Retirements T ℝ≥0 n) {tree : Tree T}
    (valid : Valid compare order (pendingPrice compare ports cuts (state.cursor.store.view addr)) tree) :
    let results := runTracked addr rawOrder admit rows fuel state
    let next := pendingPrice compare ports cuts (results.cursor.store.view addr)
    Valid compare order next (rekey compare order next results.touched tree) := by
  apply rekey_valid compare order _ valid
  intro t unaffected
  obtain ⟨_,raw,done⟩ := (runTracked_untouched addr rawOrder admit rows fuel state) t unaffected
  simp only [pendingPrice,raw,done]

end NativeRekey


section ScopedAdvance

open NativePassiveDeltas (Delivery)
open ClosedPhysicalRoot (Ports)
open ProxyCalendar (Fire)

variable {A : Type*} {n : Nat}

private theorem pending_some (compare : DecidableLE ℝ) (ports : Ports A T) (cuts : A → Cut ℝ)
    (bank : RawRetirement.Bank T ℝ≥0) (t : T) (key : ℝ) :
    pendingPrice compare ports cuts bank t = some key ↔
      ∃ z, bank.done t = none ∧ bank.raw t = some z ∧ ports.ticketRoot t = ports.root ∧
        ¬ (cuts (ports.ticket t)).Admits (ports.adjust t z) ∧ ports.adjust t z = key := by
  have misses (z : ℝ≥0) :
      admitted compare (cuts (ports.ticket t)) (ports.adjust t z) = false ↔
        ¬ (cuts (ports.ticket t)).Admits (ports.adjust t z) := by
    rw [Bool.eq_false_iff]
    exact not_congr (NativePassiveDeltas.admitted_iff compare _ _)
  cases done : bank.done t <;> cases raw : bank.raw t
  all_goals simp [pendingPrice,done,raw,misses,and_assoc]

/-- A scoped operation assigns the same real tagged cut across one
contiguous block in the flattened placement. All other roles keep their
cuts. The proof records exact installation before dynamic writes. -/
structure Scope (ports : Ports A T) (order : TicketOrder T) (oldCuts newCuts : A → Cut ℝ)
    (cut : Cut ℝ) (lo hi : Nat) : Prop where
  inside : ∀ k x, lo≤k → k<hi → order.entries[k]? = some x →
    (ports.ticketRoot x = ports.root) → newCuts (ports.ticket x) = cut
  covers : ∀ x, ports.ticketRoot x = ports.root → oldCuts (ports.ticket x) ≠ newCuts (ports.ticket x) →
    ∃ k, lo≤k ∧ k<hi ∧ order.entries[k]? = some x
  monotone : ∀ t, (oldCuts t).Included (newCuts t)

/-- Bind an actual native tag range to the corresponding constant-cut
scope of the flattened pending tournament. -/
theorem compileScope {t : Nat} (addr : Addressing T n) (tag : T → Fin t) (tickets : List T)
    (ports : Ports A T) (oldCuts newCuts : A → Cut ℝ) (cut : Cut ℝ) (lo hi : Fin (t+1))
    (present : ∀ x, ports.ticketRoot x = ports.root → x ∈ tickets)
    (uniform : ∀ x, ports.ticketRoot x = ports.root → lo.val≤(tag x).val → (tag x).val<hi.val →
      newCuts (ports.ticket x) = cut)
    (unmoved : ∀ x, ports.ticketRoot x = ports.root → ¬ (lo.val≤(tag x).val ∧ (tag x).val<hi.val) →
      oldCuts (ports.ticket x) = newCuts (ports.ticket x))
    (monotone : ∀ a, (oldCuts a).Included (newCuts a)) :
    let placement := compileTags addr tag tickets
    let range := placement.window lo hi
    Scope ports placement.order oldCuts newCuts cut range.1 range.2 := by
  refine ⟨?_,?_,monotone⟩
  · intro k x low high read home
    obtain ⟨earlier,later⟩ := (compileTags_window addr tag tickets lo hi k x read).mp ⟨low,high⟩
    exact uniform x home earlier later
  · intro x home different
    obtain ⟨k,read⟩ := compileTags_has addr tag tickets x (present x home)
    have own : lo.val≤(tag x).val ∧ (tag x).val<hi.val := by
      by_contra away
      exact different (unmoved x home away)
    obtain ⟨low,high⟩ := (compileTags_window addr tag tickets lo hi k x read).mpr own
    exact ⟨k,low,high,read⟩

def released (compare : DecidableLE ℝ) (cut : Cut ℝ) (lo hi : Nat) (tree : Tree T) : List T :=
  (query compare cut lo hi 0 tree).entries.map (fun e => e.2.1)

theorem released_exact (compare : DecidableLE ℝ) {ports : Ports A T} {order : TicketOrder T}
    {oldCuts newCuts : A → Cut ℝ} {cut : Cut ℝ} {lo hi : Nat} {tree : Tree T}
    {bank : RawRetirement.Bank T ℝ≥0}
    (valid : Valid compare order (pendingPrice compare ports oldCuts bank) tree)
    (scope : Scope ports order oldCuts newCuts cut lo hi) (t : T) :
    t ∈ released compare cut lo hi tree ↔
      ∃ z, bank.done t = none ∧ bank.raw t = some z ∧ ports.ticketRoot t = ports.root ∧
        ¬ (oldCuts (ports.ticket t)).Admits (ports.adjust t z) ∧
        (newCuts (ports.ticket t)).Admits (ports.adjust t z) := by
  constructor
  · intro seen
    obtain ⟨⟨k,⟨x,p⟩⟩,member,rfl⟩ := List.mem_map.mp seen
    obtain ⟨low,high,spot,price,due⟩ := (due_at valid cut lo hi k x p).mp member
    obtain ⟨z,live,raw,home,old,rfl⟩ := (pending_some compare ports oldCuts bank x p).mp price
    rw [← scope.inside k x low high spot home] at due
    exact ⟨z,live,raw,home,old,due⟩
  · rintro ⟨z,live,raw,home,old,due⟩
    have different : oldCuts (ports.ticket t) ≠ newCuts (ports.ticket t) := fun eq => old (eq.symm ▸ due)
    obtain ⟨k,low,high,spot⟩ := scope.covers t home different
    let p := ports.adjust t z
    have price := (pending_some compare ports oldCuts bank t p).mpr ⟨z,live,raw,home,old,rfl⟩
    have now : cut.Admits p := scope.inside k t low high spot home ▸ due
    have selected := (due_at valid cut lo hi k t p).mpr ⟨low,high,spot,price,now⟩
    exact List.mem_map.mpr ⟨_,selected,rfl⟩

private theorem admission_stays {ports : Ports A T} {order : TicketOrder T}
    {oldCuts newCuts : A → Cut ℝ} {cut : Cut ℝ} {lo hi : Nat} {tree : Tree T}
    {bank : RawRetirement.Bank T ℝ≥0}
    (compare : DecidableLE ℝ) (valid : Valid compare order (pendingPrice compare ports oldCuts bank) tree)
    (scope : Scope ports order oldCuts newCuts cut lo hi) (t : T) (z : ℝ≥0)
    (home : ports.ticketRoot t = ports.root) (live : bank.done t = none) (raw : bank.raw t = some z)
    (untouched : t ∉ released compare cut lo hi tree) :
    (oldCuts (ports.ticket t)).Admits (ports.adjust t z) ↔ (newCuts (ports.ticket t)).Admits (ports.adjust t z) := by
  refine ⟨fun was => scope.monotone _ was,?_⟩
  intro now
  by_contra was
  exact untouched ((released_exact compare valid scope t).mpr ⟨z,live,raw,home,was,now⟩)

theorem pending_unchanged (compare : DecidableLE ℝ) {ports : Ports A T} {order : TicketOrder T}
    {oldCuts newCuts : A → Cut ℝ} {cut : Cut ℝ} {lo hi : Nat} {tree : Tree T}
    {bank : RawRetirement.Bank T ℝ≥0}
    (valid : Valid compare order (pendingPrice compare ports oldCuts bank) tree)
    (scope : Scope ports order oldCuts newCuts cut lo hi) (t : T)
    (untouched : t ∉ released compare cut lo hi tree) :
    pendingPrice compare ports oldCuts bank t = pendingPrice compare ports newCuts bank t := by
  unfold pendingPrice
  cases done : bank.done t <;> cases raw : bank.raw t
  all_goals simp
  rename_i z
  by_cases home : ports.ticketRoot t = ports.root
  · have equivalent := admission_stays compare valid scope t z home done raw untouched
    have same : admitted compare (oldCuts (ports.ticket t)) (ports.adjust t z) =
        admitted compare (newCuts (ports.ticket t)) (ports.adjust t z) := by
      apply Bool.eq_iff_iff.mpr
      simpa only [NativePassiveDeltas.admitted_iff] using equivalent
    rw [same]
  · simp [home]

private theorem gate_unchanged (compare : DecidableLE ℝ) {ports : Ports A T} {order : TicketOrder T}
    {oldCuts newCuts : A → Cut ℝ} {cut : Cut ℝ} {lo hi : Nat} {tree : Tree T}
    {bank : RawRetirement.Bank T ℝ≥0}
    (valid : Valid compare order (pendingPrice compare ports oldCuts bank) tree)
    (scope : Scope ports order oldCuts newCuts cut lo hi) (oldFire newFire : Fire) (t : T)
    (outside : t ∉ released compare cut lo hi tree) :
    RawRetirement.eligible bank (RawRetirement.InCut ⟨[],ClosedPhysicalRoot.gate ports oldCuts oldFire⟩) t =
    RawRetirement.eligible bank (RawRetirement.InCut ⟨[],ClosedPhysicalRoot.gate ports newCuts newFire⟩) t := by
  unfold RawRetirement.eligible
  cases done : bank.done t <;> cases raw : bank.raw t
  all_goals simp only
  rename_i z
  have same :
      RawRetirement.InCut ⟨[],ClosedPhysicalRoot.gate ports oldCuts oldFire⟩ t z ↔
      RawRetirement.InCut ⟨[],ClosedPhysicalRoot.gate ports newCuts newFire⟩ t z := by
    unfold RawRetirement.InCut ClosedPhysicalRoot.gate
    simp only [decide_eq_true_eq]
    by_cases home : ports.ticketRoot t = ports.root
    · have due := admission_stays compare valid scope t z home done raw outside
      simp only [home,lt_self_iff_false,false_or,true_and]
      exact due
    · simp [home]
  by_cases yes : RawRetirement.InCut ⟨[],ClosedPhysicalRoot.gate ports oldCuts oldFire⟩ t z
  · simp [yes,same.mp yes]
  · have no : ¬ RawRetirement.InCut ⟨[],ClosedPhysicalRoot.gate ports newCuts newFire⟩ t z :=
      fun later => yes (same.mpr later)
    simp [yes,no]

structure Dual (T : Type*) (n : Nat) where
  raw : Cursor T ℝ≥0 n
  pending : Tree T

/-- Query the adjusted tournament once for the newly admitted list.
Move precisely those addresses between the two priority views. -/
noncomputable def advanceScope (compare : DecidableLE ℝ) (addr : Addressing T n)
    (rawOrder pendingOrder : TicketOrder T) (ports : Ports A T) (newCuts : A → Cut ℝ)
    (cut : Cut ℝ) (lo hi : Nat) (fire : Fire) (state : Dual T n) : Dual T n :=
  let moved := released compare cut lo hi state.pending
  let price := pendingPrice compare ports newCuts (state.raw.store.view addr)
  ⟨Cursor.reseed addr rawOrder (RawRetirement.InCut ⟨[],ClosedPhysicalRoot.gate ports newCuts fire⟩)
    state.raw state.raw.store moved,
    rekey compare pendingOrder price moved state.pending⟩

theorem advanceScope_valid (compare : DecidableLE ℝ) (addr : Addressing T n)
    (rawOrder pendingOrder : TicketOrder T) (ports : Ports A T) (oldCuts newCuts : A → Cut ℝ)
    (cut : Cut ℝ) (lo hi : Nat) (oldFire newFire : Fire) (state : Dual T n)
    (scope : Scope ports pendingOrder oldCuts newCuts cut lo hi)
    (rawValid : state.raw.Valid addr rawOrder (RawRetirement.InCut ⟨[],ClosedPhysicalRoot.gate ports oldCuts oldFire⟩))
    (pendingValid : Valid compare pendingOrder (pendingPrice compare ports oldCuts (state.raw.store.view addr))
      state.pending) :
    let next := advanceScope compare addr rawOrder pendingOrder ports newCuts cut lo hi newFire state
    next.raw.Valid addr rawOrder (RawRetirement.InCut ⟨[],ClosedPhysicalRoot.gate ports newCuts newFire⟩) ∧
      Valid compare pendingOrder (pendingPrice compare ports newCuts (state.raw.store.view addr)) next.pending := by
  refine ⟨?_,?_⟩
  · apply Cursor.reseed_valid addr rawOrder _ _ rawValid
    exact gate_unchanged compare pendingValid scope oldFire newFire
  · exact rekey_valid compare pendingOrder _ pendingValid (pending_unchanged compare pendingValid scope)

/-- Both tournaments represent the same finite physical bank under the
current native gate. -/
def Dual.Good (compare : DecidableLE ℝ) (addr : Addressing T n) (rawOrder pendingOrder : TicketOrder T)
    (ports : Ports A T) (cuts : A → Cut ℝ) (fire : Fire) (state : Dual T n) : Prop :=
  state.raw.Valid addr rawOrder (RawRetirement.InCut ⟨[],ClosedPhysicalRoot.gate ports cuts fire⟩) ∧
    Valid compare pendingOrder (pendingPrice compare ports cuts (state.raw.store.view addr)) state.pending

noncomputable def Dual.initial (compare : DecidableLE ℝ) (addr : Addressing T n)
    (rawOrder pendingOrder : TicketOrder T) (ports : Ports A T) (cuts : A → Cut ℝ) (fire : Fire)
    (store : Storage n ℝ≥0) : Dual T n :=
  ⟨Cursor.init addr rawOrder (RawRetirement.InCut ⟨[],ClosedPhysicalRoot.gate ports cuts fire⟩) store,
    init compare pendingOrder (pendingPrice compare ports cuts (store.view addr))⟩

theorem Dual.initial_good (compare : DecidableLE ℝ) (addr : Addressing T n)
    (rawOrder pendingOrder : TicketOrder T) (ports : Ports A T) (cuts : A → Cut ℝ) (fire : Fire)
    (store : Storage n ℝ≥0) :
    (Dual.initial compare addr rawOrder pendingOrder ports cuts fire store).Good
      compare addr rawOrder pendingOrder ports cuts fire :=
  ⟨Cursor.init_valid addr rawOrder _ store,init_valid compare pendingOrder _⟩

/-- Settle the current raw queue, retaining a compiled pending index.
Every raw write is processed once by retirement; its receiving address
then refreshes only its indexed adjusted-key positions. -/
noncomputable def Dual.settle (compare : DecidableLE ℝ) (addr : Addressing T n)
    (rawOrder pendingOrder : TicketOrder T) (ports : Ports A T) (cuts : A → Cut ℝ) (fire : Fire)
    (rows : T → List (T × ℝ≥0)) (fuel : Nat) (state : Dual T n) : Dual T n :=
  let result := runTracked addr rawOrder (RawRetirement.InCut ⟨[],ClosedPhysicalRoot.gate ports cuts fire⟩)
    rows fuel ⟨state.raw,[]⟩
  let pending := pendingPrice compare ports cuts (result.cursor.store.view addr)
  ⟨result.cursor,rekey compare pendingOrder pending result.touched state.pending⟩

theorem Dual.settle_exact [DecidableEq T] (compare : DecidableLE ℝ) (addr : Addressing T n)
    (rawOrder pendingOrder : TicketOrder T) (ports : Ports A T) (cuts : A → Cut ℝ) (fire : Fire)
    (rows : T → List (T × ℝ≥0)) (fuel : Nat) (state : Dual T n)
    (good : state.Good compare addr rawOrder pendingOrder ports cuts fire) :
    let result := state.settle compare addr rawOrder pendingOrder ports cuts fire rows fuel
    result.raw.store.view addr =
      RawRetirement.run (RawRetirement.InCut ⟨[],ClosedPhysicalRoot.gate ports cuts fire⟩)
        rows rawOrder.entries.toList fuel (state.raw.store.view addr) ∧
      result.Good compare addr rawOrder pendingOrder ports cuts fire := by
  let admit := RawRetirement.InCut ⟨[],ClosedPhysicalRoot.gate ports cuts fire⟩
  have physical := Cursor.run_exact addr rawOrder admit rows fuel state.raw good.1
  have same := runTracked_exact addr rawOrder admit rows fuel ⟨state.raw,[]⟩
  have priority := rekey_retirements compare ports cuts addr pendingOrder rawOrder admit rows fuel
    ⟨state.raw,[]⟩ good.2
  refine ⟨?_,?_,priority⟩
  · exact (congrArg (fun c : Cursor T ℝ≥0 n => c.store.view addr) same).trans physical.1
  · change (runTracked addr rawOrder admit rows fuel ⟨state.raw,[]⟩).cursor.Valid addr rawOrder admit
    rw [same]
    exact physical.2

/-- Update both existing tournaments from one physical delivery. Its
certified receipt footprint supplies the only point refreshes. -/
noncomputable def Dual.receive (compare : DecidableLE ℝ) (addr : Addressing T n)
    (rawOrder pendingOrder : TicketOrder T) (ports : Ports A T) (cuts : A → Cut ℝ) (fire : Fire)
    (state : Dual T n) (delivered : Delivery T n) : Dual T n :=
  ⟨Cursor.reseed addr rawOrder (RawRetirement.InCut ⟨[],ClosedPhysicalRoot.gate ports cuts fire⟩)
    state.raw delivered.storage delivered.receipts,
    rekey compare pendingOrder (pendingPrice compare ports cuts (delivered.storage.view addr))
      delivered.receipts state.pending⟩

theorem Dual.receive_good (compare : DecidableLE ℝ) (addr : Addressing T n)
    (rawOrder pendingOrder : TicketOrder T) (ports : Ports A T) (cuts : A → Cut ℝ) (fire : Fire)
    (state : Dual T n) {initial delivered : Delivery T n}
    {reference : PhysicalBusiness.Body T × List ScalarExecution.Proposal}
    (sent : Delivery.Step addr initial delivered reference)
    (priorBank : state.raw.store.view addr = initial.physical.1.bank)
    (good : state.Good compare addr rawOrder pendingOrder ports cuts fire) :
    (state.receive compare addr rawOrder pendingOrder ports cuts fire delivered).Good
      compare addr rawOrder pendingOrder ports cuts fire := by
  constructor
  · apply Cursor.reseed_valid addr rawOrder _ _ good.1
    intro t untouched
    rw [priorBank,show delivered.storage.view addr = delivered.physical.1.bank from sent.valid]
    simp only [RawRetirement.eligible,sent.done,sent.raw t untouched]
  · have old : Valid compare pendingOrder (pendingPrice compare ports cuts initial.physical.1.bank) state.pending := by
      rw [← priorBank]
      exact good.2
    exact rekey_delivery compare ports cuts addr pendingOrder sent old

end ScopedAdvance

end UndirectedSSSP.NativePendingPriority
