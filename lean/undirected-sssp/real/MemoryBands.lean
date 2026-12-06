import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! Body-local memory bands. A gap starts a new occupied segment at an
actual radius. The pass uses comparison and doubling, with no search across
empty scales. -/

namespace UndirectedSSSP.MemoryBands

structure Band (R : Type u) where
  bottom : R
  index : Nat
  segment : Nat
  deriving Repr, DecidableEq

structure Entry (V : Type v) (R : Type u) where
  site : V
  radius : R
  band : Band R
  deriving Repr, DecidableEq

variable {R : Type u} {V : Type v}

def twice [Add R] (r : R) : R := r+r

/-- Return the current or next occupied band and whether a new slot opened. -/
def place [LT R] [DecidableLT R] [Add R] (current : Band R) (radius : R) :
    Band R × Bool :=
  let next := twice current.bottom
  if radius < next then (current,false)
  else if radius < twice next then (⟨next,current.index+1,current.segment⟩,true)
  else (⟨radius,current.index+1,current.segment+1⟩,true)

structure Result (V : Type v) (R : Type u) where
  assigned : List (Entry V R)
  opened : List (Band R)

def sweep [LT R] [DecidableLT R] [Add R] : Band R → List (V × R) → Result V R
  | _, [] => ⟨[],[]⟩
  | current, (v,r)::xs =>
    let next := place current r
    let rest := sweep next.1 xs
    ⟨⟨v,r,next.1⟩ :: rest.assigned,
      if next.2 then next.1 :: rest.opened else rest.opened⟩

/-- The first nonempty band uses the first actual radius as its origin. -/
def build [LT R] [DecidableLT R] [Add R] : List (V × R) → Result V R
  | [] => ⟨[],[]⟩
  | (v,r)::xs =>
    let first : Band R := ⟨r,0,0⟩
    let rest := sweep first xs
    ⟨⟨v,r,first⟩ :: rest.assigned,first :: rest.opened⟩

theorem sweep_records [LT R] [DecidableLT R] [Add R] (current : Band R) (xs : List (V × R)) :
    (sweep current xs).assigned.map (fun r => (r.site,r.radius)) = xs ∧
    (sweep current xs).opened.length ≤ xs.length := by
  induction xs generalizing current with
  | nil => simp [sweep]
  | cons row xs ih =>
    obtain ⟨v,r⟩ := row
    obtain ⟨rows,count⟩ := ih (place current r).1
    simp only [sweep,List.map_cons,rows,List.length_cons,true_and]
    split <;> (try simp only [List.length_cons]) <;> omega

theorem build_records [LT R] [DecidableLT R] [Add R] (xs : List (V × R)) :
    (build xs).assigned.map (fun r => (r.site,r.radius)) = xs ∧
    (build xs).opened.length ≤ xs.length := by
  cases xs with
  | nil => simp [build]
  | cons row xs =>
    obtain ⟨v,r⟩ := row
    obtain ⟨rows,count⟩ := sweep_records (⟨r,0,0⟩ : Band R) xs
    simp [build,rows,count]

variable [DecidableLT ℝ]

/-- Consecutive occupied bands increase the index by one. Within a segment
the next band is a doubling. A new segment skips at least two old bands. -/
def Follows (p q : Band ℝ) : Prop :=
  q.index = p.index+1 ∧
    ((q.segment = p.segment ∧ q.bottom = twice p.bottom) ∨
      (q.segment = p.segment+1 ∧ twice (twice p.bottom) ≤ q.bottom))

theorem place_bounds (p : Band ℝ) (r : ℝ) (positive : 0 < p.bottom) (ordered : p.bottom ≤ r) :
    let q := place p r
    0 < q.1.bottom ∧ q.1.bottom ≤ r ∧ r < twice q.1.bottom ∧
      (q.2 = false → q.1 = p) ∧ (q.2 = true → Follows p q.1) := by
  by_cases stay : r < twice p.bottom
  · simp [place,stay,positive,ordered]
  · have later : twice p.bottom ≤ r := le_of_not_gt stay
    by_cases step : r < twice (twice p.bottom)
    · have above : 0 < twice p.bottom := by unfold twice; linarith
      simp [place,stay,step,above,later,Follows]
    · have above : 0 < r := positive.trans_le ordered
      have enough : r < twice r := by unfold twice; linarith
      simp [place,stay,step,above,enough,Follows,le_of_not_gt step]

def Contains (e : Entry V ℝ) : Prop :=
  0 < e.band.bottom ∧ e.band.bottom ≤ e.radius ∧ e.radius < twice e.band.bottom

theorem sweep_bounds (p : Band ℝ) (xs : List (V × ℝ))
    (positive : 0 < p.bottom) (first : ∀ r ∈ xs, p.bottom ≤ r.2)
    (sorted : xs.Pairwise (fun x y => x.2 ≤ y.2)) :
    (∀ r ∈ (sweep p xs).assigned, Contains r) ∧
      List.IsChain Follows (p :: (sweep p xs).opened) := by
  induction xs generalizing p with
  | nil =>
    simp [sweep]
  | cons item tail ih =>
    obtain ⟨v,r⟩ := item
    let q := place p r
    obtain ⟨pos,low,up,same,follows⟩ := place_bounds p r positive (first _ List.mem_cons_self)
    have ordered := List.pairwise_cons.mp sorted
    have next (z : V × ℝ) (hz : z ∈ tail) : q.1.bottom ≤ z.2 :=
      low.trans (ordered.1 z hz)
    obtain ⟨records,chain⟩ := ih q.1 pos next ordered.2
    constructor
    · intro e he
      change e ∈ ⟨v,r,q.1⟩ :: (sweep q.1 tail).assigned at he
      rcases List.mem_cons.mp he with rfl | later
      · exact ⟨pos,low,up⟩
      · exact records e later
    · change List.IsChain Follows (p :: (if q.2 then q.1 :: (sweep q.1 tail).opened
          else (sweep q.1 tail).opened))
      cases h : q.2
      · simp only [Bool.false_eq_true,ite_false]
        exact (same h) ▸ chain
      · simp only [ite_true]
        exact List.isChain_cons_cons.mpr ⟨follows h,chain⟩

theorem build_bounds (xs : List (V × ℝ)) (positive : ∀ r ∈ xs, 0 < r.2)
    (sorted : xs.Pairwise (fun x y => x.2 ≤ y.2)) :
    (∀ r ∈ (build xs).assigned, Contains r) ∧ List.IsChain Follows (build xs).opened := by
  cases xs with
  | nil => simp [build]
  | cons item tail =>
    obtain ⟨v,r⟩ := item
    let p : Band ℝ := ⟨r,0,0⟩
    have pos : 0 < r := positive _ List.mem_cons_self
    have order := List.pairwise_cons.mp sorted
    obtain ⟨rows,chain⟩ := sweep_bounds p tail pos order.1 order.2
    refine ⟨?_,chain⟩
    intro e he
    change e ∈ ⟨v,r,p⟩ :: (sweep p tail).assigned at he
    rcases List.mem_cons.mp he with rfl | later
    · exact ⟨pos,le_rfl,by change r < r+r; linarith⟩
    · exact rows e later

/-- A native memory or the very next occupied band in its own segment
satisfies the paper's half-bottom and double-bottom radius bounds. -/
theorem memory_window {e : Entry V ℝ} {memory : Band ℝ} (inside : Contains e)
    (allowed : memory = e.band ∨ (Follows e.band memory ∧ memory.segment = e.band.segment)) :
    memory.bottom / 2 ≤ e.radius ∧ e.radius < twice memory.bottom := by
  obtain ⟨pos,low,up⟩ := inside
  rcases allowed with rfl | ⟨⟨_,doubling | jump⟩,same⟩
  · exact ⟨by linarith,up⟩
  · rw [doubling.2]
    unfold twice at *
    constructor <;> linarith
  · omega

/-- Every vertex gets its native slot and, if it exists in the same
segment, the following slot. The array lookup never scans a segment. -/
def choices (opened : Array (Band R)) (e : Entry V R) : List (Band R) :=
  e.band :: (((opened[e.band.index+1]?).filter fun b => b.segment == e.band.segment).toList)

def compile [LT R] [DecidableLT R] [Add R] (sites : List (V × R)) :
    List (Entry V R × List (Band R)) :=
  let state := build sites
  let opened := state.opened.toArray
  state.assigned.map fun e => (e,choices opened e)

omit [DecidableLT ℝ] in
theorem choice_count (opened : Array (Band R)) (e : Entry V R) :
    (choices opened e).length ≤ 2 := by
  cases next : opened[e.band.index+1]? <;>
    simp [choices,next,Option.filter]

private theorem assigned_band (p : Band ℝ) (xs : List (V × ℝ)) (e : Entry V ℝ)
    (mem : e ∈ (sweep p xs).assigned) : e.band ∈ p :: (sweep p xs).opened := by
  induction xs generalizing p with
  | nil => simp [sweep] at mem
  | cons row tail ih =>
    obtain ⟨v,r⟩ := row
    let q := place p r
    change e ∈ ⟨v,r,q.1⟩ :: (sweep q.1 tail).assigned at mem
    have before : e.band ∈ q.1 :: (sweep q.1 tail).opened := by
      rcases List.mem_cons.mp mem with rfl | later
      · exact List.mem_cons_self
      · exact ih q.1 later
    change e.band ∈ p :: (if q.2 then q.1 :: (sweep q.1 tail).opened
      else (sweep q.1 tail).opened)
    cases fresh : q.2
    · have same : q.1 = p := by
        by_cases keep : r < twice p.bottom
        · simp [q,place,keep]
        · by_cases later : r < twice (twice p.bottom) <;>
            simp [q,place,keep,later] at fresh
      simpa [same] using before
    · simpa using List.mem_cons_of_mem p before

omit [DecidableLT ℝ] in
private theorem chain_index (p : Band ℝ) (tail : List (Band ℝ))
    (chain : List.IsChain Follows (p :: tail)) (i : Nat) (inRange : i < (p :: tail).length) :
    ((p :: tail)[i]'inRange).index = p.index + i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have step := (List.isChain_iff_getElem.mp chain i inRange).1
    exact step.trans (by rw [ih (by omega)]; omega)

private theorem assigned_index (xs : List (V × ℝ)) (positive : ∀ r ∈ xs, 0 < r.2)
    (sorted : xs.Pairwise (fun x y => x.2 ≤ y.2)) (e : Entry V ℝ)
    (mem : e ∈ (build xs).assigned) : (build xs).opened[e.band.index]? = some e.band := by
  have chain := (build_bounds xs positive sorted).2
  cases xs with
  | nil => simp [build] at mem
  | cons first rest =>
    obtain ⟨v,r⟩ := first
    let p : Band ℝ := ⟨r,0,0⟩
    change e ∈ ⟨v,r,p⟩ :: (sweep p rest).assigned at mem
    change List.IsChain Follows (p :: (sweep p rest).opened) at chain
    have member : e.band ∈ p :: (sweep p rest).opened := by
      rcases List.mem_cons.mp mem with rfl | next
      · exact List.mem_cons_self
      · exact assigned_band p rest e next
    obtain ⟨i,bound,hit⟩ := List.mem_iff_getElem.mp member
    have index := chain_index p _ chain i bound
    rw [hit] at index
    have eq : e.band.index = i := by simpa [p] using index
    rw [eq]
    exact List.getElem?_eq_some_iff.mpr ⟨bound,hit⟩

theorem compiled_window (xs : List (V × ℝ)) (positive : ∀ r ∈ xs, 0 < r.2)
    (sorted : xs.Pairwise (fun x y => x.2 ≤ y.2)) {e : Entry V ℝ} {bands : List (Band ℝ)}
    (member : (e,bands) ∈ compile xs) :
    e.band ∈ bands ∧ bands.length ≤ 2 ∧ ∀ b ∈ bands, b.bottom / 2 ≤ e.radius ∧ e.radius < twice b.bottom := by
  obtain ⟨r,present,assigned⟩ := List.mem_map.mp member
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj assigned
  refine ⟨List.mem_cons_self,choice_count _ _,?_⟩
  intro b hb
  have bounds := (build_bounds xs positive sorted).1 r present
  rcases List.mem_cons.mp hb with same | additional
  · exact memory_window bounds (.inl same)
  · rw [Option.mem_toList,Option.filter_eq_some_iff,List.getElem?_toArray,beq_iff_eq] at additional
    have here := assigned_index xs positive sorted r present
    have yes := (build_bounds xs positive sorted).2
    obtain ⟨bound,atNext⟩ := List.getElem?_eq_some_iff.mp additional.1
    obtain ⟨_,atHere⟩ := List.getElem?_eq_some_iff.mp here
    have step := List.isChain_iff_getElem.mp yes r.band.index bound
    rw [atHere,atNext] at step
    exact memory_window bounds (.inr ⟨step,additional.2⟩)

omit [DecidableLT ℝ] in
theorem compile_slots [LT R] [DecidableLT R] [Add R] (sites : List (V × R)) :
    ((compile sites).map (fun e => e.2.length)).sum ≤ 2*sites.length := by
  let state := build sites
  unfold compile
  rw [List.map_map]
  have cardinality : state.assigned.length = sites.length := by
    have records := congrArg List.length (build_records sites).1
    simpa using records
  change (state.assigned.map (fun e => (choices state.opened.toArray e).length)).sum ≤ _
  rw [← cardinality]
  generalize state.assigned = entries
  induction entries with
  | nil => simp
  | cons e tail ih =>
    have this := choice_count state.opened.toArray e
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

/-- Use this rule in forward order for passive memory and in reverse order
for active memory. A long edge, a segment change, or a drop of at least
two bands resets to the destination's native band. -/
def advance (old native : Band R) (long : Bool) : Band R :=
  if long || old.segment != native.segment || decide (native.index+1 < old.index) then native
  else if native.index < old.index then old else native

omit [DecidableLT ℝ] in
theorem advance_shape (old native : Band R) (long : Bool) :
    advance old native long = native ∨
      (advance old native long = old ∧ old.index = native.index+1 ∧ old.segment = native.segment) := by
  unfold advance
  by_cases change : long || old.segment != native.segment || decide (native.index+1 < old.index)
  · rw [ite_eq_left change]
    exact .inl rfl
  · rw [ite_eq_right change]
    by_cases later : native.index < old.index
    · have stay : old.segment = native.segment ∧ old.index ≤ native.index+1 := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at change
        have same : old.segment = native.segment := by
          by_contra unequal
          exact change.1.2 (by simp [unequal])
        exact ⟨same,change.2⟩
      rw [ite_eq_left later]
      exact .inr ⟨rfl,by omega,stay.1⟩
    · rw [ite_eq_right later]
      exact .inl rfl

theorem advance_window {old dest : Entry V ℝ} {site : Band ℝ} (oldSlots destSlots : List (Band ℝ))
    {xs : List (V × ℝ)} (positive : ∀ r ∈ xs, 0 < r.2)
    (sorted : xs.Pairwise (fun x y => x.2 ≤ y.2))
    (oldEntry : (old,oldSlots) ∈ compile xs) (newEntry : (dest,destSlots) ∈ compile xs)
    {long : Bool} (available : site ∈ oldSlots) :
    advance site dest.band long ∈ destSlots ∧
      (advance site dest.band long).bottom / 2 ≤ dest.radius ∧
      dest.radius < twice (advance site dest.band long).bottom := by
  have oldForm : site = old.band ∨ (build xs).opened[old.band.index+1]? = some site := by
    obtain ⟨r,seen,yes⟩ := List.mem_map.mp oldEntry
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj yes
    rcases List.mem_cons.mp available with same | successor
    · exact .inl same
    · exact .inr (by
        simpa only [List.getElem?_toArray] using
          (Option.filter_eq_some_iff.mp (Option.mem_toList.mp successor)).1)
  have inTable : (build xs).opened[site.index]? = some site := by
    rcases oldForm with same | later
    · obtain ⟨r,seen,yes⟩ := List.mem_map.mp oldEntry
      have equal : r = old := congrArg Prod.fst yes
      rw [same,← equal]
      exact assigned_index xs positive sorted r seen
    · have inList : site ∈ (build xs).opened := List.mem_of_getElem? later
      have chain := (build_bounds xs positive sorted).2
      cases xs with
      | nil => simp [build] at inList
      | cons head tail =>
        obtain ⟨v,r⟩ := head
        let p : Band ℝ := ⟨r,0,0⟩
        change List.IsChain Follows (p :: (sweep p tail).opened) at chain
        change site ∈ p :: (sweep p tail).opened at inList
        obtain ⟨i,bound,hit⟩ := List.mem_iff_getElem.mp inList
        have index := chain_index p _ chain i bound
        rw [hit] at index
        rw [show site.index = i from by simpa [p] using index]
        exact List.getElem?_eq_some_iff.mpr ⟨bound,hit⟩
  have spec := compiled_window xs positive sorted newEntry
  have hit : advance site dest.band long ∈ destSlots := by
    rcases advance_shape site dest.band long with native | ⟨old,index,segment⟩
    · rw [native]
      exact spec.1
    · rw [old]
      obtain ⟨r,seen,yes⟩ := List.mem_map.mp newEntry
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj yes
      apply List.mem_cons_of_mem
      rw [Option.mem_toList,Option.filter_eq_some_iff,List.getElem?_toArray,← index]
      exact ⟨inTable,by simp [segment]⟩
  exact ⟨hit,spec.2.2 _ hit⟩

end UndirectedSSSP.MemoryBands
