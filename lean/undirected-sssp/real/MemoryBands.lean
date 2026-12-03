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

end UndirectedSSSP.MemoryBands
