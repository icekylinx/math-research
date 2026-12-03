import HandledPrim

/-! Direct indexed control for one truncated Prim growth. The cached heap
minimum selects exactly the same numbered dart as the certified cut scan.
The visited and earlier-growth tests read one bit per target. -/

namespace UndirectedSSSP.HandledPrimGrowth

open TruncatedPrim (Site Dart Graph Rows eligible Represents read head tail price extract Finish)
open HandledPrim (State Agrees)

variable {n m : Nat} {W : Type*} [LinearOrder W]

def peek (s : State n m W) : Option (Dart m) := s.queue.minimum.bind (read s.darts)

omit [LinearOrder W] in
theorem cut_key_injective {g : Graph n m W} {cut : Finset (Site n)} {a b : Dart m}
    (ha : eligible g cut a) (hb : eligible g cut b) (eq : price g a = price g b) : a = b := by
  have idEq : a.1 = b.1 := g.unique eq
  obtain ⟨i,p⟩ := a
  obtain ⟨j,q⟩ := b
  change i=j at idEq
  subst j
  cases p <;> cases q
  · rfl
  · exact False.elim (hb.2 ha.1)
  · exact False.elim (hb.2 ha.1)
  · rfl

/-- The array minimum and the cached heap minimum agree, including the
original orientation. No heap consolidation premise is needed for a peek. -/
theorem peek_eq {g : Graph n m W} {s : State n m W} {cut : Finset (Site n)}
    (agree : Agrees g s) (rep : Represents g (eligible g cut) s.darts) :
    peek s = extract g s.darts := by
  have lo := agree.minimum
  cases index : s.queue.minimum with
  | none =>
    rw [index] at lo
    cases prior : extract g s.darts with
    | none => simp [peek,index]
    | some p =>
      have chosen := (TruncatedPrim.extract_minimum g cut s.darts rep p prior).1
      obtain ⟨q,stored,_⟩ := rep.cheapest p chosen
      have empty := lo (head g p)
      rw [agree.keys,stored] at empty
      contradiction
  | some v =>
    rw [index] at lo
    obtain ⟨k,atV,least⟩ := lo
    rw [agree.keys v] at atV
    obtain ⟨p,hp,hk⟩ := Option.mem_map.mp atV
    change read s.darts v = some p at hp
    have hcut := (rep.origin v p hp).1
    have minCut : ∀ d, eligible g cut d → price g p ≤ price g d := by
      intro d valid
      obtain ⟨q,atQ,bound⟩ := rep.cheapest d valid
      rw [hk]
      apply (least (head g d) (price g q) ?_).trans bound
      rw [agree.keys,atQ]
      rfl
    have select : peek s = some p := by simp [peek,index,hp]
    cases scan : extract g s.darts with
    | none =>
      exact False.elim (TruncatedPrim.exhausted_cut g cut s.darts rep scan p hcut)
    | some q =>
      obtain ⟨qcut,minimum⟩ := TruncatedPrim.extract_minimum g cut s.darts rep q scan
      rw [select, cut_key_injective hcut qcut (le_antisymm (minCut q qcut) (minimum p hcut))]

def put (bits : Vector Bool n) (x : Fin n) : Vector Bool n := bits.set x.val true x.isLt

def scan (g : Graph n m W) (rows : Rows g) (visited : Vector Bool n)
    (state : State n m W) (v : Site n) : State n m W × Nat :=
  HandledPrim.feed g state ((rows.row v).filter fun d => !(visited.get (head g d)))

theorem scan_matches (g : Graph n m W) (rows : Rows g) (visited : Vector Bool n)
    (state : State n m W) (v : Site n) (current : Finset (Site n))
    (bits : ∀ x, visited.get x = true ↔ x ∈ insert v current) :
    scan g rows visited state v = HandledPrim.scan g rows current state v := by
  unfold scan HandledPrim.scan
  congr 1
  apply List.filter_congr
  intro d _
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true',decide_eq_true_eq,← bits]
  exact Bool.eq_false_iff

theorem put_matches (visited : Vector Bool n) (current : Finset (Site n))
    (bits : ∀ x, visited.get x = true ↔ x ∈ current) (v x : Site n) :
    (put visited v).get x = true ↔ x ∈ insert v current := by
  by_cases same : x = v
  · subst x
    have hit : (put visited v).get v = true := Vector.getElem_set_self v.isLt
    simp [hit]
  · have miss : (put visited v).get x = visited.get x :=
      Vector.getElem_set_ne v.isLt x.isLt (fun eq => same (Fin.ext eq.symm))
    simp [miss,bits,same]

structure Step (n m : Nat) (W : Type*) where
  dart : Dart m
  visited : Vector Bool n
  state : State n m W
  cuts : Nat

def step (g : Graph n m W) (rows : Rows g) (capacity : Nat)
    (visited : Vector Bool n) (state : State n m W) : Option (Step n m W) := do
  let (dart,next) ← HandledPrim.pull state capacity
  let x := head g dart
  let now := put visited x
  let (frontier,cost) := scan g rows now next x
  return ⟨dart,now,frontier,cost⟩

structure Growth (n m : Nat) (W : Type*) where
  visited : Vector Bool n
  state : State n m W
  kept : List (Fin m)
  stop : Option (Finish n)
  rawRows : Nat
  cuts : Nat

/-- A paid attachment reads the original edge from the cached minimum.
It stops before modifying the heap, which can then be cleared via its
touched handles. A fresh target is extracted and scanned exactly once. -/
def advance (g : Graph n m W) (rows : Rows g) (prior : Vector Bool n) (B capacity : Nat) :
    Nat → Vector Bool n → State n m W → List (Fin m) → Nat → Nat → Growth n m W
  | 0, visited, state, kept, raw, cuts => ⟨visited,state,kept,none,raw,cuts⟩
  | fuel+1, visited, state, kept, raw, cuts =>
    if B < state.count then ⟨visited,state,kept,some .overflow,raw,cuts⟩
    else match peek state with
    | none => ⟨visited,state,kept,some .exhausted,raw,cuts⟩
    | some d =>
      let target := head g d
      if prior.get target then ⟨visited,state,d.1::kept,some (.attached target),raw,cuts⟩
      else match step g rows capacity visited state with
      | none => ⟨visited,state,kept,none,raw,cuts⟩
      | some next =>
        advance g rows prior B capacity fuel next.visited next.state (next.dart.1::kept)
          (raw+(rows.row (head g next.dart)).length) (cuts+next.cuts)

theorem pull_matches_peek {g : Graph n m W} {cut : Finset (Site n)} {state : State n m W}
    (capacity : Nat) (h : Agrees g state) (rep : Represents g (eligible g cut) state.darts)
    (ready : HandledPrim.Ready state) :
    (HandledPrim.pull state capacity).map Prod.fst = peek state := by
  rw [peek_eq h rep]
  cases pulled : HandledPrim.pull state capacity with
  | none =>
    cases prior : extract g state.darts with
    | none => rfl
    | some x =>
      have found := (TruncatedPrim.extract_minimum g cut state.darts rep x prior).1
      exact False.elim (HandledPrim.pull_empty (eligible g cut) capacity h rep ready pulled x found)
  | some out =>
    obtain ⟨d,next⟩ := out
    obtain ⟨certificate,_,_⟩ := HandledPrim.pull_cut cut capacity h rep ready d next pulled
    cases prior : extract g state.darts with
    | none =>
      exact False.elim (TruncatedPrim.exhausted_cut g cut state.darts rep prior d certificate.chosen)
    | some x =>
      obtain ⟨inside,minimal⟩ := TruncatedPrim.extract_minimum g cut state.darts rep x prior
      exact congrArg some (cut_key_injective certificate.chosen inside
        (le_antisymm (certificate.minimum x inside) (minimal d certificate.chosen)))

theorem step_spec {g : Graph n m W} (rows : Rows g) (capacity : Nat) {state : State n m W}
    {visited : Vector Bool n} {current : Finset (Site n)}
    (bits : ∀ x, visited.get x = true ↔ x ∈ current)
    (agree : Agrees g state) (frontier : Represents g (eligible g current) state.darts)
    (ready : HandledPrim.Ready state) {dart : Dart m} (cached : peek state = some dart) :
    ∃ next, step g rows capacity visited state = some next ∧ next.dart = dart ∧
      (∀ x, next.visited.get x = true ↔ x ∈ insert (head g dart) current) ∧
      Agrees g next.state ∧
      Represents g (eligible g (insert (head g dart) current)) next.state.darts ∧
      TruncatedPrim.CutWitness g dart.1 := by
  have matchDart := (pull_matches_peek capacity agree frontier ready).trans cached
  cases answer : HandledPrim.pull state capacity with
  | none => simp [answer] at matchDart
  | some pair =>
    obtain ⟨d,s⟩ := pair
    rw [answer] at matchDart
    have hit : d = dart := Option.some.inj matchDart
    subst d
    let now := put visited (head g dart)
    let result := scan g rows now s (head g dart)
    have diagram := scan_matches g rows now s (head g dart) current (put_matches visited current bits _)
    have got := HandledPrim.pull_cut current capacity agree frontier ready dart s answer
    have work := HandledPrim.scan_after_pull rows current frontier got.1
    refine ⟨⟨dart,now,result.1,result.2⟩,?_,rfl,put_matches visited current bits _,?_,?_,got.2.1⟩
    · simp [step,answer,now,result]
    · exact congrArg Prod.fst diagram ▸ work.1
    · exact congrArg Prod.fst diagram ▸ work.2

end UndirectedSSSP.HandledPrimGrowth
