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
  sites : List (Site n)
  stop : Option (Finish n)
  rawRows : Nat
  cuts : Nat

/-- A paid attachment reads the original edge from the cached minimum.
It stops before modifying the heap, which can then be cleared via its
touched handles. A fresh target is extracted and scanned exactly once. -/
def advance (g : Graph n m W) (rows : Rows g) (prior : Vector Bool n) (B capacity : Nat) :
    Nat → Vector Bool n → State n m W → List (Fin m) → List (Site n) → Nat → Nat → Growth n m W
  | 0, visited, state, kept, sites, raw, cuts => ⟨visited,state,kept,sites,none,raw,cuts⟩
  | fuel+1, visited, state, kept, sites, raw, cuts =>
    if B < state.count then ⟨visited,state,kept,sites,some .overflow,raw,cuts⟩
    else match peek state with
    | none => ⟨visited,state,kept,sites,some .exhausted,raw,cuts⟩
    | some d =>
      let target := head g d
      if prior.get target then ⟨visited,state,d.1::kept,sites,some (.attached target),raw,cuts⟩
      else match step g rows capacity visited state with
      | none => ⟨visited,state,kept,sites,none,raw,cuts⟩
      | some next =>
        advance g rows prior B capacity fuel next.visited next.state (next.dart.1::kept) (head g next.dart::sites)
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

/-- Structural heap properties to preserve through the live growth. The
frontier, visited bits and cut facts are proved independently below. -/
structure QueueInvariant (g : Graph n m W) (rows : Rows g) (capacity : Nat) where
  held : State n m W → Prop
  ready : ∀ s, held s → HandledPrim.Ready s
  feed : ∀ s ds, held s → Agrees g s → held (HandledPrim.feed g s ds).1
  next : ∀ {visited s result}, held s → Agrees g s → step g rows capacity visited s = some result → held result.state

def Certified (g : Graph n m W) (earlier : Finset (Site n)) (B : Nat) (seed : Site n)
    (capacity : Nat) {rows : Rows g} (invariant : QueueInvariant g rows capacity)
    (actual : Growth n m W) : Prop :=
  ∃ result : TruncatedPrim.Growth g earlier B seed,
    actual.stop = some result.stop ∧ actual.kept = result.kept ∧
    actual.state.darts = result.final ∧ actual.rawRows = result.charges.scans ∧
    actual.sites = result.charges.vertices ∧
    (∀ v, actual.visited.get v = true ↔ v ∈ result.members) ∧
    invariant.held actual.state ∧ Agrees g actual.state

/-- The native loop certifies each original-ID edge and its stopping case.
The proof uses only the heap's structural transition invariant beyond
the ordinary input-row and cut conditions. -/
theorem advance_certified (g : Graph n m W) (rows : Rows g) (prior : Vector Bool n)
    (earlier : Finset (Site n)) (priorBits : ∀ v, prior.get v = true ↔ v ∈ earlier)
    (B capacity : Nat) (invariant : QueueInvariant g rows capacity) (seed : Site n)
    (fuel : Nat) (visited : Vector Bool n) (state : State n m W) (kept : List (Fin m))
    (current : Finset (Site n)) (bits : ∀ v, visited.get v = true ↔ v ∈ current)
    (held : invariant.held state) (agree : Agrees g state)
    (frontier : Represents g (eligible g current) state.darts)
    (started : seed ∈ current) (apart : Disjoint current earlier)
    (safe : ∀ i ∈ kept, g.edge i ∈ Kruskal.forest (TruncatedPrim.input g))
    (joined : ∀ v ∈ current, TruncatedPrim.Walk g kept seed v)
    (filled : kept.length+1 ≤ current.card) (charge : TruncatedPrim.Charges g B current kept)
    (enough : n-current.card+1 ≤ fuel) (cuts : Nat) :
    Certified g earlier B seed capacity invariant (advance g rows prior B capacity fuel visited state kept charge.vertices charge.scans cuts) := by
  induction fuel generalizing visited state kept current cuts with
  | zero => omega
  | succ fuel ih =>
    by_cases over : B < state.count
    · let result : TruncatedPrim.Growth g earlier B seed :=
        ⟨current,kept,state.darts,.overflow,started,apart,frontier,safe,joined,
          by omega,charge,agree.count ▸ over⟩
      refine ⟨result,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> simp [advance,over,result,bits,held,agree]
    · have best := peek_eq agree frontier
      cases atDart : peek state with
      | none =>
        have empty := TruncatedPrim.exhausted_cut g current state.darts frontier (best.symm.trans atDart)
        let result : TruncatedPrim.Growth g earlier B seed :=
          ⟨current,kept,state.darts,.exhausted,started,apart,frontier,safe,joined,by omega,charge,empty⟩
        refine ⟨result,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> simp [advance,over,atDart,result,bits,held,agree]
      | some dart =>
        let x := head g dart
        have correct := TruncatedPrim.extract_minimum g current state.darts frontier dart (best.symm.trans atDart)
        have witness : TruncatedPrim.CutWitness g dart.1 := ⟨current,dart,rfl,correct⟩
        let pulled := TruncatedPrim.recordPull g charge state.count dart.1 (Nat.le_of_not_gt over) witness
        have keptSafe (i : Fin m) (hi : i ∈ dart.1::kept) : g.edge i ∈ Kruskal.forest (TruncatedPrim.input g) := by
          rcases List.mem_cons.mp hi with rfl | member
          · exact TruncatedPrim.safe_minimum g current dart correct.1 correct.2
          · exact safe i member
        have stays (v : Site n) (hv : v ∈ current) : TruncatedPrim.Walk g (dart.1::kept) seed v :=
          TruncatedPrim.widen (List.subset_cons_self _ _) (joined v hv)
        have atX : TruncatedPrim.Walk g (dart.1::kept) seed x :=
          (stays (tail g dart) correct.1.1).append (.cons ⟨dart,List.mem_cons_self,rfl,rfl⟩ (.nil _))
        cases previous : prior.get x with
        | true =>
          let result : TruncatedPrim.Growth g earlier B seed :=
            ⟨current,dart.1::kept,state.darts,.attached x,started,apart,frontier,keptSafe,
              stays,filled,pulled,(priorBits x).mp previous,atX⟩
          have previous' : prior.get (head g dart) = true := previous
          refine ⟨result,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
            simp [advance,over,atDart,previous',result,pulled,TruncatedPrim.recordPull,bits,x,held,agree]
        | false =>
          obtain ⟨next,performed,was,updated,agreeNext,frontierNext,_⟩ :=
            step_spec rows capacity bits agree frontier (invariant.ready state held) atDart
          have fresh : x ∉ current := correct.1.2
          have elsewhere : x ∉ earlier := by
            intro yes
            have false' := (priorBits x).mpr yes
            rw [previous] at false'
            contradiction
          have nextApart : Disjoint (insert x current) earlier := by
            simp [Finset.disjoint_insert_left,elsewhere,apart]
          have cardGrowth := Finset.card_insert_of_notMem fresh
          have nextCap : (insert x current).card ≤ n := by
            simpa using Finset.card_le_univ (insert x current)
          have nextFuel : n-(insert x current).card+1 ≤ fuel := by omega
          have nextFilled : (dart.1::kept).length+1 ≤ (insert x current).card := by
            rw [List.length_cons,cardGrowth]
            omega
          have nextJoined : ∀ v ∈ insert x current, TruncatedPrim.Walk g (dart.1::kept) seed v := by
            intro v hv
            rcases Finset.mem_insert.mp hv with rfl | old
            · exact atX
            · exact stays v old
          let nextCharge := TruncatedPrim.recordScan g rows pulled x fresh
          have nextRun := ih next.visited next.state (dart.1::kept) (insert x current)
            updated (invariant.next held agree performed) agreeNext frontierNext
            (Finset.mem_insert_of_mem started) nextApart keptSafe nextJoined nextFilled nextCharge
            nextFuel (cuts+next.cuts)
          have count : nextCharge.scans = charge.scans+(rows.row x).length := by
            simp [nextCharge,TruncatedPrim.recordScan,pulled,TruncatedPrim.recordPull,Nat.add_comm]
          have previous' : prior.get (head g dart) = false := previous
          unfold advance
          rw [ite_eq_right over,atDart]
          simp only [previous',Bool.false_eq_true,ite_false]
          rw [performed]
          change Certified g earlier B seed capacity invariant (advance g rows prior B capacity fuel next.visited next.state
            (next.dart.1::kept) (head g next.dart::charge.vertices) (charge.scans+(rows.row (head g next.dart)).length) (cuts+next.cuts))
          rw [was]
          simpa only [count, show nextCharge.vertices = x::charge.vertices from rfl] using nextRun


/-- The dense arrays are supplied by the enclosing pass. Only the seed's
bit, row and offers are written before entering the bounded loop. -/
def oneGrowth (g : Graph n m W) (rows : Rows g) (B capacity : Nat)
    (prior visited : Vector Bool n) (state : State n m W) (seed : Site n) : Growth n m W :=
  let visited := put visited seed
  let scanned := scan g rows visited state seed
  advance g rows prior B capacity n visited scanned.1 [] [seed] (rows.row seed).length scanned.2

theorem oneGrowth_certified (g : Graph n m W) (rows : Rows g) (B capacity : Nat)
    (invariant : QueueInvariant g rows capacity) (prior visited : Vector Bool n)
    (earlier : Finset (Site n)) (priorBits : ∀ v, prior.get v = true ↔ v ∈ earlier)
    (blankBits : ∀ v, visited.get v = false) (state : State n m W)
    (held : invariant.held state) (agree : Agrees g state)
    (empty : Represents g (eligible g ∅) state.darts) (seed : Site n) (fresh : seed ∉ earlier) :
    Certified g earlier B seed capacity invariant (oneGrowth g rows B capacity prior visited state seed) := by
  have initial : ∀ v, visited.get v = true ↔ v ∈ (∅ : Finset (Site n)) := by
    intro v
    simp [blankBits]
  have bits := put_matches visited ∅ initial seed
  let marked := put visited seed
  let scanned := scan g rows marked state seed
  have scanHeld : invariant.held scanned.1 := invariant.feed state _ held agree
  have scanAgrees : Agrees g scanned.1 := HandledPrim.feed_agrees agree _
  have diagram := scan_matches g rows marked state seed ∅ bits
  have frontier : Represents g (eligible g {seed}) scanned.1.darts := by
    have noSeed : read state.darts seed = none := by
      cases here : read state.darts seed with
      | none => rfl
      | some d =>
        exact False.elim (by simpa [eligible] using (empty.origin seed d here).1)
    have retired : TruncatedPrim.write state.darts seed none = state.darts := by
      apply Vector.ext
      intro i bound
      simp only [TruncatedPrim.write,Vector.getElem_set]
      split
      · rename_i same
        subst i
        exact noSeed.symm
      · rfl
    have proof := TruncatedPrim.scan_correct g rows ∅ state.darts empty seed
    change Represents g (eligible g {seed}) ((scan g rows marked state seed).1.darts)
    rw [diagram]
    simp only [HandledPrim.scan,HandledPrim.feed_table]
    simpa only [TruncatedPrim.scanned,retired,show insert seed (∅ : Finset (Site n)) = {seed} from by simp] using proof
  let charge : TruncatedPrim.Charges g B {seed} [] :=
    ⟨(rows.row seed).length,[],TruncatedPrim.one_row g rows seed,rfl,by simp,
      [seed],by simp,by simp,by simp⟩
  have run := advance_certified g rows prior earlier priorBits B capacity invariant seed n
    marked scanned.1 [] {seed} (by simpa using bits) scanHeld scanAgrees frontier
    (by simp) (by simpa using fresh) (by simp) (by
      intro v member
      have same := Finset.mem_singleton.mp member
      subst v
      exact .nil _) (by simp) charge (by have size := seed.isLt; simp; omega) scanned.2
  exact run



theorem scan_touched (g : Graph n m W) (rows : Rows g) (visited : Vector Bool n)
    (state : State n m W) (v : Site n) :
    (scan g rows visited state v).1.touched.length ≤ state.touched.length+(rows.row v).length :=
  (HandledPrim.feed_touches g state _).trans
    (Nat.add_le_add_left (List.length_filter_le _ _) _)

theorem step_touched (g : Graph n m W) (rows : Rows g) (capacity : Nat)
    (visited : Vector Bool n) (state : State n m W) {next : Step n m W}
    (ran : step g rows capacity visited state = some next) :
    next.state.touched.length ≤ state.touched.length+(rows.row (head g next.dart)).length := by
  cases found : HandledPrim.pull state capacity with
  | none => simp [step,found] at ran
  | some out =>
    obtain ⟨dart,pulled⟩ := out
    rw [step,found] at ran
    let updated := put visited (head g dart)
    let scanned := scan g rows updated pulled (head g dart)
    have eq : (⟨dart,updated,scanned.1,scanned.2⟩ : Step n m W) = next := Option.some.inj ran
    rw [← eq,← HandledPrim.pull_touched state capacity found]
    exact scan_touched g rows updated pulled (head g dart)

private theorem advance_touched (g : Graph n m W) (rows : Rows g) (prior : Vector Bool n)
    (B capacity fuel : Nat) (visited : Vector Bool n) (state : State n m W)
    (kept : List (Fin m)) (sites : List (Site n)) (raw cuts : Nat) :
    let result := advance g rows prior B capacity fuel visited state kept sites raw cuts
    result.state.touched.length+raw ≤ state.touched.length+result.rawRows := by
  induction fuel generalizing visited state kept sites raw cuts with
  | zero => simp [advance]
  | succ fuel ih =>
    by_cases over : B < state.count
    · simp [advance,over]
    · cases chosen : peek state with
      | none => simp [advance,over,chosen]
      | some dart =>
        by_cases seen : prior.get (head g dart) = true
        · simp [advance,over,chosen,seen]
        · cases ran : step g rows capacity visited state with
          | none => simp [advance,over,chosen,seen,ran]
          | some next =>
            have added := step_touched g rows capacity visited state ran
            have rest := ih next.visited next.state (next.dart.1::kept)
              (head g next.dart::sites) (raw+(rows.row (head g next.dart)).length) (cuts+next.cuts)
            dsimp only at rest ⊢
            simp only [advance,over,chosen,seen,ran,Bool.false_eq_true,ite_false]
            omega

theorem oneGrowth_touched (g : Graph n m W) (rows : Rows g) (B capacity : Nat)
    (prior visited : Vector Bool n) (state : State n m W) (seed : Site n) :
    let result := oneGrowth g rows B capacity prior visited state seed
    result.state.touched.length ≤ state.touched.length+result.rawRows := by
  let updated := put visited seed
  let scanned := scan g rows updated state seed
  have source := scan_touched g rows updated state seed
  have rest := advance_touched g rows prior B capacity n updated scanned.1 [] [seed]
    (rows.row seed).length scanned.2
  dsimp only [updated,scanned] at source rest
  dsimp [oneGrowth]
  omega

end UndirectedSSSP.HandledPrimGrowth
