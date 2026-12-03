import SSSP.MultiBox

/-! Topological scheduling of local calendar chains and cross-component
endpoint obligations. -/
namespace UndirectedSSSP.FrameSchedule
open UndirectedSSSP.Hardening
open UndirectedSSSP.Geometry
open UndirectedSSSP.MultiBox

variable {E : Type u} [DecidableEq E]

/-- Each comparison component supplies its chain of distinct barriers.
Disconnected components can use unrelated real units. -/
def consecutive : List E → List (E × E)
  | a::b::rest => (a,b) :: consecutive (b::rest)
  | _ => []

def arcs (chains : List (List E)) (ports : List (E × E)) : List (E × E) :=
  chains.flatMap consecutive ++ ports

def ready (edge : E → E → Bool) (remaining : List E) (x : E) :=
  remaining.all (fun y => !(edge y x))

/-- Deterministically choose the first currently source event. The specification
uses a finite scan of predecessor IDs and makes no real comparison. -/
def kahn (edge : E → E → Bool) : Nat → List E → List E
  | 0, _ => []
  | n+1, remaining =>
    match remaining.find? (ready edge remaining) with
    | none => []
    | some x => x :: kahn edge n (remaining.erase x)

def schedule (events : List E) (chains : List (List E)) (ports : List (E × E)) :=
  let links := arcs chains ports
  kahn (fun a b => decide ((a,b) ∈ links)) events.length events

omit [DecidableEq E] in
private theorem minimal {rel : E → E → Prop} (irr : ∀ x, ¬ rel x x)
    (trans : ∀ {x y z}, rel x y → rel y z → rel x z) (xs : List E) (nonempty : xs ≠ []) :
    ∃ x ∈ xs, ∀ y ∈ xs, ¬ rel y x := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    by_cases nils : xs = []
    · subst xs
      exact ⟨a,.head _, fun y hy => by simpa using (List.mem_singleton.mp hy ▸ irr a)⟩
    · obtain ⟨b,hb,least⟩ := ih nils
      by_cases ab : rel a b
      · refine ⟨a,.head _,?_⟩
        intro y hy h
        rcases List.mem_cons.mp hy with rfl | hy
        · exact irr _ h
        · exact least y hy (trans h ab)
      · refine ⟨b,.tail _ hb,?_⟩
        intro y hy h
        rcases List.mem_cons.mp hy with rfl | hy
        · exact ab h
        · exact least y hy h

/-- All event IDs survive and no dependency points backwards. No event
ordering, topological-sort output, or scheduling oracle is assumed. -/
theorem kahn_correct {edge : E → E → Bool} {rel : E → E → Prop}
    (irr : ∀ x, ¬ rel x x) (trans : ∀ {x y z}, rel x y → rel y z → rel x z)
    (increases : ∀ {x y}, edge x y = true → rel x y) (n : Nat) (xs : List E)
    (size : xs.length ≤ n) :
    (kahn edge n xs).Perm xs ∧
      (kahn edge n xs).Pairwise (fun x y => edge y x = false) := by
  induction n generalizing xs with
  | zero =>
    have h : xs = [] := List.length_eq_zero_iff.mp (by omega)
    subst xs
    exact ⟨.nil,.nil⟩
  | succ n ih =>
    cases sel : xs.find? (ready edge xs) with
    | none =>
      have nils : xs = [] := by
        apply Classical.byContradiction
        intro notNil
        obtain ⟨m,hm,hmin⟩ := minimal irr trans xs notNil
        have ok : ready edge xs m = true := by
          apply List.all_eq_true.mpr
          intro y hy
          simp only [Bool.not_eq_true']
          apply Bool.eq_false_iff.mpr
          exact fun h => hmin y hy (increases h)
        exact List.find?_eq_none.mp sel m hm ok
      subst xs
      simp [kahn]
    | some x =>
      have mem := List.mem_of_find?_eq_some sel
      have ok : ready edge xs x = true := List.find?_some sel
      have enough : (xs.erase x).length ≤ n := by rw [List.length_erase_of_mem mem]; omega
      obtain ⟨per,order⟩ := ih (xs.erase x) enough
      simp only [kahn,sel]
      refine ⟨(per.cons x).trans (List.perm_cons_erase mem).symm,.cons ?_ order⟩
      intro y hy
      have inXs := List.mem_of_mem_erase (per.mem_iff.mp hy)
      have h := List.all_eq_true.mp ok y inXs
      simpa using h

theorem direct_index {edge : E → E → Bool} {xs : List E}
    (ordered : xs.Pairwise (fun x y => edge y x = false))
    {a b : E} (irref : edge b b = false) (ha : a ∈ xs) (hb : b ∈ xs)
    (ab : edge a b = true) : xs.idxOf a < xs.idxOf b := by
  have ne : a ≠ b := by rintro rfl; simp [ab] at irref
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp ordered
    by_cases xa : x = a
    · subst x
      simp [List.idxOf_cons,cond_eq_if,beq_iff_eq,ne,Ne.symm ne]
    · have aMem : a ∈ xs := (List.mem_cons.mp ha).resolve_left (Ne.symm xa)
      by_cases xb : x = b
      · subst x
        have h := head a aMem
        rw [ab] at h
        contradiction
      · have bMem : b ∈ xs := (List.mem_cons.mp hb).resolve_left (Ne.symm xb)
        have h := ih tail aMem bMem
        simpa [List.idxOf_cons, cond_eq_if, beq_iff_eq, xa, xb, Ne.symm xa, Ne.symm xb] using h

variable {D : Type v} [Length D]

omit [DecidableEq E] in
private theorem rank_irref (key : E → D × Nat) (x : E) : ¬ RankBelow (key x) (key x) := by
  intro h
  rcases h with bad | ⟨_,_,bad⟩
  · exact bad (Length.refl _)
  · exact (Nat.lt_irrefl _) bad

/-- The mathematical key consists of an actual time and an integer tie
position. Intra-component equal times may use successive tie positions.
Cross-component endpoint arcs have strictly increasing actual time. The
key is absent from the scheduling program. -/
theorem schedule_correct (events : List E) (chains : List (List E)) (ports : List (E × E))
    (key : E → D × Nat)
    (localSteps : ∀ c ∈ chains, ∀ p ∈ consecutive c, RankBelow (key p.1) (key p.2))
    (endpoints : ∀ p ∈ ports, Strict (key p.1).1 (key p.2).1) :
    let out := schedule events chains ports
    out.Perm events ∧
      ∀ {a b}, a ∈ events → b ∈ events → (a,b) ∈ arcs chains ports →
        out.idxOf a < out.idxOf b := by
  let edge := fun a b => decide ((a,b) ∈ arcs chains ports)
  have inc : ∀ {a b}, edge a b = true → RankBelow (key a) (key b) := by
    intro a b e
    have mem : (a,b) ∈ arcs chains ports := of_decide_eq_true e
    rcases List.mem_append.mp mem with localEdge | port
    · obtain ⟨c,hc,hx⟩ := List.mem_flatMap.mp localEdge
      exact localSteps c hc _ hx
    · exact Or.inl (endpoints _ port)
  have result := kahn_correct (edge := edge) (rel := fun a b => RankBelow (key a) (key b))
    (rank_irref key)
    (fun h h' => rank_transitive h h') inc events.length events (Nat.le_refl _)
  refine ⟨result.1, ?_⟩
  intro a b ha hb link
  apply direct_index result.2 _ (result.1.mem_iff.mpr ha) (result.1.mem_iff.mpr hb)
    (decide_eq_true link)
  apply Bool.eq_false_iff.mpr
  exact fun h => rank_irref key b (inc h)

def Connects (chains : List (List E)) (ports : List (E × E)) (x y : E) :=
  NonemptyPath (fun a b => (a,b) ∈ arcs chains ports) x y

omit [DecidableEq E] in
private theorem append_path {r : E → E → Prop} {a b c : E}
    (x : NonemptyPath r a b) (y : NonemptyPath r b c) : NonemptyPath r a c := by
  induction x with
  | one edge => exact .cons edge y
  | cons edge _ ih => exact .cons edge (ih y)

omit [DecidableEq E] in
private theorem consecutive_get (c : List E) (i : Nat) (h : i+1 < c.length) :
    (c[i],c[i+1]) ∈ consecutive c := by
  induction i generalizing c with
  | zero =>
    cases c with
    | nil => simp at h
    | cons a c =>
      cases c with
      | nil => simp at h
      | cons b c => exact .head _
  | succ i ih =>
    cases c with
    | nil => simp at h
    | cons a c =>
      cases c with
      | nil => simp at h
      | cons b c =>
        exact .tail _ (ih (b::c) (by simp at h ⊢; omega))

omit [DecidableEq E] in
/-- Every ordered pair of slots in one actual chain is linked by its
consecutive edges, independently of the spacing of the numeric times. -/
theorem chain_connects (chains : List (List E)) (ports : List (E × E)) {c : List E}
    (member : c ∈ chains) (i j : Nat) (ij : i < j) (hj : j < c.length) :
    Connects chains ports c[i] c[j] := by
  induction j with
  | zero => omega
  | succ j ih =>
    have last : (c[j],c[j+1]) ∈ arcs chains ports := List.mem_append_left _ <|
      List.mem_flatMap.mpr ⟨c,member,consecutive_get c j hj⟩
    by_cases eq : i=j
    · subst j
      exact .one last
    · exact append_path (ih (by omega) (by omega)) (.one last)

def ChainLe (chains : List (List E)) (a b : E) :=
  ∃ c ∈ chains, ∃ i j : Nat, ∃ hi : i < c.length, ∃ hj : j < c.length,
    i ≤ j ∧ a=c[i] ∧ b=c[j]

omit [DecidableEq E] in
/-- An endpoint dependency also covers exact equality at either local port.
The equal case uses the same completed barrier. The two weak local legs
and the strictly increasing cross-component edge form a nonempty path. -/
theorem through_ports (chains : List (List E)) (ports : List (E × E)) {a b p q : E}
    (before : ChainLe chains a p) (port : (p,q) ∈ ports) (after : ChainLe chains q b) :
    Connects chains ports a b := by
  have weak : ∀ {x y : E}, ChainLe chains x y → x=y ∨ Connects chains ports x y := by
    intro x y h
    obtain ⟨c,hc,i,j,hi,hj,ij,rfl,rfl⟩ := h
    by_cases eq : i=j
    · subst j
      exact Or.inl rfl
    · exact Or.inr (chain_connects chains ports hc i j (by omega) hj)
  have cross : Connects chains ports p q := .one (List.mem_append_right _ port)
  have first : Connects chains ports a q := by
    rcases weak before with rfl | pre
    · exact cross
    · exact append_path pre cross
  rcases weak after with rfl | last
  · exact first
  · exact append_path first last

theorem path_index {out events : List E} {chains : List (List E)} {ports : List (E × E)}
    (allEvents : ∀ x, x ∈ events)
    (direct : ∀ {a b}, a ∈ events → b ∈ events → (a,b) ∈ arcs chains ports →
      out.idxOf a < out.idxOf b)
    {a b : E} (path : Connects chains ports a b) : out.idxOf a < out.idxOf b := by
  induction path with
  | one h => exact direct (allEvents _) (allEvents _) h
  | cons h _ ih => exact Nat.lt_trans (direct (allEvents _) (allEvents _) h) ih

private theorem in_past_of_index (past : List E) (e : E) (future : List E) (a : E)
    (prior : (past ++ e::future).idxOf a < (past ++ e::future).idxOf e) : a ∈ past := by
  induction past with
  | nil => simp at prior
  | cons k ks ih =>
    by_cases ka : k=a
    · subst a
      exact .head _
    · by_cases ke : k=e
      · subst e
        simp at prior
      · apply List.Mem.tail
        apply ih
        simpa [List.idxOf_cons,cond_eq_if,beq_iff_eq,ka,ke] using prior

variable {V : Type x} {B : Type w} [DecidableRel ((· ≤ ·) : D → D → Prop)]

private theorem append_visits {adj : V → List (V × D)} {owner : V → B} {d : V → D}
    (past block future : List (Frame B D))
    (readyBlock : ∀ f ∈ block, PriorCross adj owner d past f)
    (after : ∀ enlarged, past ⊆ enlarged → block ⊆ enlarged →
      Chronological adj owner d enlarged future) :
    Chronological adj owner d past (block++future) := by
  induction block generalizing past with
  | nil => exact after past (fun _ h => h) (fun _ h => by simp at h)
  | cons f fs ih =>
    refine ⟨readyBlock f (.head _), ih (f::past) ?_ ?_⟩
    · intro g hg u v w edge tight fits diff
      obtain ⟨p,hp,paid⟩ := readyBlock g (.tail _ hg) edge tight fits diff
      exact ⟨p,.tail _ hp,paid⟩
    · intro expanded old inside
      apply after expanded (fun _ h => old (.tail _ h))
      intro frame hm
      rcases List.mem_cons.mp hm with rfl | later
      · exact old (.head _)
      · exact inside later

/-- One event may serve many co-timed frames. Any list order within its
payload works, because the required incoming source occupies a strictly
earlier event in the integer topological order. -/
theorem flatten_chronological {adj : V → List (V × D)} {owner : V → B} {d : V → D}
    (out : List E) (payload : E → List (Frame B D))
    (precedes : ∀ e ∈ out, ∀ f ∈ payload e, ∀ {u v w},
      (v,w) ∈ adj u → d u+w ≤ d v → Fits owner d f v → owner u ≠ f.atom →
      ∃ a, out.idxOf a < out.idxOf e ∧ Seen owner d (payload a) u) :
    Chronological adj owner d [] (out.flatMap payload) := by
  have go : ∀ past rest : List E, out=past++rest →
      ∀ old : List (Frame B D),
      (∀ a ∈ past, payload a ⊆ old) →
      Chronological adj owner d old (rest.flatMap payload) := by
    intro past rest
    induction rest generalizing past with
    | nil => intro _ _ _; trivial
    | cons e es ih =>
      intro split old oldPayload
      have member : e ∈ out := by rw [split]; simp
      apply append_visits old (payload e) (es.flatMap payload)
      · intro f hf u v w edge tight fits diff
        obtain ⟨a,order,g,hg,covered⟩ := precedes e member f hf edge tight fits diff
        rw [split] at order
        exact ⟨g,oldPayload a (in_past_of_index past e es a order) hg,covered⟩
      · intro enlarged oldSub withinEvent
        apply ih (past++[e]) (by simpa using split) enlarged
        intro a mem x hx
        rcases List.mem_append.mp mem with oldA | atE
        · exact oldSub (oldPayload a oldA hx)
        · obtain rfl := List.mem_singleton.mp atE
          exact withinEvent hx
  exact go [] out (by simp) [] (by simp)

def SameChain (chains : List (List E)) (a b : E) := ∃ c ∈ chains, a ∈ c ∧ b ∈ c

omit [DecidableEq E] [DecidableRel ((· ≤ ·) : D → D → Prop)] in
private theorem monotone_on_chain (key : E → D × Nat) (c : List E)
    (order : ∀ p ∈ consecutive c, RankBelow (key p.1) (key p.2))
    (i j : Nat) (ij : i ≤ j) (hj : j < c.length) :
    (key c[i]).1 ≤ (key c[j]).1 := by
  induction j with
  | zero =>
    have eq : i=0 := by omega
    subst i
    exact Length.refl _
  | succ j ih =>
    by_cases eq : i=j+1
    · subst i
      exact Length.refl _
    · have h := order _ (consecutive_get c j hj)
      have le : (key c[j]).1 ≤ (key c[j+1]).1 := by
        rcases h with h | ⟨lo,_,_⟩
        · exact (Length.total _ _).resolve_right h
        · exact lo
      exact Length.trans (ih (by omega) (by omega)) le

omit [DecidableEq E] [DecidableRel ((· ≤ ·) : D → D → Prop)] in
theorem earlier_in_one_chain (chains : List (List E)) (ports : List (E × E))
    (key : E → D × Nat)
    (order : ∀ c ∈ chains, ∀ p ∈ consecutive c, RankBelow (key p.1) (key p.2))
    {x y : E} (chain : SameChain chains x y) (earlier : Strict (key x).1 (key y).1) :
    Connects chains ports x y := by
  obtain ⟨c,hc,hx,hy⟩ := chain
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hy
  apply chain_connects chains ports hc i j _ hj
  apply Nat.lt_of_not_ge
  intro rev
  exact earlier (monotone_on_chain key c (order c hc) j i rev hi)

def timeAt (left step : D) (j : Nat) := left + multiple step j

/-- Locate the least deadline at or beyond the price, saturating at the
last slot of the actual finite table. This is a reference locator using
addition and comparisons alone. -/
def firstCover (left step p : D) : Nat → Nat
  | 0 => 0
  | n+1 => if p ≤ left then 0 else firstCover (left+step) step p n + 1

omit [DecidableRel ((· ≤ ·) : D → D → Prop)] in
private theorem shift_grid (left step : D) (j : Nat) :
    timeAt left step (j+1) = timeAt (left+step) step j := (Length.assoc _ _ _).symm

/-- All boundary alignments, including an exact first or final deadline,
a table of one slot, and a point strictly inside an interval. -/
theorem firstCover_spec (left step p : D) (n : Nat)
    (first : left ≤ p+step) (last : p ≤ timeAt left step n) :
    let j := firstCover left step p n
    j ≤ n ∧ p ≤ timeAt left step j ∧ timeAt left step j ≤ p+step := by
  induction n generalizing left with
  | zero =>
    simp only [firstCover, timeAt, multiple, Length.add_zero] at last ⊢
    exact ⟨Nat.le_refl _,last,first⟩
  | succ n ih =>
    by_cases hit : p ≤ left
    · simp only [firstCover, hit, ↓reduceIte, timeAt, multiple, Length.add_zero]
      exact ⟨Nat.zero_le _, trivial, first⟩
    · have low := (Length.total _ _).resolve_left hit
      have nextFirst := Length.add_mono low (Length.refl step)
      rw [shift_grid] at last
      obtain ⟨bound,covered,lag⟩ := ih (left+step) nextFirst last
      simp only [firstCover, hit, ↓reduceIte, shift_grid]
      exact ⟨by omega,covered,lag⟩

/-- There are three geometric possibilities at a crossing. Same-component
deadlines are strictly separated by overshoot; remote low-to-high incidences
use a genuine port, with possibly empty source and target chain legs; and a
reverse heavy incidence is dominated by the target's attained tree arm. -/
inductive Crossing (chains : List (List E)) (ports : List (E × E))
    (probe target : E) (lag arm weight : D) : Prop
  | localChain : SameChain chains probe target → Strict lag weight →
      Crossing chains ports probe target lag arm weight
  | remote : ChainLe chains probe p → (p,q) ∈ ports → ChainLe chains q target →
      Crossing chains ports probe target lag arm weight
  | dominated : Strict arm weight → Crossing chains ports probe target lag arm weight

/-- Construct the chronological frame list from the supplied local chains
and endpoint links. This statement no longer assumes any event order.
Each actual probe is located in its own finite grid by firstCover_spec. -/
theorem constructed_frames {adj : V → List (V × D)} {owner : V → B} {d : V → D}
    (events : List E) (allEvents : ∀ e, e ∈ events) (chains : List (List E))
    (ports : List (E × E)) (key : E → D × Nat) (payload : E → List (Frame B D))
    (localSteps : ∀ c ∈ chains, ∀ p ∈ consecutive c, RankBelow (key p.1) (key p.2))
    (endpoints : ∀ p ∈ ports, Strict (key p.1).1 (key p.2).1)
    (probe : V → E) (lag arm : V → D)
    (paidProbe : ∀ x, Seen owner d (payload (probe x)) x)
    (overshoot : ∀ x, (key (probe x)).1 ≤ d x + lag x)
    (upper : ∀ x, d x ≤ arm x)
    (deadline : ∀ e f, f ∈ payload e → f.right ≤ (key e).1)
    (geometry : ∀ {u v w}, (v,w) ∈ adj u → ∀ e f, f ∈ payload e →
      Fits owner d f v → owner u ≠ f.atom →
      Crossing chains ports (probe u) e (lag u) (arm v) w) :
    let frames := (schedule events chains ports).flatMap payload
    Chronological adj owner d [] frames ∧ ∀ x, Seen owner d frames x := by
  let out := schedule events chains ports
  obtain ⟨perm,direct⟩ := schedule_correct events chains ports key localSteps endpoints
  constructor
  · apply flatten_chronological out payload
    intro e _ f hf u v w edge tight fits diff
    have probeEarly : Connects chains ports (probe u) e := by
      cases geometry edge e f hf fits diff with
      | localChain chain gap =>
        have atCut : d v ≤ f.right := by
          have h := fits.2
          cases flag : f.inclusive with
          | false =>
            rw [flag] at h
            simp only [ThresholdCalendar.within, Bool.false_eq_true, ↓reduceIte,
              decide_eq_true_eq] at h
            exact (Length.total _ _).resolve_right h
          | true =>
            rw [flag] at h
            simpa only [ThresholdCalendar.within, ↓reduceIte, decide_eq_true_eq] using h
        exact earlier_in_one_chain chains ports key localSteps chain
          (crossing_deadline (overshoot u) (Length.trans atCut (deadline e f hf)) gap tight)
      | remote before port after => exact through_ports chains ports before port after
      | dominated reverseTooHeavy =>
        have h := Length.add_mono (Length.nonneg (d u)) (Length.refl w)
        rw [Length.zero_add] at h
        exact (reverseTooHeavy (Length.trans h (Length.trans tight (upper v)))).elim
    exact ⟨probe u, path_index allEvents direct probeEarly, paidProbe u⟩
  · intro x
    obtain ⟨f,hf,fits⟩ := paidProbe x
    exact ⟨f,List.mem_flatMap.mpr ⟨probe x,perm.mem_iff.mpr (allEvents _),hf⟩,fits⟩

open ThresholdCalendar

/-- Compute a covering grid index for either global endpoint convention. -/
def firstPermitted (left step price : D) (inclusive : Bool) : Nat → Nat
  | 0 => 0
  | n+1 => if within left inclusive price then 0
    else firstPermitted (left+step) step price inclusive n + 1

private theorem missed {left p : D} {inc : Bool} (miss : ¬ within left inc p = true) :
    left ≤ p := by
  cases inc with
  | true =>
    simp only [within, ↓reduceIte, decide_eq_true_eq] at miss
    exact (Length.total _ _).resolve_left miss
  | false =>
    simp only [within, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at miss
    exact Classical.byContradiction miss

theorem permitted_spec (left step p : D) (inc : Bool) (n : Nat)
    (first : left ≤ p+step) (last : within (timeAt left step n) inc p = true) :
    let i := firstPermitted left step p inc n
    i ≤ n ∧ within (timeAt left step i) inc p = true ∧ timeAt left step i ≤ p+step := by
  induction n generalizing left with
  | zero => exact ⟨Nat.le_refl _,last,
      by simpa [firstPermitted,timeAt,multiple,Length.add_zero] using first⟩
  | succ n ih =>
    by_cases hit : within left inc p = true
    · simp only [firstPermitted,hit,↓reduceIte,timeAt,multiple,Length.add_zero]
      exact ⟨Nat.zero_le _,trivial,first⟩
    · rw [shift_grid] at last
      obtain ⟨hl,hm,hr⟩ := ih (left+step) (Length.add_mono (missed hit) (Length.refl _)) last
      simp only [firstPermitted,hit,Bool.false_eq_true,↓reduceIte,shift_grid]
      exact ⟨by omega,hm,hr⟩

/-- Any known later affordable slot is an upper index bound on the first
eligible visit, including the equality case at a coalesced port. -/
theorem permitted_le_slot (left step p : D) (inc : Bool) (n j : Nat)
    (inside : j ≤ n) (fits : within (timeAt left step j) inc p = true) :
    firstPermitted left step p inc n ≤ j := by
  induction n generalizing left j with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    by_cases hit : within left inc p = true
    · simp [firstPermitted,hit]
    · cases j with
      | zero =>
        have bad : within left inc p = true := by
          simpa only [timeAt,multiple,Length.add_zero] using fits
        exact (hit bad).elim
      | succ j =>
        rw [shift_grid] at fits
        have rest := ih (left+step) j (by omega) fits
        simp [firstPermitted,hit,rest]

omit [DecidableEq E] [DecidableRel ((· ≤ ·) : D → D → Prop)] in
theorem chain_le_at_times (chains : List (List E)) (key : E → D × Nat)
    (order : ∀ c ∈ chains, ∀ p ∈ consecutive c, RankBelow (key p.1) (key p.2))
    (coalesced : ∀ c ∈ chains, ∀ x ∈ c, ∀ y ∈ c,
        (key x).1 ≤ (key y).1 → (key y).1 ≤ (key x).1 → x=y)
    {x y : E} (one : SameChain chains x y) (forward : (key x).1 ≤ (key y).1) :
    ChainLe chains x y := by
  obtain ⟨c,hc,hx,hy⟩ := one
  obtain ⟨i,hi,xe⟩ := List.mem_iff_getElem.mp hx
  obtain ⟨j,hj,ye⟩ := List.mem_iff_getElem.mp hy
  by_cases ij : i≤j
  · exact ⟨c,hc,i,j,hi,hj,ij,xe.symm,ye.symm⟩
  · have rev := monotone_on_chain key c (order c hc) j i (by omega) hi
    rw [xe,ye] at rev
    have same := coalesced c hc x hx y hy forward rev
    exact ⟨c,hc,i,i,hi,hi,Nat.le_refl _,xe.symm,same.symm.trans xe.symm⟩

/-- A positive vertex's actual finite time grid and the integer barrier
handle of each slot. Tables may share arbitrarily many event handles. -/
structure Grid (E : Type u) (D : Type v) where
  base : D
  width : D
  count : Nat
  inclusive : Bool
  slot : Nat → E

def Grid.time (g : Grid E D) (i : Nat) := timeAt g.base g.width i
def Grid.index (g : Grid E D) (p : D) := firstPermitted g.base g.width p g.inclusive g.count
def Grid.frame (g : Grid E D) (body : B) (j : Nat) : Frame B D :=
  ⟨body,g.time j,g.inclusive⟩

/-- Data obtained solely from the two endpoint intervals, the original
weight and their integer event handles. The source price is absent. -/
inductive StaticCross (chains : List (List E)) (ports : List (E × E))
    (key : E → D × Nat) (g : Grid E D) (target : E) (lowV armU armV w : D) : Prop
  | nearby : Strict g.width w → (∀ i ≤ g.count, SameChain chains (g.slot i) target) →
      StaticCross chains ports key g target lowV armU armV w
  | forward (j : Nat) (q : E) : j ≤ g.count → within (g.time j) g.inclusive armU = true →
      (g.slot j,q) ∈ ports → (∀ i ≤ j, ChainLe chains (g.slot i) (g.slot j)) →
      (key q).1 ≤ lowV → SameChain chains q target →
      StaticCross chains ports key g target lowV armU armV w
  | reverse : Strict armV w → StaticCross chains ports key g target lowV armU armV w

/-- The frame sequence is computed from integer dependencies only. Proof
probes are found on actual input tables, and never enter the algorithm.
No global time sort or externally chosen candidate schedule is supplied. -/
theorem from_static_tables {adj : V → List (V × D)} {owner : V → B} {d : V → D}
    (events : List E) (allEvents : ∀ e, e ∈ events) (chains : List (List E))
    (ports : List (E × E)) (key : E → D × Nat) (payload : E → List (Frame B D))
    (localSteps : ∀ c ∈ chains, ∀ p ∈ consecutive c, RankBelow (key p.1) (key p.2))
    (coalesced : ∀ c ∈ chains, ∀ x ∈ c, ∀ y ∈ c,
      (key x).1 ≤ (key y).1 → (key y).1 ≤ (key x).1 → x=y)
    (endpoints : ∀ p ∈ ports, Strict (key p.1).1 (key p.2).1)
    (grid : V → Grid E D) (lo arm : V → D)
    (encloses : ∀ v, lo v ≤ d v ∧ d v ≤ arm v)
    (start : ∀ v, (grid v).base ≤ lo v + (grid v).width)
    (finish : ∀ v, within ((grid v).time (grid v).count) (grid v).inclusive (arm v)=true)
    (handles : ∀ v i, i ≤ (grid v).count →
      (key ((grid v).slot i)).1 = (grid v).time i ∧
      (grid v).frame (owner v) i ∈ payload ((grid v).slot i))
    (deadline : ∀ e f, f ∈ payload e → f.right ≤ (key e).1)
    (data : ∀ {u v w}, (v,w) ∈ adj u → ∀ e f, f ∈ payload e →
      f.atom = owner v → owner u ≠ owner v →
      StaticCross chains ports key (grid u) e (lo v) (arm u) (arm v) w) :
    let cells := (schedule events chains ports).flatMap payload
    Chronological adj owner d [] cells ∧ ∀ x, Seen owner d cells x := by
  let idx := fun v => (grid v).index (d v)
  let probe := fun v => (grid v).slot (idx v)
  have found : ∀ v, idx v ≤ (grid v).count ∧
      within ((grid v).time (idx v)) (grid v).inclusive (d v)=true ∧
      (grid v).time (idx v) ≤ d v+(grid v).width := by
    intro v
    exact permitted_spec _ _ _ _ _
      (Length.trans (start v) (Length.add_mono (encloses v).1 (Length.refl _)))
      (within_downward _ _ (encloses v).2 (finish v))
  apply constructed_frames events allEvents chains ports key payload localSteps endpoints
    probe (fun v => (grid v).width) arm
  · intro v
    exact ⟨(grid v).frame (owner v) (idx v),(handles v _ (found v).1).2,rfl,(found v).2.1⟩
  · intro v
    change (key ((grid v).slot (idx v))).1 ≤ _
    rw [(handles v _ (found v).1).1]
    exact (found v).2.2
  · exact fun v => (encloses v).2
  · exact deadline
  · intro u v w edge e f hf fits diff
    have distinct : owner u ≠ owner v := fun h => diff (h.trans fits.1)
    cases data edge e f hf fits.1.symm distinct with
    | nearby gap same => exact .localChain (same _ (found u).1) gap
    | reverse heavy => exact .dominated heavy
    | forward j q inside affordable port sourceLeg lowGate targetChain =>
      have under := within_downward _ _ (encloses u).2 affordable
      have early : idx u ≤ j := permitted_le_slot _ _ _ _ _ _ inside under
      have targetTime : d v ≤ f.right := by
        have h := fits.2
        cases flag : f.inclusive with
        | false =>
          rw [flag] at h
          simp only [within,Bool.false_eq_true,↓reduceIte,decide_eq_true_eq] at h
          exact (Length.total _ _).resolve_right h
        | true =>
          rw [flag] at h
          simpa only [within,↓reduceIte,decide_eq_true_eq] using h
      have qt := Length.trans lowGate
        (Length.trans (encloses v).1 (Length.trans targetTime (deadline e f hf)))
      exact .remote (sourceLeg _ early) port
        (chain_le_at_times chains key localSteps coalesced targetChain qt)

end UndirectedSSSP.FrameSchedule
