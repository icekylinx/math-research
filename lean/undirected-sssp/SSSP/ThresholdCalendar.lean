import SSSP.Geometry

/-! An executable stopped multi-source Dijkstra sweep on an actual atom.
Inputs are finite seed prices, the actual adjacency lists, a chronological
eligibility cut, and the pending vertex list. The selection here is the
linear-scan specification of the manuscript's priority queue. -/
namespace UndirectedSSSP.ThresholdCalendar
open UndirectedSSSP.Hardening
open UndirectedSSSP.Geometry

variable {D : Type u} [Length D] [DecidableRel ((· ≤ ·) : D → D → Prop)]
variable {V : Type v} [DecidableEq V]

def smaller (a b : D) : D := if a ≤ b then a else b

private theorem smaller_left (a b : D) : smaller a b ≤ a := by
  unfold smaller
  split <;> rename_i h
  · exact Length.refl _
  · exact (Length.total _ _).resolve_left h

private theorem smaller_right (a b : D) : smaller a b ≤ b := by
  unfold smaller
  split <;> rename_i h
  · exact h
  · exact Length.refl _

def relax (base : D) (prior : V → D) : List (V × D) → V → D
  | [], z => prior z
  | e :: es, z =>
    let next := relax base prior es z
    if z = e.1 then smaller next (base + e.2) else next

theorem relax_old (p : D) (f : V → D) (es : List (V × D)) (y : V) :
    relax p f es y ≤ f y := by
  induction es with
  | nil => exact Length.refl _
  | cons e es ih =>
    simp only [relax]
    split
    · exact Length.trans (smaller_left _ _) ih
    · exact ih

theorem relax_edge (p : D) (f : V → D) {es : List (V × D)} {y : V} {w : D}
    (edge : (y,w) ∈ es) : relax p f es y ≤ p+w := by
  induction es with
  | nil => simp at edge
  | cons e es ih =>
    rcases List.mem_cons.mp edge with rfl | old
    · simp only [relax, if_true]
      exact smaller_right _ _
    · simp only [relax]
      split
      · exact Length.trans (smaller_left _ _) (ih old)
      · exact ih old

/-- This is the actual graph metric with one finite initial source offer at
every vertex. A path pays its seed and each listed edge. -/
inductive OfferPath (adj : V → List (V × D)) (seed : V → D) (extra : V → D → Prop) :
    V → D → Prop
  | start (x : V) : OfferPath adj seed extra x (seed x)
  | arrival : extra x p → OfferPath adj seed extra x p
  | step : OfferPath adj seed extra x p → (y,w) ∈ adj x → OfferPath adj seed extra y (p+w)

abbrev SeedPath (adj : V → List (V × D)) (seed : V → D) :=
  OfferPath adj seed (fun _ _ => False)

def Honest (adj : V → List (V × D)) (seed f : V → D) (extra : V → D → Prop) :=
  ∀ y, OfferPath adj seed extra y (f y)

theorem relax_honest {adj : V → List (V × D)} {seed f : V → D} {extra : V → D → Prop}
    (honest : Honest adj seed f extra) (x : V) :
    Honest adj seed (relax (f x) f (adj x)) extra := by
  have aux : ∀ es : List (V × D), (∀ e ∈ es, e ∈ adj x) →
      Honest adj seed (relax (f x) f es) extra := by
    intro es
    induction es with
    | nil => intro _; exact honest
    | cons e es ih =>
      intro sub z
      have old := ih (fun k hk => sub k (.tail _ hk)) z
      simp only [relax]
      split <;> rename_i equal
      · unfold smaller
        split
        · exact old
        · subst z
          exact .step (honest x) (sub e (.head _))
      · exact old
  exact aux _ (fun _ h => h)

structure State (V : Type v) (D : Type u) where
  pending : List V
  label : V → D

def finish (adj : V → List (V × D)) (s : State V D) (x : V) : State V D :=
  ⟨s.pending.erase x, relax (s.label x) s.label (adj x)⟩

def sweep (adj : V → List (V × D)) (eligible : D → Bool) :
    Nat → State V D → State V D
  | 0, s => s
  | n+1, s =>
    match cheapest (fun _ => true) s.label s.pending with
    | none => s
    | some x => if eligible (s.label x) then sweep adj eligible n (finish adj s x) else s

/-- The exactness and outgoing-relaxation invariants refer to all walks
from all initial seeds, including those whose intermediate vertices have
yet to be settled. -/
structure Invariant (adj : V → List (V × D)) (seed : V → D) (s : State V D)
    (extra : V → D → Prop := fun _ _ => False) : Prop where
  honest : Honest adj seed s.label extra
  initial : ∀ y, s.label y ≤ seed y
  injected : ∀ {y p}, extra y p → s.label y ≤ p
  done : ∀ y, y ∉ s.pending → ∀ {p}, OfferPath adj seed extra y p →
    s.label y ≤ p ∧ ∀ {v w}, (v,w) ∈ adj y → s.label v ≤ p+w

omit [DecidableRel ((· ≤ ·) : D → D → Prop)] in
private theorem first_pending {adj : V → List (V × D)} {seed : V → D} {s : State V D}
    {extra : V → D → Prop} (good : Invariant adj seed s extra)
    {x : V} {p : D} (path : OfferPath adj seed extra x p)
    (pending : x ∈ s.pending) : ∃ y ∈ s.pending, s.label y ≤ p := by
  induction path with
  | start x => exact ⟨x,pending,good.initial x⟩
  | arrival e => exact ⟨_, pending, good.injected e⟩
  | @step u q v w prev e ih =>
    by_cases left : u ∈ s.pending
    · obtain ⟨y,hy,hq⟩ := ih left
      have add := Length.add_mono hq (Length.nonneg w)
      exact ⟨y, hy, by simpa only [Length.add_zero] using add⟩
    · exact ⟨v, pending, (good.done u left prev).2 e⟩

theorem selected_exact {adj : V → List (V × D)} {seed : V → D} {s : State V D}
    {extra : V → D → Prop} (good : Invariant adj seed s extra) {x : V}
    (selected : cheapest (fun _ => true) s.label s.pending = some x) :
    ∀ {p}, OfferPath adj seed extra x p → s.label x ≤ p := by
  have spec := cheapest_spec (fun _ => true) s.label s.pending
  have member := (spec.1 x selected).1
  intro p path
  obtain ⟨y,hy,lower⟩ := first_pending good path member
  obtain ⟨z,hz,hzy⟩ := spec.2 y hy rfl
  obtain rfl : x = z := Option.some.inj (selected.symm.trans hz)
  exact Length.trans hzy lower

theorem finish_invariant {adj : V → List (V × D)} {seed : V → D} {s : State V D}
    {extra : V → D → Prop} (good : Invariant adj seed s extra) {x : V}
    (selected : cheapest (fun _ => true) s.label s.pending = some x) :
    Invariant adj seed (finish adj s x) extra := by
  refine ⟨relax_honest good.honest x,
    fun y => Length.trans (relax_old _ _ _ _) (good.initial y),
    fun h => Length.trans (relax_old _ _ _ _) (good.injected h), ?_⟩
  intro u removed p path
  by_cases ux : u = x
  · subst u
    have exactPrice := selected_exact good selected path
    refine ⟨Length.trans (relax_old _ _ _ _) exactPrice, ?_⟩
    intro v w e
    exact Length.trans (relax_edge _ _ e) (Length.add_mono exactPrice (Length.refl _))
  · have old : u ∉ s.pending := by
      intro hu
      apply removed
      exact (List.mem_erase_of_ne ux).2 hu
    have h := good.done u old path
    exact ⟨Length.trans (relax_old _ _ _ _) h.1,
      fun e => Length.trans (relax_old _ _ _ _) (h.2 e)⟩

theorem sweep_invariant (adj : V → List (V × D)) (eligible : D → Bool) (n : Nat)
    {seed : V → D} {s : State V D} {extra : V → D → Prop}
    (good : Invariant adj seed s extra) :
    Invariant adj seed (sweep adj eligible n s) extra := by
  induction n generalizing s with
  | zero => exact good
  | succ n ih =>
    simp only [sweep]
    split <;> rename_i selected
    · exact good
    · split
      · exact ih (finish_invariant good selected)
      · exact good

def Downward (eligible : D → Bool) := ∀ {a b : D}, a ≤ b → eligible b = true → eligible a = true

theorem sweep_exhausts (adj : V → List (V × D)) (eligible : D → Bool)
    (down : Downward eligible) (n : Nat) (s : State V D) (enough : s.pending.length ≤ n) :
    ∀ y ∈ (sweep adj eligible n s).pending, eligible ((sweep adj eligible n s).label y) = false := by
  induction n generalizing s with
  | zero =>
    have empty : s.pending = [] := List.length_eq_zero_iff.mp (by omega)
    simp only [sweep, empty, List.not_mem_nil, false_implies, implies_true]
  | succ n ih =>
    have spec := cheapest_spec (fun _ => true) s.label s.pending
    cases sel : cheapest (fun _ => true) s.label s.pending with
    | none =>
      simp only [sweep, sel]
      intro y hy
      obtain ⟨j,hj,_⟩ := spec.2 y hy rfl
      simp [sel] at hj
    | some x =>
      by_cases act : eligible (s.label x) = true
      · simp only [sweep, sel, act, ↓reduceIte]
        apply ih (finish adj s x)
        change (s.pending.erase x).length ≤ n
        rw [List.length_erase_of_mem (spec.1 x sel).1]
        omega
      · simp only [sweep, sel, act, ↓reduceIte]
        intro y hy
        apply Bool.eq_false_iff.mpr
        intro activeY
        obtain ⟨j,hj,lower⟩ := spec.2 y hy rfl
        obtain rfl : x = j := Option.some.inj (sel.symm.trans hj)
        exact act (down lower activeY)

/-- The same executable handles a right-open cell and an inclusive permanent
deadline. -/
def within (right : D) (inclusive : Bool) (p : D) :=
  if inclusive then decide (p ≤ right) else decide (¬ right ≤ p)

theorem within_downward (right : D) (inclusive : Bool) : Downward (within right inclusive) := by
  intro a b ab hb
  cases inclusive with
  | false =>
    simp only [within, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hb ⊢
    exact fun h => hb (Length.trans h ab)
  | true =>
    simp only [within, ↓reduceIte, decide_eq_true_eq] at hb ⊢
    exact Length.trans ab hb

/-- Run the atom from its supplied finite seed vector. Tree arms give finite
initial seeds in the marked-site use. -/
def solveAtom {n : Nat} (adj : Fin n → List (Fin n × D)) (seed : Fin n → D)
    (right : D) (inclusive : Bool) : State (Fin n) D :=
  sweep adj (within right inclusive) n ⟨List.finRange n, seed⟩

/-- Unconditional exactness on every finite actual input graph, for every
vertex having a seed path in the selected time slice. The returned key is
the length of an actual input walk and is no larger than any competing walk.
No numerical shortest-distance function or priority-queue oracle is given. -/
theorem solveAtom_correct {n : Nat} (adj : Fin n → List (Fin n × D)) (seed : Fin n → D)
    (right : D) (inclusive : Bool) {x : Fin n} {p : D} (path : SeedPath adj seed x p)
    (inCut : within right inclusive p = true) :
    let out := solveAtom adj seed right inclusive
    x ∉ out.pending ∧ SeedPath adj seed x (out.label x) ∧
      ∀ {q}, SeedPath adj seed x q → out.label x ≤ q := by
  let start : State (Fin n) D := ⟨List.finRange n, seed⟩
  have init : Invariant adj seed start := by
    refine ⟨fun y => .start y, fun y => Length.refl _, fun h => h.elim, ?_⟩
    intro y missing
    have rangeMember : y ∈ List.finRange n :=
      List.mem_of_getElem (i := y.val) (h := by simp)
        (by apply Fin.ext; simp)
    exact (missing rangeMember).elim
  let out := solveAtom adj seed right inclusive
  have committed : Invariant adj seed out := sweep_invariant adj _ n init
  have inactive : ∀ y ∈ out.pending, within right inclusive (out.label y) = false :=
    sweep_exhausts adj _ (within_downward right inclusive) n start
      (by simp [start])
  have settled : x ∉ out.pending := by
    intro hx
    obtain ⟨y,hy,lower⟩ := first_pending committed path hx
    have eligible := within_downward right inclusive lower inCut
    rw [inactive y hy] at eligible
    contradiction
  exact ⟨settled, committed.honest x, fun q => (committed.done x settled q).1⟩

/-- A previously opened atom accepts a new exterior offer without rebuilding
its state or reinstating any settled vertex. Only the addressed bank changes. -/
def deliver (s : State V D) (x : V) (offer : D) : State V D :=
  ⟨s.pending, fun y => if y = x then smaller (s.label y) offer else s.label y⟩

def withOffer (prior : V → D → Prop) (x : V) (offer : D) (y : V) (p : D) :=
  prior y p ∨ (y=x ∧ p=offer)

private theorem delivered_le (s : State V D) (x y : V) (a : D) :
    (deliver s x a).label y ≤ s.label y := by
  simp only [deliver]
  split
  · exact smaller_left _ _
  · exact Length.refl _

omit [DecidableRel ((· ≤ ·) : D → D → Prop)] [DecidableEq V] in
private theorem extend_origin {adj : V → List (V × D)} {seed : V → D}
    {prior newer : V → D → Prop} (grows : ∀ {y p}, prior y p → newer y p)
    {y : V} {p : D} (path : OfferPath adj seed prior y p) :
    OfferPath adj seed newer y p := by
  induction path with
  | start z => exact .start z
  | arrival e => exact .arrival (grows e)
  | step _ e ih => exact .step ih e

omit [DecidableRel ((· ≤ ·) : D → D → Prop)] [DecidableEq V] in
private theorem new_path {adj : V → List (V × D)} {seed : V → D}
    {prior : V → D → Prop} {x y : V} {a p : D}
    (path : OfferPath adj seed (withOffer prior x a) y p) :
    OfferPath adj seed prior y p ∨ a ≤ p := by
  induction path with
  | start z => exact Or.inl (.start z)
  | arrival e =>
    rcases e with old | ⟨_,rfl⟩
    · exact Or.inl (.arrival old)
    · exact Or.inr (Length.refl _)
  | @step u q y w _ e ih =>
    rcases ih with old | cheap
    · exact Or.inl (.step old e)
    · have h := Length.add_mono cheap (Length.nonneg w)
      exact Or.inr (by simpa only [Length.add_zero] using h)

/-- A timely handoff preserves the complete settling invariant. Its only
timing obligation is that no already-emitted true value exceed the offered
price. The separated endpoint barriers supply this obligation in the bare
quotient. Exterior offers can occur successively and at different entrances. -/
theorem deliver_invariant {adj : V → List (V × D)} {seed : V → D}
    {s : State V D} {prior : V → D → Prop} (good : Invariant adj seed s prior)
    (x : V) (a : D) (timely : ∀ y, y ∉ s.pending → s.label y ≤ a) :
    Invariant adj seed (deliver s x a) (withOffer prior x a) := by
  constructor
  · intro y
    have old : OfferPath adj seed (withOffer prior x a) y (s.label y) :=
      extend_origin (fun h => Or.inl h) (good.honest y)
    simp only [deliver]
    split <;> rename_i xy
    · unfold smaller
      split
      · exact old
      · exact .arrival (Or.inr ⟨xy,rfl⟩)
    · exact old
  · intro y
    exact Length.trans (delivered_le s x y a) (good.initial y)
  · intro y p arrival
    rcases arrival with old | ⟨rfl,rfl⟩
    · exact Length.trans (delivered_le s x y a) (good.injected old)
    · simp only [deliver, if_true]
      exact smaller_right _ _
  · intro y closed p path
    rcases new_path path with old | fromNew
    · have h := good.done y closed old
      exact ⟨Length.trans (delivered_le _ _ _ _) h.1,
        fun e => Length.trans (delivered_le _ _ _ _) (h.2 e)⟩
    · have price := Length.trans (timely y closed) fromNew
      have already := good.done y closed (good.honest y)
      exact ⟨Length.trans (delivered_le _ _ _ _) price,
        fun ew => Length.trans (delivered_le _ _ _ _)
          (Length.trans (already.2 ew) (Length.add_mono price (Length.refl _)))⟩

/-- Consume a later cut of the very same state. Its proof includes paths
originating at every previously delivered outside offer. -/
def resume (adj : V → List (V × D)) (s : State V D) (right : D) (inclusive : Bool) :=
  sweep adj (within right inclusive) s.pending.length s

theorem resume_correct {adj : V → List (V × D)} {seed : V → D} {prior : V → D → Prop}
    {s : State V D} (good : Invariant adj seed s prior) (right : D) (inclusive : Bool)
    {x : V} {p : D} (path : OfferPath adj seed prior x p)
    (admitted : within right inclusive p = true) :
    let out := resume adj s right inclusive
    x ∉ out.pending ∧ OfferPath adj seed prior x (out.label x) ∧
      ∀ {q}, OfferPath adj seed prior x q → out.label x ≤ q := by
  let out := resume adj s right inclusive
  have g : Invariant adj seed out prior := sweep_invariant adj _ _ good
  have exhausted := sweep_exhausts adj _ (within_downward right inclusive)
    s.pending.length s (Nat.le_refl _)
  have settled : x ∉ out.pending := by
    intro h
    obtain ⟨y,hy,under⟩ := first_pending g path h
    have a := within_downward right inclusive under admitted
    have off : within right inclusive (out.label y) = false := exhausted y hy
    rw [off] at a
    contradiction
  exact ⟨settled,g.honest x,fun h => (g.done x settled h).1⟩

end UndirectedSSSP.ThresholdCalendar
