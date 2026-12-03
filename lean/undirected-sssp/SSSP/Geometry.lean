import SSSP.Hardening

/-! Corrective geometry for nearest-mark plateaus, rooted bare calendars and
parallel radial rows. All scale inequalities are polymorphic in the ordered
nonnegative length type used by the manuscript. -/
namespace UndirectedSSSP.Geometry
open UndirectedSSSP.Hardening

variable {D : Type u} [Length D]

/-- This strict relation only uses the permitted non-strict comparison. -/
def Strict (a b : D) : Prop := ¬ b ≤ a

private theorem strict_of_le_strict {a b c : D} (h : a ≤ b) (k : Strict b c) :
    Strict a c := fun e => k (Length.trans e h)

private theorem strict_of_strict_le {a b c : D} (h : Strict a b) (k : b ≤ c) :
    Strict a c := fun e => h (Length.trans k e)

private theorem le_of_strict {a b : D} (h : Strict a b) : a ≤ b :=
  (Length.total _ _).resolve_right h

def double (a : D) := a + a

def octave (a : D) : Nat → D
  | 0 => a
  | n+1 => double (octave a n)

theorem le_double (a : D) : a ≤ double a := by
  have h := Length.add_mono (Length.refl a) (Length.nonneg a)
  simpa [double, Length.add_zero] using h

theorem double_mono {a b : D} (h : a ≤ b) : double a ≤ double b :=
  Length.add_mono h h

theorem octave_monotone (a : D) {i j : Nat} (h : i ≤ j) :
    octave a i ≤ octave a j := by
  induction h with
  | refl => exact Length.refl _
  | step _ ih => exact Length.trans ih (le_double _)

/-- E is a strict dyadic successor of the low endpoint's tree arm, and L
is 32 times the high endpoint's width. Only the two containing octaves enter
the proof. Multiplication and division on arbitrary lengths are absent. -/
theorem cross_component_barrier {arm radius lower previous : D}
    (outside : Strict (octave arm 4) radius)
    (previousFits : previous ≤ arm)
    (radiusBelowNext : Strict radius (double lower)) :
    Strict (double previous) lower := by
  intro h
  have i : double lower ≤ double (double arm) :=
    double_mono (Length.trans h (double_mono previousFits))
  have j : double (double arm) ≤ octave arm 4 :=
    octave_monotone arm (i := 2) (j := 4) (by decide)
  exact outside (Length.trans (le_of_strict radiusBelowNext) (Length.trans i j))

/-- The tail offer is already available when E completes. The high endpoint
cannot have fired at a true price earlier than L. A return step cannot
improve the known low-side arm, even if its tail happens to be at zero. -/
theorem cross_component_service {arm radius lower previous dLow dHigh w : D}
    (outside : Strict (octave arm 4) radius)
    (previousFits : previous ≤ arm) (successorAbove : Strict arm (double previous))
    (lowerFits : lower ≤ radius) (radiusBelowNext : Strict radius (double lower))
    (tailBound : dLow ≤ arm) (headBound : radius ≤ dHigh) (bottleneck : radius ≤ w) :
    Strict dLow (double previous) ∧ Strict (double previous) lower ∧
      lower ≤ dHigh ∧ Strict arm (dHigh + w) := by
  have aw : Strict arm w :=
    strict_of_strict_le (strict_of_le_strict
      (octave_monotone arm (i := 0) (j := 4) (by decide)) outside) bottleneck
  have total : w ≤ dHigh + w := by
    have h := Length.add_mono (Length.nonneg dHigh) (Length.refl w)
    simpa only [Length.zero_add] using h
  exact ⟨strict_of_le_strict tailBound successorAbove,
    cross_component_barrier outside previousFits radiusBelowNext,
    Length.trans lowerFits headBound,strict_of_strict_le aw total⟩

/-- An exact crossing between two ordinary atoms in one local comparison
component lives in strictly separated half-open width cells. Their first
and last grid points may be on different dyadic widths. -/
theorem separate_half_open_cells {left right qTail qHead dTail dHead w : D}
    (tailIn : left ≤ dTail)
    (headIn : Strict dHead (right + qHead))
    (tight : dHead = dTail + w) (paysBoth : qTail + qHead ≤ w) :
    Strict (left + qTail) right := by
  intro backwards
  have before := Length.add_mono backwards (Length.refl qHead)
  rw [Length.assoc] at before
  exact headIn (tight ▸ Length.trans before (Length.add_mono tailIn paysBoth))

/-- A tight arc that runs backwards in a child order pays the parent's unit.
It cannot require service from a later child in the same nominal cell,
including the case in which its exact head price is the next boundary. -/
theorem no_backward_same_cell {left unit dTail dHead w : D}
    (tailIn : left ≤ dTail) (headIn : Strict dHead (left + unit))
    (tight : dHead = dTail + w) (barrier : unit ≤ w) : False :=
  headIn (tight ▸ Length.add_mono tailIn barrier)

inductive NonemptyPath (step : V → V → Prop) : V → V → Prop
  | one : step x y → NonemptyPath step x y
  | cons : step x y → NonemptyPath step y z → NonemptyPath step x z

/-- A barrier graph certified by strictly increasing event times is acyclic.
The time function is mathematical; topological sorting need not evaluate it. -/
theorem chronological_acyclic {V : Type v} {step : V → V → Prop} {time : V → D}
    (increases : ∀ {x y}, step x y → Strict (time x) (time y)) (v : V) :
    ¬ NonemptyPath step v v := by
  have along : ∀ {x y}, NonemptyPath step x y → Strict (time x) (time y) := by
    intro x y p
    induction p with
    | one e => exact increases e
    | cons e _ ih => exact strict_of_le_strict (le_of_strict (increases e)) ih
  intro p
  exact along p (Length.refl _)

/-! The symmetric complete-calendar counterexample. The intra-component
first high barrier is 32 and each low calendar extends to 100. -/
inductive BadEvent where
  | lowA | highA | lowB | highB
deriving DecidableEq

inductive WholeCalendarPrecedence : BadEvent → BadEvent → Prop
  | crossAB : WholeCalendarPrecedence .lowA .highB
  | insideB : WholeCalendarPrecedence .highB .lowB
  | crossBA : WholeCalendarPrecedence .lowB .highA
  | insideA : WholeCalendarPrecedence .highA .lowA

theorem no_whole_calendar_order :
    ¬ ∃ rank : BadEvent → Nat,
      ∀ {x y}, WholeCalendarPrecedence x y → rank x < rank y := by
  rintro ⟨rank,hr⟩
  have h₁ := hr WholeCalendarPrecedence.crossAB
  have h₂ := hr WholeCalendarPrecedence.insideB
  have h₃ := hr WholeCalendarPrecedence.crossBA
  have h₄ := hr WholeCalendarPrecedence.insideA
  omega

section Plateaus
variable {V : Type v}

/-- A walk all of whose actual edge weights are at most cap. -/
inductive Bounded (edge : V → D → V → Prop) (cap : D) : V → V → Prop
  | nil : Bounded edge cap x x
  | cons : edge x w y → w ≤ cap → Bounded edge cap y z → Bounded edge cap x z

inductive Reach (adj : V → V → Prop) : V → V → Prop
  | nil : Reach adj x x
  | cons : adj x y → Reach adj y z → Reach adj x z

def AtLevel (level : V → D) (b : D) (x : V) := level x ≤ b ∧ b ≤ level x

def PlateauStep (edge : V → D → V → Prop) (level : V → D) (b : D) (x y : V) :=
  AtLevel level b x ∧ AtLevel level b y ∧ ∃ w, edge x w y ∧ w ≤ b

/-- On an attaining bounded tree path, the first strict decrease is
reachable using only equal-level edges whose individual weights fit the
level. The hypothesis lowFromPath is precisely the upper-bound direction
of the definition of a bottleneck distance to the marks. -/
theorem plateau_exit {edge : V → D → V → Prop} {level : V → D} {mark : V → Prop}
    {b : D} (lowFromPath : ∀ {x t}, mark t → Bounded edge b x t → level x ≤ b)
    {x t : V} (path : Bounded edge b x t) (mt : mark t)
    (initial : AtLevel level b x) (endpoint : Strict (level t) b) :
    ∃ p q w, Reach (PlateauStep edge level b) x p ∧
      edge p w q ∧ w ≤ b ∧ Strict (level q) b := by
  induction path with
  | nil => exact (endpoint initial.2).elim
  | @cons x w y z e hw rest ih =>
    by_cases same : b ≤ level y
    · have yl : AtLevel level b y := ⟨lowFromPath mt rest,same⟩
      obtain ⟨p,q,w',walk,ex,le,lo⟩ := ih mt yl endpoint
      exact ⟨p,q,w',.cons ⟨initial,yl,w,e,hw⟩ walk,ex,le,lo⟩
    · exact ⟨x,y,w,.nil,e,hw,same⟩

def multiple (b : D) : Nat → D
  | 0 => 0
  | n + 1 => b + multiple b n

/-- Certified output of the plateau orientations. Each step carries its
actual edge, a weight bound at its own tail and its level monotonicity. -/
inductive Arm (edge : V → D → V → Prop) (level : V → D) :
    V → V → Nat → D → Prop
  | nil : Arm edge level x x 0 0
  | cons : edge x w y → w ≤ level x → level y ≤ level x →
      Arm edge level y z n s → Arm edge level x z (n+1) (w+s)

theorem arm_cost {edge : V → D → V → Prop} {level : V → D}
    {x z : V} {n : Nat} {s b : D} (path : Arm edge level x z n s) (upper : level x ≤ b) :
    s ≤ multiple b n := by
  induction path with
  | nil => exact Length.refl _
  | cons _ wlev drop _ ih =>
    exact Length.add_mono (Length.trans wlev upper) (ih (Length.trans drop upper))

/-- The lexicographic rank (old bottleneck, distance to a measured exit)
precludes a repeated vertex in a selected arm. -/
def RankBelow (a b : D × Nat) :=
  Strict a.1 b.1 ∨ (a.1 ≤ b.1 ∧ b.1 ≤ a.1 ∧ a.2 < b.2)

theorem rank_transitive {a b c : D × Nat} (ab : RankBelow a b) (bc : RankBelow b c) :
    RankBelow a c := by
  rcases ab with as | ⟨al,ba,an⟩
  · rcases bc with bs | ⟨bl,_,_⟩
    · exact Or.inl (strict_of_strict_le as (le_of_strict bs))
    · exact Or.inl (strict_of_strict_le as bl)
  · rcases bc with bs | ⟨bl,cb,bn⟩
    · exact Or.inl (strict_of_le_strict al bs)
    · exact Or.inr ⟨Length.trans al bl, Length.trans cb ba, Nat.lt_trans an bn⟩

theorem descending_arm_acyclic {step : V → V → Prop} {rank : V → D × Nat}
    (drops : ∀ {x y}, step x y → RankBelow (rank y) (rank x)) (x : V) :
    ¬ NonemptyPath step x x := by
  have along : ∀ {v w}, NonemptyPath step v w → RankBelow (rank w) (rank v) := by
    intro v w p
    induction p with
    | one e => exact drops e
    | cons e _ ih => exact rank_transitive ih (drops e)
  intro p
  rcases along p with h | ⟨_,_,h⟩
  · exact h (Length.refl _)
  · exact (Nat.lt_irrefl _) h
end Plateaus

section Parallel
variable {R : Type v} [DecidableRel ((· ≤ ·) : D → D → Prop)]

/-- Select an actual minimum after testing each individual row at its own
support. Ties preserve the first row. -/
def cheapest (admit : R → Bool) (score : R → D) : List R → Option R
  | [] => none
  | x :: xs =>
    let rest := cheapest admit score xs
    if admit x then
      match rest with
      | none => some x
      | some y => if score x ≤ score y then some x else some y
    else rest

omit [DecidableRel ((· ≤ ·) : D → D → Prop)] in
private theorem choose_le_right {a b : D} (h : ¬ a ≤ b) : b ≤ a :=
  (Length.total _ _).resolve_left h

theorem cheapest_spec (admit : R → Bool) (score : R → D) (rows : List R) :
    (∀ j, cheapest admit score rows = some j → j ∈ rows ∧ admit j = true) ∧
    (∀ i ∈ rows, admit i = true →
      ∃ j, cheapest admit score rows = some j ∧ score j ≤ score i) := by
  induction rows with
  | nil => simp [cheapest]
  | cons x xs ih =>
    by_cases ax : admit x = true
    · cases rest : cheapest admit score xs with
      | none =>
        simp only [cheapest, ax, ↓reduceIte, rest, Option.some.injEq,
          List.mem_cons, forall_eq', true_or, and_true]
        refine ⟨trivial, ?_⟩
        intro i hi ai
        refine ⟨x, rfl, ?_⟩
        rcases hi with rfl | hi
        · exact Length.refl _
        · obtain ⟨j, hj, _⟩ := ih.2 i hi ai
          simp [rest] at hj
      | some y =>
        obtain ⟨ym,ay⟩ := ih.1 y rest
        by_cases xy : score x ≤ score y
        · simp only [cheapest, ax, ↓reduceIte, rest, xy, Option.some.injEq,
            List.mem_cons, forall_eq', true_or, and_true]
          refine ⟨trivial, ?_⟩
          intro i hi ai
          refine ⟨x, rfl, ?_⟩
          rcases hi with rfl | hi
          · exact Length.refl _
          · obtain ⟨j,hj,hji⟩ := ih.2 i hi ai
            obtain rfl : y = j := Option.some.inj (rest.symm.trans hj)
            exact Length.trans xy hji
        · simp only [cheapest, ax, ↓reduceIte, rest, xy, Option.some.injEq,
            List.mem_cons, forall_eq', ym, or_true, ay, and_true]
          refine ⟨trivial, ?_⟩
          intro i hi ai
          refine ⟨y, rfl, ?_⟩
          rcases hi with rfl | hi
          · exact choose_le_right xy
          · obtain ⟨j,hj,hji⟩ := ih.2 i hi ai
            obtain rfl : y = j := Option.some.inj (rest.symm.trans hj)
            exact hji
    · simp only [cheapest, ax, ↓reduceIte, List.mem_cons]
      constructor
      · intro j hj
        obtain ⟨hm,ha⟩ := ih.1 j hj
        exact ⟨Or.inr hm,ha⟩
      · intro i hi ai
        rcases hi with rfl | hi
        · exact (ax ai).elim
        · exact ih.2 i hi ai

/-- The selected auxiliary edge certifies the rooted-coordinate bound for
every admitted original row. The common additive detour is kept explicit. -/
theorem radial_row_witness (admit : R → Bool) (support : R → D) (rows : List R)
    (detour : D) {i : R} (member : i ∈ rows) (radial : admit i = true) :
    ∃ j, cheapest admit support rows = some j ∧ j ∈ rows ∧ admit j = true ∧
      support j + detour ≤ support i + detour := by
  obtain ⟨j, hj, hjc⟩ := (cheapest_spec admit support rows).2 i member radial
  obtain ⟨hm, ha⟩ := (cheapest_spec admit support rows).1 j hj
  exact ⟨j, hj, hm, ha, Length.add_mono hjc (Length.refl _)⟩

/-- If the retained row gives an available undirected auxiliary edge,
every originally admitted parallel row obeys both rooted Lipschitz
inequalities at its own auxiliary cost. -/
theorem radial_lipschitz (admit : R → Bool) (support : R → D) (rows : List R)
    (detour jLeft jRight : D)
    (edge : ∀ j, cheapest admit support rows = some j →
      jLeft ≤ jRight + (support j + detour) ∧ jRight ≤ jLeft + (support j + detour))
    {i : R} (member : i ∈ rows) (radial : admit i = true) :
    jLeft ≤ jRight + (support i + detour) ∧ jRight ≤ jLeft + (support i + detour) := by
  obtain ⟨j,hj,_,_,hjc⟩ := radial_row_witness admit support rows detour member radial
  have hjr := edge j hj
  exact ⟨Length.trans hjr.1 (Length.add_mono (Length.refl _) hjc),
    Length.trans hjr.2 (Length.add_mono (Length.refl _) hjc)⟩
end Parallel

section Quotient
local instance : Std.Associative (α := D) (· + ·) := ⟨Length.assoc⟩
local instance : Std.Commutative (α := D) (· + ·) := ⟨Length.comm⟩

theorem multiple_mono {a b : D} (h : a ≤ b) (n : Nat) :
    multiple a n ≤ multiple b n := by
  induction n with
  | zero => exact Length.refl _
  | succ _ ih => exact Length.add_mono h ih

theorem multiple_add (a b : D) (n : Nat) :
    multiple (a+b) n = multiple a n + multiple b n := by
  induction n with
  | zero => exact (Length.add_zero _).symm
  | succ n ih =>
    simp only [multiple, ih]
    ac_rfl

theorem multiple_zero (k : Nat) : multiple (0 : D) k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [multiple, ih, Length.add_zero]

def crossingAllowance (k : Nat) (w : D) := multiple w k + w + multiple w k

/-- The fine quotient keeps a bare edge's price w. Its actual lift additionally
pays the two fine-arm lengths. Accumulators retain both metrics. -/
inductive Lift (k : Nat) : D → D → Prop
  | nil : Lift k 0 0
  | cons : a ≤ multiple w k → b ≤ multiple w k → Lift k v s →
      Lift k (w+v) ((a+w+b)+s)

theorem quotient_path_upper {k : Nat} {v s : D} (p : Lift k v s) :
    s ≤ crossingAllowance k v := by
  induction p with
  | nil => simp only [crossingAllowance, multiple_zero, Length.add_zero]; exact Length.refl _
  | @cons a w b v s aBound bBound _ ih =>
    have bound := Length.add_mono
      (Length.add_mono (Length.add_mono aBound (Length.refl w)) bBound) ih
    apply Length.trans bound
    have eq : (multiple w k + w + multiple w k) + crossingAllowance k v =
        crossingAllowance k (w+v) := by
      unfold crossingAllowance
      rw [multiple_add]
      ac_rfl
    rw [eq]
    exact Length.refl _

/-- Appending one within-cell arm converts the bare distance V to a genuine
upper of at most (3k+1)J. The statement applies to any chosen quotient path;
optimality is used only through the independently established V ≤ J. -/
theorem quotient_site_upper {k : Nat} {v s arm j : D} (p : Lift k v s)
    (projected : v ≤ j) (armBound : arm ≤ multiple j k) :
    s + arm ≤ multiple j k + j + multiple j k + multiple j k := by
  have m := multiple_mono projected k
  exact Length.add_mono (Length.trans (quotient_path_upper p)
    (Length.add_mono (Length.add_mono m projected) m)) armBound
end Quotient

section SupportBudget
local instance : Std.Associative (α := D) (· + ·) := ⟨Length.assoc⟩
local instance : Std.Commutative (α := D) (· + ·) := ⟨Length.comm⟩

private theorem partL (a b : D) : a ≤ a+b := by
  have h := Length.add_mono (Length.refl a) (Length.nonneg b)
  simpa only [Length.add_zero] using h

private theorem partR (a b : D) : b ≤ a+b := by
  rw [Length.comm]
  exact partL _ _

theorem multiple_index_add (b : D) (n m : Nat) :
    multiple b (n+m) = multiple b n + multiple b m := by
  induction n with
  | zero => simp only [Nat.zero_add, multiple, Length.zero_add]
  | succ n ih => simp only [Nat.succ_add, multiple, ih, Length.assoc]

theorem multiple_index_mono (b : D) {n m : Nat} (h : n ≤ m) :
    multiple b n ≤ multiple b m := by
  induction h with
  | refl => exact Length.refl _
  | step _ ih => exact Length.trans ih (partR _ _)

theorem multiple_double (b : D) (n : Nat) : multiple (double b) n = multiple b (2*n) := by
  rw [show 2*n = n+n by omega, multiple_index_add]
  exact multiple_add _ _ _

/-- A guarded external edge pays both endpoint radii. It is enough that
the larger radius is at least twice the smaller and radius is 1-Lipschitz. -/
theorem guarded_entry {small large w : D} (separate : double small ≤ large)
    (metric : large ≤ small+w) : small ≤ w ∧ large ≤ double w := by
  have h : small + small ≤ w + small := by
    rw [Length.comm w small]
    exact Length.trans separate metric
  have sw := Length.cancel h
  exact ⟨sw, Length.trans metric (Length.add_mono sw (Length.refl _))⟩

theorem external_support {a b w : D} (aw : a ≤ double w) (bw : b ≤ double w) :
    w+a+b ≤ multiple w 5 := by
  have h := Length.add_mono (Length.add_mono (Length.refl w) aw) bw
  apply Length.trans h
  have eq : w + double w + double w = multiple w 5 := by
    simp only [multiple,double, Length.add_zero]
    ac_rfl
  exact eq ▸ Length.refl _

/-- An actual same-body run, indexed by the first and last radii, total
physical length, total natural support, and number of edges. -/
inductive SoftRun : D → D → D → D → Nat → Prop
  | nil : SoftRun a a 0 0 0
  | cons : b ≤ a+w → SoftRun b z s c n →
      SoftRun a z (w+s) ((w+a+b)+c) (n+1)

/-- Radius increases by no more than travel length. The inequality holds
for any cap covering the first radius plus the entire run length. -/
theorem run_uniform {a z s c cap : D} {n : Nat} (run : SoftRun a z s c n)
    (covered : a+s ≤ cap) : c ≤ s + multiple (double cap) n := by
  induction run with
  | nil =>
    simp only [multiple, Length.add_zero]
    exact Length.refl _
  | @cons b a w z s c n near _ ih =>
    have tailCap : b+s ≤ cap := by
      have h := Length.add_mono near (Length.refl s)
      rw [Length.assoc] at h
      exact Length.trans h covered
    have aCap : a ≤ cap := Length.trans (partL _ _) covered
    have bCap : b ≤ cap := Length.trans (partL _ _) tailCap
    have first := Length.add_mono (Length.add_mono (Length.refl w) aCap) bCap
    have h := Length.add_mono first (ih tailCap)
    apply Length.trans h
    have eq : (w+cap+cap)+(s+multiple (double cap) n) =
        (w+s)+multiple (double cap) (n+1) := by
      simp only [multiple,double]
      ac_rfl
    exact eq ▸ Length.refl _

theorem run_budget {a z s c : D} {n t : Nat} (run : SoftRun a z s c n) (small : n ≤ t) :
    c ≤ multiple (s+a) (2*t+1) := by
  have h := run_uniform run (cap := s+a) (by rw [Length.comm]; exact Length.refl _)
  rw [multiple_double] at h
  have top := Length.add_mono (partL s a) (multiple_index_mono (s+a)
    (show 2*n ≤ 2*t by omega))
  exact Length.trans h top

/-- The remainder of a word is partitioned into an external edge and the
possibly empty following same-body run. The actual external length pays the
entering radius and the external natural support. -/
inductive JoinedRuns (t : Nat) : D → D → Prop
  | nil : JoinedRuns t 0 0
  | group : ext ≤ multiple w 5 → a ≤ double w → SoftRun a z s c n → n ≤ t →
      JoinedRuns t later support →
      JoinedRuns t ((w+s)+later) ((ext+c)+support)

theorem later_supports {t : Nat} (ht : 1 ≤ t) {v c : D} (segments : JoinedRuns t v c) :
    c ≤ multiple v (12*t) := by
  induction segments with
  | nil => rw [multiple_zero]; exact Length.refl _
  | @group ext w a z s c n later support outer entry run small _ ih =>
    let base := w+s
    have extPaid : ext ≤ multiple base 5 := Length.trans outer
      (multiple_mono (partL w s) _)
    have cap : s+a ≤ double base := by
      have h := Length.add_mono (le_double s) entry
      apply Length.trans h
      have eq : double s + double w = double base := by unfold base double; ac_rfl
      exact eq ▸ Length.refl _
    have runPaid := Length.trans (run_budget run small) (multiple_mono cap (2*t+1))
    rw [multiple_double] at runPaid
    have groupPaid := Length.add_mono extPaid runPaid
    rw [← multiple_index_add] at groupPaid
    have enough := multiple_index_mono base (show 5+2*(2*t+1) ≤ 12*t by omega)
    have h := Length.add_mono (Length.trans groupPaid enough) ih
    rw [multiple_add]
    exact h

/-- The manuscript's 12t constant for every contiguous word. Its first run
may start inside a body. All subsequent runs are charged at their own
external entering edges. The estimate even omits the terminal radius. -/
theorem natural_support_sum {t : Nat} (ht : 1 ≤ t)
    {a z s c rest restSupport : D} {n : Nat}
    (first : SoftRun a z s c n) (short : n ≤ t) (later : JoinedRuns t rest restSupport) :
    c+restSupport ≤ multiple ((s+rest)+a) (12*t) := by
  have h₁ := Length.trans (run_budget first short)
    (multiple_index_mono (s+a) (show 2*t+1 ≤ 12*t by omega))
  have h := Length.add_mono h₁ (later_supports ht later)
  rw [← multiple_add] at h
  have eq : (s+a)+rest = (s+rest)+a := by ac_rfl
  exact eq ▸ h

theorem multiple_nested (x : D) (m n : Nat) :
    multiple (multiple x m) n = multiple x (m*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change multiple x m + multiple (multiple x m) n = multiple x (m*(n+1))
    rw [ih, Nat.mul_succ, Nat.add_comm (m*n) m]
    exact (multiple_index_add x m (m*n)).symm

theorem multiple_reflect {x y : D} {n : Nat} (hn : 0 < n)
    (scaled : multiple x n ≤ multiple y n) : x ≤ y := by
  cases n with
  | zero => omega
  | succ n =>
    rcases Length.total x y with h | h
    · exact h
    · apply Length.cancel (c := multiple y n)
      exact Length.trans (Length.add_mono (Length.refl _) (multiple_mono h n)) scaled

private theorem cap_small_terms {a b m v : D}
    (am : a ≤ m) (bm : b ≤ m) (mv : multiple m 24 ≤ v) :
    multiple (multiple b 5 + a) 4 ≤ v ∧ multiple (a+b) 2 ≤ v := by
  have h₁ := Length.add_mono (multiple_mono bm 5) am
  have six : multiple m 5 + m = multiple m 6 := by
    change multiple m 5+m = m+multiple m 5
    exact Length.comm _ _
  rw [six] at h₁
  have e₁ := multiple_mono h₁ 4
  rw [multiple_nested] at e₁
  have h₂ := Length.add_mono am bm
  have e₂ := multiple_mono h₂ 2
  change multiple (a+b) 2 ≤ multiple (double m) 2 at e₂
  rw [multiple_double] at e₂
  exact ⟨Length.trans e₁ mv, Length.trans e₂
    (Length.trans (multiple_index_mono m (show 2*2 ≤ 24 by decide)) mv)⟩

/-- Absorption at the actual ledger values C₁ = 12t, η = 1/(256t)
and χ ≤ 1/24. All denominators are cleared. D is the sum of the paid
owner detours. The first hypothesis is the protected potential's host
inequality combined with the two E-long owner arms. -/
theorem trimmed_radial_length {t : Nat} (ht : 0 < t)
    {v e a b det support : D}
    (potential : v ≤ multiple e 6 + (multiple det 3 + (multiple b 5+a)))
    (startSmall : multiple a 24 ≤ v) (endSmall : multiple b 24 ≤ v)
    (paid : multiple det (256*t) ≤ support)
    (enclosure : support ≤ multiple (v+(a+b)) (12*t)) :
    v ≤ multiple e 12 := by
  obtain ⟨ends,radii⟩ : multiple (multiple b 5+a) 4 ≤ v ∧ multiple (a+b) 2 ≤ v := by
    rcases Length.total a b with ab | ba
    · exact cap_small_terms ab (Length.refl b) endSmall
    · exact cap_small_terms (Length.refl a) ba startSmall
  have h₁ := Length.trans paid enclosure
  rw [← multiple_nested det 256 t, ← multiple_nested (v+(a+b)) 12 t] at h₁
  have detBound := multiple_reflect ht h₁
  have h₂ : multiple (v+(a+b)) 2 ≤ multiple v 3 := by
    rw [multiple_add]
    have h := Length.add_mono (Length.refl (multiple v 2)) radii
    have xe : multiple v 2+v = multiple v 3 := Length.comm _ _
    exact xe ▸ h
  have h₃ := multiple_mono detBound 2
  rw [multiple_nested, multiple_nested] at h₃
  have h₄ := multiple_mono h₂ 12
  rw [multiple_nested, multiple_nested] at h₄
  have h₅ := Length.trans
    (multiple_index_mono det (show 12*36 ≤ 256*2 by decide)) (Length.trans h₃ h₄)
  rw [← multiple_nested det 12 36] at h₅
  have twelve : multiple det 12 ≤ v := multiple_reflect (by decide : 0 < 36) h₅
  let expense := multiple det 3 + (multiple b 5+a)
  have twiceExpense : multiple expense 2 ≤ v := by
    apply multiple_reflect (by decide : 0 < 2)
    rw [multiple_nested]
    unfold expense
    rw [multiple_add, multiple_nested]
    have h := Length.add_mono twelve ends
    simpa only [multiple, Length.add_zero] using h
  have h₆ := multiple_mono potential 2
  rw [multiple_add, multiple_nested] at h₆
  have h₇ := Length.trans h₆ (Length.add_mono (Length.refl _) twiceExpense)
  apply Length.cancel (c := v)
  simpa only [multiple, Length.add_zero] using h₇
end SupportBudget

section Normalization

/-- Comparison of normalized charges w/u. This is the ordinary quotient
of nonnegative reals when interpreting the running-time proof. The runtime
does not evaluate it. The target P can be any nonnegative length model. -/
structure UnitPricing (D : Type u) (P : Type v) [Length D] [Length P] where
  cost : D → D → P
  one : P
  antitone : ∀ w {u v}, Strict 0 u → u ≤ v → cost w v ≤ cost w u
  monotone : ∀ {w v} u, w ≤ v → cost w u ≤ cost v u
  dyadic : ∀ w u, Strict 0 u → double (cost w (double u)) = cost w u
  additive : ∀ w v u, Strict 0 u → cost (w+v) u = cost w u + cost v u
  zeroMass : ∀ u, Strict 0 u → cost 0 u = 0
  unitMass : ∀ u, Strict 0 u → cost u u = one

def total (xs : List D) : D :=
  match xs with
  | [] => 0
  | x :: xs => x + total xs

def DoublesAbove (u : D) : List D → Prop
  | [] => True
  | v :: vs => double u ≤ v ∧ DoublesAbove v vs

/-- Distinct indices in a common doubling table have sufficiently separated
units. -/
theorem same_table_doubles (base : D) {i j : Nat} (h : i < j) :
    double (octave base i) ≤ octave base j := octave_monotone base h

/-- At a break between scale tables, rawParent exceeds four child reserves
while its normalized unit is within an octave. -/
theorem different_tables_double {childUnit childReserve rawParent parentUnit : D}
    (inReserve : childUnit ≤ childReserve)
    (breaks : Strict (double (double childReserve)) rawParent)
    (rounds : rawParent ≤ double parentUnit) : double childUnit ≤ parentUnit := by
  apply (Length.total _ _).resolve_right
  intro h
  exact breaks (Length.trans rounds (double_mono (Length.trans h (double_mono inReserve))))

variable {P : Type v} [Length P]

/-- Tails of ancestor charges fit within the first charge, uniformly in
the number of linked tables and the number of surviving ancestors. -/
theorem ancestor_tail (c : UnitPricing D P) (w u : D) (ancestors : List D)
    (positive : Strict 0 u) (spacing : DoublesAbove u ancestors) :
    total (ancestors.map (c.cost w)) ≤ c.cost w u := by
  induction ancestors generalizing u with
  | nil => exact Length.nonneg _
  | cons v vs ih =>
    have posDouble : Strict 0 (double u) := strict_of_strict_le positive (le_double _)
    have posV := strict_of_strict_le posDouble spacing.1
    have h₁ := ih v posV spacing.2
    have h₂ := c.antitone w posDouble spacing.1
    have bound := Length.trans (Length.add_mono (Length.refl (c.cost w v)) h₁)
      (double_mono h₂)
    rw [c.dyadic w u positive] at bound
    exact bound

/-- A primitive of native height h contributes at most 4(w/h) across its
surviving ancestors. -/
theorem normalized_primitive (c : UnitPricing D P) (w h u : D) (ancestors : List D)
    (nativePositive : Strict 0 h) (positive : Strict 0 u)
    (firstFloor : h ≤ double u) (spacing : DoublesAbove u ancestors) :
    total ((u :: ancestors).map (c.cost w)) ≤ double (double (c.cost w h)) := by
  have tail := ancestor_tail c w u ancestors positive spacing
  have first : c.cost w u ≤ double (c.cost w h) := by
    rw [← c.dyadic w u positive]
    exact double_mono (c.antitone w nativePositive firstFloor)
  exact Length.trans (Length.add_mono (Length.refl _) tail) (double_mono first)

theorem same_unit_multiple (c : UnitPricing D P) (h : D) (n : Nat)
    (pos : Strict 0 h) : c.cost (multiple h n) h = multiple c.one n := by
  induction n with
  | zero => exact c.zeroMass h pos
  | succ n ih =>
    simp only [multiple, c.additive h (multiple h n) h pos, c.unitMass h pos, ih]

/-- Each certificate of length at most C times its native height pays an
absolute 4C units across the full chain. Summing over actual node heights and
child-tree edges now counts only the linear number of certificate primitives. -/
theorem certificate_charge (c : UnitPricing D P) (w h u : D) (ancestors : List D)
    (C : Nat) (bounded : w ≤ multiple h C)
    (nativePositive : Strict 0 h) (positive : Strict 0 u)
    (firstFloor : h ≤ double u) (spacing : DoublesAbove u ancestors) :
    total ((u :: ancestors).map (c.cost w)) ≤ double (double (multiple c.one C)) := by
  have native := c.monotone h bounded
  rw [same_unit_multiple c h C nativePositive] at native
  exact Length.trans (normalized_primitive c w h u ancestors nativePositive positive
    firstFloor spacing) (double_mono (double_mono native))

/-- The same charging estimate bounds the bare-quotient calendar volume:
when a tree edge of weight w first pays at width q with w ≤ 64q, its charge
over every larger dyadic width totals at most 128. The nearest-mark calendar
uses threshold 2 instead of 64. -/
theorem calendar_edge_charge (c : UnitPricing D P) (w q : D) (widths : List D)
    (factor : Nat) (active : w ≤ multiple q factor)
    (positive : Strict 0 q) (spacing : DoublesAbove q widths) :
    total ((q :: widths).map (c.cost w)) ≤ double (multiple c.one factor) := by
  have localBound := c.monotone q active
  rw [same_unit_multiple c q factor positive] at localBound
  exact Length.trans (Length.add_mono (Length.refl _) (ancestor_tail c w q widths positive spacing))
    (double_mono localBound)

/-- Summing the charges of actual certificate primitives spends the displayed
constant once per primitive, irrespective of their ancestor-chain lengths. -/
theorem sum_per_primitive {A : Type w} (rows : List A) (charge : A → List P) (budget : P)
    (paid : ∀ x ∈ rows, total (charge x) ≤ budget) :
    total (rows.map (fun x => total (charge x))) ≤ multiple budget rows.length := by
  induction rows with
  | nil => exact Length.refl _
  | cons x xs ih =>
    exact Length.add_mono (paid x (.head _))
      (ih (fun y hy => paid y (.tail _ hy)))
end Normalization

end UndirectedSSSP.Geometry
