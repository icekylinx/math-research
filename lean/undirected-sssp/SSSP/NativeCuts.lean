import Std

/-! Endpoint-tagged admission at a native execution cell. This module derives the
single-cell deadline, exclusion and backward-leg laws. Event order is an
explicit input to the separate chronological seed lemma. -/
namespace UndirectedSSSP.NativeCuts

class Clock (P : Type u) extends Zero P, Add P, LE P where
  refl : ∀ p : P, p ≤ p
  trans : ∀ {p q r : P}, p ≤ q → q ≤ r → p ≤ r
  total : ∀ p q : P, p ≤ q ∨ q ≤ p
  add_mono : ∀ {p q : P}, p ≤ q → ∀ w : P, p + w ≤ q + w
  zero_add : ∀ p : P, 0 + p = p
  add_zero : ∀ p : P, p + 0 = p
  comm : ∀ p q : P, p + q = q + p

variable {P : Type u} [Clock P]

structure Cut (P : Type u) where
  endpoint : P
  closed : Bool
  deriving Repr

def Cut.Admits (c : Cut P) (v : P) : Prop :=
  if c.closed then v ≤ c.endpoint else ¬ c.endpoint ≤ v

theorem Cut.downward (cut : Cut P) {u v : P} (huv : u ≤ v)
    (hv : cut.Admits v) : cut.Admits u := by
  cases cut with
  | mk endpoint bit =>
    cases bit with
    | false =>
      exact fun h => hv (Clock.trans h huv)
    | true =>
      exact Clock.trans huv hv

/-- The right cut is at or before the open nominal end. -/
structure Slice (P : Type u) [Clock P] where
  nominal : P
  width : P
  lower : P
  rightCut : Cut P
  start_le : nominal ≤ lower
  right_le : rightCut.endpoint ≤ nominal + width
  closed_before_end : rightCut.closed = true → ¬ nominal + width ≤ rightCut.endpoint

def Slice.Contains (j : Slice P) (k : P) : Prop := j.lower ≤ k ∧ j.rightCut.Admits k

def Slice.admission (j : Slice P) (earlier : Bool) : Cut P :=
  if earlier then j.rightCut else ⟨j.lower, false⟩

theorem Slice.below_nominal_end (j : Slice P) {v : P}
    (hv : j.rightCut.Admits v) : ¬ j.nominal + j.width ≤ v := by
  cases h : j.rightCut.closed with
  | false =>
    have hv' : ¬ j.rightCut.endpoint ≤ v := by simpa [Cut.Admits, h] using hv
    exact fun he => hv' (Clock.trans j.right_le he)
  | true =>
    have hv' : v ≤ j.rightCut.endpoint := by simpa [Cut.Admits, h] using hv
    exact fun he => j.closed_before_end h (Clock.trans he hv')

/-- The traditional numerical deadline implies the actual tagged admission. -/
theorem deadline (j : Slice P) {k v : P} (hk : j.Contains k) (earlier : Bool)
    (h : v + (if earlier then 0 else j.width) ≤ k) :
    (j.admission earlier).Admits v := by
  cases earlier with
  | true =>
    have hv : v ≤ k := by simpa [Clock.add_zero] using h
    exact j.rightCut.downward hv hk.2
  | false =>
    have hv : v + j.width ≤ k := by simpa using h
    show ¬ j.lower ≤ v
    intro hlow
    have hnom := Clock.add_mono (Clock.trans j.start_le hlow) j.width
    exact j.below_nominal_end hk.2 (Clock.trans hnom hv)

/-- At the writer's own visit its barrier-shifted key lies outside the
receiver's admission segment. Here earlier refers to the receiver. -/
theorem writer_excluded (j : Slice P) {k : P} (hk : j.Contains k) (earlier : Bool) :
    ¬ (j.admission earlier).Admits (k + (if earlier then j.width else 0)) := by
  cases earlier with
  | false =>
    show ¬ (¬ j.lower ≤ k + 0)
    simpa [Clock.add_zero] using (fun h : ¬ j.lower ≤ k => h hk.1)
  | true =>
    intro hv
    apply j.below_nominal_end hv
    exact Clock.add_mono (Clock.trans j.start_le hk.1) j.width

/-- In the enclosing LCA slice, a backward positive-unit leg starts before
the nominal lower endpoint whenever its end is admitted in that slice. -/
theorem backward_leg {a w s t : P} (head_before_end : ¬ a + w ≤ t)
    (leg : s + w ≤ t) : ¬ a ≤ s := by
  intro h
  exact head_before_end (Clock.trans (Clock.add_mono h w) leg)

/-- Inclusion of the real initial segments represented by two tagged cuts. -/
def Cut.Included (a b : Cut P) : Prop := ∀ ⦃v⦄, a.Admits v → b.Admits v

theorem Cut.inc_refl (a : Cut P) : a.Included a := fun {_} h => h

theorem Cut.Included.inc_trans {a b c : Cut P} (h : a.Included b) (k : b.Included c) :
    a.Included c := fun {_} hv => k (h hv)

/-- A cut's endpoint and boundary bit encode its inclusion order. -/
def EndpointOrder (a b : Cut P) : Prop :=
  (¬ b.endpoint ≤ a.endpoint) ∨
    (a.endpoint = b.endpoint ∧ (a.closed = true → b.closed = true))

theorem included_of_endpoint_order {a b : Cut P} (order : EndpointOrder a b) : a.Included b := by
  intro v hv
  cases ha : a.closed <;> cases hb : b.closed
  all_goals simp only [Cut.Admits, ha, hb, Bool.false_eq_true, if_false, if_true] at hv ⊢
  all_goals rcases order with strict | ⟨equal, flags⟩
  · intro h
    exact hv (Clock.trans ((Clock.total _ _).resolve_right strict) h)
  · simpa only [equal] using hv
  · exact Clock.trans ((Clock.total _ _).resolve_right hv) ((Clock.total _ _).resolve_right strict)
  · simpa only [equal] using (Clock.total _ _).resolve_right hv
  · intro h
    exact strict (Clock.trans h hv)
  · simp [ha,hb] at flags
  · exact Clock.trans hv ((Clock.total _ _).resolve_right strict)
  · simpa only [equal] using hv

/-- Every allowed side at this visit admits a price strictly below its
nominal start. This also covers the singleton at an inclusive terminal cap. -/
theorem Slice.before_start (j : Slice P) {k v : P} (hk : j.Contains k)
    (below : ¬ j.nominal ≤ v) (earlier : Bool) : (j.admission earlier).Admits v := by
  cases earlier with
  | false =>
    exact fun h => below (Clock.trans j.start_le h)
  | true =>
    have vn := (Clock.total v j.nominal).resolve_right below
    exact j.rightCut.downward (Clock.trans vn (Clock.trans j.start_le hk.1)) hk.2

/-- Both ticket sides lie below the open nominal end, including when the
actual upper endpoint itself is admitted at a cap. -/
theorem Slice.admitted_before_end (j : Slice P) {k v : P} (hk : j.Contains k)
    (earlier : Bool) (h : (j.admission earlier).Admits v) : ¬ j.nominal+j.width ≤ v := by
  cases earlier with
  | true => exact j.below_nominal_end h
  | false =>
    have hv : ¬ j.lower ≤ v := h
    intro he
    have hnk := j.below_nominal_end hk.2
    exact hnk (Clock.trans he (Clock.trans ((Clock.total _ _).resolve_right hv) hk.1))

/-- The three cases at an actual LCA in the transitive admission proof.
For an outside observer the two cut records are identical. For a forward
leg the target cut is included in the source cut by the static leaf order.
In the remaining case both cuts belong to a common enclosing nominal cell. -/
inductive LegView (source target : Cut P) (s t : P) : Prop where
  | ordered (price : s ≤ t) (cuts : target.Included source) : LegView source target s t
  | outside (price : s ≤ t) (same : source = target) : LegView source target s t
  | backward (lo width : P) (leg : s+width ≤ t)
      (lower : ∀ {v}, (¬ lo ≤ v) → source.Admits v)
      (upper : ∀ {v}, target.Admits v → ¬ lo+width ≤ v) : LegView source target s t

theorem predecessor_admission {source target : Cut P} {s t : P}
    (geometry : LegView source target s t) (due : target.Admits t) : source.Admits s := by
  cases geometry with
  | ordered price cuts => exact source.downward price (cuts due)
  | outside price same => exact same ▸ target.downward price due
  | backward lo width leg lower upper => exact lower (backward_leg (upper due) leg)

/-- A fixed ticket's visible occurrences. A callback in an outside child
contributes one constant cut, nested visits stay within their enclosing cuts,
and successive temporal visits have disjoint ordered ranges. Leaves can be
omitted when their subtrees have no real callback. -/
inductive Occurrences : Cut P → Cut P → List (Cut P) → Prop where
  | silent {lo hi} (bounds : lo.Included hi) : Occurrences lo hi []
  | observed (c : Cut P) : Occurrences c c [c]
  | nested {lo hi a b xs} (left : lo.Included a) (child : Occurrences a b xs)
      (right : b.Included hi) : Occurrences lo hi xs
  | sequence {a b c d xs ys} (early : Occurrences a b xs)
      (separate : b.Included c) (late : Occurrences c d ys) :
      Occurrences a d (xs ++ ys)

theorem Occurrences.span {lo hi : Cut P} {xs : List (Cut P)}
    (h : Occurrences lo hi xs) : lo.Included hi := by
  induction h with
  | silent bounds => exact bounds
  | observed c => exact c.inc_refl
  | nested left _ right ih => exact left.inc_trans (ih.inc_trans right)
  | sequence _ separate _ ihl ihr => exact ihl.inc_trans (separate.inc_trans ihr)

theorem Occurrences.bounds {lo hi : Cut P} {xs : List (Cut P)} (trace : Occurrences lo hi xs) :
    ∀ x ∈ xs, lo.Included x ∧ x.Included hi := by
  induction trace with
  | silent _ => simp
  | observed c =>
    intro x hx
    have eq : x = c := by simpa using hx
    subst x
    exact ⟨c.inc_refl, c.inc_refl⟩
  | nested left _ right ih =>
    intro x hx
    exact ⟨left.inc_trans (ih x hx).1, (ih x hx).2.inc_trans right⟩
  | sequence early separate late ihl ihr =>
    intro x hx
    rcases List.mem_append.mp hx with hl | hr
    · exact ⟨(ihl x hl).1, (ihl x hl).2.inc_trans (separate.inc_trans late.span)⟩
    · exact ⟨early.span.inc_trans (separate.inc_trans (ihr x hr).1), (ihr x hr).2⟩

/-- Monotonicity follows from local nesting and temporal separation,
including a closed terminal cut at an equal numerical endpoint. -/
theorem Occurrences.chronological {lo hi : Cut P} {xs : List (Cut P)}
    (trace : Occurrences lo hi xs) : xs.Pairwise Cut.Included := by
  induction trace with
  | silent _ => exact .nil
  | observed _ => simp
  | nested _ _ _ ih => exact ih
  | sequence early separate late ihl ihr =>
    apply List.pairwise_append.mpr
    refine ⟨ihl, ihr, ?_⟩
    intro x hx y hy
    exact (early.bounds x hx).2.inc_trans (separate.inc_trans (late.bounds y hy).1)

/-- Consequence of monotone cuts and writer exclusion on a chronological
sequence of actual events, indexed in callback order. -/
theorem seed_precedes (cuts : Nat → Cut P)
    (ordered : ∀ ⦃m n⦄, m ≤ n → ∀ ⦃v⦄, (cuts m).Admits v → (cuts n).Admits v)
    {writer observer : Nat} {lower trueValue : P}
    (excluded : ¬ (cuts writer).Admits lower) (writtenBy : lower ≤ trueValue)
    (due : (cuts observer).Admits trueValue) : writer < observer := by
  have h : ¬ observer ≤ writer := by
    intro he
    exact excluded (ordered he ((cuts observer).downward writtenBy due))
  omega

end UndirectedSSSP.NativeCuts
