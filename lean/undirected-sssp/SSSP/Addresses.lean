import Std

/-! Simultaneous choice of a native address for each demanded role. -/
namespace UndirectedSSSP.Addresses

/-- A numbered operation with an address bound; endpoint addresses use their
order in the corresponding fiber. -/
structure Row (V : Type u) where
  tail : V
  head : V
  permits : Nat → Nat → Prop
  earlier : ∀ {a a' b}, a' ≤ a → permits a b → permits a' b
  later : ∀ {a b b'}, b ≤ b' → permits a b → permits a b'

/-- Words retain their particular rows even when several rows have the same endpoints. -/
inductive Word {V : Type u} (rows : Row V → Prop) (s : V) : V → Type u
  | nil : Word rows s s
  | snoc (w : Word rows s x) (e : Row V) (existsRow : rows e) (tailEq : e.tail = x) :
      Word rows s e.head

/-- An address trace realizes every operation in order, with a prescribed source address. -/
def Lift {V : Type u} {rows : Row V → Prop} {s : V} (start : Nat) :
    {v : V} → Word rows s v → Nat → Prop
  | _, .nil, a => a = start
  | _, .snoc w e _ _, b => ∃ a, Lift start w a ∧ e.permits a b

private theorem leastWitness (p : Nat → Prop) {a : Nat} (ha : p a) :
    ∃ x, p x ∧ ∀ j, p j → x ≤ j := by
  classical
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases hl : ∃ j, j < a ∧ p j
    · obtain ⟨j, hj, hp⟩ := hl
      exact ih j hj hp
    · exact ⟨a, ha, fun j hp => by
        by_cases h : j < a
        · exact (hl ⟨j, h, hp⟩).elim
        · omega⟩

private theorem greatestBounded (p : Nat → Prop) (cap : Nat) (h : ∃ a, p a)
    (bounded : ∀ a, p a → a ≤ cap) :
    ∃ a, p a ∧ ∀ b, p b → b ≤ a := by
  classical
  induction cap with
  | zero =>
    obtain ⟨a, ha⟩ := h
    exact ⟨a, ha, fun b hb => by have := bounded b hb; omega⟩
  | succ cap ih =>
    by_cases hcap : p (cap + 1)
    · exact ⟨cap + 1, hcap, bounded⟩
    · apply ih
      intro a ha
      have hh := bounded a ha
      by_cases eq : a = cap + 1
      · exact (hcap (eq ▸ ha)).elim
      · omega

variable {V : Type u} {rows : Row V → Prop} {s : V}

private def Earliest (start : Nat) {v : V} (w : Word rows s v) (a : Nat) :=
  Lift start w a ∧ ∀ b, Lift start w b → a ≤ b

/-- A bounded lift of each source word gives one compatible address at
every reachable role. Roles outside the dependency graph use address zero. -/
theorem simultaneous_reachable (start : Nat) (cap : V → Nat)
    (lifts : ∀ {v} (w : Word rows s v), ∃ a ≤ cap v, Lift start w a) :
    ∃ phi : V → Nat, (∀ v, phi v ≤ cap v) ∧
      ∀ e, rows e → Nonempty (Word rows s e.tail) → e.permits (phi e.tail) (phi e.head) := by
  classical
  let E (v : V) (a : Nat) := ∃ w : Word rows s v, Earliest start w a
  have least (v : V) (w : Word rows s v) : ∃ a, Earliest start w a := by
    obtain ⟨a, _, ha⟩ := lifts w
    exact leastWitness _ ha
  have bounded (v : V) (a : Nat) (ha : E v a) : a ≤ cap v := by
    obtain ⟨w, _, hmin⟩ := ha
    obtain ⟨b, hb, hl⟩ := lifts w
    exact Nat.le_trans (hmin b hl) hb
  have greatest (v : V) (reachable : Nonempty (Word rows s v)) :
      ∃ a, E v a ∧ ∀ b, E v b → b ≤ a := by
    obtain ⟨w⟩ := reachable
    obtain ⟨a, ha⟩ := least v w
    exact greatestBounded _ (cap v) ⟨a, w, ha⟩ (bounded v)
  let phi (v : V) := if h : Nonempty (Word rows s v) then (greatest v h).choose else 0
  have chosen (v : V) (h : Nonempty (Word rows s v)) :
      E v (phi v) ∧ ∀ b, E v b → b ≤ phi v := by
    simpa only [phi, dite_eq_left h] using (greatest v h).choose_spec
  refine ⟨phi, ?_, ?_⟩
  · intro v
    by_cases h : Nonempty (Word rows s v)
    · exact bounded v _ (chosen v h).1
    · simp [phi,h]
  intro e he reachable
  obtain ⟨w, _, hmin⟩ := (chosen e.tail reachable).1
  let ext := Word.snoc w e he rfl
  obtain ⟨b, eb⟩ := least e.head ext
  have bh := (chosen e.head ⟨ext⟩).2 b ⟨ext, eb⟩
  obtain ⟨hl, _⟩ := eb
  obtain ⟨a, prefixOK, legal⟩ := hl
  exact e.later bh (e.earlier (hmin a prefixOK) legal)

/-- On a reachable dependency graph the common choice serves every row,
including parallel rows and joins with several incoming words. -/
theorem simultaneous (start : Nat) (cap : V → Nat)
    (reachable : ∀ v, Nonempty (Word rows s v))
    (lifts : ∀ {v} (w : Word rows s v), ∃ a ≤ cap v, Lift start w a) :
    ∃ phi : V → Nat, (∀ v, phi v ≤ cap v) ∧
      ∀ e, rows e → e.permits (phi e.tail) (phi e.head) := by
  obtain ⟨phi, bounded, legal⟩ := simultaneous_reachable start cap lifts
  exact ⟨phi, bounded, fun e he => legal e he (reachable e.tail)⟩

end UndirectedSSSP.Addresses
