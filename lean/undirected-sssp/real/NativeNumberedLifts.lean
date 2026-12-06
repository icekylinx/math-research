import NativeCappedForest
import ExecutionBridge
import NativeDemandWords

/-! Interpret a numbered shell lift in an old-clock fiber. Administrative
phase switches use no semantic demand. The old endpoint can stay at an
earlier live slot until the next numbered operation. -/

noncomputable section

namespace UndirectedSSSP.NativeNumberedLifts

open scoped NNReal
open NativeRoles (Address Table)
open NativeOldRegistration (Demand Rows Fibers)
open LocalCopies (Copy Mesh Arc)
open OriginalSSSP (Edges)
open LocalArms (Uses)
open NativeCappedForest (ClockTree Port Move)

variable {n m b c v a : Nat} {original : NativeRoles.Edges n m} {base : Nat → ClockTree}
variable (F : Fibers n c base) (ε : ℝ) (factor : ℝ≥0) (cache : Table n b) (selected : Demand original → Prop)
variable (net : Edges v a) (labels : Fin a → Fin v → Fin v → Demand original → Prop)

/-- A shadow, stub or shoulder ID cannot serve as an original number
unless its own entry in `labels` records that occurrence. The reversed
list supports constant-time extension at the end of the semantic word. -/
inductive Spells (origin : Fin v) (source : Address n) :
    List (Fin a) → Fin v → {target : Address n} →
      Addresses.Word (Rows F ε factor cache selected) source target → Prop
  | nil : Spells origin source [] origin (.nil)
  | snoc {rev x y z} {previous : Addresses.Word (Rows F ε factor cache selected) source z}
      (prior : Spells origin source rev x previous) (i : Fin a) (e : Demand original)
      (edge : Uses net x i y) (label : labels i x y e) (chosen : selected e) (tail : e.tail=z) :
      Spells origin source (i::rev) y (.snoc previous (e.row F ε factor cache) ⟨e,chosen,rfl⟩ tail)

private theorem same_head {x y z : Fin v} {i : Fin a} (first : Uses net x i y) (second : Uses net x i z) : y=z := by
  obtain ⟨t,lookup,_,two⟩ := first
  obtain ⟨r,known,_,three⟩ := second
  obtain rfl := Option.some.inj (lookup.symm.trans known)
  rcases two with ⟨l,r⟩ | ⟨l,r⟩ <;> rcases three with ⟨p,q⟩ | ⟨p,q⟩ <;> grind

private theorem physical_row {mesh : Mesh v} {mac : Fin a → Bool} {x y : Copy v} {i : Fin a}
    (row : (⟨x,some i,y⟩ : Arc v a) ∈ LocalCopies.rows net mesh mac) : Uses net x.site i y.site := by
  exact ExecutionBridge.numbered_incidence_iff.1 (ExecutionBridge.actual_arc (a := ⟨x,some i,y⟩)
    (List.mem_append.mpr (.inl row)))

private theorem same_on_turn (net : Edges v a) {mesh : Mesh v} {mac : Fin a → Bool} {x y : Copy v}
    (turn : (⟨x,none,y⟩ : Arc v a) ∈ LocalCopies.switches mesh) : x.site=y.site :=
  (ExecutionBridge.turn_incidence (ExecutionBridge.actual_arc (es := net) (mac := mac) (a := ⟨x,none,y⟩)
    (List.mem_append.mpr (.inr turn)))).2

variable {mesh : Mesh v} {mac : Fin a → Bool}

/-- Only registered local rows and switches are interpreted. Each test
is on the slots of the individual physical arc. -/
theorem interpret (slot : Copy v → Nat)
    (advance : ∀ i (x y : Copy v) e, (⟨x,some i,y⟩ : Arc v a) ∈ LocalCopies.rows net mesh mac →
      labels i x.site y.site e → (e.row F ε factor cache).permits (slot x) (slot y))
    (switch : ∀ (x y : Copy v), (⟨x,none,y⟩ : Arc v a) ∈ LocalCopies.switches mesh → slot x≤slot y)
    {u finish : Copy v} {ids : List (Fin a)} (lift : LocalWords.Lift net mesh mac u finish ids)
    {source target : Address n} {destination : Fin v} {word : Addresses.Word (Rows F ε factor cache selected) source target}
    (spells : Spells F ε factor cache selected net labels u.site source ids.reverse destination word) :
    finish.site=destination ∧ ∃ i≤slot finish, Addresses.Lift 0 word i := by
  induction lift generalizing target destination with
  | nil =>
    cases spells
    exact ⟨rfl,0,Nat.zero_le _,rfl⟩
  | @row x y i before _ member ih =>
    simp only [List.reverse_append,List.reverse_singleton,List.singleton_append] at spells
    cases spells
    rename_i physicalStart sem previous e chosen tail prior edge label
    obtain ⟨atTail,j,early,legal⟩ := ih prior
    have orig := physical_row net member
    have atHead := same_head net orig (atTail.symm ▸ edge)
    have witnessed : labels i x.site y.site e := by simpa only [atTail,atHead] using label
    have paid := (e.row F ε factor cache).earlier early (advance i x y e member witnessed)
    exact ⟨atHead,slot y,le_rfl,j,legal,paid⟩
  | @turn x y ids _ member ih =>
    obtain ⟨atTail,j,early,legal⟩ := ih spells
    exact ⟨(same_on_turn net (mac := mac) member).symm.trans atTail,j,early.trans (switch x y member),legal⟩

section Capped

variable (upper : Nat → ClockTree) (inside : (r : Nat) → MarkTree.Site (upper r) → ClockTree)
    (ceiling : (r : Nat) → MarkTree.Site (upper r) → ℝ)
    (fibers : Fibers n c (NativeCappedForest.family upper inside ceiling))

/-- Slot alignment is checked at each numbered row. Its geometry applies
to arbitrary local copies on exterior entries and long resets. -/
structure Placement (ε : ℝ) (factor : ℝ≥0) (cache : Table n b) (net : Edges v a)
    (labels : Fin a → Fin v → Fin v → Demand original → Prop) (mesh : Mesh v) (mac : Fin a → Bool) where
  port : Copy v → Port upper inside
  slot : Copy v → Nat
  numbered : ∀ i (x y : Copy v) e, (⟨x,some i,y⟩ : Arc v a) ∈ LocalCopies.rows net mesh mac →
    labels i x.site y.site e →
    fibers.old e.tail (slot x) = (port x).location upper inside ceiling ∧
      fibers.old e.head (slot y) = (port y).location upper inside ceiling ∧
      Move upper inside ceiling (e.fee ε factor cache) (port x) (port y)
  switch : ∀ x y, (⟨x,none,y⟩ : Arc v a) ∈ LocalCopies.switches mesh → slot x≤slot y

theorem Placement.passes (placement : Placement upper inside ceiling fibers ε factor cache net labels mesh mac)
    (localShape : ∀ r x, OrderedCuts.Hierarchy (inside r x)) (i : Fin a) (x y : Copy v) (e : Demand original)
    (row : (⟨x,some i,y⟩ : Arc v a) ∈ LocalCopies.rows net mesh mac) (named : labels i x.site y.site e) :
    (e.row fibers ε factor cache).permits (placement.slot x) (placement.slot y) := by
  obtain ⟨tail,head,move⟩ := placement.numbered i x y e row named
  apply (NativeOldRegistration.test_exact (NativeCappedForest.shape upper inside ceiling localShape) _ _ _).1
  rw [tail,head]
  exact NativeCappedForest.move_paid upper inside ceiling move

theorem capped (placement : Placement upper inside ceiling fibers ε factor cache net labels mesh mac)
    (localShape : ∀ r x, OrderedCuts.Hierarchy (inside r x)) {u finish : Copy v} {ids : List (Fin a)}
    (lift : LocalWords.Lift net mesh mac u finish ids) {source target : Address n} {destination : Fin v}
    {word : Addresses.Word (Rows fibers ε factor cache selected) source target}
    (spells : Spells fibers ε factor cache selected net labels u.site source ids.reverse destination word) :
    finish.site=destination ∧ ∃ i≤(fibers.last target).val, Addresses.Lift 0 word i := by
  obtain ⟨site,j,_,valid⟩ := interpret fibers ε factor cache selected net labels placement.slot
    (Placement.passes ε factor cache net labels upper inside ceiling fibers placement localShape)
    placement.switch lift spells
  refine ⟨site,min j (fibers.last target).val,Nat.min_le_right ..,?_⟩
  cases word with
  | nil =>
    change j=0 at valid
    simp [valid,Addresses.Lift]
  | snoc previous r mem atTail =>
    obtain ⟨e,_,rfl⟩ := mem
    obtain ⟨i,old,paid⟩ := valid
    refine ⟨i,old,?_⟩
    change OrderedCuts.PairLe _ (OrderedCuts.contracted _ (fibers.old e.head (min j (fibers.last e.head).val)))
    simpa only [Demand.row,OrderedCuts.forestRow,Fibers.old,Fibers.slot,Nat.min_assoc,Nat.min_self] using paid

end Capped
end UndirectedSSSP.NativeNumberedLifts
