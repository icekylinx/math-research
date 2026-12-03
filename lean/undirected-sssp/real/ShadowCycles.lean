import ThresholdComponents
import Mathlib.Order.MinMax
import Mathlib.Data.List.Basic

/-! Strict acyclicity for the shadow quotient. A light cycle meeting a
macro or an open shadow propagates both seed bounds around its entire
length. A remaining cycle has constant macro-free block rank and collapses
inside a single atom. -/
namespace UndirectedSSSP.ShadowCycles
variable {V C A D : Type*} [DecidableEq C] [LinearOrder D]

/-- The entries are the incomes, outgoings, radii, owner sites and integer
topological ranks at the actual states. -/
structure Gates (V C A D : Type*) where
  incoming : V → D
  outgoing : V → D
  radius : V → D
  owner : V → C
  atom : V → A
  rank : V → Nat

def gate (g : Gates V C A D) (x : V) := max (max (g.incoming x) (g.outgoing x)) (g.radius x)
def opened (g : Gates V C A D) (s : D) (x : V) : Prop := gate g x<s

omit [DecidableEq C] in
theorem open_iff (g : Gates V C A D) (s : D) (x : V) :
    opened g s x ↔ g.incoming x<s ∧ g.outgoing x<s ∧ g.radius x<s := by
  simp [opened,gate,max_lt_iff,and_assoc]

/-- The core identifier is the component of the *actual list* of light
corridor cuts. Inactive vertices use their atom identifier. -/
noncomputable instance (g : Gates V C A D) (s : D) (x : V) : Decidable (opened g s x) :=
  inferInstanceAs (Decidable (gate g x<s))

noncomputable def block (g : Gates V C A D) (cuts : List (C × C)) (s : D) (x : V) : Sum C A :=
  if opened g s x then .inl (ThresholdComponents.names cuts (g.owner x)) else .inr (g.atom x)

structure Arc (g : Gates V C A D) (s : D) (cuts : List (C × C)) (x y : V) where
  cost : D
  light : cost<s
  isMacro : Bool
  inward : isMacro=false → g.incoming y≤g.incoming x
  outward : isMacro=false → g.outgoing x≤g.outgoing y
  starts : isMacro=true → g.incoming y≤cost
  ends : isMacro=true → g.outgoing x≤cost
  macroRadius : isMacro=true → g.radius x≤cost
  rise : g.radius y≤max (g.radius x) cost
  corridor : Bottleneck.Path (ThresholdComponents.arc cuts) (g.owner x) (g.owner y)
  ordered : isMacro=false → g.rank x≤g.rank y
  internal : isMacro=false → g.rank x=g.rank y → cost<max (gate g x) (gate g y) → g.atom x=g.atom y

/-- An intra-atom hop may jump across a high unrevealed edge. Both numerical
gates agree. When the common gate opens, the atom's witnessing edges also
lie in the light cut component. -/
structure AtomHop (g : Gates V C A D) (s : D) (cuts : List (C × C)) (x y : V) where
  atom : g.atom x=g.atom y
  rank : g.rank x=g.rank y
  incoming : g.incoming x=g.incoming y
  outgoing : g.outgoing x=g.outgoing y
  gate : gate g x=gate g y
  corridor : opened g s x → Bottleneck.Path (ThresholdComponents.arc cuts) (g.owner x) (g.owner y)

inductive Step (g : Gates V C A D) (s : D) (cuts : List (C × C)) (x y : V)
  | row (a : Arc g s cuts x y)
  | atom (a : AtomHop g s cuts x y)
  | shadow (ox : opened g s x) (oy : opened g s y)
      (cores : ThresholdComponents.names cuts (g.owner x)=ThresholdComponents.names cuts (g.owner y))

def seed {g : Gates V C A D} {s : D} {cuts : List (C × C)} {x y : V} :
    Step g s cuts x y → Prop
  | .row a => a.isMacro=true
  | .atom _ => False
  | .shadow .. => True

theorem forward {g : Gates V C A D} {s : D} {cuts : List (C × C)} {x y : V}
    (e : Step g s cuts x y) (h : g.incoming x<s) : g.incoming y<s := by
  cases e with
  | row a =>
    cases eq : a.isMacro with
    | true => exact (a.starts eq).trans_lt a.light
    | false => exact (a.inward eq).trans_lt h
  | atom a => exact a.incoming ▸ h
  | shadow _ oy _ => exact ((open_iff _ _ _).mp oy).1

theorem backward {g : Gates V C A D} {s : D} {cuts : List (C × C)} {x y : V}
    (e : Step g s cuts x y) (h : g.outgoing y<s) : g.outgoing x<s := by
  cases e with
  | row a =>
    cases eq : a.isMacro with
    | true => exact (a.ends eq).trans_lt a.light
    | false => exact (a.outward eq).trans_lt h
  | atom a => exact a.outgoing.symm ▸ h
  | shadow ox _ _ => exact ((open_iff _ _ _).mp ox).2.1

theorem seed_prices {g : Gates V C A D} {s : D} {cuts : List (C × C)} {x y : V}
    (e : Step g s cuts x y) (h : seed e) :
    g.incoming y<s ∧ g.outgoing x<s ∧ g.radius x<s := by
  cases e with
  | row a => exact ⟨(a.starts h).trans_lt a.light,(a.ends h).trans_lt a.light,
      (a.macroRadius h).trans_lt a.light⟩
  | atom _ => exact h.elim
  | shadow ox oy _ => exact ⟨((open_iff _ _ _).mp oy).1,((open_iff _ _ _).mp ox).2⟩

theorem radius_step {g : Gates V C A D} {s : D} {cuts : List (C × C)} {x y : V}
    (e : Step g s cuts x y) (ix : g.incoming x<s) (ox : g.outgoing x<s)
    (rx : g.radius x<s) : g.radius y<s := by
  cases e with
  | row a => exact a.rise.trans_lt (max_lt rx a.light)
  | atom a =>
    have openedX := (open_iff g s x).mpr ⟨ix,ox,rx⟩
    have openedY : opened g s y := by change gate g y<s;rw [←a.gate];exact openedX
    exact ((open_iff _ _ _).mp openedY).2.2
  | shadow _ oy _ => exact ((open_iff _ _ _).mp oy).2.2

theorem open_same {g : Gates V C A D} {s : D} {cuts : List (C × C)} {x y : V}
    (e : Step g s cuts x y) (ox : opened g s x) (oy : opened g s y) :
    block g cuts s x=block g cuts s y := by
  simp only [block,if_pos ox,if_pos oy,Sum.inl.injEq]
  cases e with
  | row a => exact (ThresholdComponents.components_iff _ _ _).mpr a.corridor
  | atom a => exact (ThresholdComponents.components_iff _ _ _).mpr (a.corridor ox)
  | shadow _ _ same => exact same

theorem forward_segment {P : Nat → Prop} (k : Nat) (step : ∀ j<k,P j → P (j+1)) {a b : Nat}
    (ab : a≤b) (bk : b≤k) (start : P a) : P b := by
  induction b with
  | zero =>
    have eq : a=0 := Nat.eq_zero_of_le_zero ab
    exact eq ▸ start
  | succ b ih =>
    by_cases eq : a=b+1
    · exact eq ▸ start
    · exact step b (by omega) (ih (by omega) (by omega))

theorem around {P : Nat → Prop} (k : Nat) (step : ∀ j<k,P j → P (j+1))
    (closed : P k ↔ P 0) (somewhere : ∃ i≤k,P i) : ∀ j≤k,P j := by
  obtain ⟨i,hi,hit⟩ := somewhere
  have final := forward_segment k step hi (le_refl _) hit
  exact fun j hj => forward_segment k step (Nat.zero_le _) hj (closed.mp final)

theorem around_back {P : Nat → Prop} (k : Nat) (step : ∀ j<k,P (j+1) → P j)
    (closed : P k ↔ P 0) (somewhere : ∃ i≤k,P i) : ∀ j≤k,P j := by
  have forward (j : Nat) (hj : j<k) (h : P (k-j)) : P (k-(j+1)) := by
    have eq : k-j = k-(j+1)+1 := by omega
    exact step _ (by omega) (eq ▸ h)
  obtain ⟨i,hi,found⟩ := somewhere
  have hit : ∃ j≤k, P (k-j) := ⟨k-i,by omega,by simpa [Nat.sub_sub_self hi] using found⟩
  have all := around (P := fun j => P (k-j)) k forward (by simpa using closed.symm) hit
  intro j hj
  simpa [Nat.sub_sub_self hj] using all (k-j) (by omega)


theorem no_seed_order {g : Gates V C A D} {s : D} {cuts : List (C × C)} {x y : V}
    (e : Step g s cuts x y) (plain : ¬seed e) : g.rank x≤g.rank y := by
  cases e with
  | row a =>
    cases eq : a.isMacro with
    | false => exact a.ordered eq
    | true => exact (plain eq).elim
  | atom a => exact a.rank.le
  | shadow _ _ _ => exact (plain trivial).elim

theorem closed_same {g : Gates V C A D} {s : D} {cuts : List (C × C)} {x y : V}
    (e : Step g s cuts x y) (plain : ¬seed e) (nx : ¬opened g s x) (ny : ¬opened g s y)
    (same : g.rank x=g.rank y) : block g cuts s x=block g cuts s y := by
  simp only [block,if_neg nx,if_neg ny,Sum.inr.injEq]
  cases e with
  | row a =>
    cases eq : a.isMacro with
    | true => exact (plain eq).elim
    | false => exact a.internal eq same (a.light.trans_le ((le_of_not_gt nx).trans (le_max_left _ _)))
  | atom a => exact a.atom
  | shadow _ _ _ => exact (plain trivial).elim

theorem strict_cycle (g : Gates V C A D) (s : D) (cuts : List (C × C))
    (site : Nat → V) (k : Nat) (closed : site k=site 0)
    (moves : ∀ j, j<k → Step g s cuts (site j) (site (j+1))) :
    ∀ j, j<k → block g cuts s (site j)=block g cuts s (site (j+1)) := by
  by_cases marked : (∃ j≤k, opened g s (site j)) ∨ ∃ j, ∃ hj : j<k, seed (moves j hj)
  · have starters : (∃ i≤k,g.incoming (site i)<s) ∧ (∃ i≤k,g.outgoing (site i)<s) ∧
        (∃ i≤k,g.radius (site i)<s) := by
      rcases marked with ⟨j,hj,attached⟩ | ⟨j,hj,m⟩
      · obtain ⟨lo,hi,r⟩ := (open_iff _ _ _).mp attached
        exact ⟨⟨j,hj,lo⟩,⟨j,hj,hi⟩,⟨j,hj,r⟩⟩
      · obtain ⟨lo,hi,r⟩ := seed_prices _ m
        exact ⟨⟨j+1,hj,lo⟩,⟨j,hj.le,hi⟩,⟨j,hj.le,r⟩⟩
    have inc := around (P := fun j => g.incoming (site j)<s) k
      (fun j h => forward (moves j h)) (by simp only [closed]) starters.1
    have out := around_back (P := fun j => g.outgoing (site j)<s) k
      (fun j h => backward (moves j h)) (by simp only [closed]) starters.2.1
    have rad := around (P := fun j => g.radius (site j)<s) k
      (fun j h => radius_step (moves j h) (inc j h.le) (out j h.le)) (by simp only [closed]) starters.2.2
    have active (j) (hj : j≤k) := (open_iff g s (site j)).mpr ⟨inc j hj,out j hj,rad j hj⟩
    exact fun j h => open_same (moves j h) (active j h.le) (active _ h)
  · have no (j) (hj : j≤k) : ¬opened g s (site j) := fun h => marked (.inl ⟨j,hj,h⟩)
    have plain (j) (hj : j<k) : ¬seed (moves j hj) := fun h => marked (.inr ⟨j,hj,h⟩)
    have rank (a b) (ab : a≤b) (bk : b≤k) : g.rank (site a)≤g.rank (site b) :=
      forward_segment (P := fun i => g.rank (site a)≤g.rank (site i)) k
        (fun j h le => le.trans (no_seed_order _ (plain j h))) ab bk (le_refl _)
    intro j h
    have returnPath := rank (j+1) k h (le_refl _)
    rw [closed] at returnPath
    have eq := Nat.le_antisymm (rank j (j+1) (Nat.le_succ _) h)
      (returnPath.trans (rank 0 j (Nat.zero_le _) h.le))
    exact closed_same _ (plain j h) (no j h.le) (no (j+1) h) eq

end UndirectedSSSP.ShadowCycles
