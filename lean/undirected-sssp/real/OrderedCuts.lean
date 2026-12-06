import MarkTree
import SSSP.Addresses

/-! At a threshold, backward permission at the true LCA is exactly
nondecreasing order of the contracted child intervals. -/
namespace UndirectedSSSP.OrderedCuts
open UndirectedSSSP.MarkTree (Tree Site)
open UndirectedSSSP.Addresses (Row)
variable {D : Type u} [LinearOrder D]

def Below (a : D) : Tree D → Prop
  | .vertex _ => True
  | .join l h r => h ≤ a ∧ Below a l ∧ Below a r

def Hierarchy : Tree D → Prop
  | .vertex _ => True
  | .join l h r => Below h l ∧ Below h r ∧ Hierarchy l ∧ Hierarchy r

theorem below_mono {a b : D} (h : a ≤ b) (g : Tree D) : Below a g → Below b g := by
  induction g with
  | vertex => exact id
  | join l w r il ir => exact fun ⟨hw,hl,hr⟩ => ⟨hw.trans h,il hl,ir hr⟩

def groups (a : D) : Tree D → Nat
  | .vertex _ => 1
  | .join l h r => if h ≤ a then 1 else groups a l + groups a r

def block (a : D) : {g : Tree D} → Site g → Nat
  | _, .vertex _ => 0
  | .join _ h _, .left x => if h ≤ a then 0 else block a x
  | .join l h _, .right x => if h ≤ a then 0 else groups a l + block a x

def rank : {g : Tree D} → Site g → Nat
  | _, .vertex _ => 0
  | _, .left x => rank x
  | .join l _ _, .right y => lpack l + rank y
where lpack : Tree D → Nat
  | .vertex _ => 1
  | .join l _ r => lpack l + lpack r

theorem block_lt (a : D) {g : Tree D} (x : Site g) : block a x < groups a g := by
  induction x with
  | vertex => exact Nat.zero_lt_one
  | @left l r h x ih =>
    simp only [block,groups]
    split
    · omega
    · omega
  | @right l r h x ih =>
    simp only [block,groups]
    split <;> omega

omit [LinearOrder D] in
theorem rank_lt {g : Tree D} (x : Site g) : rank x < rank.lpack g := by
  induction x with
  | vertex => exact Nat.zero_lt_one
  | left x ih => simp only [rank,rank.lpack]; omega
  | right x ih => simp only [rank,rank.lpack]; omega

theorem block_mono (a : D) {g : Tree D} (x y : Site g) (h : rank x ≤ rank y) :
    block a x ≤ block a y := by
  induction g with
  | vertex => cases x; cases y; exact le_rfl
  | join l w r il ir =>
    cases x <;> cases y <;> simp only [block] <;> split <;> try omega
    · exact il _ _ h
    · rename_i x y _
      have := block_lt a x
      omega
    · rename_i x y _
      have := rank_lt y
      simp only [rank] at h
      omega
    · apply Nat.add_le_add_left
      apply ir
      simpa only [rank, Nat.add_le_add_iff_left] using h

/-- A physical original row may use a forward pair; a backward pair costs
its exact LCA unit. No backward root crossing is permitted. -/
def permits (a : D) : {g : Tree D} → Site g → Site g → Prop
  | _, .vertex _, .vertex _ => True
  | _, .left x, .left y => permits a x y
  | _, .right x, .right y => permits a x y
  | _, .left _, .right _ => True
  | .join _ h _, .right _, .left _ => h ≤ a

theorem permits_below {a : D} {g : Tree D} (hb : Below a g) (x y : Site g) :
    permits a x y := by
  induction g with
  | vertex => cases x; cases y; trivial
  | join l w r il ir =>
    cases x <;> cases y
    · exact il hb.2.1 _ _
    · trivial
    · exact hb.1
    · exact ir hb.2.2 _ _

theorem permits_iff {a : D} {g : Tree D} (hg : Hierarchy g) (x y : Site g) :
    permits a x y ↔ block a x ≤ block a y := by
  induction g with
  | vertex => cases x; cases y; simp [permits,block]
  | join l w r il ir =>
    by_cases small : w ≤ a
    · have pure : Below a (.join l w r) :=
        ⟨small,below_mono small l hg.1,below_mono small r hg.2.1⟩
      have pos := permits_below pure x y
      cases x <;> cases y <;> simp [block,small,pos]
    · cases x <;> cases y
      · simpa only [permits,block,if_neg small] using il hg.2.2.1 _ _
      · rename_i x y
        have := block_lt a x
        simp only [permits,block,if_neg small,true_iff]
        omega
      · rename_i x y
        have := block_lt a y
        simp only [permits,block,if_neg small,small,false_iff,if_false]
        omega
      · simpa only [permits,block,if_neg small,Nat.add_le_add_iff_left] using ir hg.2.2.2 _ _

/-- The actual LCA threshold rule produces a monotone incidence on two
ordered old fibers, as required by the simultaneous address theorem. -/
def incidence {g : Tree D} {V : Type v} (hg : Hierarchy g) (a : D) (x y : V)
    (tail head : Nat → Site g)
    (tailOrder : ∀ i j, i ≤ j → rank (tail i) ≤ rank (tail j))
    (headOrder : ∀ i j, i ≤ j → rank (head i) ≤ rank (head j)) : Row V where
  tail := x
  head := y
  permits i j := permits a (tail i) (head j)
  earlier := by
    intro i k j hk h
    apply (permits_iff hg _ _).mpr
    exact (block_mono a _ _ (tailOrder _ _ hk)).trans ((permits_iff hg _ _).mp h)
  later := by
    intro i j k hk h
    apply (permits_iff hg _ _).mpr
    exact ((permits_iff hg _ _).mp h).trans (block_mono a _ _ (headOrder _ _ hk))


/-- A forest may use unrelated numerical scales in distinct roots. The
root identifier is its position in the topological order of physical roots. -/
structure Location (g : Nat → Tree D) where
  tree : Nat
  site : Site (g tree)

def PairLe (x y : Nat × Nat) : Prop :=
  x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 ≤ y.2)

theorem pair_trans {u v w : Nat × Nat} (a : PairLe u v) (b : PairLe v w) : PairLe u w := by
  unfold PairLe at *
  rcases a with h | ⟨h,k⟩ <;> rcases b with j | ⟨j,l⟩ <;> omega

def original {g : Nat → Tree D} (x : Location g) := (x.tree,rank x.site)

def contracted {g : Nat → Tree D} (a : D) (x : Location g) := (x.tree,block a x.site)

theorem packed_mono {g : Nat → Tree D} (a : D) {x y : Location g}
    (h : PairLe (original x) (original y)) : PairLe (contracted a x) (contracted a y) := by
  rcases h with h | ⟨eq,h⟩
  · exact .inl h
  · obtain ⟨u,x⟩ := x
    obtain ⟨v,y⟩ := y
    change u=v at eq
    subst v
    exact .inr ⟨rfl,block_mono a _ _ h⟩

def forestRow {g : Nat → Tree D} {V : Type v} (a : D) (x y : V)
    (tail head : Nat → Location g)
    (early : ∀ i j, i ≤ j → PairLe (original (tail i)) (original (tail j)))
    (late : ∀ i j, i ≤ j → PairLe (original (head i)) (original (head j))) : Row V where
  tail := x
  head := y
  permits i j := PairLe (contracted a (tail i)) (contracted a (head j))
  earlier := fun {_ _ _} h k => pair_trans (packed_mono a (early _ _ h)) k
  later := fun {_ _ _} h k => pair_trans k (packed_mono a (late _ _ h))

theorem same_root {g : Nat → Tree D} (hg : ∀ i, Hierarchy (g i)) (a : D) (i : Nat)
    (x y : Site (g i)) :
    PairLe (contracted a (⟨i,x⟩ : Location g)) (contracted a (⟨i,y⟩ : Location g)) ↔
    permits a x y := by
  simp only [PairLe,contracted,lt_self_iff_false,true_and,false_or]
  exact (permits_iff (hg i) x y).symm

theorem different_roots {g : Nat → Tree D} (a : D) {x y : Location g} (diff : x.tree ≠ y.tree) :
    PairLe (contracted a x) (contracted a y) ↔ x.tree < y.tree := by
  simp [PairLe,contracted,diff]

end UndirectedSSSP.OrderedCuts
