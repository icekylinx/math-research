import NativeSoftBodyIndexedPrices

/-! A cached price used for a threshold test is attained by a live
ticket in that subtree, including after every repair from a physical
write journal. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyAttainedPrices
open scoped NNReal
open IndexedPassiveRetirement (Addressing Storage)
open NativeSoftBodyPriceTrie (Hit Box Trie single merge summary join children entries Sound contains put leaf)
open NativeSoftBodyIndexedPrices (Page Ready sync)
open NativeCuts (Cut)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

def ExactMin : Trie n d → Prop
  | .nil => True
  | .leaf _ => True
  | .fork b l r => ExactMin l ∧ ExactMin r ∧ ∃x∈entries l++entries r,x.price=b.price

theorem witness (t : Trie n d) (ok : ExactMin t) (b : Box) (stored : summary t=some b) :
    ∃x∈entries t,x.price=b.price := by
  cases t with
  | nil => contradiction
  | leaf x =>
    have eq : single x=b := Option.some.inj stored
    subst b
    exact ⟨x,List.mem_singleton_self _,rfl⟩
  | fork top l r =>
    have eq : top=b := Option.some.inj stored
    subst b
    exact ok.2.2

theorem joined (l r : Trie n d) (hl : ExactMin l) (hr : ExactMin r) : ExactMin (join l r) := by
  cases a : summary l with
  | none =>
    cases b : summary r with
    | none => simp [join,a,b,ExactMin]
    | some br =>
      obtain ⟨x,mem,eq⟩ := witness r hr br b
      simpa only [join,a,b,ExactMin] using
        And.intro hl (And.intro hr (show ∃y∈entries l++entries r,y.price=br.price from
          ⟨x,List.mem_append_right _ mem,eq⟩))
  | some bl =>
    obtain ⟨x,mem,eq⟩ := witness l hl bl a
    cases b : summary r with
    | none =>
      simpa only [join,a,b,ExactMin] using
        And.intro hl (And.intro hr (show ∃y∈entries l++entries r,y.price=bl.price from
          ⟨x,List.mem_append_left _ mem,eq⟩))
    | some br =>
      simp only [join,a,b,ExactMin]
      refine ⟨hl,hr,?_⟩
      by_cases lower : bl.price≤br.price
      · exact ⟨x,List.mem_append_left _ mem,eq.trans (min_eq_left lower).symm⟩
      · obtain ⟨y,inR,ey⟩ := witness r hr br b
        exact ⟨y,List.mem_append_right _ inR,ey.trans (min_eq_right (le_of_not_ge lower)).symm⟩

theorem written (t : Trie n d) (good : ExactMin t) (k : Nat) (v : Option (Hit n)) :
    ExactMin (put d t k v) := by
  induction d generalizing k with
  | zero => cases v <;> trivial
  | succ d ih =>
    have childs : ExactMin (children t).1 ∧ ExactMin (children t).2 := by
      cases t <;> simp_all [children,ExactMin]
    simp only [put]
    split
    · exact joined _ _ (ih _ childs.1 _) childs.2
    · exact joined _ _ childs.1 (ih _ childs.2 _)

variable {T : Type} (addr : Addressing T n) (owner : Fin n→Option (Fin b))
variable (home ordinal : Fin n→Nat) (bias : Fin n→ℝ)

theorem synced (s : Storage n ℝ≥0) (xs : List T) (p : Page n) (good : ExactMin p) :
    ExactMin (sync addr owner home ordinal bias s xs p) := by
  induction xs generalizing p with
  | nil => exact good
  | cons x xs ih => exact ih _ (written p good _ _)

def Valid (s : Storage n ℝ≥0) (p : Page n) := Ready addr owner home ordinal bias s p ∧ ExactMin p

theorem initial (s : Storage n ℝ≥0) (empty : ∀t,(s.view addr).raw t=none) :
    Valid addr owner home ordinal bias s .nil :=
  ⟨NativeSoftBodyIndexedPrices.initial addr owner home ordinal bias s empty,trivial⟩

theorem updated (before after : Storage n ℝ≥0) (xs : List T) (p : Page n)
    (good : Valid addr owner home ordinal bias before p)
    (quiet : ∀t,t∉xs → (after.view addr).raw t=(before.view addr).raw t ∧
      (after.view addr).done t=(before.view addr).done t) :
    Valid addr owner home ordinal bias after (sync addr owner home ordinal bias after xs p) :=
  ⟨NativeSoftBodyIndexedPrices.updated addr owner home ordinal bias before after xs p good.1 quiet,
    synced addr owner home ordinal bias after xs p good.2⟩

theorem threshold (compare : DecidableLE ℝ) (cap : Cut ℝ) (t : Trie n d)
    (valid : Sound t) (exact_ : ExactMin t) (b : Box) (stored : summary t=some b) :
    NativeSoftBodyPriceReport.accepts compare cap b.price=true ↔ ∃x∈entries t,cap.Admits x.price := by
  rw [NativeSoftBodyPriceReport.accepted]
  constructor
  · intro yes
    obtain ⟨x,here,price⟩ := witness t exact_ b stored
    exact ⟨x,here,by simpa only [price] using yes⟩
  · rintro ⟨x,here,yes⟩
    obtain ⟨other,eq,inside⟩ := NativeSoftBodyPriceTrie.stored valid x here
    obtain rfl := Option.some.inj (stored.symm.trans eq)
    exact cap.downward inside.2.2.2.2 yes

end UndirectedSSSP.NativeSoftBodyAttainedPrices
