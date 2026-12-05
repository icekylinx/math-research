import NativeSoftBodyFusedRoster

/-! An address trie stores only live adjusted ticket prices. A branch
keeps its earliest root, earliest leaf ordinal, least price, and interval
of owners. Point insertion and retirement rewrite one address path. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyPriceTrie

structure Hit (n : Nat) where
  ticket : Fin n
  body : Nat
  home : Nat
  ordinal : Nat
  price : ℝ

structure Box where
  first : Nat
  last : Nat
  home : Nat
  ordinal : Nat
  price : ℝ

def single (x : Hit n) : Box := ⟨x.body,x.body,x.home,x.ordinal,x.price⟩

def merge (a b : Box) : Box :=
  ⟨min a.first b.first,max a.last b.last,min a.home b.home,min a.ordinal b.ordinal,min a.price b.price⟩

def contains (a : Box) (x : Hit n) :=
  a.first≤x.body ∧ x.body≤a.last ∧ a.home≤x.home ∧ a.ordinal≤x.ordinal ∧ a.price≤x.price

theorem left (a b : Box) (x : Hit n) (h : contains a x) : contains (merge a b) x :=
  ⟨(min_le_left ..).trans h.1,h.2.1.trans (le_max_left ..),(min_le_left ..).trans h.2.2.1,
    (min_le_left ..).trans h.2.2.2.1,(min_le_left ..).trans h.2.2.2.2⟩

theorem right (a b : Box) (x : Hit n) (h : contains b x) : contains (merge a b) x :=
  ⟨(min_le_right ..).trans h.1,h.2.1.trans (le_max_right ..),(min_le_right ..).trans h.2.2.1,
    (min_le_right ..).trans h.2.2.2.1,(min_le_right ..).trans h.2.2.2.2⟩

inductive Trie (n : Nat) : Nat → Type
  | nil {d} : Trie n d
  | leaf (x : Hit n) : Trie n 0
  | fork {d} (box : Box) (a b : Trie n d) : Trie n (d+1)

def summary : Trie n d→Option Box
  | .nil => none
  | .leaf x => some (single x)
  | .fork b _ _ => some b

def join (l r : Trie n d) : Trie n (d+1) :=
  match summary l,summary r with
  | none,none => .nil
  | some a,none => .fork a l r
  | none,some b => .fork b l r
  | some a,some b => .fork (merge a b) l r

def children : Trie n (d+1)→Trie n d × Trie n d
  | .nil => (.nil,.nil)
  | .fork _ a b => (a,b)

theorem missing {t : Trie n d} (h : summary t=none) : t=.nil := by cases t <;> first | rfl | contradiction

theorem parts (l r : Trie n d) : children (join l r)=(l,r) := by
  unfold join
  split
  · rename_i a b
    rw [missing a,missing b];rfl
  all_goals rfl

def get : {d : Nat} → Trie n d → Nat → Option (Hit n)
  | _,.nil,_ => none
  | _,.leaf x,_ => some x
  | d+1,.fork _ l r,k => if k<2^d then get l k else get r (k-2^d)

theorem joined (l r : Trie n d) (i : Nat) :
    get (join l r) i=if i<2^d then get l i else get r (i-2^d) := by
  unfold join
  split
  · rename_i a b
    rw [missing a,missing b];simp [get]
  all_goals rfl

def leaf (v : Option (Hit n)) : Trie n 0 := v.elim .nil Trie.leaf

def put : (d : Nat) → Trie n d → Nat → Option (Hit n) → Trie n d
  | 0,_,_,v => leaf v
  | d+1,t,k,v =>
    let c := children t
    if k<2^d then join (put d c.1 k v) c.2 else join c.1 (put d c.2 (k-2^d) v)

theorem readBack (t : Trie n d) (k i : Nat) (small : k<2^d) (room : i<2^d) (v : Option (Hit n)) :
    get (put d t k v) i=if i=k then v else get t i := by
  induction d generalizing k i with
  | zero =>
    have eq : i=k := by simp only [pow_zero] at small room;omega
    cases v <;> simp [put,leaf,get,eq]
  | succ d ih =>
    have old : get t i=if i<2^d then get (children t).1 i else get (children t).2 (i-2^d) := by
      cases t <;> simp [children,get]
    rw [old]
    simp only [put]
    by_cases a : k<2^d <;> by_cases b : i<2^d <;> simp only [a,b,ite_true,ite_false,joined]
    · exact ih _ _ _ a b
    · rw [ite_eq_right (by omega : i≠k)]
    · rw [ite_eq_right (by omega : i≠k)]
    · rw [pow_succ] at small room
      rw [ih _ _ _ (by omega) (by omega)]
      by_cases same : i=k
      · subst i;simp
      · have apart : i-2^d≠k-2^d := by omega
        simp [same,apart]

def entries : Trie n d→List (Hit n)
  | .nil => []
  | .leaf x => [x]
  | .fork _ a b => entries a++entries b

theorem joinedEntries (l r : Trie n d) : entries (join l r)=entries l++entries r := by
  unfold join
  split
  · rename_i a b
    rw [missing a,missing b];rfl
  all_goals rfl

def Sound : Trie n d→Prop
  | .nil => True
  | .leaf _ => True
  | .fork b a c => Sound a ∧ Sound c ∧ ∀x∈entries a++entries c,contains b x

theorem stored {t : Trie n d} (ok : Sound t) (x : Hit n) (hit : x∈entries t) : ∃b,summary t=some b ∧ contains b x := by
  cases t with
  | nil => contradiction
  | leaf x' =>
    obtain rfl := List.mem_singleton.mp hit
    exact ⟨_,rfl,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl⟩
  | fork _ a b => exact ⟨_,rfl,ok.2.2 x hit⟩

theorem soundJoin (l r : Trie n d) (a : Sound l) (b : Sound r) : Sound (join l r) := by
  unfold join
  split
  · trivial
  all_goals
    refine ⟨a,b,?_⟩
    intro x hit
    rcases List.mem_append.mp hit with hl|hr
    · obtain ⟨q,eq,below⟩ := stored a x hl
      first | exact False.elim (by grind) | (convert below using 1; grind) | apply left;(convert below using 1; grind)
    · obtain ⟨q,eq,below⟩ := stored b x hr
      first | exact False.elim (by grind) | (convert below using 1; grind) | apply right;(convert below using 1; grind)

theorem soundPut (t : Trie n d) (ok : Sound t) (k : Nat) (v : Option (Hit n)) : Sound (put d t k v) := by
  induction d generalizing k with
  | zero => cases v <;> trivial
  | succ d ih =>
    have good : Sound (children t).1 ∧ Sound (children t).2 := by cases t <;> simp_all [children,Sound]
    simp only [put];split
    · exact soundJoin _ _ (ih _ good.1 _) good.2
    · exact soundJoin _ _ good.1 (ih _ good.2 _)

theorem member (t : Trie n d) (k : Nat) (x : Hit n) (hit : get t k=some x) : x∈entries t := by
  induction t generalizing k with
  | nil => contradiction
  | leaf y => exact List.mem_singleton.mpr (Option.some.inj hit).symm
  | fork b l r il ir =>
    rw [get] at hit
    split at hit
    · exact List.mem_append_left _ (il _ hit)
    · exact List.mem_append_right _ (ir _ hit)

end UndirectedSSSP.NativeSoftBodyPriceTrie
