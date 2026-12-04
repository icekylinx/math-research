import NativeGroupChildren

/-! The complete numbered group catalog is built by the one actual
traversal. Every stored internal node owns exactly its strict children,
and all parent indices precede their children. -/
namespace UndirectedSSSP.NativeGroupCatalog
open NativeMergeHierarchy (Tree Link)
open NativeGroupRosters (Entry Parent walk owner shared)
open NativeGroupChildren (Earlier selected)
variable {n : Nat} {I : Type*}

def ParentFirst (es : List (Entry n I)) := ∀e∈es,∀p,e.parent=some p → p.1<e.node
def Complete (es : List (Entry n I)) := ∀a∈es,∀l e r,a.tree=Tree.join l e r →
  selected (some (a.node,e.height)) es=(NativeLevelGroups.children (.join l e r)).reverse

theorem owner_le (p : Option Parent) (start h : Nat) (old : Earlier p start) : (owner p start h).1≤start := by
  cases p with
  | none => exact le_rfl
  | some q =>
    change (if q.2=h then q else (start,h)).1≤start
    split
    · exact (old q rfl).le
    · exact le_rfl

theorem added (t : Tree n I Nat) (p : Option Parent) (start : Nat) (tail : List (Entry n I))
    (a : Entry n I) (present : a∈(walk t p start tail).entries) : a∈tail ∨ start≤a.node := by
  induction t generalizing p start tail with
  | leaf x =>
    rcases List.mem_cons.mp present with rfl|old
    · exact .inr le_rfl
    · exact .inl old
  | join l e r il ir =>
    let own := owner p start e.height
    let saved := if shared p e.height then tail else (⟨start,p,.join l e r⟩ : Entry n I)::tail
    let left := walk l (some own) (start+1) saved
    rcases ir (some own) left.next left.entries present with inLeft|later
    · rcases il (some own) (start+1) saved inLeft with inSaved|new
      · unfold saved at inSaved
        split at inSaved
        · exact .inl inSaved
        · rcases List.mem_cons.mp inSaved with rfl|old
          · exact .inr le_rfl
          · exact .inl old
      · exact .inr (by omega)
    · have count := NativeGroupRosters.next l (some own) (start+1) saved
      change left.next=_ at count
      exact .inr (by omega)

theorem parents (t : Tree n I Nat) (p : Option Parent) (start : Nat) (tail : List (Entry n I))
    (old : Earlier p start) (prior : ParentFirst tail) : ParentFirst (walk t p start tail).entries := by
  induction t generalizing p start tail with
  | leaf x =>
    intro a seen q eq
    rcases List.mem_cons.mp seen with rfl|seen
    · exact old q eq
    · exact prior a seen q eq
  | join l e r il ir =>
    let own := owner p start e.height
    let saved := if shared p e.height then tail else (⟨start,p,.join l e r⟩ : Entry n I)::tail
    let left := walk l (some own) (start+1) saved
    have savedGood : ParentFirst saved := by
      intro a seen q eq
      unfold saved at seen
      split at seen
      · exact prior a seen q eq
      · rcases List.mem_cons.mp seen with rfl|seen
        · exact old q eq
        · exact prior a seen q eq
    have low : Earlier (some own) (start+1) := by
      rintro q eq
      obtain rfl := Option.some.inj eq
      have bound : own.1≤start := owner_le p start e.height old
      exact Nat.lt_succ_of_le bound
    have after : Earlier (some own) left.next := by
      rw [NativeGroupRosters.next]
      exact NativeGroupChildren.earlier_mono low (by omega)
    exact ir (some own) left.next left.entries after (il (some own) (start+1) saved low savedGood)

theorem empty_new (tail : List (Entry n I)) (start h : Nat)
    (bound : ∀e∈tail,e.node<start) (prior : ParentFirst tail) : selected (some (start,h)) tail=[] := by
  unfold selected
  rw [List.filter_eq_nil_iff.mpr]
  · rfl
  · intro a seen
    simp only [decide_eq_true_eq]
    intro same
    have := prior a seen (start,h) same
    have := bound a seen
    omega

theorem fresh_complete (t : Tree n I Nat) (order : t.Ordered) (p : Option Parent)
    (start : Nat) (tail : List (Entry n I)) (old : Earlier p start)
    (bound : ∀e∈tail,e.node<start) (prior : ParentFirst tail) :
    ∀a∈(walk t p start tail).entries,start≤a.node → ∀l e r,a.tree=Tree.join l e r →
      selected (some (a.node,e.height)) (walk t p start tail).entries=
        (NativeLevelGroups.children (.join l e r)).reverse := by
  induction t generalizing p start tail with
  | leaf x =>
    intro a seen lower l e r same
    rcases List.mem_cons.mp seen with rfl|seen
    · cases same
    · have := bound a seen;omega
  | join l e r il ir =>
    let own := owner p start e.height
    let saved := if shared p e.height then tail else (⟨start,p,.join l e r⟩ : Entry n I)::tail
    let left := walk l (some own) (start+1) saved
    have ownLow : Earlier (some own) (start+1) := by
      rintro q eq;obtain rfl := Option.some.inj eq
      have bound : own.1≤start := owner_le p start e.height old
      exact Nat.lt_succ_of_le bound
    have savedBound : ∀a∈saved,a.node<start+1 := by
      intro a seen
      unfold saved at seen
      split at seen
      · have := bound a seen;omega
      · rcases List.mem_cons.mp seen with rfl|seen
        · exact Nat.lt_succ_self _
        · have := bound a seen;omega
    have savedParents : ParentFirst saved := by
      intro a seen q eq
      unfold saved at seen
      split at seen
      · exact prior a seen q eq
      · rcases List.mem_cons.mp seen with rfl|seen
        · exact old q eq
        · exact prior a seen q eq
    have leftBound := NativeGroupRosters.bounded l (some own) (start+1) saved savedBound
    have leftParents := parents l (some own) (start+1) saved ownLow savedParents
    have rightLow : Earlier (some own) left.next := by
      rw [NativeGroupRosters.next]
      exact NativeGroupChildren.earlier_mono ownLow (by omega)
    intro a seen lower u f v treeAt
    by_cases late : left.next≤a.node
    · exact ir order.2.1 (some own) left.next left.entries rightLow leftBound leftParents a seen late u f v treeAt
    · have inLeft : a∈left.entries := (added r (some own) left.next left.entries a seen).resolve_right late
      by_cases afterRoot : start+1≤a.node
      · have done := il order.1 (some own) (start+1) saved ownLow savedBound savedParents a inLeft afterRoot u f v treeAt
        have earlier : Earlier (some (a.node,f.height)) left.next := by
          rintro q eq;obtain rfl := Option.some.inj eq;omega
        have different : some own≠some (a.node,f.height) := by
          intro eq
          have ids := congrArg Prod.fst (Option.some.inj eq)
          have := owner_le p start e.height old
          change (owner p start e.height).1=a.node at ids
          omega
        change selected (some (a.node,f.height)) (walk r (some own) left.next left.entries).entries=_
        rw [NativeGroupChildren.earlier r (some own) _ left.next left.entries earlier different]
        exact done
      · have inSaved : a∈saved := (added l (some own) (start+1) saved a inLeft).resolve_right afterRoot
        unfold saved at inSaved
        split at inSaved
        · have := bound a inSaved;omega
        · rename_i notShared
          rcases List.mem_cons.mp inSaved with atRoot|past
          · subst a
            cases treeAt
            have fresh : shared p e.height=false := Bool.eq_false_of_not_eq_true notShared
            rw [NativeGroupChildren.children l r e order p start tail old fresh,empty_new tail start e.height bound prior]
            simp
          · have := bound a past;omega

theorem complete (t : Tree n I Nat) (order : t.Ordered) : Complete (NativeGroupRosters.run t).entries := by
  intro a seen l e r same
  exact fresh_complete t order none 0 [] (by simp [Earlier]) (by simp) (by simp [ParentFirst])
    a seen (Nat.zero_le _) l e r same

end UndirectedSSSP.NativeGroupCatalog
