import NativeLevelGroups

/-! One binary-tree traversal numbers the strict children of all maximal
equal-height groups. Equal-height intermediate joins emit no extra child.
Every emitted child retains its original tree pointer and physical leaf
anchor; no subtree size or leaf roster is recomputed during traversal. -/
namespace UndirectedSSSP.NativeGroupRosters
open NativeMergeHierarchy (Tree)
open NativeLevelGroups (size)
variable {n : Nat} {I : Type*}

abbrev Parent := Nat × Nat

structure Entry (n : Nat) (I : Type*) where
  node : Nat
  parent : Option Parent
  tree : Tree n I Nat

def anchor : Tree n I Nat → Fin n
  | .leaf x => x
  | .join _ e _ => e.tail

theorem anchor_mem (t : Tree n I Nat) (joined : t.Joined) : anchor t∈t.leaves := by
  cases t with
  | leaf => simp [anchor,Tree.leaves]
  | join l e r => exact List.mem_append_left _ joined.1

def shared (p : Option Parent) (h : Nat) : Bool := p.any (fun x => decide (x.2=h))
def owner (p : Option Parent) (id h : Nat) : Parent :=
  match p with
  | none => (id,h)
  | some q => if q.2=h then q else (id,h)

structure Result (n : Nat) (I : Type*) where
  next : Nat
  entries : List (Entry n I)
  visits : Nat

def walk : Tree n I Nat → Option Parent → Nat → List (Entry n I) → Result n I
  | .leaf x,p,start,tail => ⟨start+1,⟨start,p,.leaf x⟩::tail,1⟩
  | .join l e r,p,start,tail =>
    let own := owner p start e.height
    let saved := if shared p e.height then tail else ⟨start,p,.join l e r⟩::tail
    let left := walk l (some own) (start+1) saved
    let right := walk r (some own) left.next left.entries
    ⟨right.next,right.entries,1+left.visits+right.visits⟩

theorem next (t : Tree n I Nat) (p : Option Parent) (start : Nat) (tail : List (Entry n I)) :
    (walk t p start tail).next=start+size t := by
  induction t generalizing p start tail with
  | leaf => rfl
  | join l e r il ir => simp only [walk,il,ir,size]; omega

theorem visits (t : Tree n I Nat) (p : Option Parent) (start : Nat) (tail : List (Entry n I)) :
    (walk t p start tail).visits=size t := by
  induction t generalizing p start tail with
  | leaf => rfl
  | join l e r il ir => simp only [walk,il,ir,size]; omega

theorem count (t : Tree n I Nat) (p : Option Parent) (start : Nat) (tail : List (Entry n I)) :
    (walk t p start tail).entries.length≤size t+tail.length := by
  induction t generalizing p start tail with
  | leaf => simp only [walk,size,List.length_cons];omega
  | join l e r il ir =>
    let own := owner p start e.height
    let saved := if shared p e.height then tail else (⟨start,p,.join l e r⟩ : Entry n I)::tail
    let left := walk l (some own) (start+1) saved
    have a := il (some own) (start+1) saved
    have b := ir (some own) left.next left.entries
    have savedCount : saved.length≤tail.length+1 := by unfold saved;split <;> simp
    change (walk r (some own) left.next left.entries).entries.length≤size (.join l e r)+tail.length
    change left.entries.length≤size l+saved.length at a
    simp only [size]
    omega

theorem bounded (t : Tree n I Nat) (p : Option Parent) (start : Nat) (tail : List (Entry n I))
    (old : ∀e∈tail,e.node<start) : ∀e∈(walk t p start tail).entries,e.node<(walk t p start tail).next := by
  induction t generalizing p start tail with
  | leaf x =>
    intro e seen
    rcases List.mem_cons.mp seen with rfl|seen
    · exact Nat.lt_succ_self _
    · exact (old e seen).trans (Nat.lt_succ_self _)
  | join l e r il ir =>
    let own := owner p start e.height
    let saved := if shared p e.height then tail else (⟨start,p,.join l e r⟩ : Entry n I)::tail
    have low : ∀x∈saved,x.node<start+1 := by
      intro x seen
      unfold saved at seen
      split at seen
      · exact (old x seen).trans (Nat.lt_succ_self _)
      · rcases List.mem_cons.mp seen with rfl|seen
        · exact Nat.lt_succ_self _
        · exact (old x seen).trans (Nat.lt_succ_self _)
    exact ir (some own) _ _ (il (some own) (start+1) saved low)

theorem unique (t : Tree n I Nat) (p : Option Parent) (start : Nat) (tail : List (Entry n I))
    (old : ∀e∈tail,e.node<start) (uniq : (tail.map Entry.node).Nodup) :
    ((walk t p start tail).entries.map Entry.node).Nodup := by
  induction t generalizing p start tail with
  | leaf x =>
    apply List.nodup_cons.mpr
    refine ⟨?_,uniq⟩
    intro mem
    obtain ⟨e,seen,eq⟩ := List.mem_map.mp mem
    dsimp only at eq
    have := old e seen
    omega
  | join l e r il ir =>
    let own := owner p start e.height
    let saved := if shared p e.height then tail else (⟨start,p,.join l e r⟩ : Entry n I)::tail
    have low : ∀x∈saved,x.node<start+1 := by
      intro x seen
      unfold saved at seen
      split at seen
      · exact (old x seen).trans (Nat.lt_succ_self _)
      · rcases List.mem_cons.mp seen with rfl|seen
        · exact Nat.lt_succ_self _
        · exact (old x seen).trans (Nat.lt_succ_self _)
    have fresh : (saved.map Entry.node).Nodup := by
      unfold saved
      split
      · exact uniq
      · apply List.nodup_cons.mpr
        refine ⟨?_,uniq⟩
        intro mem
        obtain ⟨x,seen,eq⟩ := List.mem_map.mp mem
        dsimp only at eq
        have := old x seen
        omega
    exact ir (some own) _ _ (bounded l (some own) (start+1) saved low) (il (some own) (start+1) saved low fresh)

def run (t : Tree n I Nat) := walk t none 0 []

theorem run_unique (t : Tree n I Nat) : ((run t).entries.map Entry.node).Nodup :=
  unique t none 0 [] (by simp) (by simp)

theorem linear (t : Tree n I Nat) :
    (run t).visits+1=2*t.leaves.length ∧ (run t).entries.length≤(run t).visits := by
  have physical : size t+1=2*t.leaves.length := by
    induction t with
    | leaf => rfl
    | join l e r il ir => simp only [size,Tree.leaves,List.length_append];omega
  rw [run,visits]
  exact ⟨physical,by simpa using count t none 0 []⟩

end UndirectedSSSP.NativeGroupRosters
