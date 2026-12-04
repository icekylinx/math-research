import NativeGroupRosters

/-! The one-pass numbered rosters contain exactly the strict children of
each maximal equal-height group, not merely a subset of named leaves. -/
namespace UndirectedSSSP.NativeGroupChildren
open NativeMergeHierarchy (Tree Link)
open NativeGroupRosters (Parent Entry walk owner shared)
open NativeLevelGroups (size)
variable {n : Nat} {I : Type*}

def selected (p : Option Parent) (xs : List (Entry n I)) : List (Tree n I Nat) :=
  (xs.filter (fun e => decide (e.parent=p))).map Entry.tree

def Earlier (p : Option Parent) (start : Nat) := ∀q,p=some q → q.1<start

theorem earlier_mono {p : Option Parent} {a b : Nat} (old : Earlier p a) (more : a≤b) : Earlier p b :=
  fun q eq => (old q eq).trans_le more

theorem owner_shared (p : Option Parent) (start h : Nat) (same : shared p h=true) :
    some (owner p start h)=p := by
  cases p with
  | none => simp [shared] at same
  | some q =>
    have eq : q.2=h := of_decide_eq_true same
    simp [owner,eq]

theorem owner_fresh (p : Option Parent) (start h : Nat) (different : shared p h=false) :
    owner p start h=(start,h) := by
  cases p with
  | none => rfl
  | some q =>
    have ne : q.2≠h := of_decide_eq_false different
    simp [owner,ne]

theorem owner_away (p target : Option Parent) (start h : Nat)
    (old : Earlier target start) (different : p≠target) : some (owner p start h)≠target := by
  cases same : shared p h with
  | true => rw [owner_shared p start h same];exact different
  | false =>
    rw [owner_fresh p start h same]
    intro eq
    have impossible := old (start,h) eq.symm
    exact Nat.lt_irrefl _ impossible

theorem earlier (t : Tree n I Nat) (p target : Option Parent) (start : Nat) (tail : List (Entry n I))
    (old : Earlier target start) (different : p≠target) :
    selected target (walk t p start tail).entries=selected target tail := by
  induction t generalizing p start tail with
  | leaf x => simp [walk,selected,different]
  | join l e r il ir =>
    let own := owner p start e.height
    let saved := if shared p e.height then tail else (⟨start,p,.join l e r⟩ : Entry n I)::tail
    let left := walk l (some own) (start+1) saved
    have away : some own≠target := owner_away p target start e.height old different
    have after : Earlier target (start+1) := earlier_mono old (by omega)
    have later : Earlier target left.next := by
      rw [NativeGroupRosters.next]
      exact earlier_mono after (by omega)
    change selected target (walk r (some own) left.next left.entries).entries=selected target tail
    rw [ir (some own) left.next left.entries later away,il (some own) (start+1) saved after away]
    unfold saved
    split <;> simp [selected,different]

def frontier : Tree n I Nat → Option Parent → List (Tree n I Nat)
  | .leaf x,_ => [.leaf x]
  | .join l e r,p => if shared p e.height then frontier l p++frontier r p else [.join l e r]

theorem parent (t : Tree n I Nat) (p : Option Parent) (start : Nat) (tail : List (Entry n I))
    (old : Earlier p start) :
    selected p (walk t p start tail).entries=(frontier t p).reverse++selected p tail := by
  induction t generalizing p start tail with
  | leaf x => simp [walk,selected,frontier]
  | join l e r il ir =>
    cases same : shared p e.height with
    | true =>
      have owned := owner_shared p start e.height same
      have leftLow : Earlier p (start+1) := earlier_mono old (by omega)
      have rightLow : Earlier p (walk l p (start+1) tail).next := by
        rw [NativeGroupRosters.next]
        exact earlier_mono leftLow (by omega)
      simp only [walk,same,ite_true,owned,frontier]
      rw [ir _ _ _ rightLow,il _ _ _ leftLow]
      simp [List.reverse_append,List.append_assoc]
    | false =>
      have owned := owner_fresh p start e.height same
      let saved : List (Entry n I) := ⟨start,p,.join l e r⟩::tail
      have away : some (start,e.height)≠p := fun eq => Nat.lt_irrefl _ (old _ eq.symm)
      have leftLow : Earlier p (start+1) := earlier_mono old (by omega)
      have rightLow : Earlier p (walk l (some (start,e.height)) (start+1) saved).next := by
        rw [NativeGroupRosters.next]
        exact earlier_mono leftLow (by omega)
      simp only [walk,same,Bool.false_eq_true,ite_false,owned,frontier]
      rw [earlier r _ _ _ _ rightLow away,earlier l _ _ _ _ leftLow away]
      simp [selected]

def Below (t : Tree n I Nat) (h : Nat) := ∀e∈t.links,e.height≤h

theorem frontier_cut (t : Tree n I Nat) (h id : Nat) (below : Below t h) :
    frontier t (some (id,h))=t.cutSubtrees (fun x => decide (x<h)) := by
  induction t with
  | leaf => rfl
  | join l e r il ir =>
    have root := below e List.mem_cons_self
    have left : Below l h := fun f mem => below f (List.mem_cons_of_mem _ (List.mem_append_left _ mem))
    have right : Below r h := fun f mem => below f (List.mem_cons_of_mem _ (List.mem_append_right _ mem))
    by_cases same : h=e.height
    · subst h
      simp [frontier,shared,Tree.cutSubtrees,il left,ir right]
    · have less : e.height<h := by omega
      simp [frontier,shared,same,Tree.cutSubtrees,less]

theorem children (l r : Tree n I Nat) (e : Link n I Nat) (order : (Tree.join l e r).Ordered)
    (p : Option Parent) (start : Nat) (tail : List (Entry n I))
    (old : Earlier p start) (fresh : shared p e.height=false) :
    selected (some (start,e.height)) (walk (.join l e r) p start tail).entries=
      (NativeLevelGroups.children (.join l e r)).reverse++selected (some (start,e.height)) tail := by
  let current := some (start,e.height)
  let saved : List (Entry n I) := ⟨start,p,.join l e r⟩::tail
  have leftLow : Earlier current (start+1) := by rintro q eq;obtain rfl := Option.some.inj eq;exact Nat.lt_succ_self _
  have rightLow : Earlier current (walk l current (start+1) saved).next := by
    rw [NativeGroupRosters.next]
    exact earlier_mono leftLow (by omega)
  have different : p≠current := fun eq => Nat.lt_irrefl _ (old _ eq)
  have left := frontier_cut l e.height start (fun f mem => order.2.2 f (List.mem_append_left _ mem))
  have right := frontier_cut r e.height start (fun f mem => order.2.2 f (List.mem_append_right _ mem))
  simp only [walk,fresh,Bool.false_eq_true,ite_false,owner_fresh p start e.height fresh]
  rw [parent r _ _ _ rightLow,parent l _ _ _ leftLow,left,right]
  simp [selected,different,NativeLevelGroups.children,List.reverse_append,List.append_assoc]
  rfl

end UndirectedSSSP.NativeGroupChildren
