import NativeDispatchIds

/-! Store the leftmost structural leaf of every original forest node in
one postorder pass. Each descriptor then reads the physical root-sweep
entrance in constant time without descending its left spine. -/

namespace UndirectedSSSP.NativeRootTips
open NativeMergeHierarchy (Tree Link)
open NativeGroupRosters (Entry Parent)
open NativeLevelGroups (size)
open NativeCertificateOrder (start)
variable {n : Nat} {I : Type*}

structure Branch (n : Nat) where
  next : Nat
  tip : Fin n
  values : List (Nat × Fin n)

def tree : Tree n I Nat → Nat → List (Nat × Fin n) → Branch n
  | .leaf x,base,old => ⟨base+1,x,(base,x)::old⟩
  | .join l _ r,base,old =>
    let left := tree l (base+1) old
    let right := tree r left.next left.values
    ⟨right.next,left.tip,(base,left.tip)::right.values⟩

theorem next (t : Tree n I Nat) (base : Nat) (old : List (Nat × Fin n)) :
    (tree t base old).next=base+size t := by
  induction t generalizing base old with
  | leaf => rfl
  | join l e r il ir => simp only [tree,ir,il,size];omega

theorem tip (t : Tree n I Nat) (base : Nat) (old : List (Nat × Fin n)) :
    (tree t base old).tip=(start t).val := by
  induction t generalizing base old with
  | leaf => rfl
  | join l e r il ir => exact il (base+1) old

theorem retained (t : Tree n I Nat) (base : Nat) (old : List (Nat × Fin n)) :
    old⊆(tree t base old).values := by
  induction t generalizing base old with
  | leaf => exact List.subset_cons_self _ _
  | join l e r il ir =>
    intro a hit
    exact List.mem_cons_of_mem _ (ir (tree l (base+1) old).next (tree l (base+1) old).values (il (base+1) old hit))

theorem generated (t : Tree n I Nat) (base : Nat) (old : List (Nat × Fin n)) (p : Option Parent)
    (tail : List (Entry n I)) (a : Entry n I) (seen : a∈(NativeGroupRosters.walk t p base tail).entries) :
    a∈tail ∨ (a.node,(start a.tree).val)∈(tree t base old).values := by
  induction t generalizing base old p tail with
  | leaf x =>
    rcases List.mem_cons.mp seen with rfl|h
    · exact .inr List.mem_cons_self
    · exact .inl h
  | join l e r il ir =>
    let own := NativeGroupRosters.owner p base e.height
    let saved := if NativeGroupRosters.shared p e.height then tail else (⟨base,p,.join l e r⟩ : Entry n I)::tail
    let L := tree l (base+1) old
    let R := tree r L.next L.values
    let left := NativeGroupRosters.walk l (some own) (base+1) saved
    have eq : left.next=L.next := (NativeGroupRosters.next ..).trans (next ..).symm
    change a∈(NativeGroupRosters.walk r (some own) left.next left.entries).entries at seen
    rw [eq] at seen
    rcases ir L.next L.values (some own) left.entries seen with prev|fresh
    · rcases il (base+1) old (some own) saved prev with savedAt|leftAt
      · unfold saved at savedAt
        split at savedAt
        next => exact .inl savedAt
        next =>
          rcases List.mem_cons.mp savedAt with rfl|prior
          · exact .inr (List.mem_cons.mpr (.inl (Prod.ext rfl (tip l _ _).symm)))
          · exact .inl prior
      · exact .inr (List.mem_cons_of_mem _ (retained r L.next L.values leftAt))
    · exact .inr (List.mem_cons_of_mem _ fresh)

def forest : List (Tree n I Nat) → Nat → List (Nat × Fin n) → List (Nat × Fin n)
  | [],_,old => old
  | t::ts,base,old =>
    let one := tree t base old
    forest ts one.next one.values

theorem includes (ts : List (Tree n I Nat)) (base : Nat) (old : List (Nat × Fin n)) :
    old⊆forest ts base old := by
  induction ts generalizing base old with
  | nil => exact List.Subset.refl _
  | cons t ts ih => exact fun _ hit => ih _ _ (retained t base old hit)

theorem catalog (ts : List (Tree n I Nat)) (base : Nat) (old : List (Nat × Fin n))
    (tail : List (Entry n I)) (a : Entry n I) (seen : a∈(NativeForestCatalog.run ts base tail).entries) :
    a∈tail ∨ (a.node,(start a.tree).val)∈forest ts base old := by
  induction ts generalizing base old tail with
  | nil => exact .inl seen
  | cons t ts ih =>
    let out := tree t base old
    let step := NativeGroupRosters.walk t none base tail
    have eq : step.next=out.next := (NativeGroupRosters.next ..).trans (next ..).symm
    change a∈(NativeForestCatalog.run ts step.next step.entries).entries at seen
    rw [eq] at seen
    rcases ih out.next out.values step.entries seen with present|new_
    · rcases generated t base old none tail a present with old_|fresh
      · exact .inl old_
      · exact .inr (includes ts out.next out.values fresh)
    · exact .inr new_

def Increasing (xs : List (Nat × Fin n)) := (xs.map Prod.fst).Nodup

theorem interval (t : Tree n I Nat) (base : Nat) (old : List (Nat × Fin n))
    (a : Nat × Fin n) (seen : a∈(tree t base old).values) :
    a∈old ∨ base≤a.1 ∧ a.1<(tree t base old).next := by
  induction t generalizing base old with
  | leaf x =>
    rcases List.mem_cons.mp seen with rfl|prior
    · exact .inr ⟨le_rfl,Nat.lt_succ_self _⟩
    · exact .inl prior
  | join l e r il ir =>
    let L := tree l (base+1) old
    let R := tree r L.next L.values
    have lc : L.next=base+1+size l := next ..
    have rc : R.next=L.next+size r := next ..
    change a∈(base,L.tip)::R.values at seen
    change a∈old ∨ base≤a.1 ∧ a.1<R.next
    rcases List.mem_cons.mp seen with rfl|seen
    · exact .inr ⟨le_rfl,by dsimp only;omega⟩
    · rcases ir L.next L.values seen with left|right
      · rcases il (base+1) old left with prior|fresh
        · exact .inl prior
        · change base+1≤a.1 ∧ a.1<L.next at fresh
          exact .inr ⟨by omega,by omega⟩
      · exact .inr ⟨by omega,right.2⟩

theorem unique (t : Tree n I Nat) (base : Nat) (old : List (Nat × Fin n)) (bound : ∀a∈old,a.1<base)
    (distinct : Increasing old) : Increasing (tree t base old).values := by
  induction t generalizing base old with
  | leaf x =>
    apply List.nodup_cons.mpr
    exact ⟨fun seen => by obtain ⟨a,ha,eq⟩ := List.mem_map.mp seen;exact (Nat.ne_of_lt (bound a ha)) eq,distinct⟩
  | join l e r il ir =>
    let L := tree l (base+1) old
    let R := tree r L.next L.values
    have lc : L.next=base+1+size l := next ..
    have ul := il (base+1) old (fun a ha => (bound a ha).trans (Nat.lt_succ_self _)) distinct
    have boundL (a) (ha : a∈L.values) : a.1<L.next := by
      rcases interval l (base+1) old a ha with prev|fresh
      · have low := bound a prev;omega
      · exact fresh.2
    have ur := ir L.next L.values boundL ul
    apply List.nodup_cons.mpr
    refine ⟨?_,ur⟩
    intro seen
    obtain ⟨a,inside,eq⟩ := List.mem_map.mp seen
    rcases interval r L.next L.values a inside with left|fresh
    · rcases interval l (base+1) old a left with prior|after
      · exact (Nat.ne_of_lt (bound a prior)) eq
      · omega
    · omega

theorem document (ts : List (Tree n I Nat)) (base : Nat) (old : List (Nat × Fin n))
    (bound : ∀a∈old,a.1<base) (distinct : Increasing old) : Increasing (forest ts base old) := by
  induction ts generalizing base old with
  | nil => exact distinct
  | cons t ts ih =>
    apply ih (tree t base old).next (tree t base old).values _ (unique t base old bound distinct)
    intro a seen
    rcases interval t base old a seen with prior|fresh
    · rw [next]
      exact (bound a prior).trans_le (Nat.le_add_right _ _)
    · exact fresh.2

def slot (capacity : Nat) (a : Nat × Fin n) : Option (Fin capacity × Fin n) :=
  if h : a.1<capacity then some (⟨a.1,h⟩,a.2) else none

def table (ts : List (Tree n I Nat)) (capacity : Nat) :=
  NativeMergePointers.scatter ((forest ts 0 []).filterMap (slot capacity))

theorem get (ts : List (Tree n I Nat)) (capacity : Nat) (a : Entry n I)
    (seen : a∈(NativeForestCatalog.run ts 0 []).entries) (bounded : a.node<capacity) :
    (table ts capacity).get ⟨a.node,bounded⟩=some (start a.tree).val := by
  let rows := forest ts 0 []
  have present : (a.node,(start a.tree).val)∈rows := (catalog ts 0 [] [] a seen).resolve_left (by simp)
  have distinct : (rows.map Prod.fst).Nodup := document ts 0 [] (by simp) (by simp [Increasing])
  apply NativeMergePointers.scatter_read
  · exact List.mem_filterMap.mpr ⟨_,present,by simp [slot,bounded]⟩
  · intro other hit
    obtain ⟨row,hr,got⟩ := List.mem_filterMap.mp hit
    unfold slot at got
    split at got
    next valid =>
      have same := Option.some.inj got
      have key : row.1=a.node := congrArg (fun v => v.1.val) same
      have eq := List.inj_on_of_nodup_map distinct hr present key
      exact (congrArg Prod.snd same).symm.trans (congrArg Prod.snd eq)
    next => contradiction

end UndirectedSSSP.NativeRootTips
