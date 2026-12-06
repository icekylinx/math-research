import NativeDiscoveryLocalBills
import NativeRootTips

/-! One postorder addition pass computes each actual catalog child's
subtree mass. Values occupy the same structural addresses as the root
tips. Subsequent packet registration uses a single integer lookup. -/
noncomputable section
namespace UndirectedSSSP.NativeDiscoveryReserves
open scoped NNReal
open NativeMergeHierarchy (Tree Link)
open NativeGroupRosters (Entry Parent)
open NativeLevelGroups (size)
open NativeDiscoveryLocalBills (mass)
variable {n : Nat} {I : Type*} (fee : Link n I Nat→ℝ≥0)

structure Result where
  next : Nat
  amount : ℝ≥0
  values : List (Nat × ℝ≥0)
  adds : Nat

def tree : Tree n I Nat→Nat→List (Nat × ℝ≥0)→Result
  | .leaf _,base,old => ⟨base+1,0,(base,0)::old,0⟩
  | .join l e r,base,old =>
    let left := tree l (base+1) old
    let right := tree r left.next left.values
    let value := fee e+left.amount+right.amount
    ⟨right.next,value,(base,value)::right.values,left.adds+right.adds+2⟩

theorem next (t : Tree n I Nat) (base : Nat) (old : List (Nat × ℝ≥0)) : (tree fee t base old).next=base+size t := by
  induction t generalizing base old with
  | leaf => rfl
  | join l e r il ir => simp only [tree,ir,il,size];omega

theorem amount (t : Tree n I Nat) (base : Nat) (old : List (Nat × ℝ≥0)) : (tree fee t base old).amount=mass fee t := by
  induction t generalizing base old with
  | leaf => rfl
  | join l e r il ir => simp [tree,il,ir,mass,Tree.links,add_assoc]

theorem additions (t : Tree n I Nat) (base : Nat) (old : List (Nat × ℝ≥0)) : (tree fee t base old).adds=2*t.links.length := by
  induction t generalizing base old with
  | leaf => rfl
  | join l e r il ir => simp only [tree,Tree.links,List.length_cons,List.length_append,il,ir];omega

theorem keys (t : Tree n I Nat) (base : Nat) (old : List (Nat × ℝ≥0)) (tips : List (Nat × Fin n))
    (same : old.map Prod.fst=tips.map Prod.fst) :
    (tree fee t base old).values.map Prod.fst=(NativeRootTips.tree t base tips).values.map Prod.fst := by
  induction t generalizing base old tips with
  | leaf => simp [tree,NativeRootTips.tree,same]
  | join l e r il ir =>
    simp only [tree,NativeRootTips.tree,List.map_cons,List.cons.injEq,true_and]
    rw [next,NativeRootTips.next]
    exact ir _ _ _ (il _ _ _ same)

theorem keep (t : Tree n I Nat) (base : Nat) (old : List (Nat × ℝ≥0)) : old⊆(tree fee t base old).values := by
  induction t generalizing base old with
  | leaf => exact List.subset_cons_self _ _
  | join l e r il ir => exact fun a h => List.mem_cons_of_mem _ (ir _ _ (il _ _ h))

theorem written (t : Tree n I Nat) (base : Nat) (old : List (Nat × ℝ≥0)) (p : Option Parent) (tail : List (Entry n I)) (a : Entry n I)
    (seen : a∈(NativeGroupRosters.walk t p base tail).entries) : a∈tail ∨ (a.node,mass fee a.tree)∈(tree fee t base old).values := by
  induction t generalizing base old p tail with
  | leaf x => rcases List.mem_cons.mp seen with rfl|h;exact .inr List.mem_cons_self;exact .inl h
  | join l e r il ir =>
    let own := NativeGroupRosters.owner p base e.height
    let saved := if NativeGroupRosters.shared p e.height then tail else (⟨base,p,.join l e r⟩ : Entry n I)::tail
    let left := tree fee l (base+1) old
    let right := tree fee r left.next left.values
    let prior := NativeGroupRosters.walk l (some own) (base+1) saved
    have eq : prior.next=left.next := (NativeGroupRosters.next ..).trans (next ..).symm
    change a∈(NativeGroupRosters.walk r (some own) prior.next prior.entries).entries at seen
    rw [eq] at seen
    rcases ir left.next left.values (some own) prior.entries seen with prev|put
    · rcases il (base+1) old (some own) saved prev with prev|put
      · unfold saved at prev
        split at prev
        next => exact .inl prev
        next =>
          rcases List.mem_cons.mp prev with rfl|old_
          · exact .inr (List.mem_cons.mpr (.inl (Prod.ext rfl (amount fee (.join l e r) base old).symm)))
          · exact .inl old_
      · exact .inr (List.mem_cons_of_mem _ (keep fee r left.next left.values put))
    · exact .inr (List.mem_cons_of_mem _ put)

def forest : List (Tree n I Nat)→Nat→List (Nat × ℝ≥0)→List (Nat × ℝ≥0)
  | [],_,old => old
  | t::ts,base,old => let x := tree fee t base old;forest ts x.next x.values

theorem unique (ts : List (Tree n I Nat)) (base : Nat) (old : List (Nat × ℝ≥0)) (tips : List (Nat × Fin n))
    (same : old.map Prod.fst=tips.map Prod.fst) :
    (forest fee ts base old).map Prod.fst=(NativeRootTips.forest ts base tips).map Prod.fst := by
  induction ts generalizing base old tips with
  | nil => exact same
  | cons t ts ih => simp only [forest,NativeRootTips.forest,next,NativeRootTips.next];exact ih _ _ _ (keys fee t _ _ _ same)

theorem kept (ts : List (Tree n I Nat)) (base : Nat) (old : List (Nat × ℝ≥0)) : old⊆forest fee ts base old := by
  induction ts generalizing base old with
  | nil => exact List.Subset.refl _
  | cons t ts ih => exact fun a h => ih _ _ (keep fee t base old h)

theorem saved (ts : List (Tree n I Nat)) (base : Nat) (old : List (Nat × ℝ≥0)) (tail : List (Entry n I)) (a : Entry n I)
    (seen : a∈(NativeForestCatalog.run ts base tail).entries) : a∈tail ∨ (a.node,mass fee a.tree)∈forest fee ts base old := by
  induction ts generalizing base old tail with
  | nil => exact .inl seen
  | cons t ts ih =>
    let out := tree fee t base old
    let step := NativeGroupRosters.walk t none base tail
    have same : step.next=out.next := (NativeGroupRosters.next ..).trans (next ..).symm
    change a∈(NativeForestCatalog.run ts step.next step.entries).entries at seen
    rw [same] at seen
    rcases ih out.next out.values step.entries seen with prev|put
    · rcases written fee t base old none tail a prev with before|inT
      · exact .inl before
      · exact .inr (kept fee ts out.next out.values inT)
    · exact .inr put

def slot (capacity : Nat) (a : Nat × ℝ≥0) : Option (Fin capacity × ℝ≥0) :=
  if h : a.1<capacity then some (⟨a.1,h⟩,a.2) else none

def table (ts : List (Tree n I Nat)) (capacity : Nat) :=
  NativeMergePointers.scatter ((forest fee ts 0 []).filterMap (slot capacity))

theorem read (ts : List (Tree n I Nat)) (capacity : Nat) (a : Entry n I)
    (seen : a∈(NativeForestCatalog.run ts 0 []).entries) (bound : a.node<capacity) :
    (table fee ts capacity).get ⟨a.node,bound⟩=some (mass fee a.tree) := by
  let rows := forest fee ts 0 []
  have exists_ : (a.node,mass fee a.tree)∈rows := (saved fee ts 0 [] [] a seen).resolve_left (by simp)
  have distinct : (rows.map Prod.fst).Nodup := (unique fee ts 0 [] [] rfl).symm ▸ NativeRootTips.document ts 0 [] (by simp) (by simp [NativeRootTips.Increasing])
  apply NativeMergePointers.scatter_read
  · exact List.mem_filterMap.mpr ⟨_,exists_,by simp [slot,bound]⟩
  · intro other hit
    obtain ⟨row,hr,got⟩ := List.mem_filterMap.mp hit
    unfold slot at got
    split at got
    next valid =>
      have same := Option.some.inj got
      have key : row.1=a.node := congrArg (fun v => v.1.val) same
      exact (congrArg Prod.snd same).symm.trans (congrArg Prod.snd (List.inj_on_of_nodup_map distinct hr exists_ key))
    next => contradiction

end UndirectedSSSP.NativeDiscoveryReserves
