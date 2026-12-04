import NativeMemoryAssemblyIndex
import NativeDonorBank
import NativeBucketVolume

/-! Number the compressed children from the sparse preorder parent
register. A single reverse sweep over that roster computes subtree
sizes and the largest child of every retained node. -/
namespace UndirectedSSSP.NativeSoftBodyHeavyRows
open NativeDonorBank (set read_set)

def children (parent : Vector (Fin n) n) : Vector (List (Fin n)) n :=
  BusinessIndex.bucketed (fun i => if parent.get i=i then none else some (parent.get i)) (List.finRange n)

theorem child_iff (parent : Vector (Fin n) n) (x y : Fin n) :
    y∈(children parent).get x ↔ parent.get y=x ∧ y≠x := by
  rw [children,BusinessIndex.bucketed_at,List.mem_filter]
  by_cases self : parent.get y=y
  · simp [self]
  · simp [self]
    exact fun eq => eq ▸ Ne.symm self

theorem child_volume (parent : Vector (Fin n) n) :
    ((List.finRange n).map (fun x => ((children parent).get x).length)).sum≤n := by
  simpa only [children,List.length_finRange] using
    (NativeBucketVolume.bucket_mass (fun i => if parent.get i=i then none else some (parent.get i)) (List.finRange n))

structure Info (n : Nat) where
  mass : Nat
  heavy : Option (Fin n)
deriving DecidableEq

def summarize (weight : Fin n→Nat) : List (Fin n)→Info n
  | [] => ⟨1,none⟩
  | x::xs =>
    let rest := summarize weight xs
    let choice := match rest.heavy with
      | none => x
      | some y => if weight x≥weight y then x else y
    ⟨weight x+rest.mass,some choice⟩

theorem sum (weight : Fin n→Nat) (xs : List (Fin n)) : (summarize weight xs).mass=(xs.map weight).sum+1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [summarize,ih,List.map_cons,List.sum_cons,Nat.add_assoc]

theorem largest (weight : Fin n→Nat) (xs : List (Fin n)) :
    match (summarize weight xs).heavy with
    | none => xs=[]
    | some h => h∈xs ∧ ∀y∈xs,weight y≤weight h := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases best : (summarize weight xs).heavy with
    | none =>
      rw [best] at ih
      subst xs
      exact ⟨List.mem_cons_self,fun y hy => (List.mem_singleton.mp hy) ▸ le_rfl⟩
    | some b =>
      rw [best] at ih
      simp only [summarize,best]
      split
      · rename_i test
        exact ⟨List.mem_cons_self,fun y hy => (List.mem_cons.mp hy).elim (fun eq => eq ▸ le_rfl) (fun mem => (ih.2 _ mem).trans test)⟩
      · rename_i test
        exact ⟨List.mem_cons_of_mem _ ih.1,fun y hy => (List.mem_cons.mp hy).elim (fun eq => eq ▸ (le_of_not_ge test)) (ih.2 _)⟩

private theorem add_two {a b : Fin n} (weight : Fin n→Nat) (xs : List (Fin n)) (first : a∈xs) (second : b∈xs) (different : a≠b) :
    weight a+weight b≤(xs.map weight).sum := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp first with rfl|aTail <;> rcases List.mem_cons.mp second with rfl|bTail
    · contradiction
    · exact Nat.add_le_add_left (List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem (f:=weight) bTail)) _
    · have low := List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem (f:=weight) aTail)
      omega
    · exact (ih aTail bTail).trans (Nat.le_add_left _ _)

theorem light (weight : Fin n→Nat) {xs : List (Fin n)} {y : Fin n} (member : y∈xs) (small : (summarize weight xs).heavy≠some y) :
    2*weight y<(summarize weight xs).mass := by
  have picked := largest weight xs
  cases eq : (summarize weight xs).heavy with
  | none => rw [eq] at picked;subst xs;contradiction
  | some x =>
    rw [eq] at picked small
    have two := add_two weight xs member picked.1 (fun same => small (congrArg some same.symm))
    have high := picked.2 y member
    rw [sum];omega

variable (rows : Vector (List (Fin n)) n)
def visit (x : Fin n) (tab : Vector (Info n) n) : Vector (Info n) n :=
  set tab x (summarize (fun y => (tab.get y).mass) (rows.get x))

def sweep (xs : List (Fin n)) := xs.foldr (visit rows) (Vector.replicate n (⟨1,none⟩ : Info n))

theorem unchanged {xs : List (Fin n)} (x : Fin n) (missing : x∉xs) : (sweep rows xs).get x=⟨1,none⟩ := by
  induction xs with
  | nil => exact Vector.getElem_replicate x.isLt
  | cons y xs ih =>
    have apart : x≠y := fun eq => missing (List.mem_cons.mpr (.inl eq))
    change (visit rows y (sweep rows xs)).get x=_
    simpa only [visit,read_set,ite_eq_right apart] using ih (fun h => missing (List.mem_cons_of_mem _ h))

private theorem summarize_congr (w z : Fin n→Nat) (xs : List (Fin n)) (same : ∀x∈xs,w x=z x) : summarize w xs=summarize z xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [summarize,summarize,same a List.mem_cons_self,ih (fun y mem => same y (List.mem_cons_of_mem _ mem))]
    cases best : (summarize z xs).heavy with
    | none => rfl
    | some y =>
      have picked := largest z xs
      rw [best] at picked
      simp only [same y (List.mem_cons_of_mem _ picked.1)]

def ordered (xs : List (Fin n)) : Prop := xs.Pairwise (·<·)

theorem fixed (forward : ∀i j,j∈rows.get i → i<j) (xs : List (Fin n)) (sorted : ordered xs) (x : Fin n) (mem : x∈xs) :
    (sweep rows xs).get x=summarize (fun y => ((sweep rows xs).get y).mass) (rows.get x) := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    let tail := sweep rows xs
    change (visit rows a tail).get x=summarize (fun y => ((visit rows a tail).get y).mass) _
    rcases List.mem_cons.mp mem with rfl|later
    · simp only [visit,read_set]
      apply summarize_congr
      intro y child
      simp only [ite_eq_right (forward x y child).ne']
    · have ahead := (List.pairwise_cons.mp sorted).1 x later
      have eq := ih sorted.tail later
      rw [show (visit rows a tail).get x=tail.get x by simp [visit,read_set,ahead.ne']]
      exact eq.trans (summarize_congr _ _ _ (fun y child => by
        simp only [visit,read_set,ite_eq_right (ahead.trans (forward x y child)).ne'];rfl))

open AffordablePlacement (Container)
open NativeVirtualParents (Times assemble)
variable {g : MarkTree.Tree ℝ} (times : Times g) (sites : List (Container g))

def build :=
  let parent := (NativeMemoryAssemblyIndex.build times sites).pointers
  sweep (children parent) (List.finRange parent.size)

theorem actual (x : Fin (assemble times sites).parents.rows.length) :
    let parent := (NativeMemoryAssemblyIndex.build times sites).pointers
    let kids := (children parent).get x
    let tab := build times sites
    tab.get x=summarize (fun y => (tab.get y).mass) kids ∧
      ∀y∈kids,(tab.get x).heavy≠some y → 2*(tab.get y).mass<(tab.get x).mass := by
  intro parent kids tab
  have forward i j (h : j∈(children parent).get i) : i<j := by
    obtain ⟨atParent,ne⟩ := (child_iff parent i j).mp h
    have past := NativeMemoryAssemblyIndex.before times sites j
    change (parent.get j).val≤j.val at past
    rw [atParent] at past
    exact lt_of_le_of_ne past ne.symm
  have regular := fixed (children parent) forward (List.finRange _) (List.pairwise_lt_finRange _) x (List.mem_finRange _)
  refine ⟨regular,?_⟩
  intro y inside small
  change (tab.get x).heavy≠some y at small
  change tab.get x=_ at regular
  rw [regular] at small ⊢
  exact light _ inside small

end UndirectedSSSP.NativeSoftBodyHeavyRows
