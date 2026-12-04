import NativeSoftBodyHeavyMass
import NativeMemorySparseBody

/-! Compile the light exits of every sparse address by one forward pass
over its compressed parent pointers. A heavy edge reuses the parent's
list; a light edge conses one descriptor. The total allocator work is
linear, and enumerating one callback's descriptors is logarithmic. -/
namespace UndirectedSSSP.NativeSoftBodyHeavyPaths
open NativeSoftBodyHeavyRows (Info children)
open NativeDonorBank (set read_set)
structure Exit (n : Nat) where
  chain : Fin n
  fork : Fin n
  child : Fin n
  depth : Nat
  left : Bool

structure Hook (n : Nat) where
  chain : Fin n
  depth : Nat
  exits : List (Exit n)

variable (parent : Vector (Fin n) n) (data : Vector (Info n) n)

def origin (i : Fin n) : Hook n := ⟨i,0,[]⟩
def next (i : Fin n) (prior : Hook n) : Hook n :=
  let p := parent.get i
  if p=i then origin i else
    match (data.get p).heavy with
    | none => origin i
    | some h =>
      if h=i then {prior with depth:=prior.depth+1}
      else ⟨i,0,⟨prior.chain,p,i,prior.depth,decide (i<h)⟩::prior.exits⟩

def add (tab : Vector (Hook n) n) (i : Fin n) : Vector (Hook n) n :=
  set tab i (next parent data i (tab.get (parent.get i)))

def build := (List.finRange n).foldl (add parent data) (Vector.ofFn origin)

private theorem stable (xs : List (Fin n)) (tab : Vector (Hook n) n) (i : Fin n) (missing : i∉xs) :
    (xs.foldl (add parent data) tab).get i=tab.get i := by
  induction xs generalizing tab with
  | nil => rfl
  | cons a xs ih =>
    have ne : i≠a := fun same => missing (List.mem_cons.mpr (.inl same))
    exact (ih _ (fun h => missing (List.mem_cons_of_mem _ h))).trans (by simp [add,read_set,ne])

private theorem finished (top : ∀i,parent.get i≤i) (xs : List (Fin n)) (tab : Vector (Hook n) n)
    (sorted : xs.Pairwise (·<·)) (x : Fin n) (member : x∈xs) :
    let final_ := xs.foldl (add parent data) tab
    final_.get x=next parent data x (final_.get (parent.get x)) := by
  induction xs generalizing tab with
  | nil => contradiction
  | cons a xs ih =>
    rcases List.mem_cons.mp member with rfl|tail
    · intro final_
      let updated := add parent data tab x
      have away (v) (before : v≤x) : v∉xs := fun mem => (not_lt_of_ge before) ((List.pairwise_cons.mp sorted).1 v mem)
      have atX : final_.get x=next parent data x (tab.get (parent.get x)) := (stable parent data xs updated x (away x le_rfl)).trans (by simp [updated,add,read_set])
      by_cases root : parent.get x=x
      · rw [atX];simp [next,root]
      · have atP : final_.get (parent.get x)=tab.get (parent.get x) := (stable parent data xs updated _ (away _ (top x))).trans (by simp [updated,add,read_set,root])
        rw [atX,atP]
    · exact ih (add parent data tab a) sorted.tail tail

theorem path (top : ∀i,parent.get i≤i) (x : Fin n) :
    (build parent data).get x=next parent data x ((build parent data).get (parent.get x)) :=
  finished parent data top (List.finRange n) _ (List.pairwise_lt_finRange _) x (List.mem_finRange x)

def Budget (tab : Vector (Hook n) n) : Prop := ∀i,2^(tab.get i).exits.length*(data.get i).mass≤n

private theorem spend (size : ∀i,(data.get i).mass≤n)
    (lower : ∀i,(data.get i).mass≤(data.get (parent.get i)).mass)
    (halve : ∀i,parent.get i≠i → (data.get (parent.get i)).heavy≠some i → 2*(data.get i).mass≤(data.get (parent.get i)).mass)
    (tab : Vector (Hook n) n) (old : Budget data tab) (i : Fin n) : Budget data (add parent data tab i) := by
  intro x
  by_cases same : x=i
  · subst x
    simp only [add,read_set]
    let p := parent.get i
    by_cases root : parent.get i=i
    · simpa [next,root,origin] using size i
    · cases tag : (data.get (parent.get i)).heavy with
      | none => simpa [next,root,tag,origin] using size i
      | some h =>
        by_cases heavy : h=i
        · simp only [next,root,tag,heavy,↓reduceIte]
          exact (Nat.mul_le_mul_left _ (lower i)).trans (old p)
        · have half := halve i root (fun use => heavy (Option.some.inj (tag.symm.trans use)))
          simp only [next,root,tag,heavy,↓reduceIte,List.length_cons,pow_succ,Nat.mul_assoc]
          exact (Nat.mul_le_mul_left _ half).trans (old p)
  · simpa only [add,read_set,ite_eq_right same] using old x

open AffordablePlacement (Container)
open NativeVirtualParents (Times assemble)
variable {g : MarkTree.Tree ℝ} (times : Times g) (sites : List (Container g))
def hooks := build (NativeMemoryAssemblyIndex.build times sites).pointers (NativeSoftBodyHeavyRows.build times sites)

theorem length (i : Fin (assemble times sites).parents.rows.length) :
    ((hooks times sites).get i).exits.length≤(assemble times sites).parents.rows.length.log2 := by
  let table := NativeSoftBodyHeavyRows.build times sites
  let par := (NativeMemoryAssemblyIndex.build times sites).pointers
  have sized i := (NativeSoftBodyHeavyMass.actual times sites i).2
  have low (x) : (table.get x).mass≤(table.get (par.get x)).mass := by
    by_cases root : par.get x=x
    · rw [root]
    · have mem := (NativeSoftBodyHeavyRows.child_iff par (par.get x) x).mpr ⟨rfl,Ne.symm root⟩
      have eq := congrArg Info.mass (NativeSoftBodyHeavyRows.actual times sites (par.get x)).1
      have bound := List.single_le_sum (fun z _ => Nat.zero_le z) _ (List.mem_map_of_mem (f:=fun j => (table.get j).mass) mem)
      have balance := eq.trans (NativeSoftBodyHeavyRows.sum ..)
      exact bound.trans (Nat.le_succ _ |>.trans_eq balance.symm)
  have half (x) (nonroot : par.get x≠x) (light : (table.get (par.get x)).heavy≠some x) :=
    ((NativeSoftBodyHeavyRows.actual times sites (par.get x)).2 x ((NativeSoftBodyHeavyRows.child_iff par _ x).mpr ⟨rfl,Ne.symm nonroot⟩) light).le
  have initial : Budget table (Vector.ofFn origin) := by
    intro x
    have atX : (Vector.ofFn origin).get x=origin x := Vector.getElem_ofFn x.isLt
    simpa only [atX,origin,List.length_nil,pow_zero,one_mul] using sized x
  have loop (xs : List _) (t : Vector (Hook _) _) (ok : Budget table t) : Budget table (xs.foldl (add par table) t) := by
    induction xs generalizing t with
    | nil => exact ok
    | cons x xs ih => exact ih _ (spend par table sized low half t ok x)
  have value := loop (List.finRange _) _ initial i
  have mag := (NativeSoftBodyHeavyMass.actual times sites i).1
  have npos : (assemble times sites).parents.rows.length≠0 := Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)
  apply (Nat.le_log2 npos).mpr
  exact (Nat.le_mul_of_pos_right _ mag).trans value

end UndirectedSSSP.NativeSoftBodyHeavyPaths
