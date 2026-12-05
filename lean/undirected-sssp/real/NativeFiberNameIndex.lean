import NativeFiberJobs

/-! A two-level direct-address index maps an actual forest leaf back to
its live physical callback. It first buckets the emitted handles by
root, then by the DFS rank in that root. The table allocates one cell
per leaf across the supplied finite roots. -/

noncomputable section
namespace UndirectedSSSP.NativeFiberNameIndex
open MarkTree (Site)
open OrderedCuts (rank Location)
variable {A : Type*} {roots : Nat} {trees : Nat → MarkTree.Tree ℝ}

private def key (bound i : Nat) : Option (Fin bound) := if h : i<bound then some ⟨i,h⟩ else none

private theorem key_eq (bound i : Nat) (j : Fin bound) : key bound i=some j ↔ i=j.val := by
  by_cases hi : i<bound
  · simp [key,hi,Fin.ext_iff]
  · have diff : i≠j.val := fun eq => hi (eq ▸ j.isLt)
    simp [key,hi,diff]

def groups (roots : Nat) (position : A → Nat × Nat) (xs : List A) :=
  BusinessIndex.bucketed (fun a => key roots (position a).1) xs

def cells (trees : Nat → MarkTree.Tree ℝ) (roots : Nat) (position : A → Nat × Nat) (xs : List A) :
    Vector (Array (Option A)) roots :=
  let byRoot := groups roots position xs
  Vector.ofFn fun i : Fin roots =>
    let width := rank.lpack (trees i.val)
    let byRank := BusinessIndex.bucketed (fun a => key width (position a).2) (byRoot.get i)
    (byRank.map List.head?).toArray

def inverse (trees : Nat → MarkTree.Tree ℝ) (roots : Nat) (position : A → Nat × Nat) (xs : List A) :
    (i : Fin roots) → Site (trees i.val) → Option A :=
  let indexed := cells trees roots position xs
  fun i u => ((indexed.get i)[rank u]?).join

private theorem cell (trees : Nat → MarkTree.Tree ℝ) (roots : Nat) (position : A → Nat × Nat)
    (xs : List A) (i : Fin roots) :
    (cells trees roots position xs).get i =
      ((BusinessIndex.bucketed (fun a => key (rank.lpack (trees i.val)) (position a).2)
        ((groups roots position xs).get i)).map List.head?).toArray :=
  Vector.getElem_ofFn ..

theorem row_size (position : A → Nat × Nat) (xs : List A) (i : Fin roots) :
    ((cells trees roots position xs).get i).size=rank.lpack (trees i.val) := by
  rw [cell]
  exact Vector.size_toArray _

private theorem query (position : A → Nat × Nat) (xs : List A) (i : Fin roots) (u : Site (trees i.val)) :
    inverse trees roots position xs i u = (((BusinessIndex.bucketed
        (fun a => key (rank.lpack (trees i.val)) (position a).2) ((groups roots position xs).get i)).get
          ⟨rank u,OrderedCuts.rank_lt u⟩).head?) := by
  unfold inverse
  rw [cell]
  simp only [Vector.getElem?_toArray,Vector.getElem?_map]
  simp [OrderedCuts.rank_lt u]
  rfl

private theorem bucket (position : A → Nat × Nat) (xs : List A) (i : Fin roots) (u : Site (trees i.val)) (a : A) :
    a ∈ (BusinessIndex.bucketed (fun a => key (rank.lpack (trees i.val)) (position a).2)
      ((groups roots position xs).get i)).get ⟨rank u,OrderedCuts.rank_lt u⟩ ↔ a∈xs ∧ position a = (i.val,rank u) := by
  rw [BusinessIndex.bucketed_at,groups,BusinessIndex.bucketed_at]
  simp [key_eq,Prod.ext_iff,and_comm]

private theorem first {A : Type*} (xs : List A) (a : A) (contains : a∈xs) (unique : ∀ b∈xs, b=a) :
    xs.head?=some a := by
  cases xs with
  | nil => contradiction
  | cons x xs => simpa using unique x List.mem_cons_self

theorem finds (position : A → Nat × Nat) (xs : List A)
    (unique : ∀ a∈xs, ∀ b∈xs, position a=position b → a=b)
    (i : Fin roots) (u : Site (trees i.val)) (a : A) (member : a∈xs) (located : position a=(i.val,rank u)) :
    inverse trees roots position xs i u=some a := by
  rw [query]
  apply first _ _ ((bucket position xs i u a).mpr ⟨member,located⟩)
  intro b hb
  obtain ⟨listed,eq⟩ := (bucket position xs i u b).mp hb
  exact unique b listed a member (eq.trans located.symm)

theorem sound (position : A → Nat × Nat) (xs : List A) (i : Fin roots) (u : Site (trees i.val)) (a : A)
    (read : inverse trees roots position xs i u=some a) : a∈xs ∧ position a=(i.val,rank u) := by
  rw [query] at read
  apply (bucket position xs i u a).mp
  let xs' := (BusinessIndex.bucketed (fun a => key (rank.lpack (trees i.val)) (position a).2)
    ((groups roots position xs).get i)).get ⟨rank u,OrderedCuts.rank_lt u⟩
  change xs'.head?=some a at read
  change a∈xs'
  cases h : xs' with
  | nil => simp [h] at read
  | cons b bs =>
    rw [h] at read
    have eq : b=a := Option.some.inj read
    rw [←eq]
    exact List.mem_cons_self

end UndirectedSSSP.NativeFiberNameIndex
