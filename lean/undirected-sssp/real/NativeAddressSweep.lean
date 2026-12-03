import NativeOldRegistration

/-! Compile the least common old slots for a finite list of selected demands.
The sweep is a proof-side certificate algorithm. The row table used by the
physical solver registers all permitted pairs independently of the selection. -/

noncomputable section

namespace UndirectedSSSP.NativeAddressSweep

open scoped NNReal
open NativeRoles (Address Edges Table)
open NativeOldRegistration (Fibers Demand Rows capacity Installed)
open NativeCopiedRows (Copy)

variable {n m b c : Nat} {edges : Edges n m} {trees : Nat → MarkTree.Tree ℝ}
variable (F : Fibers n c trees) (ε : ℝ) (factor : ℝ≥0) (cache : Table n b)

def trial (e : Demand edges) (i j : Nat) : Bool :=
  NativeOldRegistration.test (e.fee ε factor cache) (F.old e.tail i) (F.old e.head j)

theorem trial_exact (shape : ∀ i, OrderedCuts.Hierarchy (trees i)) (e : Demand edges) (i j : Nat) :
    trial F ε factor cache e i j = true ↔ (e.row F ε factor cache).permits i j :=
  NativeOldRegistration.test_exact shape _ _ _

/-- The order compares integer row indices or physical potentials. Ties
between tails are harmless because every demand strictly advances its key. -/
def byTail {K : Type*} [LinearOrder K] (key : Address n → K) (es : List (Demand edges)) :=
  es.mergeSort fun e f => decide (key e.tail ≤ key f.tail)

theorem byTail_ordered {K : Type*} [LinearOrder K] (key : Address n → K) (es : List (Demand edges))
    (advances : ∀ e ∈ es, key e.tail < key e.head) :
    AddressRelaxation.Ordered (Demand.row F ε factor cache) (byTail key es) := by
  let cmp := fun (e f : Demand edges) => decide (key e.tail ≤ key f.tail)
  have sorted : (byTail key es).Pairwise (fun e f => key e.tail ≤ key f.tail) := by
    have trans (e f h : Demand edges) (a : cmp e f = true) (b : cmp f h = true) :
        cmp e h = true := decide_eq_true ((of_decide_eq_true a).trans (of_decide_eq_true b))
    have total (e f : Demand edges) : (cmp e f || cmp f e) = true := by
      simpa [cmp] using le_total (key e.tail) (key f.tail)
    exact (List.pairwise_mergeSort trans total es).imp (fun h => of_decide_eq_true h)
  have forward (e) (mem : e ∈ byTail key es) := advances e ((List.mergeSort_perm es cmp).mem_iff.mp mem)
  refine ⟨?_,fun e mem equal => (ne_of_lt (forward e mem)) (congrArg key equal)⟩
  apply sorted.imp_of_mem
  intro e f _ hf before equal
  exact (ne_of_lt (before.trans_lt (forward f hf))) (congrArg key equal)

def run (source : Address n) (es : List (Demand edges)) :=
  AddressRelaxation.sweep (Demand.row F ε factor cache) (trial F ε factor cache)
    (capacity F source) es (fun _ => 0)

/-- A successful sweep picks the source copy and installs every selected
numbered incidence or actual host batch. Failure certifies an incompatible
finite instance of the common-address problem. -/
theorem run_spec (shape : ∀ i, OrderedCuts.Hierarchy (trees i)) (container : Copy n c → Nat)
    (source : Address n) (es : List (Demand edges))
    (ordered : AddressRelaxation.Ordered (Demand.row F ε factor cache) es)
    (generated : ∀ e ∈ es, e.Generated factor cache) :
    match run F ε factor cache source es with
    | none => ¬ ∃ y, AddressRelaxation.Feasible (Demand.row F ε factor cache) (capacity F source) es y
    | some z =>
      (F.slot source (z source)).val = 0 ∧
      (∀ e ∈ es, Installed F container ε factor cache (fun v => F.slot v (z v)) e) ∧
      ∀ y, AddressRelaxation.Feasible (Demand.row F ε factor cache) (capacity F source) es y →
        ∀ v, z v ≤ y v := by
  have spec := AddressRelaxation.sweep_spec (cap := capacity F source) (trial_exact F ε factor cache shape) es ordered
  unfold run
  cases ran : AddressRelaxation.sweep (Demand.row F ε factor cache) (trial F ε factor cache)
    (capacity F source) es (fun _ => 0) with
  | none => rwa [ran] at spec
  | some z =>
    rw [ran] at spec
    obtain ⟨⟨bounded,pass⟩,least⟩ := spec
    refine ⟨?_,?_,least⟩
    · have zero : z source = 0 := Nat.eq_zero_of_le_zero (by simpa [capacity] using bounded source)
      simp [Fibers.slot,zero]
    · intro e mem
      exact NativeOldRegistration.installed_of_test F container ε factor cache _
        (fun _ => Nat.min_le_right ..) e (generated e mem)
        ((trial_exact F ε factor cache shape e _ _).mpr (pass e mem))

/-- Individual lifts of source words guarantee that the finite sweep
succeeds, even when a join has several tight predecessors. -/
theorem succeeds_of_lifts (shape : ∀ i, OrderedCuts.Hierarchy (trees i))
    (source : Address n) (es : List (Demand edges))
    (reachable : ∀ e ∈ es, Nonempty (Addresses.Word
      (Rows F ε factor cache (fun d => d ∈ es)) source e.tail))
    (lifted : ∀ {v} (w : Addresses.Word (Rows F ε factor cache (fun d => d ∈ es)) source v),
      ∃ a ≤ capacity F source v, Addresses.Lift 0 w a) :
    ∃ z, run F ε factor cache source es = some z := by
  obtain ⟨phi,bounded,passes⟩ := Addresses.simultaneous_reachable 0 (capacity F source) lifted
  have feasible : AddressRelaxation.Feasible (Demand.row F ε factor cache) (capacity F source) es phi :=
    ⟨bounded,fun e mem => passes _ ⟨e,mem,rfl⟩ (reachable e mem)⟩
  obtain ⟨z,done,_⟩ := AddressRelaxation.sweep_least (trial_exact F ε factor cache shape)
    (fun v => Nat.zero_le (phi v)) feasible
  exact ⟨z,done⟩

end UndirectedSSSP.NativeAddressSweep
