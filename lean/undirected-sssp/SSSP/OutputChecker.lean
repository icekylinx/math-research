import SSSP.OriginalOutput

/-! A two-pass executable checker for the original-input SSSP output.
The input arrays have linear size, Fin edge indices are original IDs, and
each iteration reads a bounded number of vector entries. -/
namespace UndirectedSSSP.OutputChecker
open UndirectedSSSP.Hardening (Length)
open UndirectedSSSP.OriginalOutput

structure Arrays (n m : Nat) (D : Type u) where
  edges : Vector (Edge (Fin n) D) m
  labels : Vector (Option D) n
  parents : Vector (Option (Fin n × Fin m)) n
  ranks : Vector Nat n

variable {n m : Nat} {D : Type u}

def Arrays.graph (a : Arrays n m D) : Graph (Fin n) D (Fin m) := fun id => some (a.edges.get id)

def Arrays.output (a : Arrays n m D) : Output (Fin n) D (Fin m) :=
  ⟨a.labels.get, a.parents.get, a.ranks.get⟩

/-- Tail-recursive backward scan through the first k indices, with no
materialized index lists or per-element recursion over the input vectors. -/
def allPrefix (f : Fin n → Bool) : (k : Nat) → k ≤ n → Bool
  | 0, _ => true
  | k+1, hk => if f ⟨k, hk⟩ then allPrefix f k (by omega) else false

theorem allPrefix_true (f : Fin n → Bool) (k : Nat) (hk : k ≤ n) :
    allPrefix f k hk = true ↔ ∀ i : Fin n, i.val < k → f i = true := by
  induction k with
  | zero => simp [allPrefix]
  | succ k ih =>
    have lt : k < n := hk
    have smaller : k ≤ n := by omega
    let last : Fin n := ⟨k,lt⟩
    by_cases h : f last = true
    · have hlast : f ⟨k,lt⟩ = true := h
      simp only [allPrefix, hlast, if_true]
      rw [ih smaller]
      constructor
      · intro rest i hi
        by_cases eq : i.val = k
        · have same : i = last := Fin.ext eq
          exact same ▸ h
        · exact rest i (by omega)
      · intro every i hi
        exact every i (by omega)
    · have bad : f ⟨k,lt⟩ = false := Bool.eq_false_iff.mpr h
      simp only [allPrefix, bad, Bool.false_eq_true, if_false, false_iff]
      intro every
      exact h (every last (Nat.lt_succ_self _))

def prefixTests (f : Fin n → Bool) : (k : Nat) → k ≤ n → Nat
  | 0, _ => 0
  | k+1, hk => if f ⟨k,hk⟩ then 1 + prefixTests f k (by omega) else 1

theorem prefixTests_le (f : Fin n → Bool) (k : Nat) (hk : k ≤ n) :
    prefixTests f k hk ≤ k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    simp only [prefixTests]
    split
    · have lower := ih (by omega); omega
    · omega

variable [Length D] [DecidableEq D] [DecidableRel (fun (a b : D) => a ≤ b)]

def checkDirection (a : Arrays n m D) (u v : Fin n) (w : D) : Bool :=
  match a.labels.get u, a.labels.get v with
  | none, _ => true
  | some _, none => false
  | some p, some q => decide (q ≤ p+w)

def checkEdge (a : Arrays n m D) (id : Fin m) : Bool :=
  let e := a.edges.get id
  checkDirection a e.left e.right e.weight && checkDirection a e.right e.left e.weight

def checkVertex (a : Arrays n m D) (s v : Fin n) : Bool :=
  if v = s then decide (a.labels.get v = some 0 ∧ a.parents.get v = none)
  else match a.labels.get v, a.parents.get v with
  | none, none => true
  | some dv, some (p,id) =>
    let e := a.edges.get id
    match a.labels.get p with
    | none => false
    | some dp => decide (((e.left = p ∧ e.right = v) ∨ (e.left = v ∧ e.right = p)) ∧
        dv = dp+e.weight ∧ a.ranks.get p < a.ranks.get v)
  | _, _ => false

def check (a : Arrays n m D) (s : Fin n) : Bool :=
  allPrefix (checkVertex a s) n (Nat.le_refl _) &&
    allPrefix (checkEdge a) m (Nat.le_refl _)

/-- Instrumented count of tested original vertex/edge records. -/
def tests (a : Arrays n m D) (s : Fin n) : Nat :=
  prefixTests (checkVertex a s) n (Nat.le_refl _) +
    (if allPrefix (checkVertex a s) n (Nat.le_refl _)
     then prefixTests (checkEdge a) m (Nat.le_refl _) else 0)

theorem tests_le (a : Arrays n m D) (s : Fin n) : tests a s ≤ n+m := by
  have vert := prefixTests_le (checkVertex a s) n (Nat.le_refl _)
  have edge := prefixTests_le (checkEdge a) m (Nat.le_refl _)
  unfold tests
  split <;> omega

omit [DecidableEq D] in
private theorem direction_sound (a : Arrays n m D) (u v : Fin n) (w p : D)
    (ok : checkDirection a u v w = true) (hu : a.labels.get u = some p) :
    ∃ q, a.labels.get v = some q ∧ q ≤ p+w := by
  cases h : a.labels.get v with
  | none => simp [checkDirection, hu, h] at ok
  | some q => exact ⟨q, rfl, by simpa [checkDirection, hu, h] using ok⟩

/-- The boolean's result establishes the original graph certificate without
prior knowledge of any actual source distance. -/
theorem sound (a : Arrays n m D) (s : Fin n) (passed : check a s = true) :
    Valid a.graph s a.output := by
  obtain ⟨hv,he⟩ := Bool.and_eq_true_iff.mp passed
  have vertex (v : Fin n) : checkVertex a s v = true :=
    (allPrefix_true _ _ _).mp hv v v.isLt
  have edge (id : Fin m) : checkEdge a id = true :=
    (allPrefix_true _ _ _).mp he id id.isLt
  have source : a.labels.get s = some 0 ∧ a.parents.get s = none := by
    simpa [checkVertex] using vertex s
  refine ⟨source.1, source.2, ?_, ?_, ?_⟩
  · intro v empty
    change a.labels.get v = none at empty
    change a.parents.get v = none
    by_cases same : v = s
    · exact same ▸ source.2
    · cases hp : a.parents.get v with
      | none => rfl
      | some pair =>
        obtain ⟨p,id⟩ := pair
        have bad := vertex v
        simp [checkVertex, same, empty, hp] at bad
  · intro p id v w dp inc hp
    obtain ⟨e, found, hw, ends⟩ := inc
    change some (a.edges.get id) = some e at found
    have eq := Option.some.inj found
    subst e
    subst w
    have ⟨direct,back⟩ := Bool.and_eq_true_iff.mp (edge id)
    rcases ends with ⟨hl,hr⟩ | ⟨hl,hr⟩
    · subst p; subst v
      exact direction_sound a _ _ _ dp direct hp
    · subst p; subst v
      exact direction_sound a _ _ _ dp back hp
  · intro v dv diff hval
    change a.labels.get v = some dv at hval
    have ok := vertex v
    cases hpar : a.parents.get v with
    | none => simp [checkVertex, diff, hval, hpar] at ok
    | some pair =>
      obtain ⟨p,id⟩ := pair
      cases hpc : a.labels.get p with
      | none => simp [checkVertex, diff, hval, hpar, hpc] at ok
      | some dp =>
        simp only [checkVertex, if_neg diff, hval, hpar, hpc, decide_eq_true_eq] at ok
        refine ⟨p,id,dp,(a.edges.get id).weight,hpar,?_,hpc,ok.2.1,ok.2.2⟩
        exact ⟨a.edges.get id,rfl,rfl,ok.1⟩

/-- Conversely every valid mathematical certificate is accepted. -/
theorem complete (a : Arrays n m D) (s : Fin n) (valid : Valid a.graph s a.output) :
    check a s = true := by
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply (allPrefix_true _ _ _).mpr
    intro v _
    by_cases same : v = s
    · subst v
      have hs : a.labels.get s = some 0 ∧ a.parents.get s = none :=
        ⟨valid.sourceLabel, valid.sourceParent⟩
      simpa [checkVertex] using hs
    · cases hl : a.labels.get v with
      | none =>
        have hp : a.parents.get v = none := valid.unreachableParent hl
        simp [checkVertex, same, hl, hp]
      | some dv =>
        obtain ⟨u,id,du,w,hpar,inc,hu,hw,hr⟩ := valid.tree same hl
        obtain ⟨e,found,we,ends⟩ := inc
        change some (a.edges.get id) = some e at found
        have eq := Option.some.inj found
        subst e
        subst w
        change a.parents.get v = some (u,id) at hpar
        change a.labels.get u = some du at hu
        change a.ranks.get u < a.ranks.get v at hr
        simpa only [checkVertex, if_neg same, hl, hpar, hu, decide_eq_true_eq] using
          (show (((a.edges.get id).left = u ∧ (a.edges.get id).right = v) ∨
              ((a.edges.get id).left = v ∧ (a.edges.get id).right = u)) ∧
              dv = du+(a.edges.get id).weight ∧ a.ranks.get u < a.ranks.get v
            from ⟨ends,hw,hr⟩)
  · apply (allPrefix_true _ _ _).mpr
    intro id _
    let e := a.edges.get id
    have named : Incident a.graph id e.left e.weight e.right := ⟨e,rfl,rfl,Or.inl ⟨rfl,rfl⟩⟩
    have works {u v : Fin n} (inc : Incident a.graph id u e.weight v) :
        checkDirection a u v e.weight = true := by
      cases hu : a.labels.get u with
      | none => simp [checkDirection, hu]
      | some p =>
        obtain ⟨q,hq,ineq⟩ := valid.bellman inc hu
        change a.labels.get v = some q at hq
        simpa [checkDirection, hu, hq] using ineq
    exact Bool.and_eq_true_iff.mpr ⟨works named, works named.reverse⟩

theorem check_iff (a : Arrays n m D) (s : Fin n) :
    check a s = true ↔ Valid a.graph s a.output := ⟨sound a s, complete a s⟩

/-- A passing checker returns a tree walk of exact cost to every finite site. -/
theorem exact_when_true (a : Arrays n m D) (s v : Fin n) (d : D)
    (passed : check a s = true) (finite : a.labels.get v = some d) :
    IsDistance a.graph s v d ∧ Walk a.graph (UsesParent a.output) s v d :=
  ⟨(sound a s passed).exact finite, (sound a s passed).attained_by_parents finite⟩

end UndirectedSSSP.OutputChecker
