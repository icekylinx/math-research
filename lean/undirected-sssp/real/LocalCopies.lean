import LocalArms

/-! Constant native and adjacent addresses of the local hierarchy, with
original edge IDs registered on every emitted nonadministrative row. -/
namespace UndirectedSSSP.LocalCopies
open OriginalSSSP (Edges)
open LocalArms (Uses)
variable {n m : Nat}

inductive Phase | inward | outward deriving DecidableEq, Repr
structure Copy (n : Nat) where
  site : Fin n
  phase : Phase
  adjacent : Bool
  deriving DecidableEq, Repr

structure Mesh (n : Nat) where
  radius : Fin n → ℝ
  factor : ℝ
  component : Fin n → Fin n
  bottom : Fin n → ℝ
  level : Fin n → Nat
  nonnegative : ∀ x, 0 ≤ radius x
  one : 1 ≤ factor
  basePositive : ∀ x, 0 < bottom x
  lower : ∀ x, 0<radius x → bottom (component x)*factor^(level x) ≤ radius x
  upper : ∀ x, 0<radius x → radius x < bottom (component x)*factor^(level x+1)

def native (x : Fin n) (phase : Phase) : Copy n := ⟨x,phase,false⟩

def memory (g : Mesh n) (c : Copy n) : Nat :=
  if c.adjacent then
    match c.phase with
    | .inward => g.level c.site-1
    | .outward => g.level c.site+1
  else g.level c.site

def fits (g : Mesh n) (p : Phase) (x : Fin n) (t : Nat) : Prop :=
  match p with
  | .inward => t ≤ g.level x ∧ g.level x ≤ t+1
  | .outward => g.level x ≤ t ∧ t ≤ g.level x+1

instance (g : Mesh n) (p : Phase) (x : Fin n) (t : Nat) : Decidable (fits g p x t) := by
  cases p <;> unfold fits <;> infer_instance

def address (g : Mesh n) (p : Phase) (x : Fin n) (t : Nat) : Copy n :=
  ⟨x,p,decide (t≠g.level x)⟩

@[simp] theorem mem_native (g : Mesh n) (x : Fin n) (p : Phase) :
    memory g (native x p)=g.level x := rfl

theorem address_exact (g : Mesh n) {p x t} (h : fits g p x t) :
    memory g (address g p x t)=t := by
  by_cases eq : t=g.level x
  · simp [address,memory,eq]
  · cases p <;> simp [address,memory,eq] <;> simp [fits] at h <;> omega

def legal (g : Mesh n) (c : Copy n) : Prop :=
  c.adjacent=false ∨ (0<g.radius c.site ∧ (c.phase=.inward → 0<g.level c.site))

noncomputable instance (g : Mesh n) (c : Copy n) : Decidable (legal g c) :=
  inferInstanceAs (Decidable (_ ∨ _))

theorem native_legal (g : Mesh n) (x : Fin n) (p : Phase) : legal g (native x p) := .inl rfl

theorem address_legal (g : Mesh n) {p x t} (h : fits g p x t)
    (zero : g.radius x=0 → t=g.level x) : legal g (address g p x t) := by
  by_cases eq : t=g.level x
  · exact .inl (by simp [address,eq])
  · apply Or.inr
    constructor
    · exact lt_of_le_of_ne (g.nonnegative x) (fun z => eq (zero z.symm))
    · intro phase
      change p=.inward at phase
      subst p
      change t ≤ g.level x ∧ g.level x ≤ t+1 at h
      change 0<g.level x
      omega

/-- Near radial rows share the actual origin and have the prescribed
two-shell numerical ratio. An equality at the cutoff belongs to near. -/
def near (g : Mesh n) (x y : Fin n) : Prop :=
  0<g.radius x ∧ 0<g.radius y ∧ g.component x=g.component y ∧
    g.radius x≤g.factor^2*g.radius y ∧ g.radius y≤g.factor^2*g.radius x

noncomputable instance (g : Mesh n) (x y : Fin n) : Decidable (near g x y) :=
  inferInstanceAs (Decidable (_ ∧ _))

def merge (p : Phase) (a b : Nat) : Nat := match p with
  | .inward => min a b
  | .outward => max a b

noncomputable def nextMemory (g : Mesh n) (c : Copy n) (y : Fin n) : Nat :=
  if near g c.site y then merge c.phase (memory g c) (g.level y) else g.level y

def direction (g : Mesh n) (p : Phase) (x y : Fin n) : Prop :=
  near g x y ∨ match p with
  | .inward => g.radius y ≤ g.radius x
  | .outward => g.radius x ≤ g.radius y

noncomputable instance (g : Mesh n) (p : Phase) (x y : Fin n) : Decidable (direction g p x y) := by
  cases p <;> unfold direction <;> infer_instance

/-- The numerical test and four-state finite scatter define the rows. A
macro always lands at the native inward address. -/
noncomputable def advance (g : Mesh n) (macroRow : Bool) (c : Copy n) (y : Fin n) : Option (Copy n) :=
  if legal g c then
    if macroRow then some (native y .inward) else
      let t := nextMemory g c y
      if direction g c.phase c.site y ∧ fits g c.phase y t then some (address g c.phase y t) else none
  else none

def copies (x : Fin n) : List (Copy n) :=
  [native x .inward,⟨x,.inward,true⟩,native x .outward,⟨x,.outward,true⟩]

theorem copies_mem (x : Fin n) (c : Copy n) : c∈copies x ↔ c.site=x := by
  obtain ⟨z,p,b⟩ := c
  cases p <;> cases b <;> simp [copies,native]

structure Arc (n m : Nat) where
  tail : Copy n
  id : Option (Fin m)
  head : Copy n
  deriving DecidableEq, Repr

noncomputable def scatter (g : Mesh n) (mac : Fin m → Bool) (i : Fin m) (x y : Fin n) : List (Arc n m) :=
  (copies x).filterMap (fun c => (advance g (mac i) c y).map (fun d => ⟨c,some i,d⟩))

noncomputable def rows (es : Edges n m) (g : Mesh n) (mac : Fin m → Bool) : List (Arc n m) :=
  (List.finRange m).flatMap (fun i =>
    let e := es.get i
    scatter g mac i e.left e.right ++ scatter g mac i e.right e.left)

noncomputable def switches (g : Mesh n) : List (Arc n m) :=
  (List.finRange n).flatMap (fun x => (copies x).filterMap (fun c =>
    if c.phase=.inward ∧ legal g c then some ⟨c,none,native x .outward⟩ else none))

theorem scatter_mem (g : Mesh n) (mac : Fin m → Bool) (id : Fin m) (x y : Fin n) (c d : Copy n) :
    ⟨c,some id,d⟩ ∈ scatter g mac id x y ↔ c.site=x ∧ advance g (mac id) c y=some d := by
  constructor
  · intro h
    obtain ⟨z,p,e⟩ := List.mem_filterMap.mp h
    cases target : advance g (mac id) z y with
    | none => simp [target] at e
    | some a =>
      simp [target] at e
      obtain ⟨rfl,rfl⟩ := e
      exact ⟨(copies_mem _ _).mp p,target⟩
  · rintro ⟨atX,step⟩
    exact List.mem_filterMap.mpr ⟨c,(copies_mem _ _).mpr atX,by simp [step]⟩

theorem original_row {es : Edges n m} {g : Mesh n} {mac : Fin m → Bool} {id : Fin m}
    {c d : Copy n} {y : Fin n} (inc : Uses es c.site id y) (toHead : advance g (mac id) c y=some d) :
    ⟨c,some id,d⟩∈rows es g mac := by
  obtain ⟨e,look,_,orient⟩ := inc
  have eq : es.get id=e := Option.some.inj look
  subst e
  apply List.mem_flatMap.mpr
  refine ⟨id,FiniteMetric.member_range _,?_⟩
  apply List.mem_append.mpr
  rcases orient with ⟨a,b⟩ | ⟨a,b⟩
  · exact .inl ((scatter_mem _ _ _ _ _ _ _).mpr ⟨a.symm,b ▸ toHead⟩)
  · exact .inr ((scatter_mem _ _ _ _ _ _ _).mpr ⟨b.symm,a ▸ toHead⟩)

theorem switch_mem {g : Mesh n} (c : Copy n) (phase : c.phase=.inward) (allowed : legal g c) :
    (⟨c,none,native c.site .outward⟩ : Arc n m) ∈ switches g := by
  apply List.mem_flatMap.mpr
  refine ⟨c.site,FiniteMetric.member_range _,List.mem_filterMap.mpr ⟨c,(copies_mem _ _).mpr rfl,?_⟩⟩
  simp [phase,allowed]

theorem macro_native {g : Mesh n} (c : Copy n) (y : Fin n) (allowed : legal g c) :
    advance g true c y=some (native y .inward) := by simp [advance,allowed]

theorem scatter_size (g : Mesh n) (mac : Fin m → Bool) (id : Fin m) (x y : Fin n) :
    (scatter g mac id x y).length ≤ 4 := List.length_filterMap_le _ _

theorem rows_size (es : Edges n m) (g : Mesh n) (mac : Fin m → Bool) :
    (rows es g mac).length ≤ 8*m := by
  suffices every : ∀ ids : List (Fin m), (ids.flatMap (fun id =>
      scatter g mac id (es.get id).left (es.get id).right ++
      scatter g mac id (es.get id).right (es.get id).left)).length ≤ 8*ids.length by
    simpa [rows] using every (List.finRange m)
  intro ids
  induction ids with
  | nil => simp
  | cons i ids ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons]
    have fwd := scatter_size g mac i (es.get i).left (es.get i).right
    have rev := scatter_size g mac i (es.get i).right (es.get i).left
    omega

end UndirectedSSSP.LocalCopies
