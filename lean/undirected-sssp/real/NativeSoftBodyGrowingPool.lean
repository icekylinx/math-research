import NativeSoftBodyGrowingCallback

/-! A dependent body bank occupies one direct-address vector. Each enrolled
body retains its own local heaps, cursor, and deferred prices. The raw inbox
and writer carry are taken from the one shared physical state on activation. -/

noncomputable section
namespace UndirectedSSSP.NativeSoftBodyGrowingPool
open scoped NNReal
open NativeSoftBodyGrowingCallback (Resident)
open NativeSoftBodyGrowingInput (Held)
open NativeSoftBodyGrowingLocals (Locals)
open NativeSoftBodyFrontierTransaction (Carry Valid)
open NativeCappedAuxSweep (Context Action Log)
open NativeDonorBank (set read_set)
open IndexedPassiveRetirement (Addressing)
open ClosedPhysicalRoot (Book)

structure Stored (n b : Nat) where
  width : Nat
  resident : Resident n width b

structure Rows (n : Nat) (width : Fin b→Nat) where
  entries : Vector (Stored n b) b
  sized : ∀j,(entries.get j).width=width j

variable {width : Fin b→Nat}

def Rows.get (row : Rows n width) (j : Fin b) : Resident n (width j) b :=
  (row.sized j) ▸ (row.entries.get j).resident

def Rows.write (row : Rows n width) (j : Fin b) (r : Resident n (width j) b) : Rows n width :=
  let next := set row.entries j (⟨width j,r⟩ : Stored n b)
  ⟨next,fun k => by
    dsimp only [next]
    rw [read_set]
    by_cases eq : k=j
    · subst k;simp
    · simpa only [ite_eq_right eq] using row.sized k⟩

private theorem selectRow (x y : Stored n b) (h : x=y) (px : x.width=w) (py : y.width=w) :
    (px ▸ x.resident : Resident n w b)=(py ▸ y.resident : Resident n w b) := by subst y;rfl

theorem written (row : Rows n width) (j : Fin b) (r : Resident n (width j) b) :
    (row.write j r).get j=r := by
  apply selectRow ((row.write j r).entries.get j) ⟨width j,r⟩ _ ((row.write j r).sized j) rfl
  change (set row.entries j (⟨width j,r⟩ : Stored n b)).get j=_
  simp only [read_set,ite_true]

theorem unchanged (row : Rows n width) (j k : Fin b) (r : Resident n (width j) b) (apart : k≠j) :
    (row.write j r).get k=row.get k := by
  apply selectRow _ _ _ ((row.write j r).sized k) (row.sized k)
  change (set row.entries j (⟨width j,r⟩ : Stored n b)).get k=_
  simp only [read_set,ite_eq_right apart]

def Rows.ofFn (width : Fin b→Nat) (r : (j : Fin b)→Resident n (width j) b) : Rows n width :=
  let cells := Vector.ofFn (fun j => (⟨width j,r j⟩ : Stored n b))
  ⟨cells,fun j => congrArg Stored.width (Vector.getElem_ofFn j.isLt)⟩

theorem booted (r : (j : Fin b)→Resident n (width j) b) (j : Fin b) :
    (Rows.ofFn width r).get j=r j := by
  apply selectRow _ ⟨width j,r j⟩ _ ((Rows.ofFn width r).sized j) rfl
  exact Vector.getElem_ofFn j.isLt

structure Pool (n : Nat) (width : Fin b→Nat) where
  rows : Rows n width
  current : Carry n b
  lookups : Nat
  writes : Nat

def replace (r : Resident n m b) (carry : Carry n b) : Resident n m b :=
  let bank := r.state.bank
  let shared := {bank.shared with carry:=carry}
  {r with state:={r.state with bank:={bank with shared:=shared}}}

variable {T A : Type} [DecidableEq T] (addr : Addressing T n) (body : Fin n→Option (Fin b)) (home : Fin n→Nat) (degree : T→Nat)

structure Ready (book : Book A T) (pool : Pool n width) : Prop where
  observed : Valid addr body home degree book pool.current
  locals : ∀j, Locals (pool.rows.get j).state.bank
  held : ∀j, Held (pool.rows.get j).state.bank

def context (width : Fin b→Nat) : Context (Log A T g) (Pool n width) :=
  ⟨fun _ => True,fun seen pool => Ready addr body home degree seen.2 pool⟩

def active (pool : Pool n width) (j : Fin b) := replace (pool.rows.get j) pool.current

def store (pool : Pool n width) (j : Fin b) (r : Resident n (width j) b) : Pool n width :=
  ⟨pool.rows.write j r,r.state.bank.shared.carry,pool.lookups+1,pool.writes+1⟩

theorem shared (pool : Pool n width) (i j : Fin b) (r : Resident n (width j) b) :
    (active (store pool j r) i).state.bank.shared.carry=r.state.bank.shared.carry := rfl

def focus (j : Fin b) {start : Log A T g} {see : X→Log A T g} {ref : X}
    (op : Action (NativeSoftBodyGrowingCallback.context addr body home degree (width j)) start see ref) :
    Action (context addr body home degree width) start see ref where
  eval pool :=
    let answer := op.eval (active pool j)
    (answer.1,store pool j answer.2)
  prior := op.prior
  correct pool old allowed := by
    let r := active pool j
    let got := (op.eval r).2
    obtain ⟨same,good⟩ := op.correct r ⟨old.locals j,old.held j,old.observed⟩ allowed
    refine ⟨same,good.carry,?_,?_⟩
    · intro i
      change Locals ((pool.rows.write j got).get i).state.bank
      by_cases eq : i=j
      · subst i;rw [written];exact good.locals
      · rw [unchanged _ _ _ _ eq];exact old.locals i
    · intro i
      change Held ((pool.rows.write j got).get i).state.bank
      by_cases eq : i=j
      · subst i;rw [written];exact good.held
      · rw [unchanged _ _ _ _ eq];exact old.held i

def passive {start : Log A T g} {see : X→Log A T g} {ref : X}
    (op : Action (NativeSoftBodyCarryLeaf.context addr body home degree) start see ref) :
    Action (context addr body home degree width) start see ref where
  eval pool :=
    let answer := op.eval pool.current
    (answer.1,{pool with current:=answer.2,lookups:=pool.lookups+1})
  prior := op.prior
  correct pool old allowed :=
    let done_ := op.correct pool.current old.observed allowed
    ⟨done_.1,done_.2,old.locals,old.held⟩

end UndirectedSSSP.NativeSoftBodyGrowingPool
