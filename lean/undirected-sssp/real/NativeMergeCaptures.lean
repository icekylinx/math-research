import NativeBucketReceipts

/-! Retain the actual current tree pointers when a component query fires.
The same two finds drive both the ordinary report and these pointers;
capturing a child never traverses or copies its leaf roster. -/
namespace UndirectedSSSP.NativeMergeCaptures
open NativeMergeHierarchy (State Tree Valid)
open NativeMergeObserver (Event Inspection inspect Report)
variable {n : Nat} {I Q : Type*}

structure Receipt (n : Nat) (I Q : Type*) where
  report : Report n Q
  leftTree : Option (Tree n I Nat)
  rightTree : Option (Tree n I Nat)

def pack (s : State n I Nat) (one : Inspection n I Nat) (id : Q) : Receipt n I Q :=
  ⟨⟨id,one.left,one.right⟩,s.trees.get one.left,s.trees.get one.right⟩

structure Result (n : Nat) (I Q : Type*) where
  state : State n I Nat
  receipts : List (Receipt n I Q)
  reads : Nat

def run (s : State n I Nat) : List (Event n I Nat Q) → Result n I Q
  | [] => ⟨s,[],0⟩
  | .link e::rest =>
    let one := NativeMergeHierarchy.measuredStep s e
    let tail := run one.1 rest
    ⟨tail.state,tail.receipts,one.2+tail.reads⟩
  | .inspect id x y::rest =>
    let one := inspect s x y
    let answer := pack s one id
    let tail := run one.state rest
    ⟨tail.state,answer::tail.receipts,one.reads+tail.reads⟩

def erase (r : Result n I Q) : NativeMergeObserver.Result n I Nat Q :=
  ⟨r.state,r.receipts.map Receipt.report,r.reads⟩

theorem simulation (s : State n I Nat) (es : List (Event n I Nat Q)) :
    erase (run s es)=NativeMergeObserver.run s es := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | link e =>
      have eq := ih (NativeMergeHierarchy.measuredStep s e).1
      cases out : run (NativeMergeHierarchy.measuredStep s e).1 es
      rw [out] at eq
      simp only [erase] at eq
      simp only [run,erase,NativeMergeObserver.run,out,←eq]
    | inspect id x y =>
      have eq := ih (inspect s x y).state
      cases out : run (inspect s x y).state es
      rw [out] at eq
      simp only [erase] at eq
      simp only [run,erase,NativeMergeObserver.run,out,←eq,List.map_cons,pack]

theorem parent_reads (es : List (Event n I Nat Q)) :
    (run (NativeMergeHierarchy.initial n) es).reads≤16*es.length+n*(Accounting.L n+3) := by
  have exact := congrArg NativeMergeObserver.Result.reads (simulation (NativeMergeHierarchy.initial n) es)
  dsimp only [erase] at exact
  rw [exact]
  exact NativeMergeObserver.linear_queries es

theorem owns (s : State n I Nat) (good : Valid s) (id : Q) (x y : Fin n) :
    ∃ l r,(pack s (inspect s x y) id).leftTree=some l ∧
      (pack s (inspect s x y) id).rightTree=some r ∧ x∈l.leaves ∧ y∈r.leaves := by
  obtain ⟨l,readL,inL⟩ := NativeMergeHierarchy.query_owns s good x
  obtain ⟨r,readR,inR⟩ := NativeMergeHierarchy.query_owns s good y
  refine ⟨l,r,readL,?_,inL,inR⟩
  change s.trees.get (inspect s x y).right=some r
  rw [NativeBucketReceipts.inspect_right]
  exact readR

theorem members (s : State n I Nat) (good : Valid s) (id : Q) (x y z : Fin n)
    (t : Tree n I Nat) (read : (pack s (inspect s x y) id).leftTree=some t) :
    z∈t.leaves ↔ (inspect s x z).left=(inspect s x z).right := by
  rw [NativeBucketReceipts.inspect_left,NativeBucketReceipts.inspect_right,eq_comm]
  exact NativeMergeHierarchy.query_member s good x t read z

theorem append (s : State n I Nat) (a b : List (Event n I Nat Q)) :
    run s (a++b)=
      let first := run s a
      let last := run first.state b
      ⟨last.state,first.receipts++last.receipts,first.reads+last.reads⟩ := by
  induction a generalizing s with
  | nil => simp [run]
  | cons op rest ih => cases op <;> simp [run,ih,Nat.add_assoc]

theorem receipt_at (s : State n I Nat) (before after : List (Event n I Nat Q)) (id : Q) (x y : Fin n) :
    let old := run s before
    (run s (before++Event.inspect id x y::after)).receipts[old.receipts.length]?=
      some (pack old.state (inspect old.state x y) id) := by
  rw [append]
  simp only [run]
  simp

end UndirectedSSSP.NativeMergeCaptures
