import NativeSplitBankLedger

/-! Execute an arbitrary stream on three levels of blocked split--findmin.
The logarithm only multiplies the initialized physical population. Each
raw decrease, range query, or requested cut contributes an absolute
constant to the amortized bound, including redundant cut requests. -/

noncomputable section
namespace UndirectedSSSP.NativeSplitRuns

open NativeSplitRegisters (Price)
open NativeSplitBlocks (Index)
open NativeSplitBank (Bank Winner fill query cut lower queryLimit)
open NativeSplitBankLedger (credit)

inductive Command (h : Nat) where
  | divide (at_ : Index h)
  | decrease (at_ : Index h) (value : ℝ)
  | minimum (first last : Index h)

structure Stream (k h : Nat) where
  state : Bank k h
  results : List (Winner h)
  work : Nat

def run (k h : Nat) (p : Bank k h) : List (Command h) → Stream k h
  | [] => ⟨p,[],0⟩
  | .divide i::rest =>
    let now := cut k h p i
    let tail := run k h now.state rest
    {tail with work:=now.work+tail.work}
  | .decrease i v::rest =>
    let now := lower k h p i v
    let tail := run k h now.state rest
    {tail with work:=now.work+tail.work}
  | .minimum a z::rest =>
    let now := query k h p a z
    let tail := run k h p rest
    {tail with work:=now.work+tail.work,results:=now.state::tail.results}

def rate (k : Nat) := max (1+3*k) (queryLimit k)

theorem paid (k h : Nat) (p : Bank k h) (commands : List (Command h)) :
    (run k h p commands).work+credit k h (run k h p commands).state≤rate k*commands.length+credit k h p := by
  have cuts : 1+3*k≤rate k := le_max_left ..
  have queries : queryLimit k≤rate k := le_max_right ..
  induction commands generalizing p with
  | nil => simp [run]
  | cons cmd tail ih =>
    cases cmd with
    | divide i =>
      have step := NativeSplitBankLedger.cut_paid k h p i
      have later := ih (cut k h p i).state
      simp only [run,List.length_cons,Nat.mul_succ];omega
    | decrease i v =>
      have unchanged := NativeSplitBankLedger.lower_credit k h p i v
      have cost := NativeSplitBank.lower_work k h p i v
      have later := ih (lower k h p i v).state
      rw [unchanged] at later
      simp only [run,List.length_cons,Nat.mul_succ];omega
    | minimum a z =>
      have now := NativeSplitBank.query_work k h p a z
      have later := ih p
      simp only [run,List.length_cons,Nat.mul_succ];omega

theorem population (k h : Nat) (data : Vector Price (2^h)) (commands : List (Command h)) :
    (run k h (fill k h data).bank commands).work≤
      rate k*commands.length+2^h*(43*k+10+33*NativeSplitBlocks.depth k h) := by
  have actual := paid k h (fill k h data).bank commands
  rw [NativeSplitBankLedger.stored] at actual
  have bound := NativeSplitBankLedger.budget_bound k h
  omega

def padded (v : Vector Price n) : Vector Price (2^(Accounting.bits n)) :=
  Vector.ofFn fun i => if original : i.val<n then v.get ⟨i.val,original⟩ else ⊤

def handle (i : Fin n) : Index (Accounting.bits n) := ⟨i.val,i.isLt.trans Nat.lt_log2_self⟩

theorem input_price (v : Vector Price n) (i : Fin n) : (padded v).get (handle i)=v.get i := by
  change (padded v)[(handle i).val]=_
  simp [padded,handle,i.isLt]

/-- Arbitrary input lengths use fewer than twice as many padded handles
for each nonempty array. The actual schedule may read any current range. -/
theorem fourth (v : Vector Price n) (positive : 0<n) (commands : List (Command (Accounting.bits n))) :
    let h := Accounting.bits n
    (run 3 h (fill 3 h (padded v)).bank commands).work≤79*commands.length+344*(n*Accounting.L n) := by
  let h := Accounting.bits n
  have pow_ : 2^h≤2*n := by
    change 2^(n.log2+1)≤2*n
    rw [Nat.pow_succ,Nat.mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.log2_self_le positive.ne')
  have log_ : NativeSplitBlocks.depth 3 h≤Accounting.L n :=
    (NativeSplitBlocks.depth_bound 3 h).trans
      (NativeSplitBlocks.descend_mono 3 (LocalCosts.bits_mono (Nat.le_add_right n 2)))
  have unit : 1≤Accounting.L n := Accounting.iter_pos 4 n
  have factor : 43*3+10+33*NativeSplitBlocks.depth 3 h≤172*Accounting.L n := by omega
  have bound := Nat.mul_le_mul pow_ factor
  have worked := population 3 h (padded v) commands
  change (run 3 h (fill 3 h (padded v)).bank commands).work≤_
  change _≤79*commands.length+_ at worked
  calc
    _ ≤ _ := worked
    _ ≤ 79*commands.length+(2*n)*(172*Accounting.L n) := Nat.add_le_add_left bound _
    _ = _ := by ring

end UndirectedSSSP.NativeSplitRuns
