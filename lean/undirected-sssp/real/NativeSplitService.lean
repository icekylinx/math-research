import NativeSplitCorrect

/-! An initialized base tape supports any interleaving of raw decreases,
queries and cuts. A dense bit per cut position prevents a repeated request
from spending its logarithmic credit twice. The initialization supplies
all state invariants; no external operation history is required. -/

noncomputable section
namespace UndirectedSSSP.NativeSplitService

open scoped BigOperators
open NativeSplitRegisters (Price put)
open NativeSplitBase (Tape Output)
open NativeSplitCorrect (Safe)
open NativeSplitPotential (potential)
open NativeSplitLayout (Inside Segment)

structure Pool (h : Nat) where
  tape : Tape h
  visited : Vector Bool (2^h)
  valid : Safe tape

def initial (h : Nat) (prices : Vector Price (2^h)) : Pool h :=
  ⟨NativeSplitBase.initial h prices,Vector.replicate (2^h) false,NativeSplitCorrect.first_state h prices⟩

def lower (p : Pool h) (i : Fin (2^h)) (price : ℝ) : Pool h :=
  ⟨NativeSplitBase.decrease p.tape i price,p.visited,NativeSplitCorrect.decreased p.tape p.valid i price⟩

def find (p : Pool h) (i : Fin (2^h)) := NativeSplitBase.lookup p.tape i

theorem query (p : Pool h) (i : Fin (2^h)) :
    let got := find p i
    ∃lo hi,Segment p.tape lo hi ∧ Inside lo.val hi i ∧ Inside lo.val hi got.1 ∧
      p.tape.cells.regs.price.get got.1=got.2 ∧
      (∀x,Inside lo.val hi x → got.2≤p.tape.cells.regs.price.get x) := by
  obtain ⟨lo,hi,seg,inside⟩ := p.valid.1 i
  have win := NativeSplitRegisters.minimum p.tape.cells.regs p.valid.2 i
  have group := (seg.find i inside).1
  exact ⟨lo,hi,seg,inside,(NativeSplitLayout.group_iff p.valid.1 seg _).mp (win.1.trans group),win.2.1,
    fun x hit => win.2.2 _ (((seg.find x hit).1).trans group.symm)⟩

structure Run (X : Type*) where
  state : X
  work : Nat

def cut (p : Pool h) (i : Fin (2^h)) : Run (Pool h) :=
  if p.visited.get i then ⟨p,1⟩ else
    let out := NativeSplitBase.split p.tape i
    ⟨⟨out.state,put p.visited i true,NativeSplitCorrect.split_valid p.tape p.valid i⟩,1+out.probes+out.repainted⟩

def free (p : Vector Bool n) := ∑ i : Fin n,if p.get i then 0 else (1:Nat)
def credit (p : Pool h) := potential p.tape.cells+free p.visited*(10+32*h)

theorem vacant (v : Vector Bool n) (i : Fin n) (first : v.get i=false) :
    free (put v i true)+1=free v := by
  have old := Finset.sum_erase_add (Finset.univ : Finset (Fin n)) (fun x => if v.get x then (0:Nat) else 1) (Finset.mem_univ i)
  have fresh := Finset.sum_erase_add (Finset.univ : Finset (Fin n)) (fun x => if (put v i true).get x then (0:Nat) else 1)
    (Finset.mem_univ i)
  have total := Finset.sum_congr (s₁:=Finset.univ.erase i) (s₂:=Finset.univ.erase i) rfl
    (f:=fun x => if (put v i true).get x then (0:Nat) else 1) (g:=fun x => if v.get x then (0:Nat) else 1)
    (fun x m => by have diff := Ne.symm (Finset.mem_erase.mp m).1;simp [diff])
  unfold free
  rw [←old,←fresh,total]
  simp [first]

theorem cut_paid (p : Pool h) (i : Fin (2^h)) :
    (cut p i).work+credit (cut p i).state≤1+credit p := by
  cases used : p.visited.get i with
  | true => simp [cut,used]
  | false =>
    have paid := NativeSplitPotential.split_paid p.tape p.valid.1 i
    have spent := vacant p.visited i used
    simp only [cut,used,Bool.false_eq_true,↓reduceIte,credit]
    have cost := congrArg (fun n : Nat => n*(10+32*h)) spent
    rw [Nat.add_mul,Nat.one_mul] at cost
    omega

theorem lower_credit (p : Pool h) (i : Fin (2^h)) (v : ℝ) : credit (lower p i v)=credit p := rfl

theorem initial_credit (h : Nat) (values : Vector Price (2^h)) :
    credit (initial h values)=2^h*(10+33*h) := by
  have free_ : free (Vector.replicate (2^h) false)=2^h := by
    unfold free
    simp only [show ∀i : Fin (2^h),(Vector.replicate (2^h) false).get i=false from fun i => Vector.getElem_replicate i.isLt,
      Bool.false_eq_true,↓reduceIte,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    rfl
  change potential (NativeSplitBase.initial h values).cells+free (Vector.replicate (2^h) false)*(10+32*h)=_
  rw [NativeSplitPotential.start,free_]
  ring

inductive Command (h : Nat) where
  | divide (at_ : Fin (2^h))
  | decrease (at_ : Fin (2^h)) (value : ℝ)
  | minimum (at_ : Fin (2^h))

structure Stream (h : Nat) where
  state : Pool h
  results : List (Fin (2^h)×Price)
  work : Nat

def run (p : Pool h) : List (Command h) → Stream h
  | [] => ⟨p,[],0⟩
  | .divide i::rest =>
    let now := cut p i
    let tail := run now.state rest
    {tail with work:=now.work+tail.work}
  | .decrease i v::rest =>
    let tail := run (lower p i v) rest
    {tail with work:=1+tail.work}
  | .minimum i::rest =>
    let result := find p i
    let tail := run p rest
    {tail with work:=1+tail.work,results:=result::tail.results}

theorem run_paid (p : Pool h) (commands : List (Command h)) :
    (run p commands).work+credit (run p commands).state≤commands.length+credit p := by
  induction commands generalizing p with
  | nil => simp [run]
  | cons head tail ih =>
    cases head with
    | divide i =>
      have cost := cut_paid p i
      have next := ih (cut p i).state
      simp only [run,List.length_cons];omega
    | decrease i v =>
      have next := ih (lower p i v)
      rw [lower_credit] at next
      simp only [run,List.length_cons];omega
    | minimum i =>
      have next := ih p
      simp only [run,List.length_cons];omega

theorem total (h : Nat) (prices : Vector Price (2^h)) (commands : List (Command h)) :
    (run (initial h prices) commands).work≤commands.length+2^h*(10+33*h) := by
  have cost := run_paid (initial h prices) commands
  rw [initial_credit] at cost
  omega

end UndirectedSSSP.NativeSplitService
