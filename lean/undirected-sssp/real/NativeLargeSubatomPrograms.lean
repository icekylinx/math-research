import NativeSubatomProgramCost

/-! The inner compilation pass on the actual large-recursion subatoms. Each
occupied root reads its own dense graph and launches its own base or ordinary
program. The comparison, arithmetic, Prim and union-find ledgers are summed
over the physical directory. -/
noncomputable section
namespace UndirectedSSSP.NativeLargeSubatomPrograms
open scoped NNReal
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeLargePivots (Stage)
open NativeLargeSubatoms (Node state directory)
open NativeLargeSubatomGraph (graph block connected)
open Accounting (bits T)
set_option quotPrecheck false
variable {n m j : Nat} {es : Edges n m} {conn : Connected (OriginalLocal.tagged es)} {s : Fin n}
variable (p : Stage es conn s j) (pos : ∀i,0<(es.get i).weight)
variable (out : NativeSmallBranchInput.Result (NativeAuxiliaryForest.input p pos))
local notation "V" => fun r => ((directory p pos out).data.get r).size
local notation "M" => fun r => (NativeLargeInternalRows.rows p pos out r).length

def root (r : Fin (4*n)) : Option (NativeSubatomProgram.Stage (V r) (M r)) :=
  match h : (state p pos out).trees.get r with
  | none => none
  | some _ =>
    let b := block p pos out h
    some (NativeSubatomProgram.compile (graph p pos out h) (connected p pos out h) ⟨0,b.positive⟩ j)

def catalog : Vector (Option (Σ v : Nat, Σ e : Nat, NativeSubatomProgram.Stage v e)) (4*n) :=
  Vector.ofFn (fun r => (root p pos out r).map (fun stage => ⟨V r,M r,stage⟩))

def operations (r : Fin (4*n)) : Nat :=
  match h : (state p pos out).trees.get r with
  | none => 0
  | some _ =>
    let b := block p pos out h
    NativeSubatomProgramCost.ops (graph p pos out h) (connected p pos out h) ⟨0,b.positive⟩ j

private theorem small {r : Fin (4*n)} {t : Node n m} (read : (state p pos out).trees.get r=some t) :
    bits (bits (V r+3))≤T n+8 := by
  let cap := NativeLargePivots.limit n
  have bound : V r≤4*cap := NativeLargeSubatomGraph.bounded p pos out read
  have exp : cap<2^(bits cap) := Nat.lt_log2_self
  have ub : V r+3<2^(bits cap+3) := by rw [Nat.pow_add]; omega
  have lg := (Nat.log2_lt (by omega : V r+3≠0)).mpr ub
  have lim : bits (V r+3)≤2*NativeBareRanks.jump n := by
    change (V r+3).log2+1≤2*(4+bits cap)
    omega
  exact (LocalCosts.bits_mono lim).trans (NativeBareRanks.fee_bound n)

theorem work : (∑r : Fin (4*n), operations p pos out r)≤6000*((8*m+4*n)+(4*n)*(T n+8+j+1)) := by
  let u := T n+8+j+1
  have one (r : Fin (4*n)) : operations p pos out r≤6000*(M r+(V r)*u) := by
    unfold operations
    split
    next => exact Nat.zero_le _
    next tree read =>
      apply (NativeSubatomProgramCost.per_graph ..).trans
      apply Nat.mul_le_mul_left
      apply Nat.add_le_add_left
      apply Nat.mul_le_mul_left
      have h := small p pos out read
      change bits (bits (V r+3))+j+1≤T n+8+j+1
      omega
  apply (Finset.sum_le_sum (fun r _ => one r)).trans
  rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.sum_mul,NativeLargeSubatoms.leaves]
  exact Nat.mul_le_mul_left 6000 (Nat.add_le_add_right ((NativeLargeInternalRows.total p pos out).trans (NativeLargeShellBank.size p pos out)) _)

end UndirectedSSSP.NativeLargeSubatomPrograms
