import NativeSubatomProgram

/-! Charge the measured Prim, merge-sort, union-find, product, pruning and
shell passes used to construct the local programs. Sum the operations over the
actual directories, including empty slots, using their exact vertex and row
volumes. -/
noncomputable section
namespace UndirectedSSSP.NativeSubatomProgramCost
open scoped NNReal
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open Accounting (bits T)
open NativeSubatomProgram (base baseEvents rows q)
variable {v e : Nat} (es : Edges v e) (conn : Connected (OriginalLocal.tagged es)) (s : Fin v) (j : Nat)

def baseOps := NativeTwoPass.measured es + (NativeLocalBase.order es).2 + (base es).reads

def ordinaryOps :=
  let graph := OriginalLocal.tagged es
  let t := NativeLocalGatePass.tree es conn s
  let input := q es conn s j
  NativeTwoPass.work graph conn +
    NativeTwoPass.work (NativeLocalFastOwners.quotient es conn s) (NativeLocalFastOwners.connected es conn s) +
    NativeLocalMacroIndex.additions es conn s + (NativeLocalMacroIndex.order es conn s).2 +
    NativePlanningDepths.additions t.tree + v*j + 4*e +
    NativeLocalStateBank.shellWork input + (NativeDistortedBank.rows es conn s j).length +
    NativeSubatomRadialGuard.work input + e

def ops := if NativeLocalModes.mode v j=.recursive then ordinaryOps es conn s j else baseOps es

private theorem fourth (v : Nat) : Accounting.L v≤bits (bits (v+3)) := by
  have a := Accounting.bits_le (Accounting.iter_pos 3 v)
  have b := Accounting.bits_le (Accounting.iter_pos 2 v)
  exact (a.trans b).trans (LocalCosts.bits_mono (LocalCosts.bits_mono (show v+2≤v+3 by omega)))

theorem per_graph : ops es conn s j ≤ 6000*(e+v*(bits (bits (v+3))+j+1)) := by
  let k := bits (bits (v+3))
  have vpos : 0<v := Nat.zero_lt_of_lt s.isLt
  have swap : bits (NativeTwoPass.budget v)≤k := LocalCosts.bits_mono (LocalCosts.bits_mono (by omega))
  have plus : (v+3)*k≤4*(v*k) := by
    rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have fourth_ := fourth v
  change Accounting.L v≤k at fourth_
  unfold ops
  split
  next rec =>
    have tree := NativeTwoPass.charged (OriginalLocal.tagged es) conn
    have owners := NativeLocalFastOwners.work es conn s
    have products := NativeLocalMacroIndex.scale_all es conn s
    have sort := NativeLocalMacroIndex.sort_work es conn s
    have sums := NativePlanningDetours.setup es conn s j
    have shell := NativeDistortedBank.work es conn s j
    have size := NativeDistortedBank.size es conn s j
    have front : (v+2)*bits (NativeTwoPass.budget v)≤4*(v*k) :=
      (Nat.mul_le_mul (by omega : v+2≤v+3) swap).trans plus
    have sh := Nat.mul_le_mul_left (4*v) (Nat.add_le_add_right
      (Nat.add_le_add_left (Nat.mul_le_mul_left 4 swap) 3) j)
    change NativeTwoPass.work (OriginalLocal.tagged es) conn≤500*(e+(v+2)*bits (NativeTwoPass.budget v)) at tree
    change NativeLocalStateBank.shellWork (q es conn s j)≤_ at shell
    have hi : 4*v*(3+4*bits (bits (v+2))+j)≤12*v+16*(v*k)+4*(v*j) := by
      exact sh.trans_eq (by ring)
    have guard := NativeSubatomRadialGuard.cost (q es conn s j)
    change NativeSubatomRadialGuard.work (q es conn s j)≤v*(NativeLocalFastStage.exponent v+j)+2*e at guard
    have wid := Nat.mul_le_mul_left v (Nat.add_le_add_right (NativeLocalFastStage.exponent_le v) j)
    have cap : v*(3+4*bits (bits (v+2))+j)≤3*v+4*(v*k)+v*j := by
      exact (Nat.mul_le_mul_left v (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 4 swap) 3) j)).trans_eq (by ring)
    unfold ordinaryOps
    change _≤6000*(e+v*(k+j+1))
    simp only [Nat.mul_add,Nat.mul_one] at sums ⊢
    omega
  next small =>
    have prim := NativeTwoPass.measured_le es
    have sorted := NativeLocalModes.base_comparisons es j small
    have parents := NativeMergeObserver.linear_queries (baseEvents es)
    have count : (baseEvents es).length≤v := by
      rw [baseEvents,List.length_map,(NativeLocalBase.perm es).length_eq,List.length_map]
      exact NativeLocalBase.size _
    change (base es).reads≤_ at parents
    have w : bits (NativeTwoPass.budget (v+1))=k := rfl
    rw [w] at prim
    have links := Nat.mul_le_mul_left v fourth_
    change _≤6000*(e+v*(k+j+1))
    unfold baseOps
    have sBound : v*(1024+16*(j+5))=1104*v+16*(v*j) := by ring
    rw [sBound] at sorted
    simp only [Nat.mul_add,Nat.mul_one] at parents ⊢
    omega

end UndirectedSSSP.NativeSubatomProgramCost
