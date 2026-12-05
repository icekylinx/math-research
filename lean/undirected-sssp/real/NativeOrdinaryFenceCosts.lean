import NativeOrdinaryWorldBanks
import NativeOrdinaryExteriorRowWork

/-! Initial packet fences consume at most twenty amortized units per packet
from the physical split banks of the final hierarchy. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryFenceCosts
open scoped BigOperators
open NativeSmallBranchInput (Input)
open NativeBranchPieces (Piece)
open NativeBranchPieceCalendars (Packet rows)
open NativeOrdinaryWorldBanks (Banks initial mounted divide scope)
open NativeSplitBankLedger (credit)
set_option quotPrecheck false
variable {n m h : Nat} (P : Input n m h)
local notation "extents" => NativeBranchPieceAccess.region P

def work (b : Banks P) (a : Piece P) :=
  let s := (b.read a).store
  s.work + credit 3 (NativeBranchPieceAccess.height P a) s.bank

theorem single (r : Packet P) (b : Banks P) :
    (∑ a, work P (divide P extents b r) a) ≤ (∑ a, work P b a) + 20 := by
  let after_ := divide P extents b r
  let a := r.1
  let old := (b.read a).store
  have paid : work P after_ a ≤ work P b a + 20 := by
    dsimp only [work, after_, divide, a]
    rw [NativeOrdinaryWorldBanks.written]
    exact NativeColdIntervals.paid old (scope P extents r)
  have rest : (∑ k ∈ Finset.univ.erase a, work P after_ k) =
      ∑ k ∈ Finset.univ.erase a, work P b k := by
    apply Finset.sum_congr rfl
    intro k selected
    dsimp only [work, after_, divide]
    rw [NativeOrdinaryWorldBanks.other _ _ _ _ (Ne.symm (Finset.mem_erase.mp selected).1)]
  have prev := Finset.sum_erase_add _ (work P b) (Finset.mem_univ a)
  have next := Finset.sum_erase_add _ (work P after_) (Finset.mem_univ a)
  change (∑ a, work P after_ a) ≤ _
  omega

theorem charged :
    (∑ a, work P (initial P) a) ≤ (∑ a, work P (mounted P) a) + 20*n := by
  have folder (rs : List (Packet P)) (b : Banks P) :
      (∑ a, work P (rs.foldl (divide P extents) b) a) ≤
        (∑ a, work P b a) + 20*rs.length := by
    induction rs generalizing b with
    | nil => simp
    | cons r rs ih =>
      have tail := ih (divide P extents b r)
      have head := single P r b
      simp only [List.foldl_cons, List.length_cons]
      omega
  have len (rs : List (Packet P)) :
      rs.length ≤ (rs.flatMap (fun r => r.2.sites)).length := by
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      simp only [List.length_cons, List.flatMap_cons, List.length_append]
      have nonempty : 0 < r.2.sites.length := by simp [NativeBranchWidthRuns.Run.sites]
      omega
  exact (folder _ _).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 20
    ((len (rows P)).trans (NativeOrdinaryExteriorRowWork.children P))) _)

end UndirectedSSSP.NativeOrdinaryFenceCosts
