import NativeLargeServiceLedger

/-! A zero gate in the materialized large shell contains a single copy.
The distortion base case handles this atom, and a loopless planning
input gives it no internal numbered rows. -/
noncomputable section
namespace UndirectedSSSP.NativeLargeZeroGate
open scoped NNReal
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeLargePivots (Stage)
open NativeLargeSubatoms (state Node)
open NativeLargeSubatomGraph (block)
open NativeLargeServiceCaps (gate)
open NativeWideBlocks (index decode)
set_option quotPrecheck false
variable {n m j : Nat} {es : Edges n m} {conn : Connected (OriginalLocal.tagged es)} {s : Fin n}
variable (p : Stage es conn s j) (pos : ∀i,0<(es.get i).weight)
variable (out : NativeSmallBranchInput.Result (NativeAuxiliaryForest.input p pos))
variable {r : Fin (4*n)} {t : Node n m} (stored : (state p pos out).trees.get r=some t)
variable (zero : gate p pos out stored=0)
local notation "B" => block p pos out stored

include zero in
theorem members {x y : Fin (4*n)} (hx : x∈t.leaves) (hy : y∈t.leaves) : x=y := by
  have path := NativeDefiningAtoms.connected t ((NativeLargeSubatoms.valid p pos out).joined _ _ stored) hx hy
  cases path with
  | nil => rfl
  | cons link _ =>
    obtain ⟨i,_,low⟩ := NativeLargeServiceCaps.treeEdge p pos out stored link
    rw [zero] at low
    exact False.elim ((not_lt_of_ge (WithTop.coe_le_coe.mpr zero_le)) low)

include zero in
theorem size : (B).size=1 := by
  have posSize := (B).positive
  by_contra wrong
  have two : 1<(B).size := by omega
  let a : Fin (B).size := ⟨0,posSize⟩
  let b : Fin (B).size := ⟨1,two⟩
  have eq := congrArg (B).index (members p pos out stored zero (NativeLargeServiceCaps.inside p pos out stored a)
    (NativeLargeServiceCaps.inside p pos out stored b))
  rw [NativeAtomBlock.Block.index_name,NativeAtomBlock.Block.index_name] at eq
  exact Nat.zero_ne_one (congrArg Fin.val eq)

include zero in
theorem mode : NativeLocalModes.mode (B).size j=.distortion := by
  rw [size p pos out stored zero]
  exact if_pos (show 1≤2^(16*(j+5)) from Nat.two_pow_pos _)

include zero in
theorem rows (apart : ∀i,(es.get i).left≠(es.get i).right) :
    NativeLargeInternalRows.rows p pos out r=[] := by
  cases eq : NativeLargeInternalRows.rows p pos out r with
  | nil => rfl
  | cons a more =>
    exfalso
    have inRows : a∈NativeLargeInternalRows.rows p pos out r := by simp [eq]
    obtain ⟨_,left,right⟩ := (NativeLargeInternalRows.resident p pos out stored a).mp inRows
    have same := congrArg decode (members p pos out stored zero left right)
    simp only [NativeWideBlocks.decode_index] at same
    obtain ⟨i,_,used,_⟩ := NativeLargeInternalRows.row p pos out stored inRows
    obtain ⟨_,atId,_,ends⟩ := used
    obtain rfl := Option.some.inj atId
    have sites := congrArg LocalCopies.Copy.site same
    rcases ends with ⟨l,h⟩|⟨l,h⟩
    · exact apart i (l.trans (sites.trans h.symm))
    · exact apart i (l.trans (sites.symm.trans h.symm))

end UndirectedSSSP.NativeLargeZeroGate
