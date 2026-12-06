import NativeMemoryCallbackVolume

/-! The installed source cache is linear in the real callback forest.
The direct role buckets contain exactly one word per wide-mode source,
while optional leaf cells also account for physical padding. -/

noncomputable section
set_option quotPrecheck false
namespace UndirectedSSSP.NativeMemorySourceVolume
open scoped NNReal BigOperators
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Bank)
open NativeGraftedClocks (Forest)
open NativeGraftedNames (Directory)
open NativeMemoryGraft (Fees Piece Output)
open NativeOldFibers (leaves)
open OrderedCuts (rank)

private theorem option_count {X A B : Type*} (xs : List X) (name : X → Option A) (value : X → A → B) :
    (xs.flatMap (fun x => (name x).toList.map (value x))).length=(xs.filterMap name).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : name x <;> simp [h,ih]

theorem emitted_count {N : Nat} (D : NativeMemoryJobs.Forest N) :
    (NativeOldFibers.emitted D.count (NativeMarkedFiberJobs.marks D.names)).length=
      (NativeGraftInventory.inventory D).length := by
  unfold NativeOldFibers.emitted NativeGraftInventory.inventory
  simp only [List.length_flatMap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  exact option_count (leaves (D.trees i)) (D.names i) _

variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : Prepared q (seed q limit) (back q limit)} {index : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} {b : Bank q limit p index ε} {f : Forest b} {d : Directory b f} {fees : Fees q ε}

theorem rows (out : Output f d fees) (eps : 0<ε) : out.sourceRows.length=32*q.addresses.size := by
  rw [out.sourceRows_eq,List.length_map]
  change (NativeOldFibers.emitted (out.forest eps).count
    (NativeMarkedFiberJobs.marks (out.forest eps).names)).length=_
  rw [emitted_count]
  have exactCount := (NativeGraftInventory.all_names out eps).length_eq
  simp only [List.length_map,List.length_finRange] at exactCount
  omega

theorem buckets (out : Output f d fees) (eps : 0<ε) :
    (∑ i : Fin (8*q.addresses.size),((NativeSourceRowBuckets.table out.sourceRows).get i).size)=
      32*q.addresses.size := by
  rw [NativeSourceRowBuckets.volume,rows out eps]

def cells (out : Output f d fees) : Nat :=
  ((List.range f.roots.size).map (fun i => (out.sourceCells[i]?.getD #[]).size)).sum

theorem cells_exact (out : Output f d fees) (eps : 0<ε) :
    cells out=NativeMemoryCallbackVolume.population (out.forest eps) := by
  unfold cells NativeMemoryCallbackVolume.population
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  let j : Fin f.roots.size := ⟨i,List.mem_range.mp hi⟩
  change ((out.roots.map Piece.sourceCells)[i]?.getD #[]).size=
    rank.lpack (NativeMemoryGraft.optTree out.roots[i]?)
  rw [Array.getElem?_map,out.get j]
  exact Piece.sourceCells_size _

theorem allocated (out : Output f d fees) (eps : 0<ε) : cells out≤324*q.addresses.size := by
  rw [cells_exact out eps]
  exact NativeMemoryCallbackVolume.forest out eps

def Piece.readWork (z : Piece fees b) : Nat :=
  let pass := NativeCallbackSourceCache.scan (NativeMemoryGraft.row fees z.book)
    (NativeGraftSourceDirectory.sources z.book) z.book.root.tree 0 []
  pass.visits+pass.sourceReads+pass.elementReads

theorem Piece.readWork_bound (z : Piece fees b) : Piece.readWork z≤4*z.sourceCells.size :=
  NativeCallbackSourceCache.work _ _ _ _

def readWork (out : Output f d fees) : Nat :=
  ((List.range f.roots.size).map (fun i => (out.roots[i]?.map Piece.readWork).getD 0)).sum

theorem readWork_bound (out : Output f d fees) (eps : 0<ε) : readWork out≤1296*q.addresses.size := by
  have each (i : Nat) (hi : i∈List.range f.roots.size) :
      (out.roots[i]?.map Piece.readWork).getD 0≤4*(out.sourceCells[i]?.getD #[]).size := by
    let j : Fin f.roots.size := ⟨i,List.mem_range.mp hi⟩
    change (out.roots[i]?.map Piece.readWork).getD 0≤4*((out.roots.map Piece.sourceCells)[i]?.getD #[]).size
    rw [Array.getElem?_map,out.get j]
    exact Piece.readWork_bound _
  have total := NativeGraftTreeVolume.sum_bound (List.range f.roots.size)
    (fun i => (out.roots[i]?.map Piece.readWork).getD 0)
    (fun i => (out.sourceCells[i]?.getD #[]).size) 4 each
  have bounded := allocated out eps
  change readWork out≤4*cells out at total
  omega

end UndirectedSSSP.NativeMemorySourceVolume
