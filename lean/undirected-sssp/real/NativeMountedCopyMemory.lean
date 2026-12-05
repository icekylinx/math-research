import NativeMountedCopyRecords
import NativeMemoryGraft
import NativeOldSourceCache

/-! Feed the copy-refined forest to the actual two memory placements.
Real leaves retain their original wide source and physical preorder;
unused rounding leaves receive the established end sentinel. -/
noncomputable section
namespace UndirectedSSSP.NativeMountedCopyMemory
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Bank)
open NativeGraftedClocks (Root Forest)
open NativeMemoryGraft (Fees sourceCount)
open NativeCappedForest (ClockTree)
open NativeWideDefining (Vertex role)
open MarkTree (Site)
open OrderedCuts (rank Location)
set_option quotPrecheck false
set_option maxHeartbeats 1000000
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : Prepared q (seed q limit) (back q limit)} {index : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} {bank : Bank q limit p index ε}

structure Piece (q : mask.Quotient) where
  tree : ClockTree
  ports : Array (Option (Vertex q × Fin 4))
  size : ports.size=rank.lpack tree
  shape : OrderedCuts.Hierarchy tree
  good : CompleteNativeGrid.PositiveWidths tree

def cells (r : Root bank) (fees : Fees q ε) (t : NativeOrdinaryGraftedMetric.Tape r) :=
  (NativeColdLeaves.emit (NativeMountedCopyFibers.tree fees t) (NativeMountedCopyFibers.named fees t) []).toArray

theorem read (r : Root bank) (fees : Fees q ε) (t : NativeOrdinaryGraftedMetric.Tape r) (u : Site (NativeMountedCopyFibers.tree fees t)) :
    (cells r fees t)[rank u]?=some (NativeMountedCopyFibers.named fees t u) := by
  simp only [cells,NativeColdLeaves.emitted,List.append_nil,List.getElem?_toArray]
  rw [List.getElem?_eq_getElem (by rw [NativeColdLeaves.size];exact OrderedCuts.rank_lt u),NativeColdLeaves.reads]

def piece (r : Root bank) (fees : Fees q ε) (eps : 0<ε) (actual : r.raw∈NativeBufferedForest.run q limit)
    (t : NativeOrdinaryGraftedMetric.Tape r) : Piece q where
  tree := NativeMountedCopyFibers.tree fees t
  ports := cells r fees t
  size := by simp [cells,NativeColdLeaves.emitted,NativeColdLeaves.size]
  shape := NativeMountedCopyFibers.hierarchy fees t
  good := NativeMountedCopyFibers.widths fees t eps actual

def Piece.mark (p : Piece q) (key : Nat) := p.ports[key]?.join
def empty (q : mask.Quotient) : Piece q :=
  ⟨.vertex false,#[none],rfl,trivial,trivial⟩

variable (fees : Fees q ε) (f : Forest bank) (eps : 0<ε)

def pieces : Vector (Piece q) f.roots.size :=
  let tapes := NativeMountedExteriorInstall.install f eps
  Vector.ofFn fun i => piece f.roots[i] fees eps (f.member i) (tapes f.roots[i])

def atRoot (data : Vector (Piece q) count) (i : Nat) := data.toArray[i]?.getD (empty q)

def sourceId (port : Option (Vertex q × Fin 4)) : Fin (sourceCount q+1) :=
  (port.map (fun d => (NativeShadowGroups.embed q d.1).castSucc)).getD (Fin.last (sourceCount q))

def buildFrom (data : Vector (Piece q) count) (limit : Nat) (ε : ℝ≥0) : NativeMemoryJobs.Forest q.addresses.size :=
  let roots := atRoot data
  let trees := fun i => (roots i).tree
  let names : NativeMarkedFiberJobs.Anchors q.addresses.size trees := fun i u => ((roots i).mark (rank u)).map (fun d => role q d.1)
  let fallback : Location trees := ⟨0,NativeGraftedNames.first _⟩
  let site := fun i k => sourceId ((roots i).mark k)
  let original := fun loc : Location trees => site loc.tree (rank loc.site)
  { count := count
    trees := trees
    names := names
    fallback := fallback
    shapes := fun i => (roots i.val).shape
    positive := fun i => (roots i.val).good
    sourceLimit := limit
    sourceFactor := ε
    sourceCount := sourceCount q
    source := fun i u => site i (rank u)
    sourceOrdinal := site
    sourceNumbered := fun _ _ => rfl
    sourceCopies := NativeOldSourceCache.reader count names fallback original
    sourceCopied := NativeOldSourceCache.actual count names fallback original
    preorder := NativeMemoryGraft.physicalOrder q limit
    complete := NativeMemoryGraft.physicalOrder_perm q limit }

def forest := buildFrom (pieces fees f eps) limit ε

theorem root (i : Fin f.roots.size) : atRoot (pieces fees f eps) i.val=
    piece f.roots[i] fees eps (f.member i) (NativeMountedExteriorInstall.install f eps f.roots[i]) := by
  change (pieces fees f eps).toArray[i.val]?.getD _=_
  rw [Array.getElem?_eq_getElem (by simpa using i.isLt)]
  exact Vector.getElem_ofFn i.isLt

def run (q : mask.Quotient) (limit : Nat) (ε : ℝ≥0) (eps : 0<ε) : NativeMemoryJobs.Forest q.addresses.size :=
  forest (NativeMemoryGraft.prices q ε) (NativeGraftedClocks.run q limit ε) eps

end UndirectedSSSP.NativeMountedCopyMemory
