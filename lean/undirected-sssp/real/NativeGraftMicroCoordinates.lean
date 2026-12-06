import NativeGraftResidualCoordinates

/-! All named leaves of a callback refinement packet have identical
host and phase. The proof covers both installed atom cells and residual
zero pockets and uses the actual per-occurrence source scatter. -/
noncomputable section
set_option maxHeartbeats 2000000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeGraftMicroCoordinates
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Bank)
open NativeGraftedClocks (Root Zone)
open NativeGraftedNames (Book)
open NativeMemoryGraft (Fees Piece)
open NativeWideDefining (Vertex)
open NativeShadowGroups (embed)
open NativePlanningLegs (points)
open NativeZeroGraft (item plain)
open MarkTree (Site)
open OrderedCuts (rank)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : Prepared q (seed q limit) (back q limit)} {index : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} {b : Bank q limit p index ε} {fees : Fees q ε}

theorem inject (r : Root b) (x : Site (plain r.shell)) (v w : Vertex q) (same : r.site x v=r.site x w) :
    (item r.shell x).site v=(item r.shell x).site w := by
  rcases r with ⟨t,sh,proper,tree,built⟩
  subst tree
  have ranks := congrArg rank same
  change rank (NativeZeroGraft.port Zone.tree sh none x _)=rank (NativeZeroGraft.port Zone.tree sh none x _) at ranks
  rw [NativeGraftRanks.quote,NativeGraftRanks.quote] at ranks
  exact NativeGraftRanks.injective _ (Nat.add_left_cancel ranks)

theorem sites (r : Root b) (eps : 0<ε) (present : r.raw∈NativeBufferedForest.run q limit) (v w : Vertex q)
    (x y : Site (plain r.shell)) (hx : embed q v∈(item r.shell x).raw.leaves) (hy : embed q w∈(item r.shell y).raw.leaves)
    (same : r.site x v=r.site y w) :
    (points q).site (embed q v)=(points q).site (embed q w) ∧
      (points q).offset (embed q v)=(points q).offset (embed q w) := by
  have equal := congrArg (NativeGraftCopyPockets.parent r) same
  rw [NativeGraftCopyPockets.placed,NativeGraftCopyPockets.placed] at equal
  subst y
  let z := item r.shell x
  have local_ := inject r x v w same
  change NativeAtomPockets.atRole z.cell v=NativeAtomPockets.atRole z.cell w at local_
  rw [z.stored] at local_
  have kept := r.kept present x
  cases chosen : NativeAtomPockets.chosen b z.raw with
  | none => exact NativeGraftResidualCoordinates.actual z.raw kept chosen _ _ hx hy
  | some e =>
    rw [chosen] at local_
    exact NativeGraftAtomCoordinates.port e eps v w (NativeAtomPockets.contains b z.raw kept chosen v hx)
      (NativeAtomPockets.contains b z.raw kept chosen w hy) local_

def prior (z : Piece fees b) : Site z.tree→Site z.book.root.tree := by
  rcases z with ⟨one,shell,eq,t,e⟩
  subst t
  subst shell
  let data := NativeMemoryGraft.row fees one
  let sh := (NativeCallbackLeaves.number data one.root.tree 0).2
  exact fun u => NativeCallbackOrigins.old data one.root.tree 0 (NativePocketOrigin.find NativeCallbackLeaves.Slot.tree sh none u).1

theorem fiber (z : Piece fees b) (eps : 0<ε) (present : z.book.root.raw∈NativeBufferedForest.run q limit)
    (a c : Site z.tree) (v w : Vertex q) (left : z.source a=some v) (right : z.source c=some w)
    (same : prior z a=prior z c) :
    (points q).site (embed q v)=(points q).site (embed q w) ∧
      (points q).offset (embed q v)=(points q).offset (embed q w) := by
  rcases z with ⟨one,shell,eq,t,e⟩
  subst t
  subst shell
  obtain ⟨x,hx,atX⟩ := NativeGraftPocketSources.physical fees one a v left
  obtain ⟨y,hy,atY⟩ := NativeGraftPocketSources.physical fees one c w right
  exact sites one.root eps present v w x y hx hy (atX.trans (same.trans atY.symm))

end UndirectedSSSP.NativeGraftMicroCoordinates
