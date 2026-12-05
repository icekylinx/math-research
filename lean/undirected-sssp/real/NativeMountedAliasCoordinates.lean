import NativeMountedPortStream
import NativeGraftMicroCoordinates
import NativeOrdinaryGraftedDispatch

/-! Every emitted alias of one mounted physical leaf has the same genuine
original hard host and phase. The stationary quote connects any such alias
to whichever registered name was selected as that leaf's price anchor. -/
noncomputable section
namespace UndirectedSSSP.NativeMountedAliasCoordinates
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeWideDefining (Vertex)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Bank Entry)
open NativeGraftedClocks (Root Zone)
open NativeOrdinaryGraftedService (field ordinary address inner)
open NativeOrdinaryGraftedMetric (points Tape)
open NativeZeroGraft (plain item)
open NativeShadowGroups (embed)
open NativeAtomCopyDispatch (digit)
open MarkTree (Site)
set_option quotPrecheck false
set_option maxHeartbeats 1200000

variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : Prepared q (seed q limit) (back q limit)} {index : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} {bank : Bank q limit p index ε}

private theorem encode (i : Fin k) (d : Fin 4) : digit (inner i d)=d := by
  have steps : d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by
    have span := d.isLt
    simp only [Fin.ext_iff]
    change d.val=0 ∨ d.val=1 ∨ d.val=2 ∨ d.val=3
    omega
  rcases steps with rfl|rfl|rfl|rfl <;> rfl

private theorem sameOrdinary (e : Entry q limit p index ε) (eps : 0<ε) (cp : 0<e.out.value)
    (v w : Vertex q) (a b : Fin 4) (hv : v∈e.tree.leaves) (hw : w∈e.tree.leaves)
    (same : (ordinary e cp).enter v a=(ordinary e cp).enter w b) :
    (points q).site v=(points q).site w ∧ (points q).offset v=(points q).offset w := by
  let part := e.out.piece.block
  let i := part.index v
  let j := part.index w
  let hosts := NativeAtomReserves.hosts e
  let inlet := NativeAtomServiceGraph.entrance e.out.base.cache
  have lx : part.names.get i=v := part.lookup _ (e.out.piece.names ▸ hv)
  have rx : part.names.get j=w := part.lookup _ (e.out.piece.names ▸ hw)
  have from_ := NativeOrdinaryGraftedService.atReceiver e eps cp (inner (inlet i) a) i rfl
  have to_ := NativeOrdinaryGraftedService.atReceiver e eps cp (inner (inlet j) b) j rfl
  simp only [encode] at from_ to_
  rw [show e.out.piece.block.names.get i=v from lx] at from_
  rw [show e.out.piece.block.names.get j=w from rx,←same] at to_
  have equal : hosts.site i=hosts.site j ∧ hosts.offset i=hosts.offset j :=
    ⟨from_.1.symm.trans to_.1,from_.2.symm.trans to_.2⟩
  change (points q).site (part.names.get i)=(points q).site (part.names.get j) ∧
    (points q).offset (part.names.get i)=(points q).offset (part.names.get j) at equal
  rwa [lx,rx] at equal

private theorem source {v w : Vertex q}
    (old : (NativePlanningLegs.points q).site (embed q v)=(NativePlanningLegs.points q).site (embed q w) ∧
      (NativePlanningLegs.points q).offset (embed q v)=(NativePlanningLegs.points q).offset (embed q w)) :
    (points q).site v=(points q).site w ∧ (points q).offset v=(points q).offset w := by
  have L := NativePlanningLegs.at_target q v
  have R := NativePlanningLegs.at_target q w
  exact ⟨L.1.symm.trans (old.1.trans R.1),L.2.symm.trans (old.2.trans R.2)⟩

theorem coincident (r : Root bank) (eps : 0<ε) (actual : r.raw∈NativeBufferedForest.run q limit)
    (x y : Site (plain r.shell)) (v w : Vertex q) (a b : Fin 4)
    (hx : embed q v∈(item r.shell x).raw.leaves) (hy : embed q w∈(item r.shell y).raw.leaves)
    (same : address r x v a=address r y w b) :
    (points q).site v=(points q).site w ∧ (points q).offset v=(points q).offset w := by
  let patch := fun z : Zone bank => (field z).tree
  let locate := NativePocketOrigin.find patch r.shell none
  have left := NativePocketOrigin.exact patch r.shell none x ((field (item r.shell x)).enter v a)
  have right := NativePocketOrigin.exact patch r.shell none y ((field (item r.shell y)).enter w b)
  have parent : x=y := (congrArg PSigma.fst left).symm.trans
    ((congrArg (fun p => (locate p).1) same).trans (congrArg PSigma.fst right))
  subst y
  let z := item r.shell x
  have local_ : (field z).enter v a=(field z).enter w b := by
    have eq := congrArg OrderedCuts.rank same
    change OrderedCuts.rank (NativeZeroGraft.port patch r.shell none x _)=
      OrderedCuts.rank (NativeZeroGraft.port patch r.shell none x _) at eq
    rw [NativeGraftRanks.quote,NativeGraftRanks.quote] at eq
    exact NativeGraftRanks.injective _ (Nat.add_left_cancel eq)
  have kept := r.kept actual x
  cases hit : z.cell with
  | none => exact source (NativeGraftResidualCoordinates.actual z.raw kept (z.stored.symm.trans hit) _ _ hx hy)
  | some e =>
    have chosen := z.stored.symm.trans hit
    have vl := NativeAtomPockets.contains bank z.raw kept chosen v hx
    have wl := NativeAtomPockets.contains bank z.raw kept chosen w hy
    let test := fun g : NativeOrdinaryGraftedService.Block q => g.enter v a=g.enter w b
    let keep : NativeOrdinaryGraftedService.Block q :=
      ⟨e.out.clock.tree,NativeAtomPockets.hierarchy (some e),NativeAtomPockets.positive (some e),
        fun u _ => e.port u,fun _ => [0]⟩
    have previous (installed : field z=keep) : (points q).site v=(points q).site w ∧ (points q).offset v=(points q).offset w :=
      source (NativeGraftAtomCoordinates.port e eps v w vl wl ((congrArg test installed).mp local_))
    by_cases cp : 0<e.out.value
    · by_cases active : NativeLocalModes.mode (NativeAtomServiceGraph.block e.out.base.cache).size (NativeAtomOrdinaryWord.scale q).rank=.recursive
      · have installed : field z=ordinary e cp := by unfold field;rw [hit];simp only [dite_eq_left cp,ite_eq_left active]
        exact sameOrdinary e eps cp v w a b vl wl ((congrArg test installed).mp local_)
      · apply previous
        unfold field
        rw [hit]
        simp only [dite_eq_left cp,ite_eq_right active,keep]
    · apply previous
      unfold field
      rw [hit]
      simp only [dite_eq_right cp,keep]

theorem atLeaf (r : Root bank) (t : Tape r) (eps : 0<ε) (actual : r.raw∈NativeBufferedForest.run q limit)
    (x : Site (NativeOrdinaryGraftedService.mounted r)) (v w : Vertex q) (a b : Fin 4)
    (left : (v,a)∈t.bins.get ⟨OrderedCuts.rank x,OrderedCuts.rank_lt x⟩)
    (right : (w,b)∈t.bins.get ⟨OrderedCuts.rank x,OrderedCuts.rank_lt x⟩) :
    (points q).site v=(points q).site w ∧ (points q).offset v=(points q).offset w := by
  obtain ⟨u,inside,_,where_⟩ := NativeMountedPortStream.tape r t x v a left
  obtain ⟨z,also,_,there⟩ := NativeMountedPortStream.tape r t x w b right
  exact coincident r eps actual u z _ _ _ _ inside also (where_.trans there.symm)

def free (r : Root bank) (t : Tape r) (eps : 0<ε) (actual : r.raw∈NativeBufferedForest.run q limit)
    (x : Site (NativeOrdinaryGraftedService.mounted r)) (v w : Vertex q) (a b : Fin 4)
    (left : (v,a)∈t.bins.get ⟨OrderedCuts.rank x,OrderedCuts.rank_lt x⟩)
    (right : (w,b)∈t.bins.get ⟨OrderedCuts.rank x,OrderedCuts.rank_lt x⟩) :
    NativeCertificateRouter.Quote (NativeSelectedPaths.graph q.numerical) (points q) v w :=
  let same := atLeaf r t eps actual x v w a b left right
  let road : NativeClockGaps.Leg (NativeSelectedPaths.graph q.numerical) (points q) v w :=
    ⟨0,same.1 ▸ NativeClockGaps.Route.point _,0,by simp [same.2]⟩
  ⟨0,⟨road,by simp [road,NativeClockGaps.Leg.cost]⟩⟩

end UndirectedSSSP.NativeMountedAliasCoordinates
