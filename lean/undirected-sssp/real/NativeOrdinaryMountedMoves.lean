import NativeOrdinaryGraftedMetric

/-! The computed ordinary copy rows retain their original ordinal and pay
at the two actual callback sites after shell capping and normalization.
Every copy of every member of the selected atom is present in the
physical rank bucket at its final address. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryMountedMoves
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeWideDefining (Vertex)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Bank Entry)
open NativeGraftedClocks (Zone Root)
open NativeZeroGraft (Shell plain item put port)
open NativeOrdinaryGraftedService (Block field address)
open NativeAtomCopyDispatch (digit)
open MarkTree (Site)
set_option quotPrecheck false
set_option maxHeartbeats 1200000

variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : Prepared q (seed q limit) (back q limit)} {index : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} {bank : Bank q limit p index ε}

def location (r : Root bank) (t : NativeOrdinaryGraftedMetric.Tape r)
    (eps : 0<ε) (actual : r.raw∈NativeBufferedForest.run q limit)
    (z : Site (plain r.shell)) (v : Vertex q) (d : Fin 4) :=
  NativeOrdinaryGraftedMetric.normalize t eps actual (address r z v d)

theorem external (r : Root bank) (t : NativeOrdinaryGraftedMetric.Tape r)
    (eps : 0<ε) (actual : r.raw∈NativeBufferedForest.run q limit)
    (x y : Site (plain r.shell)) (v u : Vertex q) (a b : Fin 4) {fee : ℝ}
    (apart : x≠y) (afford : OrderedCuts.permits fee x y) :
    OrderedCuts.permits fee (location r t eps actual x v a) (location r t eps actual y u b) :=
  NativeOrdinaryGraftedMetric.paid t eps actual
    (NativeZeroGraft.external (fun z => (field z).tree) r.shell none x y _ _ apart afford)

variable (r : Root bank) (z : Site (plain r.shell)) (e : Entry q limit p index ε)
variable (t : NativeOrdinaryGraftedMetric.Tape r)
local notation "part" => NativeAtomServiceGraph.block e.out.base.cache
local notation "inlet" => NativeAtomServiceGraph.entrance e.out.base.cache
local notation "stage" => (NativeAtomOrdinaryWord.scale q).rank
local notation "isOrd" => NativeLocalModes.mode (part).size stage=.recursive
local notation "zone" => item r.shell z
variable (stored : (item r.shell z).cell=some e) (cp : 0<e.out.value) (mode : NativeLocalModes.mode (NativeAtomServiceGraph.block e.out.base.cache).size (NativeAtomOrdinaryWord.scale q).rank=.recursive)

include stored cp mode in
theorem installed : field zone=NativeOrdinaryGraftedService.ordinary e cp := by
  simp only [field,stored,dite_eq_left cp,ite_eq_left mode]

include stored in
theorem member (actual : r.raw∈NativeBufferedForest.run q limit) (i : Fin e.out.piece.block.size) :
    e.out.piece.block.names.get i∈NativeGraftedNames.labels zone := by
  let pick := (zone).stored.symm.trans stored
  obtain ⟨v,there,nonzero,owner⟩ := NativeAtomPockets.picked bank (zone).raw pick
  have held : e.out.piece.block.names.get i∈e.tree.leaves := by
    rw [←e.out.piece.names]
    exact List.mem_iff_get.mpr ⟨i.cast (by simp),rfl⟩
  apply (NativeGraftedNames.label _ _).mpr
  exact (NativeBufferedCuts.closed (NativeVariableCenters.actual_read q p e.stored) (zone).raw (r.kept actual z)
    owner there nonzero _).mpr ⟨_,held,rfl⟩

local notation "caps" => NativeOrdinaryGraftedService.ordinary e cp
local notation "epsLoc" => location r t
local notation "nameOf" => e.out.piece.block.names.get

include stored cp mode in
theorem marked (eps : 0<ε) (actual : r.raw∈NativeBufferedForest.run q limit)
    (i : Fin e.out.piece.block.size) (d : Fin 4)
    (legal : LocalCopies.legal (NativeSubatomProgram.grid (NativeAtomServiceGraph.localGraph e.out.base.cache (ε/65))
      (NativeAtomServiceGraph.connected e.out.base.cache (ε/65)) (inlet e.out.piece.atom.anchor) stage)
      (NativeOrdinaryGraftedService.inner (inlet i) d)) :
    let site := epsLoc eps actual z (nameOf i) d
    ∃k : Fin (OrderedCuts.rank.lpack (NativeOrdinaryGraftedService.mounted r)),
      k.val=OrderedCuts.rank site ∧ (nameOf i,d)∈t.bins.get k := by
  let a := address r z (nameOf i) d
  refine ⟨⟨OrderedCuts.rank a,OrderedCuts.rank_lt a⟩,(NativeRetimePayment.ordinal (NativeOrdinaryGraftedMetric.payment t eps actual) a).symm,?_⟩
  rw [t.emitted]
  apply NativeOrdinaryGraftedMetric.contains r z _ _ (member r z e stored actual i)
  rw [installed r z e stored cp mode]
  apply List.mem_filter.mpr
  refine ⟨List.mem_finRange d,decide_eq_true ?_⟩
  rwa [e.out.piece.block.index_name]

local notation "g" => NativeAtomServiceGraph.localGraph e.out.base.cache (ε/65)
local notation "conn" => NativeAtomServiceGraph.connected e.out.base.cache (ε/65)
local notation "start" => inlet e.out.piece.atom.anchor
local notation "raw" => NativeSubatomProgram.rows g conn start stage
local notation "handles" => NativeSubatomBusinessRows.handle g conn start stage
local notation "tree" => NativeClippedDiscovery.tree g e.out.value conn start stage 4 (by decide) cp
local notation "all_" => NativeClippedDiscovery.complete g e.out.value conn start stage 4 (by decide) cp
local notation "addr" => NativeOrdinaryAddresses.address tree all_
local notation "business" => e.out.base.cache.short
local notation "par" => NativeRadialCompiler.parameters q.addresses.size
local notation "geo" => NativeGroupedSolve.geometry q par

private theorem entered (i : Fin e.out.piece.block.size) (a : LocalCopies.Copy (part).size)
    (same : a.site=inlet i) :
    (caps).enter (nameOf i) (digit a)=addr (handles a) := by
  change addr (handles (NativeOrdinaryGraftedService.inner (inlet (e.out.piece.block.index (nameOf i))) (digit a)))=_
  rw [e.out.piece.block.index_name i,←same,NativeOrdinaryGraftedService.decode]

private theorem transport (B D : Block q) (eq : B=D) (v u : Vertex q) (a b : Fin 4) (fee : ℝ)
    (ok : OrderedCuts.permits fee (D.enter v a) (D.enter u b)) : OrderedCuts.permits fee (B.enter v a) (B.enter u b) := by
  subst D
  exact ok

include stored cp mode in
theorem short (eps : 0<ε) (actual : r.raw∈NativeBufferedForest.run q limit) (k : Fin (raw).length)
    (i : Fin (business).length) (number : ((raw).get k).id=some (NativeAtomOrdinaryWord.rowId e.out.base.cache i))
    (left : ((raw).get k).tail.site=inlet ((business).get i).fromPort)
    (right : ((raw).get k).head.site=inlet ((business).get i).toPort) :
    let op := (business).get i
    let a := (raw).get k
    OrderedCuts.permits (op.demand.fee ε (par).guard (NativeRoles.table geo))
      (epsLoc eps actual z (nameOf op.fromPort) (digit a.tail))
      (epsLoc eps actual z (nameOf op.toPort) (digit a.head)) := by
  apply NativeOrdinaryGraftedMetric.paid
  apply NativeZeroGraft.internal
  apply transport _ _ (installed r z e stored cp mode)
  let a := (raw).get k
  let op := (business).get i
  let fee := op.demand.fee ε (par).guard (NativeRoles.table geo)
  have eq := congrArg₂ (OrderedCuts.permits fee («g»:=(caps).tree))
    (entered e cp op.fromPort a.tail left) (entered e cp op.toPort a.head right)
  exact eq.mpr (NativeAtomCopyDispatch.paid e stage 4 (by decide) cp k i number)

include stored cp mode in
theorem reset (eps : 0<ε) (actual : r.raw∈NativeBufferedForest.run q limit) (i k : Fin e.out.piece.block.size)
    (a b : Fin 4) {fee : ℝ} (funded : (e.out.value:ℝ)≤fee) :
    OrderedCuts.permits fee (epsLoc eps actual z (nameOf i) a) (epsLoc eps actual z (nameOf k) b) := by
  apply NativeOrdinaryGraftedMetric.paid
  apply NativeZeroGraft.internal
  apply transport _ _ (installed r z e stored cp mode)
  exact NativeClippedRowPayments.reset g e.out.value conn start stage 4 (by decide) cp _ _ fee funded

end UndirectedSSSP.NativeOrdinaryMountedMoves
