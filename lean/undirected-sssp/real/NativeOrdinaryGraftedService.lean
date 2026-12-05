import NativeOrdinaryGraftNormalize
import NativeGraftedNames
import NativeRetimeMixedService

/-! Install an ordinary service in its actual selected shell pocket. The
outer cap is applied by the existing graft builder. Every surrounding
header participates in the later physical-calendar normalization. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryGraftedService
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeWideDefining (Vertex)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Bank Entry)
open NativeGraftedClocks (Zone Root)
open NativeZeroGraft (Shell plain item put port)
open NativeCappedForest (ClockTree)
open NativeOrdinaryAddresses (mark)
open MarkTree (Site)
set_option quotPrecheck false
set_option maxHeartbeats 800000

variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : Prepared q (seed q limit) (back q limit)} {index : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} {bank : Bank q limit p index ε}

structure Block (q : mask.Quotient) where
  tree : ClockTree
  ordered : OrderedCuts.Hierarchy tree
  widths : CompleteNativeGrid.PositiveWidths tree
  enter : Vertex q→Fin 4→Site tree
  digits : Vertex q→List (Fin 4)

def inner (x : Fin k) (d : Fin 4) : LocalCopies.Copy k :=
  ⟨x,if d.val<2 then .inward else .outward,decide (d.val%2=1)⟩

theorem decode (a : LocalCopies.Copy k) : inner a.site (NativeAtomCopyDispatch.digit a)=a := by
  rcases a with ⟨x,p,adj⟩
  cases p <;> cases adj <;> norm_num [inner,NativeAtomCopyDispatch.digit,NativeWideBlocks.slot]

variable (e : Entry q limit p index ε)
local notation "cache" => e.out.base.cache
local notation "part" => NativeAtomServiceGraph.block cache
local notation "inlet" => NativeAtomServiceGraph.entrance cache
local notation "graph" => NativeAtomServiceGraph.localGraph cache (ε/65)
local notation "conn" => NativeAtomServiceGraph.connected cache (ε/65)
local notation "start" => inlet e.out.piece.atom.anchor
local notation "rank_" => (NativeAtomOrdinaryWord.scale q).rank
local notation "K" => (NativeBareComponents.partition (NativeSubatomZeroNames.graph graph conn start rank_) (NativeSubatomZeroNames.zero graph conn start rank_)).1
local notation "cap" => e.out.value
local notation "donor" => NativeSubatomBusinessRows.handle graph conn start rank_
local notation "whole" => NativeClippedDiscovery.tree graph cap conn start rank_ 4 (by decide)
local notation "full" => NativeClippedDiscovery.complete graph cap conn start rank_ 4 (by decide)
local notation "par" => NativeRadialCompiler.parameters q.addresses.size
local notation "geometry" => NativeGroupedSolve.geometry q par

def ordinary (cp : 0<e.out.value) : Block q :=
  let t := whole cp
  let where_ := NativeOrdinaryAddresses.address t (full cp)
  let point (v : Vertex q) (d : Fin 4) := where_ (donor (inner (inlet (e.out.piece.block.index v)) d))
  ⟨t.erase mark,NativeOrdinaryGraftNormalize.hierarchy graph cap conn start rank_ 4 (by decide) cp (NativeAtomOrdinaryOffers.spans e cp),
    NativeClippedDiscovery.widths graph cap conn start rank_ 4 (by decide) cp,point,fun v => (List.finRange 4).filter (fun d => decide (LocalCopies.legal (NativeSubatomProgram.grid graph conn start rank_) (inner (inlet (e.out.piece.block.index v)) d)))⟩

theorem slot_read (cp : 0<e.out.value) (i : Fin e.out.piece.block.size)
    (a : LocalCopies.Copy (part).size) (loc : a.site=inlet i) :
    (ordinary e cp).enter (e.out.piece.block.names.get i) (NativeAtomCopyDispatch.digit a)=
      NativeOrdinaryAddresses.address (whole cp) (full cp) (donor a) := by
  change NativeOrdinaryAddresses.address _ _ (donor (inner (inlet (e.out.piece.block.index _)) _))=_
  rw [e.out.piece.block.index_name,←loc,decode]

theorem slot_legal (cp : 0<e.out.value) (i : Fin e.out.piece.block.size)
    (a : LocalCopies.Copy (part).size) (loc : a.site=inlet i)
    (legal : LocalCopies.legal (NativeSubatomProgram.grid graph conn start rank_) a) :
    NativeAtomCopyDispatch.digit a∈(ordinary e cp).digits (e.out.piece.block.names.get i) := by
  apply List.mem_filter.mpr
  refine ⟨FiniteMetric.member_range _,decide_eq_true ?_⟩
  rw [e.out.piece.block.index_name,←loc,decode]
  exact legal

def memberPort (cp : 0<e.out.value) (a : Site (ordinary e cp).tree) : Fin e.out.piece.block.size :=
  NativeAtomOrdinaryOffers.endpoint e rank_ ((whole cp).name mark a)

theorem atReceiver (eps : 0<ε) (cp : 0<e.out.value) (a : LocalCopies.Copy (part).size)
    (i : Fin e.out.piece.block.size) (same : a.site=inlet i) :
    let hosts := NativeAtomReserves.hosts e
    let x := (ordinary e cp).enter (e.out.piece.block.names.get i) (NativeAtomCopyDispatch.digit a)
    hosts.site (memberPort e cp x)=hosts.site i ∧ hosts.offset (memberPort e cp x)=hosts.offset i := by
  have eq : e.out.piece.block.index (e.out.piece.block.names.get i)=i := e.out.piece.block.index_name i
  let A := NativeSubatomBusinessRows.approach graph conn start rank_ a
  obtain ⟨leg,paid⟩ := NativeAtomOrdinaryOffers.route e eps A
  have site : NativeAtomOrdinaryOffers.port cache a.site=i := same ▸ NativeAtomOrdinaryOffers.native cache i
  have zero : leg.cost=0 := by simpa only [NNReal.coe_zero,mul_zero] using paid
  have physical := NativeLegCoordinates.site (NativeGraftAtomCoordinates.positive (q:=q)) leg zero
  have time := NativeLegCoordinates.phase leg zero
  rw [site] at physical time
  let loc := NativeOrdinaryAddresses.address (whole cp) (full cp)
  have name : memberPort e cp ((ordinary e cp).enter (e.out.piece.block.names.get i) (NativeAtomCopyDispatch.digit a))=
      NativeAtomOrdinaryOffers.endpoint e rank_ (donor a) := by
    change NativeAtomOrdinaryOffers.endpoint e rank_ ((whole cp).name mark
      (loc (donor (inner (inlet (e.out.piece.block.index (e.out.piece.block.names.get i))) (NativeAtomCopyDispatch.digit a)))))=_
    rw [eq,←same,decode,NativeClippedRowPayments.named]
  dsimp only
  rw [name]
  exact ⟨physical,time⟩

def field (z : Zone bank) : Block q :=
  match z.cell with
  | none => ⟨.vertex false,trivial,trivial,fun _ _ => .vertex false,fun _ => [0]⟩
  | some e =>
    if cp : 0<e.out.value then
      if NativeLocalModes.mode (NativeAtomServiceGraph.block e.out.base.cache).size (NativeAtomOrdinaryWord.scale q).rank=.recursive
        then ordinary e cp
        else ⟨e.out.clock.tree,NativeAtomPockets.hierarchy (some e),NativeAtomPockets.positive (some e),fun a _ => e.port a,fun _ => [0]⟩
    else ⟨e.out.clock.tree,NativeAtomPockets.hierarchy (some e),NativeAtomPockets.positive (some e),fun a _ => e.port a,fun _ => [0]⟩

def mounted (r : Root bank) := put (fun z => (field z).tree) r.shell none

theorem hierarchy (r : Root bank) : OrderedCuts.Hierarchy (mounted r) :=
  NativeZeroGraft.hierarchy (fun z => (field z).tree) (fun z => (field z).ordered) r.shell none

theorem positive (r : Root bank) (eps : 0<ε) (actual : r.raw∈NativeBufferedForest.run q limit) :
    CompleteNativeGrid.PositiveWidths (mounted r) := by
  apply NativeZeroGraft.positive (fun z => (field z).tree) (fun z => (field z).widths) r.shell _ none trivial
  rw [r.shell_eq]
  apply NativeGraftedClocks.positive_map
  exact NativeZeroGraft.split_positive _ _ (NativeBufferedWidths.positive index ε eps r.raw actual)

def address (r : Root bank) (z : Site (plain r.shell)) (v : Vertex q) (d : Fin 4) : Site (mounted r) :=
  port (fun a => (field a).tree) r.shell none z ((field (item r.shell z)).enter v d)

def labels (z : Zone bank) := (NativeGraftedNames.labels z).flatMap (fun x => ((field z).digits x).map (fun d => (x,d)))

def emit (r : Root bank) := (NativeGraftRanks.scan (fun z => (field z).tree) labels
  (fun z a => (field z).enter a.1 a.2) r.shell 0 []).2

theorem stored (r : Root bank) (z : Site (plain r.shell)) (v : Vertex q) (d : Fin 4)
    (inside : v∈NativeGraftedNames.labels (item r.shell z)) (legal : d∈(field (item r.shell z)).digits v) :
    ((v,d),OrderedCuts.rank (address r z v d))∈emit r := by
  have listed : (v,d)∈labels (item r.shell z) :=
    List.mem_flatMap.mpr ⟨v,inside,List.mem_map.mpr ⟨d,legal,rfl⟩⟩
  have got := NativeGraftRanks.source (fun z => (field z).tree) labels (fun z a => (field z).enter a.1 a.2)
    r.shell 0 [] z _ listed
  have price : OrderedCuts.rank (address r z v d)=NativeGraftRanks.offset (fun z => (field z).tree) r.shell z+
      OrderedCuts.rank ((field (item r.shell z)).enter v d) :=
    NativeGraftRanks.quote (fun z => (field z).tree) r.shell none z _
  exact (congrArg (fun k => ((v,d),k)∈emit r) price).mpr (by simpa only [emit,Nat.zero_add] using got)

end UndirectedSSSP.NativeOrdinaryGraftedService
