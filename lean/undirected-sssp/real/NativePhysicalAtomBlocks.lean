import NativePhysicalAtomOffers

/-! Retain the actual registered block and gap index of every atom quote. -/
noncomputable section
namespace UndirectedSSSP.NativePhysicalAtomBlocks
open scoped NNReal
open NativeLocalCenters (Point number decode)
open NativeClockGaps (Route Leg Anchors)
open NativeAtomPorts (Atom)
open NativeAtomSnapshot (Raw)
open NativeRoles (Address)
open NativeAtomBank (Entry)
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeWideDefining (role)
open NativeCertificateRouter (Quote)
open NativeCertificateTrace (join)
set_option quotPrecheck false
set_option maxHeartbeats 400000

variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {prepared : Prepared q (seed q limit) (back q limit)} {index : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} (e : Entry q limit prepared index ε)
local notation "cache" => e.out.base.cache
local notation "qcap" => e.out.value
local notation "ports" => role q ∘ e.out.piece.block.names.get
local notation "phase" => (fun i => NativePlanningMetric.sigma q ((ports) i))
local notation "geom" => NativeGroupedSolve.geometry q (NativeRadialCompiler.parameters q.addresses.size)
local notation "ambient" => NativeSelectedPaths.graph q.numerical
local notation "hosts" => NativeAtomHosts.hosts geom ports phase
local notation "E" => NativeAtomServiceGraph.localGraph cache (ε/65)
local notation "conn" => NativeAtomServiceGraph.connected cache (ε/65)
local notation "src" => NativeAtomServiceGraph.entrance cache e.out.piece.atom.anchor

variable (j C : Nat) (size : 0<C) (positive : 0<e.out.value)
local notation "slots" => NativeSubatomPositiveRoutes.anchors E conn src j
local notation "wires" => NativeSubatomBusinessRows.wires E conn src j
local notation "net" => NativeOrdinaryWriters.graph (OriginalSSSP.Graph E) (slots).site wires
local notation "H" => NativeSubatomZeroNames.Cell E conn src j
local notation "detour" => NativeSubatomExteriorBridges.entrance E conn src j
local notation "fee" => (455/ε:ℝ≥0)

open NativeRetimeMixedService (Offer)
local notation "ss" => NativePlanningLegs.points q
local notation "srcRows" => NativeOrdinarySpanningHeader.source E qcap conn src j C size
local notation "reg" => NativeOrdinaryAnchorReceipts.register E qcap conn src j C size positive
local notation "embed" => NativePhysicalAtomOffers.embed e
variable (eps : 0<ε)

structure Block (A : Type) where
  gaps : Nat
  row : Fin gaps → A
  mass : ℝ≥0
  unit : ℝ≥0

abbrev Packet (q : mask.Quotient) :=
  Block (Offer (NativeSelectedPaths.graph q.numerical) (NativePlanningLegs.points q))

def block (p : NativeOrdinaryAnchorReceipts.Registered net slots) : Packet q :=
  ⟨p.gaps,fun k => embed (NativeAtomOrdinaryOffers.convert e j eps (NativeClippedBoundaryTape.issue p k)),p.mass,p.unit⟩

def blocks : List (Packet q) :=
  ((NativeCatalogBoundaries.catalog srcRows).entries.attach.filterMap reg).map (block e j eps)

theorem stored (v : Packet q) (hit : v∈blocks e j C size positive eps) (k : Fin v.gaps) :
    v.row k∈(NativeAtomOrdinaryOffers.offers e j C size positive eps).map embed := by
  obtain ⟨p,used,rfl⟩ := List.mem_map.mp hit
  obtain ⟨g,_,found⟩ := List.mem_filterMap.mp used
  apply List.mem_map_of_mem
  exact (NativeAtomOrdinaryOffers.generated e j C size positive eps _).mpr ⟨g,p,found,k,rfl⟩

theorem paid (v : Packet q) (hit : v∈blocks e j C size positive eps) :
    (∑ k : Fin v.gaps,((v.row k).road.amount:ℝ))≤
      (fee:ℝ)*(10*(v.mass:ℝ)+2*(v.unit:ℝ)*(v.gaps+1:Nat)) := by
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hit
  have bound := NativeAtomOrdinaryOffers.charge e j eps p
  simp only [NativeClippedBoundaryTape.rows,List.map_map,Function.comp_def] at bound
  rw [←List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange] at bound
  exact bound

def generated :=
  if h : 0<e.out.value then blocks e (NativeAtomOrdinaryWord.scale q).rank 4 (by decide) h eps else []

theorem member (v : Packet q) (present : v∈generated e eps) (k : Fin v.gaps) :
    v.row k∈NativePhysicalAtomOffers.ports eps e := by
  unfold generated at present
  split at present
  · rename_i h
    rw [NativePhysicalAtomOffers.ports,dite_eq_left h]
    exact stored e _ 4 (by decide) h eps v present k
  · contradiction

theorem locate (r : Offer ambient ss) (issued : r∈NativePhysicalAtomOffers.ports eps e) :
    ∃ p∈generated e eps,∃ k,p.row k=r := by
  unfold NativePhysicalAtomOffers.ports at issued
  split at issued
  · rename_i h
    obtain ⟨z,inBank,rfl⟩ := List.mem_map.mp issued
    let depth := (NativeAtomOrdinaryWord.scale q).rank
    obtain ⟨g,p,read,k,eq⟩ := (NativeAtomOrdinaryOffers.generated e depth 4 (by decide) h eps z).mp inBank
    refine ⟨block e depth eps p,?_,k,congrArg (NativePhysicalAtomOffers.embed e) eq⟩
    rw [generated,dite_eq_left h]
    apply List.mem_map_of_mem
    exact List.mem_filterMap.mpr ⟨g,List.mem_attach ..,read⟩
  · contradiction

theorem funded (v : Packet q) (present : v∈generated e eps) :
    (∑ k : Fin v.gaps,((v.row k).road.amount:ℝ))≤
      (fee:ℝ)*(10*(v.mass:ℝ)+2*(v.unit:ℝ)*(v.gaps+1:Nat)) := by
  unfold generated at present
  split at present
  · rename_i h
    exact paid e _ 4 (by decide) h eps v present
  · contradiction

end UndirectedSSSP.NativePhysicalAtomBlocks
