import NativeMountedAliasCoordinates
import NativeFiberGatePrices
import NativeIntegerBuckets

/-! Publish a distinct physical leaf for every emitted wide and local
copy. The local clock below a coalesced host is priced from the actual
per-tail original demand table, shared across the forest. -/
noncomputable section
namespace UndirectedSSSP.NativeMountedCopyFibers
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Bank)
open NativeGraftedClocks (Root)
open NativeWideDefining (Vertex role)
open NativeOrdinaryGraftedService (mounted)
open NativeOrdinaryGraftedMetric (Tape)
open NativeFiberRefinement (origin localTree)
open NativeMemoryGraft (Fees)
open NativeCopiedRows (Copy)
open MarkTree (Site)
open OrderedCuts (rank permits)
set_option quotPrecheck false
set_option maxHeartbeats 1100000
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : Prepared q (seed q limit) (back q limit)} {index : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} {bank : Bank q limit p index ε} {r : Root bank}

def actor (port : Vertex q × Fin 4) : Copy q.addresses.size 16 :=
  let outer := NativeAtomCopyDispatch.digit (NativeWideBlocks.decode port.1)
  ⟨role q port.1,⟨4*outer.val+port.2.val,by have := port.2.isLt;have := outer.isLt;omega⟩⟩

theorem directed (v : Vertex q) (a : LocalCopies.Copy k) :
    (actor (v,NativeAtomCopyDispatch.digit a)).slot=NativeAtomCopyDispatch.slot (NativeWideBlocks.decode v) a := rfl

def order (xs : List (Vertex q × Fin 4)) := NativeIntegerBuckets.order (fun p => (actor p).slot) xs

theorem order_mem {p : Vertex q × Fin 4} {xs : List (Vertex q × Fin 4)} : p∈order xs ↔ p∈xs :=
  (NativeIntegerBuckets.perm _ _).mem_iff

theorem order_work (xs : List (Vertex q × Fin 4)) : NativeIntegerBuckets.cells (fun p => (actor p).slot) xs=16+2*xs.length := by
  unfold NativeIntegerBuckets.cells
  rw [(NativeIntegerBuckets.perm _ _).length_eq]
  omega

structure Cell (q : mask.Quotient) where
  ports : Array (Vertex q × Fin 4)
  marks : List (NativeRoles.Address q.addresses.size)
  price : ℝ

variable (fees : Fees q ε) (t : Tape r)
local notation "N" => q.addresses.size
local notation "G" => NativeGroupedSolve.geometry q (NativeRadialCompiler.parameters q.addresses.size)
local notation "P" => (NativeRadialCompiler.parameters q.addresses.size).guard

def table := t.bins.map fun input =>
  let xs := order input
  let marks := xs.map (fun d => role q d.1)
  (⟨xs.toArray,marks,fees.charge marks⟩:Cell q)

def cell (x : Site (mounted r)) := (table fees t).get ⟨rank x,OrderedCuts.rank_lt x⟩
local notation "members" => (fun x => (cell fees t x).ports)
local notation "marks" => (fun x => (cell fees t x).marks)
local notation "bill" => (fun x => (cell fees t x).price)

theorem read (x : Site (mounted r)) :
    cell fees t x=
      let ports := order (t.bins.get ⟨rank x,OrderedCuts.rank_lt x⟩)
      let tags := ports.map (fun d => role q d.1)
      ⟨ports.toArray,tags,fees.charge tags⟩ := Vector.getElem_map _ _

theorem count (x : Site (mounted r)) : (members x).size=(marks x).length := by
  simp only [read,List.length_map,List.size_toArray]

theorem price (x : Site (mounted r)) : bill x=fees.charge (marks x) := by simp only [read]

def tree := NativeFiberRefinement.tree marks bill

theorem widths (eps : 0<ε) (actual : r.raw∈NativeBufferedForest.run q limit) :
    CompleteNativeGrid.PositiveWidths (tree fees t) :=
  NativeFiberRefinement.physical_positive marks bill (NativeOrdinaryGraftedService.positive r eps actual)
    (fun x => (fees.positive eps _).trans_eq (price fees t x).symm)

theorem hierarchy : OrderedCuts.Hierarchy (tree fees t) := NativeFiberRefinement.physical_ordered marks bill

def place (x : Site (mounted r)) (i : Fin (members x).size) : Site (tree fees t) :=
  NativeFiberRefinement.address marks bill x ⟨i.val,i.isLt.trans_eq (count fees t x)⟩

def outer (u : Site (tree fees t)) : Site (mounted r) := (origin (mounted r) (localTree marks bill) u).1

def named (u : Site (tree fees t)) : Option (Vertex q × Fin 4) :=
  let old := origin (mounted r) (localTree marks bill) u
  (members old.1)[rank old.2]?

def ticket (u : Site (tree fees t)) := (named fees t u).map actor

theorem original (x : Site (mounted r)) (i : Fin (members x).size) :
    outer fees t (place fees t x i)=x ∧ named fees t (place fees t x i)=some (members x)[i.val] := by
  let leaf := NativeFiberRefinement.port (bill x) (NativeFiberRefinement.depth (marks x).length)
    (⟨i.val,(i.isLt.trans_eq (count fees t x)).trans_le (NativeFiberRefinement.depth_size _).1⟩)
  have found := NativeFiberRefinement.origin_inject (localTree marks bill) x leaf
  refine ⟨congrArg PSigma.fst found,?_⟩
  let get := fun p : (z : Site (mounted r)) ×' Site (localTree marks bill z) => (members p.1)[rank p.2]?
  apply (congrArg get found).trans
  change (members x)[rank leaf]?=some (members x)[i.val]
  rw [show rank leaf=i.val from NativeFiberRefinement.port_rank ..]
  exact Array.getElem?_eq_getElem i.isLt

theorem issued (x : Site (mounted r)) (i : Fin (members x).size) :
    ticket fees t (place fees t x i)=some (actor (members x)[i.val]) :=
  congrArg (Option.map actor) (original fees t x i).2

theorem forward (x : Site (mounted r)) (i j : Fin (members x).size)
    (lt : (actor (members x)[i.val]).slot<(actor (members x)[j.val]).slot) :
    permits 0 (place fees t x i) (place fees t x j) := by
  have sorted : (members x).toList.Pairwise (fun a b => (actor a).slot≤(actor b).slot) := by
    simp only [read,List.toList_toArray]
    exact NativeIntegerBuckets.sorted _ _
  have inc : i.val≤j.val := by
    by_contra! reversed
    have contrary := List.pairwise_iff_getElem.mp sorted j.val i.val (by simpa using j.isLt) (by simpa using i.isLt) reversed
    exact (not_le_of_gt lt) contrary
  exact NativeFiberRefinement.inside marks bill x _ _ (.inl inc)

theorem billed (x : Site (mounted r)) (i : Fin (members x).size)
    (demand : NativeOldRegistration.Demand (HardeningPipeline.edges q.numerical))
    (made : demand.Generated P (NativeRoles.table G))
    (tail : role q (members x)[i.val].1=demand.tail) : bill x≤demand.fee ε P (NativeRoles.table G) := by
  have entry : (marks x).get ⟨i.val,i.isLt.trans_eq (count fees t x)⟩=role q (members x)[i.val].1 := by
    simp only [read,List.get_eq_getElem,List.getElem_map,List.getElem_toArray]
  have fixed : NativeOldRegistration.base demand.tail=demand.tail := by
    cases demand with
    | host w => rfl
    | original k op =>
      change NativeOldRegistration.base (NativeOldRegistration.base op.tail)=NativeOldRegistration.base op.tail
      rcases op.tail with ⟨s,kind⟩
      cases kind <;> rfl
  rw [price,fees.charge_eq]
  exact NativeFiberGatePrices.pays G ε P 1 made (marks x) _ ((congrArg NativeOldRegistration.base (entry.trans tail)).trans fixed)

theorem lift (x y : Site (mounted r)) (i : Fin (members x).size) (j : Fin (members y).size)
    (demand : NativeOldRegistration.Demand (HardeningPipeline.edges q.numerical))
    (made : demand.Generated P (NativeRoles.table G)) (tail : role q (members x)[i.val].1=demand.tail)
    (old : permits (demand.fee ε P (NativeRoles.table G)) x y) :
    permits (demand.fee ε P (NativeRoles.table G)) (place fees t x i) (place fees t y j) := by
  by_cases same : x=y
  · subst y
    exact NativeFiberRefinement.inside marks bill x _ _ (.inr (billed fees t x i demand made tail))
  · exact NativeFiberRefinement.outside marks bill x y same old _ _

end UndirectedSSSP.NativeMountedCopyFibers
