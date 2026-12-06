import NativeAtomOrdinaryWord

/-! Forward short moves dispatch their original numbered operation at the
two actual retained copies. A centre shoulder or defining link is not a
business demand. The retained ordinal keeps parallel input occurrences
distinct. The launch and the physical target carry both copy layers. -/
noncomputable section
namespace UndirectedSSSP.NativeAtomCopyDispatch
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeAtomBank (Entry)
open NativeVariableCenters (Prepared)
open NativeShadowSeeds (seed back)
open NativeClockGaps (Anchors)
open NativeSubatomZeroNames (Cell)
open NativeSubatomBusinessRows (handle)
open NativeDemandWords (Request)
open NativeCopiedRows (Copy Placement Registered)
open LocalCopies (Arc)
set_option quotPrecheck false
set_option maxHeartbeats 400000

def digit (x : LocalCopies.Copy n) : Fin 4 :=
  ⟨NativeWideBlocks.slot x.phase x.adjacent,by cases v : x.phase <;> cases h : x.adjacent <;> decide⟩

def slot (outer : LocalCopies.Copy n) (inner : LocalCopies.Copy m) : Fin 16 :=
  ⟨4*(digit outer).val+(digit inner).val,by have := (digit outer).isLt;have := (digit inner).isLt;omega⟩

structure Move (edges : NativeRoles.Edges n m) (A : Type) where
  tail : A
  head : A
  fromSlot : Fin 16
  toSlot : Fin 16
  demand : NativeOldRegistration.Demand edges

def Move.original (x : Move edges A) : Option (Registered edges 16) :=
  match x.demand with
  | .original ordinal op => some ⟨ordinal,op,x.fromSlot,x.toSlot,x.fromSlot⟩
  | .host _ => none

/-- Dispatch the true original operation's donor, effect, edge number,
and physical price, or post the true host wake at the target copy. -/
def Move.batch {edges : NativeRoles.Edges n m} (cache : NativeRoles.Table n b) (layout : Placement n 16)
    (x : Move edges A) : Option (PhysicalBusiness.Batch (OriginalRows.graph edges) (@Copy.site n 16)) :=
  match x.demand with
  | .original ord op => (⟨ord,op,x.fromSlot,x.toSlot,x.fromSlot⟩ : Registered edges 16).batch cache layout
  | .host wake =>
    let sender : Copy n 16 := ⟨⟨wake.host,.hard⟩,x.fromSlot⟩
    let receiver : Copy n 16 := ⟨⟨wake.guest,.late⟩,x.toSlot⟩
    if layout.live sender && layout.live receiver then
      some ⟨sender,.direct sender.index.val,[.hostWake (NativeCopiedRows.fire cache layout receiver) wake.beta]⟩
    else none

variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {prepared : Prepared q (seed q limit) (back q limit)} {index : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} (e : Entry q limit prepared index ε) (j : Nat)
local notation "cache" => e.out.base.cache
local notation "part" => NativeAtomServiceGraph.block cache
local notation "entry" => NativeAtomServiceGraph.entrance cache
local notation "qcap" => e.out.value
local notation "par" => NativeRadialCompiler.parameters q.addresses.size
local notation "geom" => NativeGroupedSolve.geometry q par
local notation "graph" => NativeAtomServiceGraph.localGraph cache (ε/65)
local notation "conn" => NativeAtomServiceGraph.connected cache (ε/65)
local notation "src" => entry e.out.piece.atom.anchor
local notation "K" => (NativeBareComponents.partition (NativeSubatomZeroNames.graph graph conn src j)
  (NativeSubatomZeroNames.zero graph conn src j)).1
local notation "raw" => NativeSubatomProgram.rows graph conn src j
local notation "old" => handle graph conn src j
local notation "rows" => (cache).short
local notation "edges" => HardeningPipeline.edges q.numerical
local notation "outer" => (fun i => NativeWideBlocks.decode (e.out.piece.block.names.get i))

def make (a : Arc (part).size (cache).links.length) (r : Fin (rows).length) : Move edges (Fin K) :=
  let op := (rows).get r
  ⟨old a.tail,old a.head,slot (outer op.fromPort) a.tail,slot (outer op.toPort) a.head,op.demand⟩

def forward (short : Vector (NativeLocalCenters.Occurrence geom (NativeWideDefining.role q ∘ e.out.piece.block.names.get) (par).guard) (rows).length)
    (a : Arc (part).size (cache).links.length) : Option (Move edges (Fin K)) := do
  let id ← a.id
  if h : id.val<(rows).length then
    let r : Fin (rows).length := ⟨id.val,h⟩
    let op := short.get r
    if a.tail.site=entry op.fromPort ∧ a.head.site=entry op.toPort then
      some ⟨old a.tail,old a.head,slot (outer op.fromPort) a.tail,slot (outer op.toPort) a.head,op.demand⟩
    else none
  else none

def build :=
  let short := (rows).toArray.toVector
  (raw).filterMap (forward e j short)

def directory := BusinessIndex.bucketed (fun x : Move edges (Fin K) => some x.tail) (build e j)

theorem listed (a : Arc (part).size (cache).links.length) (saved : a∈raw) (r : Fin (rows).length)
    (number : a.id=some (NativeAtomOrdinaryWord.rowId cache r))
    (left : a.tail.site=entry ((rows).get r).fromPort) (right : a.head.site=entry ((rows).get r).toPort) :
    make e j a r∈(directory e j).get (old a.tail) := by
  rw [directory,BusinessIndex.bucketed_at,List.mem_filter]
  refine ⟨List.mem_filterMap.mpr ⟨a,saved,?_⟩,by simp [make]⟩
  unfold forward
  simp only [number]
  change (if h : r.val<(rows).length then _ else _) = _
  rw [dite_eq_left r.isLt]
  change (if a.tail.site=entry ((rows).get r).fromPort ∧ a.head.site=entry ((rows).get r).toPort then _ else _)=_
  rw [ite_eq_left ⟨left,right⟩]
  rfl

theorem count : (build e j).length≤8*(cache).links.length+4*(part).size :=
  (List.length_filterMap_le ..).trans (NativeSubatomProgram.row_count graph conn src j)

private theorem fee_mono {a b : ℝ} (le : a≤b) {t : MarkTree.Tree ℝ} (x y : MarkTree.Site t) :
    OrderedCuts.permits a x y→OrderedCuts.permits b x y := by
  induction t with
  | vertex => cases x;cases y;exact id
  | join l w r il ir =>
    cases x <;> cases y
    · exact il _ _
    · exact id
    · exact fun paid => paid.trans le
    · exact ir _ _

variable (C : Nat) (pos : 0<C) (qp : 0<e.out.value)
local notation "tree" => NativeClippedDiscovery.tree graph qcap conn src j C pos qp
local notation "full" => NativeClippedDiscovery.complete graph qcap conn src j C pos qp
local notation "place" => NativeOrdinaryAddresses.address tree full

theorem paid (i : Fin (raw).length) (r : Fin (rows).length)
    (number : ((raw).get i).id=some (NativeAtomOrdinaryWord.rowId cache r)) :
    let a := (raw).get i
    OrderedCuts.permits ((make e j a r).demand.fee ε (par).guard (NativeRoles.table geom))
      (place (old a.tail)) (place (old a.head)) := by
  have receipt := NativeClippedRowPayments.wire graph qcap conn src j C pos qp (NativeAtomOrdinaryOffers.spans e qp) i
  rw [NativeSubatomBusinessRows.read] at receipt
  let a := (raw).get i
  change OrderedCuts.permits ((NativeWideBlocks.price graph a:ℝ≥0):ℝ) (place (old a.tail)) (place (old a.head)) at receipt
  apply fee_mono _ _ _ receipt
  change ((NativeWideBlocks.price graph a:ℝ≥0):ℝ)≤((rows).get r).demand.fee ε (par).guard (NativeRoles.table geom)
  have tag : a.id=some (NativeAtomOrdinaryWord.rowId cache r) := number
  rw [NativeWideBlocks.price,tag]
  simp only [Option.elim_some,NativeAtomServiceGraph.read,NativeAtomOrdinaryWord.numbered]
  let support := NativeDemandWords.support geom ε (par).guard ((rows).get r).demand
  have base := NativeBaseForest.fee geom ε ε.coe_nonneg (par).guard (by norm_num [NativeRadialCompiler.parameters]) ((rows).get r).demand
  change (ε:ℝ)*(support:ℝ)/5≤_ at base
  change (((ε/65)*support:ℝ≥0):ℝ)≤_
  push_cast
  nlinarith only [base,mul_nonneg ε.coe_nonneg support.coe_nonneg]

end UndirectedSSSP.NativeAtomCopyDispatch
