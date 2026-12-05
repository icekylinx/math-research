import NativeOrdinaryGraftedMetric
import NativeAtomCopyRuns

/-! Map original numbered rows to their true leaf pair in the complete
normalized shell, including long resets to the native inward portal. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryGraftedDispatch
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeWideDefining (Vertex)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Bank Entry)
open NativeGraftedClocks (Root)
open NativeOrdinaryGraftedService (field ordinary address)
open NativeOrdinaryGraftedMetric (normalize)
open NativeAtomCopyDispatch (digit)
open NativeZeroGraft (plain item)
open MarkTree (Site)
set_option quotPrecheck false
set_option maxHeartbeats 1000000

private theorem validAdvance {g : LocalCopies.Mesh n} {macroRow : Bool} {c d : LocalCopies.Copy n} {y : Fin n}
    (step : LocalCopies.advance g macroRow c y=some d) : LocalCopies.legal g c ∧ LocalCopies.legal g d := by
  by_cases legal : LocalCopies.legal g c
  · refine ⟨legal,?_⟩
    unfold LocalCopies.advance at step
    rw [ite_eq_left legal] at step
    cases macroRow with
    | true =>
      have eq : LocalCopies.native y .inward=d := Option.some.inj step
      exact eq ▸ LocalCopies.native_legal g y .inward
    | false =>
      simp only [Bool.false_eq_true,ite_false] at step
      split at step
      next h =>
        obtain rfl := Option.some.inj step
        apply LocalCopies.address_legal g h.2
        intro zero
        have far : ¬LocalCopies.near g c.site y := fun h => (not_lt_of_ge zero.le) h.2.1
        simp [LocalCopies.nextMemory,far]
      next => contradiction
  · simp [LocalCopies.advance,legal] at step

private theorem validArc {M N : Nat} {g : LocalCopies.Mesh N} {es : OriginalSSSP.Edges N M}
    {mac : Fin M→Bool} {a : LocalCopies.Arc N M} (saved : a∈NativeWideBlocks.bank es g mac) :
    LocalCopies.legal g a.tail ∧ LocalCopies.legal g a.head := by
  rcases List.mem_append.mp saved with physical|turn
  · obtain ⟨i,_,edge⟩ := List.mem_flatMap.mp physical
    have scatter {x y} (hit : a∈LocalCopies.scatter g mac i x y) :
        LocalCopies.legal g a.tail ∧ LocalCopies.legal g a.head := by
      obtain ⟨c,_,got⟩ := List.mem_filterMap.mp hit
      cases step : LocalCopies.advance g (mac i) c y with
      | none => simp [step] at got
      | some d =>
        have eq : (⟨c,some i,d⟩ : LocalCopies.Arc N M)=a := by simpa [step] using got
        exact eq ▸ validAdvance step
    exact (List.mem_append.mp edge).elim scatter scatter
  · obtain ⟨x,_,atX⟩ := List.mem_flatMap.mp turn
    obtain ⟨c,_,step⟩ := List.mem_filterMap.mp atX
    split at step
    next ok =>
      obtain rfl := Option.some.inj step
      exact ⟨ok.2,LocalCopies.native_legal g x .outward⟩
    next => contradiction

theorem ends {N M : Nat} (es : OriginalSSSP.Edges N M) (conn : TruncatedPrim.Connected (OriginalLocal.tagged es))
    (src : Fin N) (j : Nat) (a : LocalCopies.Arc N M) (saved : a∈NativeSubatomProgram.rows es conn src j) :
    LocalCopies.legal (NativeSubatomProgram.grid es conn src j) a.tail ∧
      LocalCopies.legal (NativeSubatomProgram.grid es conn src j) a.head := by
  obtain ⟨real,_⟩ := List.mem_filter.mp saved
  unfold NativeDistortedBank.rows at real
  rw [NativeLocalStateBank.bank_exact] at real
  exact validArc real

variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : Prepared q (seed q limit) (back q limit)} {index : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} {bank : Bank q limit p index ε}
variable (r : Root bank) (z : Site (plain r.shell)) (e : Entry q limit p index ε)
  (hit : (item r.shell z).cell=some e) (cp : 0<e.out.value)
local notation "cache" => e.out.base.cache
local notation "part" => NativeAtomServiceGraph.block cache
local notation "entry" => NativeAtomServiceGraph.entrance cache
local notation "E" => NativeAtomServiceGraph.localGraph cache (ε/65)
local notation "conn" => NativeAtomServiceGraph.connected cache (ε/65)
local notation "src" => entry e.out.piece.atom.anchor
local notation "j" => (NativeAtomOrdinaryWord.scale q).rank
local notation "ops" => (cache).short
local notation "wires" => NativeSubatomProgram.rows E conn src j
local notation "par" => NativeRadialCompiler.parameters q.addresses.size
local notation "geom" => NativeGroupedSolve.geometry q par
local notation "price" => (fun (a : NativeOldRegistration.Demand (HardeningPipeline.edges q.numerical)) => a.fee ε (par).guard (NativeRoles.table geom))
variable (active : NativeLocalModes.mode (NativeAtomServiceGraph.block e.out.base.cache).size (NativeAtomOrdinaryWord.scale q).rank=.recursive)
  (eps : 0<ε) (actual : r.raw∈NativeBufferedForest.run q limit)

include hit active
theorem chosen : field (item r.shell z)=ordinary e cp := by
  unfold field
  rw [hit]
  simp only [dite_eq_left cp,ite_eq_left active]

include cp
variable (t : NativeOrdinaryGraftedMetric.Tape r)
local notation "name" => e.out.piece.block.names.get
local notation "where_" => (fun (i : Fin e.out.piece.block.size) (a : LocalCopies.Copy (part).size) =>
  normalize t eps actual (address r z (name i) (digit a)))

include actual
theorem visible (i : Fin e.out.piece.block.size) : name i∈NativeGraftedNames.labels (item r.shell z) := by
  let zone := item r.shell z
  have chosen : NativeAtomPockets.chosen bank zone.raw=some e := zone.stored.symm.trans hit
  obtain ⟨x,atX,warm,own⟩ := NativeAtomPockets.picked bank zone.raw chosen
  apply (NativeGraftedNames.label _ _).mpr
  apply (NativeBufferedCuts.closed (NativeVariableCenters.actual_read q p e.stored) zone.raw
    (r.kept actual z) own atX warm (.inr (name i))).mpr
  exact ⟨name i,e.out.piece.names ▸ List.get_mem _ _,rfl⟩

theorem occupied (i : Fin e.out.piece.block.size) (a : LocalCopies.Copy (part).size)
    (from_ : a.site=entry i) (legal : LocalCopies.legal (NativeSubatomProgram.grid E conn src j) a) :
    let x := address r z (name i) (digit a)
    (name i,digit a) ∈ t.bins.get ⟨OrderedCuts.rank x,OrderedCuts.rank_lt x⟩ := by
  rw [t.emitted]
  apply NativeOrdinaryGraftedMetric.contains
  · exact visible r z e hit cp active actual i
  · rw [chosen r z e hit cp active]
    exact NativeOrdinaryGraftedService.slot_legal e cp i a from_ legal

local notation "locator" => NativeOrdinaryAddresses.address
  (NativeClippedDiscovery.tree E e.out.value conn src j 4 (by decide) cp)
  (NativeClippedDiscovery.complete E e.out.value conn src j 4 (by decide) cp)

local notation "atPort" => (fun (i : Fin e.out.piece.block.size) (a : LocalCopies.Copy (part).size) =>
  address r z (name i) (digit a))

omit actual in
private theorem transport (fee : ℝ) (i k : Fin e.out.piece.block.size)
    (a b : LocalCopies.Copy (part).size) (L : a.site=entry i) (R : b.site=entry k)
    (paid : OrderedCuts.permits fee (locator (NativeSubatomBusinessRows.handle E conn src j a))
      (locator (NativeSubatomBusinessRows.handle E conn src j b))) :
    OrderedCuts.permits fee (atPort i a) (atPort k b) := by
  let test := fun block : NativeOrdinaryGraftedService.Block q => OrderedCuts.permits fee
    (block.enter (name i) (digit a)) (block.enter (name k) (digit b))
  have one := NativeOrdinaryGraftedService.slot_read e cp i a L
  have two := NativeOrdinaryGraftedService.slot_read e cp k b R
  have check : test (ordinary e cp) := (congrArg₂ (OrderedCuts.permits fee) one two).mpr paid
  have accepted : test (field (item r.shell z)) := (congrArg test (chosen r z e hit cp active)).mpr check
  exact NativeZeroGraft.internal (fun zone => (field zone).tree) r.shell none z _ _ accepted

omit actual in
theorem mountedTurn (i : Fin (wires).length) (k : Fin e.out.piece.block.size)
    (code : ((wires).get i).id=none)
    (L : ((wires).get i).tail.site=entry k) (R : ((wires).get i).head.site=entry k) :
    let a := (wires).get i
    OrderedCuts.permits 0 (atPort k a.tail) (atPort k a.head) := by
  have receipt := NativeClippedRowPayments.wire E e.out.value conn src j 4 (by decide) cp (NativeAtomOrdinaryOffers.spans e cp) i
  rw [NativeSubatomBusinessRows.read] at receipt
  apply transport r z e hit cp active _ _ _ _ _ L R
  simpa only [NativeSubatomBusinessRows.view,NativeWideBlocks.price,code,Option.elim_none,NNReal.coe_zero] using receipt

omit actual in
theorem mountedShort (i : Fin (wires).length) (k : Fin (ops).length)
    (number : ((wires).get i).id=some (NativeAtomOrdinaryWord.rowId cache k))
    (left : ((wires).get i).tail.site=entry ((ops).get k).fromPort)
    (right : ((wires).get i).head.site=entry ((ops).get k).toPort) :
    let a := (wires).get i
    let op := (ops).get k
    OrderedCuts.permits (price op.demand) (atPort op.fromPort a.tail) (atPort op.toPort a.head) := by
  exact transport r z e hit cp active _ _ _ _ _ left right
    (NativeAtomCopyDispatch.paid e j 4 (by decide) cp i k number)

omit actual in
theorem mountedReset {op} (saved : op∈e.out.piece.atom.rows) (long : op∉ops)
    (a : LocalCopies.Copy (part).size) (left : a.site=entry op.fromPort) :
    OrderedCuts.permits (price op.demand) (atPort op.fromPort a)
      (atPort op.toPort (LocalCopies.native (entry op.toPort) .inward)) := by
  exact transport r z e hit cp active _ _ _ a (LocalCopies.native (entry op.toPort) .inward) left rfl
    (NativeAtomOrdinaryWord.long e 4 (by decide) cp saved long _)

theorem short (i : Fin (wires).length) (k : Fin (ops).length)
    (number : ((wires).get i).id=some (NativeAtomOrdinaryWord.rowId cache k))
    (left : ((wires).get i).tail.site=entry ((ops).get k).fromPort)
    (right : ((wires).get i).head.site=entry ((ops).get k).toPort) :
    let a := (wires).get i
    let op := (ops).get k
    OrderedCuts.permits (price op.demand) (where_ op.fromPort a.tail) (where_ op.toPort a.head) := by
  exact NativeOrdinaryGraftedMetric.paid t eps actual (mountedShort r z e hit cp active i k number left right)

theorem reset {op} (saved : op∈e.out.piece.atom.rows) (long : op∉ops)
    (a : LocalCopies.Copy (part).size) (left : a.site=entry op.fromPort) :
    OrderedCuts.permits (price op.demand) (where_ op.fromPort a)
      (where_ op.toPort (LocalCopies.native (entry op.toPort) .inward)) := by
  exact NativeOrdinaryGraftedMetric.paid t eps actual (mountedReset r z e hit cp active saved long a left)

end UndirectedSSSP.NativeOrdinaryGraftedDispatch
