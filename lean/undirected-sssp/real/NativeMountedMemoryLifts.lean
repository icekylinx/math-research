import NativeMountedMemoryWord
import NativeMountedMemoryExterior
import NativeGraftSlots

/-! Transport numbered, copy-aware local words to the simultaneous
address theorem's ordered fiber semantics. Free inner turns and outer
phase changes advance the real old slot for their common base role. -/
noncomputable section
namespace UndirectedSSSP.NativeMountedMemoryLifts
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared Operation)
open NativeAtomBank (Bank Entry)
open NativeGraftedClocks (Forest)
open NativeMemoryGraft (Fees)
open NativeWideDefining (Vertex role)
open NativeZeroGraft (plain item)
open NativeOrdinaryGraftedService (field address)
open NativeMountedCopyMemory (Piece pieces atRoot)
open NativeGraftMoves (Port)
open NativeMountedMemoryCoverage (Routed)
open NativeMountedMemoryDirectory (Paid copy)
open NativeMountedMemorySlotBounds (label)
open NativeOldRegistration (Demand)
open OrderedCuts (rank permits)
open MarkTree (Site)
set_option quotPrecheck false
set_option maxHeartbeats 950000
set_option Elab.async false

inductive Letters {A K : Type} (row : K→Addresses.Row A) (allowed : Addresses.Row A→Prop) (source : A) :
    List K→{dst : A}→Addresses.Word allowed source dst→Prop where
  | nil : Letters row allowed source [] .nil
  | snoc {ids x} {previous : Addresses.Word allowed source x} (before : Letters row allowed source ids previous)
      (k : K) (seen : allowed (row k)) (atTail : (row k).tail=x) :
      Letters row allowed source (k::ids) (.snoc previous (row k) seen atTail)

variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : Prepared q (seed q limit) (back q limit)} {index : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} {bank : Bank q limit p index ε}
variable (fees : Fees q ε) (f : Forest bank) (eps : 0<ε)
local notation "N" => q.addresses.size
local notation "D" => NativeMountedCopyMemory.forest fees f eps
local notation "par" => NativeRadialCompiler.parameters N
local notation "T" => NativeRoles.table (NativeGroupedSolve.geometry q par)
local notation "roads" => NativeMountedExteriorInstall.install f eps
local notation "geom" => NativeGroupedSolve.geometry q par
local notation "G" => NativeWideRows.edges q 4
local notation "whole" => NativeWideBlocks.bank G (NativeWideRows.mesh q 4) (NativeWideRows.macroRow q)

local notation "marks" => NativeMarkedFiberJobs.marks (D).names
local notation "fibers" => NativeMarkedFiberJobs.table (D).count (D).names (D).fallback
local notation "addr" => NativeMarkedFiberJobs.location (D).count (D).names (D).fallback
local notation "copied" => NativeMountedMemoryDirectory.copy fees f eps
local notation "seat" => fun u : Vertex q × Fin 4 => (copied u).slot.val
local notation "basis" => NativeOldRegistration.base
local notation "live_" => NativeMarkedFiberJobs.live (D).count (D).names
local notation "shape" => fun i => (NativeMountedCopyMemory.atRoot (NativeMountedCopyMemory.pieces fees f eps) i).shape
local notation "E" => HardeningPipeline.edges q.numerical

theorem old {u : Vertex q × Fin 4} (on : live_ (copied u)=true) :
    (fibers).old (basis (role q u.1)) (seat u)=addr (copied u) := by
  let a := basis (role q u.1)
  let j := (copied u).slot
  let xs := NativeOldFibers.fiber (D).count marks a
  have bound : j.val<xs.size := of_decide_eq_true on
  have small : j.val≤xs.size-1 := by omega
  have equal : (fibers).slot a j.val=j := by
    apply Fin.ext
    change min j.val (xs.size-1)=j.val
    exact Nat.min_eq_left small
  change (fibers).location a ((fibers).slot a j.val)=(fibers).location a j
  rw [equal]

theorem order {u v : Vertex q × Fin 4} (paid : Paid fees f eps 0 u v) (roleEq : basis (role q u.1)=basis (role q v.1)) :
    seat u≤seat v := by
  let a := basis (role q v.1)
  let xs := NativeOldFibers.fiber (D).count marks a
  have ub : seat u<xs.size := by
    have got : seat u<(NativeOldFibers.fiber (D).count marks (basis (role q u.1))).size := of_decide_eq_true paid.first
    simpa only [roleEq] using got
  have vb : seat v<xs.size := of_decide_eq_true paid.last
  have ub0 : seat u<(NativeOldFibers.fiber (D).count marks (basis (role q u.1))).size := of_decide_eq_true paid.first
  have left := NativeMarkedFiberJobs.live_read (D).names (D).count (D).fallback (copied u) paid.first
  change addr (copied u)=(NativeOldFibers.fiber (D).count marks (basis (role q u.1)))[seat u]'(ub0) at left
  have leftAt : addr (copied u)=xs[seat u] := left.trans (getElem_congr_coll (congrArg (NativeOldFibers.fiber (D).count marks) roleEq))
  have right : addr (copied v)=xs[seat v] := NativeMarkedFiberJobs.live_read _ _ _ _ paid.last
  have forward := NativeGraftSlots.zero_order D _ _ (NativeMarkedFiberJobs.actual_mark _ _ _ _ paid.first).1 paid.transfer
  rw [leftAt,right] at forward
  by_contra! reverse
  have earlier := (NativeOldFibers.fiber_ordered (D).count marks a).rel_getElem_of_lt
    (by simpa using vb) (by simpa using ub) reverse
  have distinct := (NativeMarkedFiberJobs.leaf_keys (D).names (D).count a).rel_getElem_of_lt
    (by simpa using vb) (by simpa using ub) reverse
  exact distinct (NativeGraftSlots.pair_antisymm earlier forward)

theorem original {u v : Vertex q × Fin 4} (o : Demand E)
    (from_ : role q u.1=o.tail) (to_ : role q v.1=o.head)
    (billed : Paid fees f eps (o.fee ε (par).guard T) u v) :
    (o.row fibers ε (par).guard T).permits (seat u) (seat v) := by
  have l : basis (role q u.1)=o.tail := from_ ▸ NativeGraftLocations.tail_base o
  have h : basis (role q v.1)=o.head := to_ ▸ NativeGraftLocations.head_base o
  apply (NativeOldRegistration.test_exact shape ..).mp
  rw [←l,←h,old fees f eps billed.first,old fees f eps billed.last]
  exact billed.transfer

variable (η : ℝ) (e : Entry q limit p index ε)
local notation "rows" => e.out.base.cache.short
local notation "pick" => e.out.piece.block.names.get
variable (selected : NativeOldRegistration.Demand (HardeningPipeline.edges q.numerical)→Prop)
local notation "wordRows" => NativeOldRegistration.Rows fibers ε (par).guard T selected

local notation "letter" => fun k : Fin (rows).length => ((rows).get k).demand.row fibers ε (par).guard T

theorem interpret {u v ids} (walk : NativeMountedMemoryWord.Walk fees f eps η e u v ids) {src dst : NativeRoles.Address N}
    {word : Addresses.Word wordRows src dst} (spells : Letters letter wordRows src ids.reverse word) :
    ∃j≤seat v,Addresses.Lift (seat u) word j := by
  induction walk generalizing dst with
  | nil =>
    cases spells
    exact ⟨_,le_rfl,rfl⟩
  | turn prior same paid ih =>
    obtain ⟨j,low,lift⟩ := ih spells
    exact ⟨j,low.trans (order fees f eps paid (congrArg (fun x => basis (role q x)) same)),lift⟩
  | write k a b paid registered prior ih =>
    simp only [List.reverse_append,List.reverse_singleton,List.singleton_append] at spells
    cases spells
    rename_i before
    obtain ⟨j,low,lift⟩ := ih before
    have next := original fees f eps (u:=(pick ((rows).get k).fromPort,a)) (v:=(pick ((rows).get k).toPort,b)) ((rows).get k).demand ((rows).get k).fromRole ((rows).get k).toRole paid
    exact ⟨_,le_rfl,j,lift,(((rows).get k).demand.row fibers ε (par).guard T).earlier low next⟩

end UndirectedSSSP.NativeMountedMemoryLifts
