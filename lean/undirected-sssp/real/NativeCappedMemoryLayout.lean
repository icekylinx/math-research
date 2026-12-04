import NativeCappedCompiledShape
import NativeCappedMemoryExhaustion

/-! All actual boxed memory roots satisfy the ordered, confined lookup
contract of the temporal service theorem. The physical padding is
proved silent from the actual tape builder. -/

noncomputable section
set_option maxHeartbeats 2200000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeCappedMemoryLayout

open scoped NNReal
open NativeColdGeometry (Tree View Fits)
open NativeColdRegistration (Valid)
open NativePacketReady (Ready)
open NativeClockBlueprint (size)
open NativeColdBuild (Prepared Packet)
open NativeColdFrontier (Head)
open NativeColdOffers (Handles)
open NativeCappedOwnedRanks (Numbered)
open NativeCappedScopedRanks (Scoped)
open NativeCappedTemporalLayout (Layout)
open NativeClockGaps (Anchors Leg)
open NativeSplitBlocks (Index)
open OrderedCuts (rank)
open OriginalOutput (Graph)
open MarkTree (Site)
variable {A V I : Type} {G : Graph V ℝ≥0 I} {pts : Anchors A V} {h : Nat}
variable (slots : Handles A h) (fallback : A) (spare : Nat → ℝ≥0) (paths : ∀a b,Leg G pts a b) (reserve : Nat → ℝ)
variable (positive : ∀i,0≤reserve i)
local notation "lookup" => NativeColdGeometry.read slots.names

theorem whole {t : Tree} (span : NativeColdGeometry.Segment) (fit : Fits lookup 0 (rank.lpack t) (some span))
    (support : ∀(i : Index h) a,slots.names.get i=some a → i.val<rank.lpack t) :
    Scoped slots (NativeColdBuild.full h) span := by
  intro x a named
  have here : NativeColdIntervals.Includes (NativeColdBuild.full h) x := ⟨Nat.zero_le _,by
    change x.val≤2^h-1;have top := x.isLt;omega⟩
  refine ⟨fun _ => fit.2.2.2.2.2 x.val (Nat.zero_le _) (support _ _ named) ?_,fun _ => here⟩
  rw [NativeCappedCompiledDirectory.get,named];rfl

include positive in
theorem fromView (n k : Nat) {t : Tree} (v : View A none t) (table : Array (Option (Packet G pts)))
    (valid : Valid lookup reserve 0 0 v) (ready : Ready lookup fallback spare paths table v)
    (depth : size t≤k) (ids : size t≤n) (tape : rank.lpack t≤2^h) (name : Site t → Option A) (num : Numbered lookup 0 name)
    {p : NativeColdProgram.Program G pts h k t}
    (found : NativeColdBuild.fromView table (NativeColdOffsets.build h n (NativeColdAuxiliary.root v)) k v=some p)
    (support : ∀(i : Index h) a,slots.names.get i=some a → i.val<rank.lpack t) : Layout slots k p name := by
  have uniq := NativeCappedAuxNames.unique v valid
  cases v with
  | quiet t => cases k with
    | zero => trivial
    | succ k => unfold NativeColdBuild.fromView at found;obtain rfl := Option.some.inj found;trivial
  | real b j idx a => cases k with
    | zero => trivial
    | succ k => change some (Sum.inl (NativeColdProgram.Terminal.leaf b))=some p at found;obtain rfl := Option.some.inj found;trivial
  | clock w pos rad j span left right =>
    let hd := Head.clock w pos rad j span left right
    have fit := valid.2.2.2.1
    have last : span.last<2^h := fit.2.2.1.trans_le (by simpa using tape)
    have room : NativeColdAtlas.Holds (NativeColdBuild.full h) hd.segment :=
      ⟨Nat.zero_le _,by change span.last≤2^h-1;omega⟩
    obtain ⟨code,eq,_,geometry⟩ := NativeCappedCompiledNode.built slots fallback spare paths table reserve positive _ uniq n k hd
      (NativeColdBuild.full h) (p:=none) valid ready (.here _) depth (by simpa using ids) room name num
    obtain rfl := Option.some.inj (eq.symm.trans found)
    exact geometry (whole slots span (by simpa only [Nat.zero_add] using fit) support)

include positive in
theorem build (t : Tree) (widths : CompleteNativeGrid.PositiveWidths t) (tape : rank.lpack t≤2^h) (name : Site t → Option A)
    (num : Numbered lookup 0 name) (support : ∀(i : Index h) a,slots.names.get i=some a → i.val<rank.lpack t)
    (code : Prepared G pts h t) :
    let table := NativeCappedPrepared.packets fallback spare paths reserve slots.names t widths
    NativeColdBuild.build table reserve slots.names t widths=some code → Layout slots code.depth code.program name := by
  intro table got
  let geom := NativeColdGeometry.build reserve lookup none 0 0 t widths
  let bank := NativeColdOffsets.build h geom.nextNode (NativeColdAuxiliary.root geom.view)
  change (do let p ← NativeColdBuild.fromView table bank geom.nextNode geom.view
             pure (⟨geom.nextNode,bank.leaders,p⟩ : Prepared G pts h t))=some code at got
  cases issued : NativeColdBuild.fromView table bank geom.nextNode geom.view with
  | none => simp [issued] at got
  | some p =>
    rw [issued] at got;obtain rfl := Option.some.inj got
    have valid := NativeColdRegistration.registered reserve lookup none 0 0 t widths
    have measure : size t=geom.nextNode := by simpa [geom] using (NativeColdGeometry.measured reserve lookup none 0 0 t widths).1.symm
    have ready := NativePacketReady.materialized lookup fallback spare paths geom.view valid (n:=geom.nextNode) (by omega)
    exact fromView slots fallback spare paths reserve positive geom.nextNode geom.nextNode geom.view table valid ready measure.le measure.le tape name num issued support

open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters)
open NativeMemoryJobs (Forest Handle capacity)
variable {n m : Nat} {source : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es source}
variable (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (δ ε : ℝ) (slot : Fin (capacity q D))
local notation "H" => Handle q D
local notation "L" => NativeMemoryRegistration.raw q p D δ ε slot
local notation "graph" => OriginalRows.graph (HardeningPipeline.edges q.numerical)
local notation "anchors" => NativeCappedMemory.anchors q p D
local notation "J" => NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count

theorem actual (spare : Nat → ℝ≥0) (roads : ∀a b,Leg graph anchors a b) (reserve : Nat → ℝ) (positive : ∀i,0≤reserve i)
    (j : J) (listed : j∈(L).jobs) (code : Prepared graph anchors (NativeColdLeaves.width j.original.tree) j.original.tree) :
    let slots := NativeColdMount.slots q p D δ ε slot j listed
    let widths := NativeClockMemory.positive q p D δ ε slot j listed
    let table := NativeCappedPrepared.packets (L).source spare roads reserve slots.names j.original.tree widths
    NativeCappedMemory.prepare q p D δ ε slot table reserve j listed=some code →
      Layout slots code.depth code.program j.original.location.handle := by
  intro slots widths table got
  apply build slots (L).source spare roads reserve positive j.original.tree widths (Nat.le_of_lt Nat.lt_log2_self) _ _ _ code got
  · intro x;rw [Nat.zero_add];exact (NativeColdGeometry.physical j.original.tree j.original.location.handle x).symm
  · intro i a named
    by_contra outside
    have absent := NativeColdLeaves.virtual j.original.tree j.original.location.handle i (Nat.le_of_not_gt outside)
    have impossible := named.symm.trans absent
    contradiction

end UndirectedSSSP.NativeCappedMemoryLayout
