import NativeSubatomClockMeetings
import NativeSubatomPlanningLegs
import NativeSubatomSparseBoundary

/-! The two actual catalog addresses and the original planning row
of a normalized request. At the last bucket its child equivalence
is exactly the full physical-root partition. -/
noncomputable section
namespace UndirectedSSSP.NativeSubatomClockReceipts
open scoped NNReal
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeMergeHierarchy (Tree Class)
open NativeCheapSiblingOrder (CheapRow)
open NativeLocalGatePass (Price)
open NativeSubatomMergeEdges (real)
open NativeSubatomPhysicalForest (Slot)
variable {n m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n) (j C : Nat) (pos : 0<C)
set_option quotPrecheck false
local notation "F" => NativeSubatomPhysicalForest.forest es conn s j
local notation "ts" => NativeSubatomClockRouting.forest es conn s j C pos
local notation "H" => NativeSubatomClockRouting.price es conn s j C pos
local notation "U" => NativeSubatomClockRouting.unit es conn s j C pos
local notation "E" => NativeSubatomClockRouting.rows es conn s j C pos
local notation "G" => NativeSubatomClockRouting.graph es conn s j C pos
local notation "bank" => NativeSubatomSparseInput.planning es conn s j
local notation "plan" => NativeSubatomProgram.rows es conn s j
local notation "B" => (NativeSubatomEventOrder.schedule es conn s j).length
local notation "sz" => (NativeCatalogBoundaries.catalog E).slots+1
local notation "S" => Slot es conn s j
local notation "R" => CheapRow (4*n) sz Price
local notation "at_" => NativeSubatomSparseInput.place es conn s j
local notation "owner" => (NativeGroupProjection.owners E).get
local notation "addr" => NativeGroupProjection.place E ([] : List (NativeBucketQueries.Ask _ B Unit))
local notation "st" => NativeSubatomClockMeetings.stage es conn s j C pos

structure Receipt (e : R) (k : Fin (B+1)) : Prop where
  source : owner e.tail=k
  dest : owner e.head=k
  start : addr k (at_ e.old.tail)=some e.tail
  stop : addr k (at_ e.old.head)=some e.head
  apart : at_ e.old.tail≠at_ e.old.head
  original : ∃a∈plan,NativeWideBlocks.index a.tail=e.old.tail ∧ NativeWideBlocks.index a.head=e.old.head ∧ ((NativeWideBlocks.price es a:ℝ≥0):Price)=e.old.cost
  cheap : e.old.cost<H k
  lca : (∃i : S,NativeIntegerRouting.locate E (at_ e.old.tail) (at_ e.old.head)=some i.val ∧ k=i.castSucc) ∨
    (NativeIntegerRouting.locate E (at_ e.old.tail) (at_ e.old.head)=none ∧ k=Fin.last B)

theorem receipt (e : R) (member : e∈G) : Receipt es conn s j C pos e (owner e.tail) := by
  rw [NativeSubatomClockRouting.actual] at member
  obtain ⟨a,used,rfl⟩ := List.mem_map.mp member
  obtain ⟨cheap,tail,head,left,right,_⟩ := NativeSparseGroupGraph.retained E at_ H bank a used
  obtain ⟨apart,answer⟩ := NativeSubatomSparseQueries.landing E at_ H bank a used
  have src := (NativeGroupProjection.owner_at E a.tail).trans tail
  have dst := (NativeGroupProjection.owner_at E a.head).trans head
  change Receipt es conn s j C pos (NativeSparseGroupGraph.cheap E bank a) (owner (NativeGroupProjection.address E a.tail))
  rw [src]
  refine ⟨src,dst,NativeGroupProjection.placed E _ _ _ _ tail left,NativeGroupProjection.placed E _ _ _ _ head right,apart,?_,cheap,answer⟩
  refine ⟨(plan).get a.id,List.get_mem _ a.id,?_⟩
  change NativeWideBlocks.index ((plan).get a.id).tail=((bank).get a.id).tail ∧ NativeWideBlocks.index ((plan).get a.id).head=((bank).get a.id).head ∧ _= ((bank).get a.id).cost
  rw [NativeSubatomPlanningLegs.read]
  exact ⟨rfl,rfl,rfl⟩

theorem external (x y : Fin (4*n)) : Class (NativeIntegerRouting.state E) (·<B) (at_ x) (at_ y) ↔
    NativeSubatomCutOrder.name es conn s j NativeSubatomSparseRoot.all x=NativeSubatomCutOrder.name es conn s j NativeSubatomSparseRoot.all y := by
  unfold NativeSubatomClockRouting.rows
  rw [NativeSubatomMeetingCuts.replay ts (NativeSubatomClockRouting.joined es conn s j C pos) (NativeSubatomClockRouting.ordered es conn s j C pos) (NativeSubatomClockRouting.partition es conn s j C pos),NativeSubatomSparseRoot.roots]
  constructor
  · rintro ⟨t,mem,yes⟩
    obtain ⟨v,inV,rfl⟩ := List.mem_map.mp mem
    obtain ⟨u,inU,rfl⟩ := List.mem_map.mp inV
    have both := Tree.cut_inside _ _ yes
    exact ⟨u,inU,NativeSubatomClockMeetings.raw es conn s j C pos u inU _ both.1,NativeSubatomClockMeetings.raw es conn s j C pos u inU _ both.2⟩
  · rintro ⟨t,mem,left,right⟩
    have cov := (NativeSubatomPositiveLeaves.actual es conn s j t mem).1
    have lx : at_ x∈(st t).leaves := (NativeSubatomOrdinalBands.leaves U none _).symm ▸ cov _ left
    have ly : at_ y∈(st t).leaves := (NativeSubatomOrdinalBands.leaves U none _).symm ▸ cov _ right
    refine ⟨st t,NativeSubatomClockMeetings.present es conn s j C pos t mem,?_⟩
    cases got : st t with
    | leaf a => rw [got] at lx ly;exact ⟨List.mem_singleton.mp lx,List.mem_singleton.mp ly⟩
    | join l e r => rw [got] at lx ly;exact .inr (.inr ⟨e.height.isLt,lx,ly⟩)

end UndirectedSSSP.NativeSubatomClockReceipts
