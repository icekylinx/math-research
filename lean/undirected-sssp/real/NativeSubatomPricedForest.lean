import NativeSubatomPhysicalForest
import NativeSubatomReplayFence
import NativeSubatomReplayExchange

/-! Numerical ordering and both original-cut conventions of the actual
locally staged union forest. A proof-only mark recovers each input
ordinal's producer stage. Real heights and original event data are
read directly from the materialized stream. -/
noncomputable section
namespace UndirectedSSSP.NativeSubatomPricedForest
open scoped NNReal
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeSubatomPhysicalForest (Slot Row Branch source rows forest)
open NativeSubatomEventOrder (Record schedule)
open NativeSubatomReplayStages (Item items Before)
open NativeSubatomReplayFence (area Safe)
open NativeSubatomIsolatedReplay (Fence)
open NativeMergeHierarchy (Tree Link)
open NativeSubatomMergeEdges (Point)
open Bottleneck (Path)
variable {n m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n) (j : Nat)
set_option quotPrecheck false
local notation "tape" => items es conn s j
local notation "src" => source es conn s j
local notation "R" => Row es conn s j
local notation "arcs" => rows es conn s j
local notation "ts" => forest es conn s j

theorem size : (tape).length=(schedule es conn s j).length := by
  simpa only [List.length_map] using congrArg List.length (NativeSubatomReplayStages.erases es conn s j)

def position (k : Slot es conn s j) : Fin (tape).length := ⟨k.val,k.isLt.trans_eq (size es conn s j).symm⟩
def item (k : Slot es conn s j) := (tape).get (position es conn s j k)
def fee (e : R) := ((src).get e.id).2

theorem actual (k : Slot es conn s j) : (item es conn s j k).2=(src).get k := by
  let i := position es conn s j k
  have mem : k.val<((tape).map Prod.snd).length := by rw [List.length_map];exact i.isLt
  have get := List.getElem_of_eq (NativeSubatomReplayStages.erases es conn s j) mem
  have plain : ((tape).get i).2=(schedule es conn s j).get k := by
    simpa only [List.getElem_map,List.get_eq_getElem,position,i] using get
  exact plain.trans (by rfl)

theorem registered (e : R) (inList : e∈arcs) :
    e.tail=(item es conn s j e.id).2.1.tail ∧ e.head=(item es conn s j e.id).2.1.head ∧ e.height=e.id.val := by
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp inList
  rw [actual]
  exact ⟨rfl,rfl,rfl⟩

theorem guarded (p q : R) (one : p∈arcs) (two : q∈arcs) (before : p.height≤q.height) :
    Safe es conn s j (item es conn s j p.id) (item es conn s j q.id) := by
  have order : p.id.val≤q.id.val := (registered es conn s j p one).2.2.symm ▸ (registered es conn s j q two).2.2 ▸ before
  have all := NativeSubatomStagePrices.order es conn s j
  have pi := NativeSubatomStageFacts.proper es conn s j (item es conn s j p.id) (List.get_mem _ _)
  have qi := NativeSubatomStageFacts.proper es conn s j (item es conn s j q.id) (List.get_mem _ _)
  rcases lt_or_eq_of_le order with less|equal
  · exact NativeSubatomReplayFence.safe es conn s j _ _ pi qi
      (List.pairwise_iff_getElem.mp all _ _ (position es conn s j p.id).isLt (position es conn s j q.id).isLt less)
  · have eq := congrArg (item es conn s j) (Fin.ext equal)
    rw [eq]
    exact NativeSubatomReplayFence.reflexive es conn s j _ qi

def zone (q : R) := area es conn s j (item es conn s j q.id)

theorem controls (q : R) (present : q∈arcs) : zone es conn s j q q.tail ∧
    ∀p∈arcs,p.height≤q.height → Fence (fee es conn s j) (zone es conn s j q) p q := by
  have atQ := registered es conn s j q present
  refine ⟨atQ.1.symm ▸ NativeSubatomReplayFence.starts es conn s j _ (NativeSubatomStageFacts.proper es conn s j _ (List.get_mem _ _)),?_⟩
  intro p raw le
  obtain ⟨flip,low⟩ := guarded es conn s j p q raw present le
  obtain ⟨l,r,_⟩ := registered es conn s j p raw
  refine ⟨by simpa only [zone,l,r] using flip,?_⟩
  intro inside
  have bound := (low (l ▸ inside)).1
  simpa only [fee,actual] using bound

def priced (t : Branch es conn s j) := NativeSubatomIsolatedReplay.priced (fee es conn s j) t

theorem ordered (t : Branch es conn s j) (present : t∈ts) : (priced es conn s j t).Ordered := by
  have used := present
  change t∈NativeMergeHierarchy.forest (NativeMergeCost.build _).1 at used
  rw [NativeMergeCost.exact] at used
  exact NativeSubatomIsolatedReplay.monotone arcs (fee es conn s j)
    (fun q mem => ⟨zone es conn s j q,controls es conn s j q mem⟩) t (NativeSubatomPhysicalForest.joined es conn s j t present)
    (NativeMergeHierarchy.forest_ordered _ (NativeSubatomPhysicalForest.ordered es conn s j) used)
    (fun _ link => NativeMergeHierarchy.forest_link (NativeSubatomPhysicalForest.ordered es conn s j) used link)

theorem cuts (allow : ℝ≥0→Prop) (down : ∀{a b},a≤b → allow b → allow a) (x y : Point n) :
    Path (NativeSubatomReplayExchange.Step (NativeSubatomReplayExchange.kept arcs) (fun r => allow (fee es conn s j r))) x y ↔
    Path (NativeSubatomReplayExchange.Step arcs (fun r => allow (fee es conn s j r))) x y :=
  NativeSubatomReplayExchange.cut arcs (NativeSubatomPhysicalForest.ordered es conn s j) _ (fun q mem => ⟨_,controls es conn s j q mem⟩) allow down x y

end UndirectedSSSP.NativeSubatomPricedForest
