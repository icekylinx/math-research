import NativeSubatomEventOrder
import NativeSubatomEventStream

/-! Retain the producer block of each stage for the proof of local
order. Erasing these integer marks recovers the literal execution
stream. No comparison between unrelated private grids is needed. -/
noncomputable section
namespace UndirectedSSSP.NativeSubatomReplayStages
open scoped NNReal
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeSubatomBlockRadii (Block)
open NativeSubatomTinyParts (Tiny)
open NativeSubatomEventOrder (Record internal owners scatter privateIndex)
variable {n m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n) (j : Nat)
set_option quotPrecheck false
local notation "C" => Tiny es conn s j
local notation "B" => Block es conn s j
local notation "T" => NativeSubatomTreeRows.Ord es conn s j
local notation "rs" => internal es conn s j
local notation "codes" => NativeSubatomRoundedInner.run es conn s j
local notation "priv" => NativeSubatomLocalGrid.grids es conn s j

inductive Stage (A D : Type*) where
  | tiny (a : A)
  | privateBlock (b : D)
  | shared
  deriving DecidableEq

abbrev Tag := Stage (Tiny es conn s j) (Block es conn s j)
abbrev Item := Tag es conn s j × Record es conn s j

def small :=
  let sorted := NativeSubatomTinySort.run es conn s j
  let src := rs
  (List.finRange sorted.size).flatMap (fun c => (sorted.get c).1.map (fun k => ((Stage.tiny c : Tag es conn s j),src.get k)))

def local_ :=
  let cls := codes
  let locals := priv
  let src := rs
  let grouped := owners es conn s j
  (List.finRange grouped.size).flatMap fun c =>
    let width := (locals.get c).values.size
    let ids := scatter (width+1) (fun i => privateIndex width (cls.get i).1) (grouped.get c)
    ids.map fun k => ((Stage.privateBlock c : Tag es conn s j),src.get k)

def large := (NativeSubatomEventOrder.global es conn s j).map (fun r => ((Stage.shared : Tag es conn s j),r))

def items := small es conn s j ++ local_ es conn s j ++ large es conn s j

theorem erases : (items es conn s j).map Prod.snd=NativeSubatomEventOrder.schedule es conn s j := by
  unfold items small local_ large NativeSubatomEventOrder.schedule NativeSubatomEventOrder.tiny NativeSubatomEventOrder.middle
  simp only [List.map_append,List.map_flatMap,List.map_map,Function.comp_def]
  simp

def Before (left right : Item es conn s j) : Prop :=
  match left.1,right.1 with
  | .tiny a,.tiny b => a=b → left.2.2≤right.2.2
  | .privateBlock a,.privateBlock b => a=b → left.2.2≤right.2.2
  | .shared,.shared => left.2.2≤right.2.2
  | .tiny _,_ | .privateBlock _,.shared => True
  | _,_ => False

theorem blocks {A V : Type*} {f : A→List V} {groups : List A} {r : V→V→Prop}
    (unique : groups.Nodup) (inside : ∀c∈groups,(f c).Pairwise r)
    (apart : ∀c∈groups,∀d∈groups,c≠d → ∀a∈f c,∀b∈f d,r a b) : (groups.flatMap f).Pairwise r := by
  apply List.pairwise_flatMap.mpr
  exact ⟨inside,unique.imp_of_mem (fun {_ _} ha hb ne => apart _ ha _ hb ne)⟩

theorem low (c : C) {k : T} (stored : k∈((NativeSubatomTinySort.run es conn s j).get c).1) :
    ((rs).get k).2=((NativeSubatomTinyParts.graph es conn s j).get k).weight := by
  have small := (NativeSubatomTinySort.sorted es conn s j c).1.mem_iff.mp stored
  have cheap := ((NativeSubatomTreeRows.lowAt es conn s j c k).mp small).1
  have exact_ := (NativeSubatomEventStream.exactCode es conn s j k).mpr cheap
  rw [(NativeSubatomEventOrder.inside es conn s j k).2,exact_]
  rfl

theorem smallSorted : (small es conn s j).Pairwise (Before es conn s j) := by
  apply blocks (List.nodup_finRange _) _ _
  · intro c _
    rw [List.pairwise_map]
    apply (NativeSubatomTinySort.sorted es conn s j c).2.1.imp_of_mem
    intro a b ha hb le _
    exact (low es conn s j c ha).trans_le (le.trans_eq (low es conn s j c hb).symm)
  · rintro c _ d _ neq a ina b inb
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp ina
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp inb
    exact fun h => (neq h).elim

end UndirectedSSSP.NativeSubatomReplayStages
