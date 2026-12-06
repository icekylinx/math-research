import NativeInducedParts
import NativeIntegerBuckets

/-! Propagate macro entrance bottlenecks through ordered ordinary blocks.
The local seed vector is read in compact original-vertex order. The
two-pass MST and its postorder/preorder gate pass allow an arbitrary
number of incoming weighted seeds without sorting their prices. -/
noncomputable section
namespace UndirectedSSSP.NativeGateBlockSweep
open scoped NNReal BigOperators
open OriginalSSSP (Edges)
open LocalArms (Uses)
open NativeLocalGatePass (Price)
open Bottleneck (Path)
variable {n m b : Nat} (es : Edges n m) (rank : Vector (Fin b) n)

def flags := es.map (fun e => decide (rank.get e.left=rank.get e.right))
abbrev Block := NativeBareComponents.Block es (flags es rank)
abbrev owner := NativeBareComponents.block es (flags es rank)
abbrev members := NativeBareComponents.groups es (flags es rank)
abbrev count (a : Block es rank) := NativeInducedParts.vertices es (flags es rank) a
abbrev graph := NativeInducedParts.graphs es (flags es rank)
abbrev site := NativeInducedParts.site es (flags es rank)
abbrev loc := NativeInducedParts.index es (flags es rank)
abbrev root (a : Block es rank) : Fin (count es rank a) := ⟨0,NativeInducedParts.positiveV es (flags es rank) a⟩

def pack (a : Block es rank) (seeds : Vector Price n) : Vector Price (count es rank a) :=
  ⟨(((members es rank).get a).map seeds.get).toArray,by simp [count,NativeInducedParts.vertices,members]⟩

theorem packed (a : Block es rank) (seeds : Vector Price n) (i : Fin (count es rank a)) :
    (pack es rank a seeds).get i=seeds.get (site es rank a i) := by
  change ((((members es rank).get a).map seeds.get).toArray)[i.val]'(by simp;exact i.isLt)=_
  rw [List.getElem_toArray,List.getElem_map]
  rfl

/-- Both directions can share the prebuilt local trees. -/
def trees := let graphs := graph es rank
  fun a : Block es rank => NativeLocalGatePass.tree (graphs a) (NativeInducedParts.connected es (flags es rank) a) (root es rank a)

def close : (a : Block es rank) → Vector Price n → Vector Price (count es rank a) :=
  let layouts := members es rank
  let graphs := graph es rank
  let forest := trees es rank
  fun a seeds =>
    let starts : Vector Price (count es rank a) := ⟨((layouts.get a).map seeds.get).toArray,by simp [layouts,count,NativeInducedParts.vertices,members]⟩
    let cost := NativeLocalGatePass.weights (graphs a)
    let saved := NativeTreeGates.prepare cost starts.get (forest a).tree
    (NativeTreeGates.emit saved ⊤ []).foldl (fun t e => t.set e.1.val e.2 e.1.isLt) (Vector.replicate _ ⊤)

def Inside (a : Block es rank) (allow : Price → Prop) (x y : Fin n) : Prop :=
  owner es rank x=a ∧ owner es rank y=a ∧ ∃i,Uses es x i y ∧ allow ((es.get i).weight:Price)

theorem closed (a : Block es rank) (seed : Vector Price n) (allow : Price → Prop)
    (down : ∀ {x y},x≤y → allow y → allow x) (finite : ¬allow ⊤) (v : Fin (count es rank a)) :
    allow ((close es rank a seed).get v) ↔ ∃u,owner es rank u=a ∧ allow (seed.get u) ∧
      Path (Inside es rank a allow) u (site es rank a v) := by
  let mark := flags es rank
  let p := graph es rank a
  let t := NativeInducedParts.connected es mark a
  let origin := root es rank a
  have raw := NativeLocalGatePass.exact p t origin (pack es rank a seed) allow down finite v
  change allow ((NativeLocalGatePass.output p t origin (pack es rank a seed)).get v) ↔ _
  rw [raw]
  constructor
  · rintro ⟨u,start,walk⟩
    refine ⟨site es rank a u,NativeInducedParts.site_owner ..,(packed es rank a seed u) ▸ start,?_⟩
    clear raw start
    induction walk with
    | nil => exact .nil _
    | @cons x y z edge _ ih =>
      obtain ⟨i,inc,low⟩ := edge
      refine .cons ⟨NativeInducedParts.site_owner ..,NativeInducedParts.site_owner ..,
        NativeInducedParts.row es mark a i,NativeInducedParts.up es mark a inc,?_⟩ ih
      exact (congrArg OriginalOutput.Edge.weight (NativeInducedParts.get es mark a i)) ▸ low
  · rintro ⟨u,where_,start,walk⟩
    refine ⟨loc es rank a u,?_,?_⟩
    · rw [packed]
      exact (congrArg (fun k => allow (seed.get k)) (NativeInducedParts.site_index es mark where_)).mpr start
    have move {x y} (p_ : Path (Inside es rank a allow) x y) :
        Path (fun l r => ∃i,Uses p l i r ∧ allow ((p.get i).weight:Price)) (loc es rank a x) (loc es rank a y) := by
      induction p_ with
      | nil => exact .nil _
      | @cons x y z edge _ ih =>
        obtain ⟨xl,yl,i,inc,small⟩ := edge
        have both := NativeInducedParts.endpoints es mark inc xl yl
        let j := NativeInducedParts.ordinal es mark a i both
        have id := NativeInducedParts.row_ordinal es mark a i both
        have price : (p.get j).weight=(es.get i).weight := (congrArg OriginalOutput.Edge.weight (NativeInducedParts.get es mark a j)).trans (congrArg (fun k => (es.get k).weight) id)
        exact .cons ⟨j,NativeInducedParts.down es mark a (id ▸ inc),price ▸ small⟩ ih
    have lifted := move walk
    exact (NativeInducedParts.index_site es mark a v) ▸ lifted

end UndirectedSSSP.NativeGateBlockSweep
