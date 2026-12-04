import NativeSubatomSparseBoundary

/-! The actual sparse graph of the ordinary builder is acyclic.
Each measured planning occurrence strictly advances the true
topological key. Consecutive occurrences at the same compact child
read the same key, as their actual group addresses share a strict
class. The SCC traversal therefore gives a legal order. -/
noncomputable section
namespace UndirectedSSSP.NativeSubatomSparseOrder
open scoped NNReal
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeCheapSiblingOrder (CheapRow indexed)
open NativeSubatomSparseInput (graph rows height planning)
open NativeMergeHierarchy (Acyclic)
open NativeSCCDFS (Edge)
open NativeLocalGatePass (Price)
open NativeSubatomSparseBoundary (allow)
open Bottleneck (Path)
variable {n m v c : Nat} {D : Type*}

theorem dag (xs : List (CheapRow v c D)) (lo hi : CheapRow v c D→Nat)
    (strict : ∀e∈xs,lo e<hi e) (chain : ∀a∈xs,∀b∈xs,a.head=b.tail → hi a=lo b) : Acyclic (indexed xs false) := by
  have edge {x y} (step : Edge (indexed xs false) x y) : ∃e∈xs,e.tail=x ∧ e.head=y :=
    (NativeCheapSiblingOrder.indexed_exact _ false x y).mp step
  have bound {x y} (w : Path (Edge (indexed xs false)) x y) (a : CheapRow v c D) (am : a∈xs) (start : a.head=x)
      (b : CheapRow v c D) (bm : b∈xs) (stop : b.tail=y) : hi a≤lo b := by
    induction w generalizing a with
    | nil => exact (chain a am b bm (start.trans stop.symm)).le
    | cons step _ ih =>
      obtain ⟨e,inE,src,dst⟩ := edge step
      exact (chain a am e inE (start.trans src.symm)).le.trans ((strict e inE).le.trans (ih e inE dst stop))
  intro x y step back
  obtain ⟨e,seen,l,r⟩ := edge step
  exact (strict e seen).not_ge (bound back e seen r e seen l)

variable (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n) (j : Nat)
set_option quotPrecheck false
local notation "G" => graph es conn s j
local notation "E" => rows es conn s j
local notation "h" => height es conn s j
local notation "data" => planning es conn s j
local notation "ptr" => NativeSubatomSparseInput.place es conn s j
local notation "B" => (NativeSubatomEventOrder.schedule es conn s j).length
local notation "C" => (NativeCatalogBoundaries.catalog E).slots+1
local notation "R" => CheapRow (4*n) C Price
local notation "owners" => (NativeGroupProjection.owners E).get
local notation "loc" => NativeGroupProjection.place E ([] : List (NativeBucketQueries.Ask _ B Unit))
local notation "K" => NativeSubatomCutOrder.key es conn s j
local notation "mode" => allow es conn s j

def rank (c : Fin C) (v : Fin (4*n)) := K (mode (owners c)) v

theorem receipt (e : R) (present : e∈G) :
    rank es conn s j e.tail e.old.tail<rank es conn s j e.head e.old.head ∧
    ∃k,owners e.tail=k ∧ owners e.head=k ∧ loc k (ptr e.old.tail)=some e.tail ∧
      ∀w,loc k (ptr w)=some e.head → rank es conn s j e.head e.old.head=rank es conn s j e.head w := by
  obtain ⟨a,used,rfl⟩ := List.mem_map.mp present
  have address := NativeSparseGroupGraph.retained E ptr h data a used
  obtain ⟨cheap,tail,head,left,right,different⟩ := address
  obtain ⟨apart,answer⟩ := NativeSubatomSparseQueries.landing E ptr h data a used
  let x := ((data).get a.id).tail
  let y := ((data).get a.id).head
  obtain ⟨dist,_,steady⟩ := NativeSubatomSparseBoundary.trueNames es conn s j a.boundary x y apart answer
  let planningRows := NativeSubatomProgram.rows es conn s j
  let old := planningRows.get a.id
  have row : (data).get a.id=⟨NativeWideBlocks.index old.tail,NativeWideBlocks.index old.head,(NativeWideBlocks.price es old:Price),
      NativeWideBlocks.reset (NativeSubatomProgram.q es conn s j).macros.get old⟩ := by
    let encode (z : LocalCopies.Arc n m) : ShadowCompiler.Row (Fin (4*n)) Price :=
      ⟨NativeWideBlocks.index z.tail,NativeWideBlocks.index z.head,(NativeWideBlocks.price es z:Price),
        NativeWideBlocks.reset (NativeSubatomProgram.q es conn s j).macros.get z⟩
    have fit : a.id.val<(planningRows.map encode).length := by rw [List.length_map];exact a.id.isLt
    have val : (data).get a.id=(planningRows.map encode)[a.id.val]'fit := rfl
    exact val.trans (List.getElem_map (f:=encode) (l:=planningRows) (i:=a.id.val))
  have low : mode a.boundary (NativeWideBlocks.price es old)=true := by
    rw [row] at cheap
    exact decide_eq_true cheap
  have forward := NativeSubatomCutOrder.row es conn s j (mode a.boundary) (NativeSubatomSparseBoundary.down es conn s j a.boundary)
    (NativeSubatomSparseBoundary.finite es conn s j a.boundary) old (List.get_mem _ a.id) low
  have px : x=NativeWideBlocks.index old.tail := congrArg ShadowCompiler.Row.tail row
  have py : y=NativeWideBlocks.index old.head := congrArg ShadowCompiler.Row.head row
  rw [←px,←py] at forward
  let ca := NativeGroupProjection.address E a.tail
  let cb := NativeGroupProjection.address E a.head
  have first : owners ca=a.boundary := (NativeGroupProjection.owner_at E _).trans tail
  have last : owners cb=a.boundary := (NativeGroupProjection.owner_at E _).trans head
  have atX : loc a.boundary (ptr x)=some ca := NativeGroupProjection.placed E _ _ _ _ tail left
  have atY : loc a.boundary (ptr y)=some cb := NativeGroupProjection.placed E _ _ _ _ head right
  change K (mode (owners ca)) x<K (mode (owners cb)) y ∧ _
  rw [first,last]
  refine ⟨lt_of_le_of_ne forward.1 (fun eq => dist (forward.2 eq)),a.boundary,first,last,atX,?_⟩
  intro w same
  have connected := (NativeGroupProjection.classes E _ _ _ _ _ _ atY same).mp rfl
  have keyed := NativeSubatomCutClasses.identified es conn s j (mode a.boundary) (NativeSubatomSparseBoundary.down es conn s j a.boundary)
    (NativeSubatomSparseBoundary.finite es conn s j a.boundary) (steady w connected)
  change K (mode (owners cb)) y=K (mode (owners cb)) w
  rw [last]
  exact keyed

theorem acyclic : Acyclic (indexed G false) := by
  apply dag G (fun e => rank es conn s j e.tail e.old.tail) (fun e => rank es conn s j e.head e.old.head) (fun e mem => (receipt es conn s j e mem).1)
  intro a ma b mb equal
  obtain ⟨k,_,dst,_,steady⟩ := (receipt es conn s j a ma).2
  obtain ⟨u,src,_,atB,_⟩ := (receipt es conn s j b mb).2
  have slots := congrArg owners equal
  rw [dst,src] at slots
  rw [←slots,←equal] at atB
  rw [←equal]
  exact steady _ atB

def order := NativeProjectedOrder.order G (acyclic es conn s j)

theorem legal (e : R) (mem : e∈G) (i k : Fin C) (tail : e.tail=(order es conn s j).get i) (head : e.head=(order es conn s j).get k) : i<k :=
  NativeProjectedOrder.forward G (acyclic es conn s j) e mem i k tail head

end UndirectedSSSP.NativeSubatomSparseOrder
