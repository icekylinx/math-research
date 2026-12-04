import NativeSubatomStrictReplay

/-! A strict child of an actual positive parent has one true cut
name on all its real copies. Conversely, two real copies with one
true cut name always lie in a common strict rounded subtree. Thus a
strictly cheap planning row crossing actual children strictly
increases the existing integer topological key. -/
noncomputable section
namespace UndirectedSSSP.NativeSubatomStrictChildren
open scoped NNReal
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeMergeHierarchy (Tree Link Arc)
open NativeSubatomPhysicalForest (Row Branch source rows forest)
open NativeSubatomPricedForest (fee)
open NativeSubatomMergeEdges (Point real events)
open NativeSubatomIsolatedReplay (priced)
open NativeSubatomStrictReplay (cut)
open NativeSubatomReplayExchange (kept)
open Bottleneck (Path)
variable {n m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n) (j : Nat)
set_option quotPrecheck false
local notation "src" => source es conn s j
local notation "R" => Row es conn s j
local notation "H" => fee es conn s j
local notation "E" => rows es conn s j
local notation "F" => forest es conn s j
local notation "raw" => events es conn s j

def mark (h : ℝ≥0) (e : R) : ℝ≥0 := if H e<h then 0 else 1

def nodes (h : ℝ≥0) := (F).map (priced (NativeSubatomZeroBuckets.bit (mark es conn s j h)))

theorem affordable (h : ℝ≥0) (e : R) : NativeSubatomZeroBuckets.bit (mark es conn s j h) e<1 ↔ H e<h := by
  rw [NativeSubatomZeroBuckets.low]
  by_cases low : H e<h <;> simp [mark,low]

theorem partition (h : ℝ≥0) : ((nodes es conn s j h).flatMap Tree.leaves).Perm (List.finRange (4*n+n)) := by
  simpa only [nodes,List.flatMap_map,Function.comp_def,NativeSubatomZeroBuckets.leaves] using NativeSubatomPhysicalForest.partition es conn s j

theorem joined (h : ℝ≥0) (t : Branch es conn s j) (mem : t∈nodes es conn s j h) : t.Joined := by
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp mem
  exact NativeSubatomZeroBuckets.joined _ _ (NativeSubatomPhysicalForest.joined es conn s j u hu)

theorem together (h : ℝ≥0) (x y : Fin (4*n)) (eq : NativeSubatomCutOrder.name es conn s j (cut h) x=NativeSubatomCutOrder.name es conn s j (cut h) y) :
    NativeForestLinkCuts.Rel (nodes es conn s j h) 1 (real x) (real y) := by
  have w := NativeSubatomStrictReplay.names es conn s j h eq
  apply NativeForestLinkCuts.global _ (joined es conn s j h) (partition es conn s j h) 1
  apply w.mono
  rintro a b ⟨e,present,small,ends⟩
  have inF : e∈(F).flatMap Tree.links := by
    change e∈(NativeMergeHierarchy.forest (NativeMergeCost.build _).1).flatMap Tree.links
    rw [NativeMergeCost.exact];exact present
  obtain ⟨u,inU,sub⟩ := List.mem_flatMap.mp inF
  let level := NativeSubatomZeroBuckets.bit (mark es conn s j h)
  refine ⟨⟨e.tail,e.head,e.id,level e⟩,List.mem_flatMap.mpr ⟨priced level u,List.mem_map.mpr ⟨u,inU,rfl⟩,?_⟩,(affordable es conn s j h e).mpr small,ends⟩
  rw [NativeSubatomIsolatedReplay.links]
  exact List.mem_map.mpr ⟨e,sub,rfl⟩

theorem apart (h : ℝ≥0) (a b : Branch es conn s j) (inA : a∈NativeCutComponents.cuts (nodes es conn s j h) 1)
    (inB : b∈NativeCutComponents.cuts (nodes es conn s j h) 1) (diff : a≠b) (x y : Fin (4*n))
    (left : real x∈a.leaves) (right : real y∈b.leaves) : NativeSubatomCutOrder.name es conn s j (cut h) x≠NativeSubatomCutOrder.name es conn s j (cut h) y := by
  intro eq
  let ts := nodes es conn s j h
  have clean := (partition es conn s j h).nodup_iff.mpr (List.nodup_finRange _)
  have both := (NativeCutComponents.component ts clean 1 a inA _ left _).mp (together es conn s j h x y eq)
  exact diff (NativeCutComponents.unique _ (NativeCutComponents.names ts 1 ▸ clean) a b inA inB _ both right)

theorem internal (l r : Branch es conn s j) (q : R) (join : (Tree.join l q r).Joined) (order : (Tree.join l q r).Ordered)
    (sub : (Tree.join l q r).links⊆E) (t : Branch es conn s j) (connected : t.Joined)
    (below : t.links⊆(Tree.join l q r).links) (cheap : ∀e∈t.links,H e<H q) (x y : Fin (4*n)) (left : real x∈t.leaves) (right : real y∈t.leaves) :
    NativeSubatomCutOrder.name es conn s j (cut (H q)) x=NativeSubatomCutOrder.name es conn s j (cut (H q)) y := by
  have ordinal (e : R) (mem : e∈t.links) : e.height<q.height+1 := by
    rcases List.mem_cons.mp (below mem) with eq|child
    · rw [eq];exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_le (order.2.2 e child)
  have w := NativeForestLinkCuts.connect t connected (q.height+1) ordinal _ _ left right
  apply (NativeSubatomMergeCuts.exact es conn s j (cut (H q)) (NativeSubatomStrictReplay.down _) (NativeSubatomStrictReplay.finite _) _ _).mp
  apply w.mono
  rintro u v ⟨e,mem,_,dirs⟩
  have low := NativeSubatomStrictReplay.reflected es conn s j l r q join order sub e (below mem) (cheap e mem)
  have registered := NativeSubatomPricedForest.registered es conn s j e (sub (below mem))
  rw [NativeSubatomPricedForest.actual] at registered
  exact ⟨_,NativeSubatomZeroNames.seen es conn s j e.id,decide_eq_true (WithTop.coe_lt_coe.mpr low),by simpa only [←registered.1,←registered.2.1] using dirs⟩

theorem forward (h : ℝ≥0) (a b : Branch es conn s j) (inA : a∈NativeCutComponents.cuts (nodes es conn s j h) 1)
    (inB : b∈NativeCutComponents.cuts (nodes es conn s j h) 1) (diff : a≠b)
    (e : LocalCopies.Arc n m) (mem : e∈NativeSubatomProgram.rows es conn s j) (cheap : NativeWideBlocks.price es e<h)
    (left : real (NativeWideBlocks.index e.tail)∈a.leaves) (right : real (NativeWideBlocks.index e.head)∈b.leaves) :
    NativeSubatomCutOrder.key es conn s j (cut h) (NativeWideBlocks.index e.tail)<NativeSubatomCutOrder.key es conn s j (cut h) (NativeWideBlocks.index e.head) := by
  have key := NativeSubatomCutOrder.row es conn s j (cut h) (NativeSubatomStrictReplay.down _) (NativeSubatomStrictReplay.finite _) e mem (decide_eq_true (WithTop.coe_lt_coe.mpr cheap))
  exact lt_of_le_of_ne key.1 (fun eq => apart es conn s j h a b inA inB diff _ _ left right (key.2 eq))

end UndirectedSSSP.NativeSubatomStrictChildren
