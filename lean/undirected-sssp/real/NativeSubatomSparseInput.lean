import NativeSubatomOrdinalBands
import NativeSparseGroupGraph

/-! Build the actual integer bridge list and planning occurrences used
by the sparse sibling graph. A bucket reads its own real opening
price from a single original event slot, with an unbounded external
root. Every positive bridge keeps its two physical zero classes. -/
noncomputable section
namespace UndirectedSSSP.NativeSubatomSparseInput
open scoped NNReal
open NativeMergeHierarchy (Tree Link)
open NativeSubatomOrdinalBands (Sorted record)
open NativeSubatomPhysicalForest (Row Branch Slot source)
open NativeSubatomPositiveProjection (metric build)
open NativeSubatomZeroNames (Cell cell)
open NativeSubatomMergeEdges (Point real)
open NativeScaleRoots (Metric)
open NativeLocalGatePass (Price)
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
variable {n b k : Nat} (group : Fin n→Fin k) (level len : Link n (Fin b) Nat→ℝ≥0)

theorem sorted (t : Tree n (Fin b) Nat) (order : t.Ordered) (ord : ∀e∈t.links,e.height=e.id.val) :
    Sorted (metric group level len t) := by
  induction t with
  | leaf => trivial
  | join l e r il ir =>
    rw [metric]
    split
    · refine ⟨il order.1 (fun v h => ord v (List.mem_cons_of_mem _ (List.mem_append_left _ h))),
        ir order.2.1 (fun v h => ord v (List.mem_cons_of_mem _ (List.mem_append_right _ h))),?_⟩
      intro a inside
      have lower (z : Link n (Fin b) Nat) (seen : z∈l.links++r.links) : z.id≤e.id := by
        change z.id.val≤e.id.val
        rw [←ord z (List.mem_cons_of_mem _ seen),←ord e List.mem_cons_self]
        exact order.2.2 z seen
      rcases List.mem_append.mp inside with x|y
      · obtain ⟨z,present,match_⟩ := NativeSubatomPositiveProjection.original _ _ _ l a x
        exact match_.2.2.1 ▸ lower z (List.mem_append_left _ present)
      · obtain ⟨z,present,match_⟩ := NativeSubatomPositiveProjection.original _ _ _ r a y
        exact match_.2.2.1 ▸ lower z (List.mem_append_right _ present)
    · trivial

variable {m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n) (j : Nat)
set_option quotPrecheck false
local notation "base" => NativeSubatomPhysicalForest.forest es conn s j
local notation "F" => NativeSubatomPositiveCertificate.forest es conn s j
local notation "src" => source es conn s j
local notation "C" => (NativeBareComponents.partition (NativeSubatomZeroNames.graph es conn s j) (NativeSubatomZeroNames.zero es conn s j)).1
local notation "B" => (NativeSubatomEventOrder.schedule es conn s j).length
local notation "T" => Tree C (Slot es conn s j) Metric

def price (i : Slot es conn s j) := ((src).get i).2

theorem origins (t : T) (mem : t∈F) : Sorted t := by
  obtain ⟨u,inside,rfl⟩ := List.mem_map.mp mem
  have used := inside
  change u∈NativeMergeHierarchy.forest (NativeMergeCost.build _).1 at used
  rw [NativeMergeCost.exact] at used
  rw [NativeSubatomPositiveProjection.actual]
  exact sorted _ _ _ _ (NativeMergeHierarchy.forest_ordered _ (NativeSubatomPhysicalForest.ordered es conn s j) used)
    (fun e h => (NativeSubatomPhysicalForest.known es conn s j inside h).2.2)

def forest : List (Tree C (Slot es conn s j) (Fin B)) :=
  let prices := src
  (F).map (record (fun i : Slot es conn s j => (prices.get i).2) none)

def rows := (forest es conn s j).flatMap Tree.links

def height (h : Fin (B+1)) : Price :=
  if z : h.val<B then (price es conn s j ⟨h.val,z⟩:Price) else ⊤

def planning : Vector (ShadowCompiler.Row (Fin (4*n)) Price) (NativeSubatomProgram.rows es conn s j).length :=
  let arcs := NativeSubatomProgram.rows es conn s j
  ⟨(arcs.map (fun a => (⟨NativeWideBlocks.index a.tail,NativeWideBlocks.index a.head,((NativeWideBlocks.price es a:ℝ≥0):Price),NativeWideBlocks.reset (NativeSubatomProgram.q es conn s j).macros.get a⟩ :
    ShadowCompiler.Row (Fin (4*n)) Price))).toArray,by simp [arcs]⟩

def place (x : Fin (4*n)) : Cell es conn s j := cell es conn s j (real x)

def graph :=
  let data := planning es conn s j
  let positions := place es conn s j
  let bridges := rows es conn s j
  NativeSparseGroupGraph.graph bridges positions (height es conn s j) data

theorem ordered (t : Tree C (Slot es conn s j) (Fin B)) (mem : t∈forest es conn s j) : t.Ordered := by
  obtain ⟨u,inside,rfl⟩ := List.mem_map.mp mem
  exact NativeSubatomOrdinalBands.ordered (price es conn s j) none u (origins es conn s j u inside) (by simp)

theorem joined (t : Tree C (Slot es conn s j) (Fin B)) (mem : t∈forest es conn s j) : t.Joined := by
  obtain ⟨u,inside,rfl⟩ := List.mem_map.mp mem
  exact NativeSubatomOrdinalBands.joined (price es conn s j) none u (NativeSubatomPositiveCertificate.joined es conn s j u inside)

theorem names : ((forest es conn s j).flatMap Tree.leaves).Perm (List.finRange C) := by
  simpa only [forest,List.flatMap_map,Function.comp_def,NativeSubatomOrdinalBands.leaves] using NativeSubatomPositiveCertificate.partition es conn s j

theorem price_read (t : Tree C (Slot es conn s j) (Fin B)) (mem : t∈forest es conn s j) (e : Link _ _ (Fin B)) (seen : e∈t.links) :
    height es conn s j e.height.castSucc=(price es conn s j e.id:Price) := by
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp mem
  obtain ⟨a,_,_,_,id,ok⟩ := NativeSubatomOrdinalBands.link (price es conn s j) none u e seen
  unfold height
  split
  swap
  · exact (by rename_i h;exact (h e.height.isLt).elim)
  exact congrArg (fun v : ℝ≥0 => (v:Price)) (ok.trans (congrArg (price es conn s j) id.symm))

theorem count : (graph es conn s j).length≤8*m+4*n := by
  apply (NativeSparseGroupGraph.count _ _ _ _).trans
  exact NativeSubatomProgram.row_count es conn s j

end UndirectedSSSP.NativeSubatomSparseInput
