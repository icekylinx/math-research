import NativeDiscoveryForestPartition
import NativeSubatomClockPackets
import NativeSubatomBusinessRows
import CompleteNativeGrid

/-! The exterior clock clips the units on the actual topologically
ordered DFS forest and combines its independent roots at the same
exterior width. Every original compact handle remains registered
once. A missing finite ordinal uses the exterior width. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryCappedTree
open scoped NNReal
open NativeMergeHierarchy (Tree Link)
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
variable {k : Nat} (q : ℝ) (unit : Nat→ℝ)
def width (h : Nat) := let w := unit h; if 0<w then min q w else q

theorem limits (qpos : 0<q) (h : Nat) : 0<width q unit h ∧ width q unit h≤q := by
  simp only [width]
  split
  next pos => exact ⟨lt_min qpos pos,min_le_left ..⟩
  next => exact ⟨qpos,le_rfl⟩

def clipped : Tree k Unit Nat→Tree k Unit ℝ
  | .leaf x => .leaf x
  | .join l e r => .join (clipped l) ⟨e.tail,e.head,(),width q unit e.height⟩ (clipped r)

theorem leaves (t : Tree k Unit Nat) : (clipped q unit t).leaves=t.leaves := by
  induction t with
  | leaf => rfl
  | join l e r left right => exact congrArg₂ List.append left right

def packed (fallback : Fin k) (ts : List (Tree k Unit Nat)) := NativeLevelGroups.bundle q (.leaf fallback) (ts.map (clipped q unit))

theorem ordered (fallback : Fin k) (ts : List (Tree k Unit Nat)) (nonempty : ts≠[]) : (packed q unit fallback ts).leaves=ts.flatMap Tree.leaves := by
  unfold packed
  rw [NativeLevelGroups.bundle_leaves _ _ _ (by simpa using nonempty),List.flatMap_map]
  exact List.flatMap_congr (fun t _ => leaves q unit t)

def Valid (q : ℝ) : Tree k Unit ℝ→Prop
  | .leaf _ => True
  | .join l e r => 0<e.height ∧ e.height≤q ∧ Valid q l ∧ Valid q r

theorem safe (pos : 0<q) (t : Tree k Unit Nat) : Valid q (clipped q unit t) := by
  induction t with
  | leaf => trivial
  | join l e r left right => exact ⟨(limits q unit pos e.height).1,(limits q unit pos e.height).2,left,right⟩

theorem weld (pos : 0<q) (t : Tree k Unit ℝ) (good : Valid q t) (ts : List (Tree k Unit ℝ)) (each : ∀u∈ts,Valid q u) :
    Valid q (NativeLevelGroups.weld q t ts) := by
  induction ts generalizing t with
  | nil => exact good
  | cons u ts ih => exact ⟨pos,le_rfl,good,ih u (each u List.mem_cons_self) (fun a h => each a (List.mem_cons_of_mem _ h))⟩

theorem positive (pos : 0<q) (fallback : Fin k) (ts : List (Tree k Unit Nat)) : Valid q (packed q unit fallback ts) := by
  cases ts with
  | nil => trivial
  | cons t xs =>
    apply weld q pos (clipped q unit t) (safe q unit pos t)
    intro u got
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp got
    exact safe q unit pos v

theorem real (mark : Fin k→Bool) (t : Tree k Unit ℝ) (v : Valid q t) : CompleteNativeGrid.PositiveWidths (t.erase mark) := by
  induction t with
  | leaf => trivial
  | join l e r left right => exact ⟨v.1,left v.2.2.1,right v.2.2.2⟩

theorem packed_all (fallback : Fin k) (ts : List (Tree k Unit Nat)) (perm : (ts.flatMap Tree.leaves).Perm (List.finRange k)) :
    (packed q unit fallback ts).leaves.Perm (List.finRange k) := by
  have nonempty : ts≠[] := by
    intro empty
    have mem := perm.mem_iff.mpr (List.mem_finRange fallback)
    rw [empty] at mem;contradiction
  rw [ordered q unit fallback ts nonempty]
  exact perm

set_option maxHeartbeats 1600000
set_option quotPrecheck false
variable {n m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n) (j C : Nat) (pos : 0<C)
local notation "E" => NativeSubatomClockRouting.rows es conn s j C pos
local notation "H" => NativeSubatomClockRouting.price es conn s j C pos
local notation "U" => NativeSubatomClockRouting.unit es conn s j C pos
local notation "where_" => NativeSubatomSparseInput.place es conn s j
local notation "plan" => NativeSubatomSparseInput.planning es conn s j
local notation "weight" => NativeSubatomClockDispatch.weight es conn s j
local notation "fee" => fun e => NativeSubatomScaleSource.fee es conn s j e.id
local notation "cache" => NativeSubatomClockDispatch.prepare es conn s j C pos
local notation "full" => NativeSubatomClockPhysical.preorder es conn s j C pos
local notation "dag" => NativeSubatomClockLayers.acyclic es conn s j C pos
local notation "start" => NativeSubatomBusinessRows.handle es conn s j (LocalCopies.native s .inward)
local notation "forest" => NativeSubatomClockForest.forest es conn s j C pos

def tree (q : ℝ) := packed q (fun h => (NativeDiscoveryPacketCatalog.level U h:ℝ)) start forest

theorem all (q : ℝ) : (tree es conn s j C pos q).leaves.Perm (List.finRange _) :=
  packed_all q (fun h => (NativeDiscoveryPacketCatalog.level U h:ℝ)) start forest
    (NativeDiscoveryForestPartition.partition E where_ H plan weight fee cache full dag)

theorem widths (q : ℝ) (qp : 0<q) : CompleteNativeGrid.PositiveWidths ((tree es conn s j C pos q).erase (fun _ => true)) :=
  real q _ _ (positive q _ qp start forest)

end UndirectedSSSP.NativeOrdinaryCappedTree
