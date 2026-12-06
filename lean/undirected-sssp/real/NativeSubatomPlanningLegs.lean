import NativeSubatomSparseInput

/-! A sparse occurrence carries its actual original edge, or a zero
turn at a single site. Reaching the stored zero-component roots at
its two ends preserves the exact horizontal price. -/
noncomputable section
namespace UndirectedSSSP.NativeSubatomPlanningLegs
open scoped NNReal
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeSubatomMergeEdges (real site)
open NativeWideBlocks (index price)
open NativeClockGaps (Route Leg)
open LocalCopies (Arc)
open NativeLocalGatePass (Price)
variable {n m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n) (j : Nat)
set_option quotPrecheck false
local notation "edges" => NativeSubatomProgram.rows es conn s j
local notation "G" => OriginalSSSP.Graph es
local notation "points" => NativeSubatomPositiveRoutes.anchors es conn s j
local notation "location" => NativeSubatomSparseInput.place es conn s j
local notation "plan" => NativeSubatomSparseInput.planning es conn s j

def physical (a : Arc n m) (mem : a∈edges) : Route G a.tail.site a.head.site (price es a) := by
  have src := NativeSubatomGateGeometry.physical es conn s j a mem
  unfold price
  cases id : a.id with
  | none =>
    have same := (src.resolve_right (fun ⟨i,h,_⟩ => by simp [id] at h)).2
    rw [same];exact .point _
  | some i =>
    refine .edge i _ ?_
    obtain ⟨k,save,uses⟩ := src.resolve_left (fun h => by simp [id] at h)
    obtain rfl := Option.some.inj (id.symm.trans save)
    exact uses

def cover (a : Arc n m) (mem : a∈edges) :
    Leg G points (location (index a.tail)) (location (index a.head)) := by
  let left := NativeSubatomPositiveRoutes.approach es conn s j (real (index a.tail))
  let right := (NativeSubatomPositiveRoutes.approach es conn s j (real (index a.head))).back
  have mid : Route G (site (real (index a.tail))) (site (real (index a.head))) (price es a) := by
    simpa only [site,real,Fin.addCases_left,NativeWideBlocks.decode_index] using physical es conn s j a mem
  exact ⟨price es a,by simpa only [zero_add,add_zero,NativeSubatomSparseInput.place] using (left.join mid).join right,0,by simp [NativeSubatomPositiveRoutes.anchors]⟩

def row (a : Arc n m) : ShadowCompiler.Row (Fin (4*n)) Price :=
  ⟨index a.tail,index a.head,(price es a:Price),NativeWideBlocks.reset (NativeSubatomProgram.q es conn s j).macros.get a⟩

theorem read (i : Fin (edges).length) : (plan).get i=row es conn s j ((edges).get i) := by
  have fit : i.val<((edges).map (row es conn s j)).length := by rw [List.length_map];exact i.isLt
  have entry : (plan).get i=((edges).map (row es conn s j))[i.val]'fit := rfl
  exact entry.trans (List.getElem_map (f:=row es conn s j) (l:=edges) (i:=i.val))

def occurrence (i : Fin (edges).length) : Leg G points (location ((plan).get i).tail) (location ((plan).get i).head) := by
  refine ⟨price es ((edges).get i),?_,0,by simp [NativeSubatomPositiveRoutes.anchors]⟩
  rw [read]
  exact (cover es conn s j _ (List.get_mem _ i)).path

theorem cost (i : Fin (edges).length) : (occurrence es conn s j i).cost=(price es ((edges).get i):ℝ) := by
  change (price es ((edges).get i):ℝ)+(0:ℝ≥0)=_
  simp

theorem paid (i : Fin (edges).length) (bound : ℝ≥0) (cheap : ((plan).get i).cost<(bound:Price)) : (occurrence es conn s j i).cost<(bound:ℝ) := by
  rw [cost]
  rw [read] at cheap
  exact_mod_cast WithTop.coe_lt_coe.mp cheap

end UndirectedSSSP.NativeSubatomPlanningLegs
