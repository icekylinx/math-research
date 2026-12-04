import NativeBufferedCuts
import NativeOuterMetric
import NativeAtomCapIndex

/-! Read each live integer barrier from the shared numeric grid. Actual
rebuilding introduces only old finite bucket heights, so each nonzero
barrier has a strictly positive real width. -/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1300000
namespace UndirectedSSSP.NativeBufferedWidths
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeMergeHierarchy (Tree)
open NativeRosterDirectory (Compiled)
open NativeShadowChildren (Bank)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} (q : mask.Quotient) (limit : Nat)
local notation "old" => NativeShadowMerge.records q limit
local notation "k" => (NativeGateIndex.table q limit).values.size
local notation "forest" => NativeBufferedForest.run q limit

theorem reference (idx : Compiled (NativeShadowMerge.records q limit)) (bank : Bank q limit idx)
    (t) (seen : t∈NativeShadowLeafOrder.forest q limit idx bank) : ∀e∈t.links,e.height≤k := by
  obtain ⟨a,mem,rfl⟩ := List.mem_map.mp seen
  have native := (NativeBufferedCuts.native_roots q limit idx).mem_iff.mp
    (List.mem_map_of_mem (f:=fun a => a.val.tree) mem)
  apply NativeIndexedGroups.bound (NativeShadowChildren.index q limit idx bank) a k
  intro e kept
  exact Nat.le_of_lt_succ (NativeCatalogBoundaries.small old a.val.tree native e kept)

theorem bounded (t) (seen : t∈forest) : ∀e∈t.links,e.height≤k := by
  unfold NativeBufferedForest.run at seen
  rw [NativeBufferedForest.rebuild_eq] at seen
  exact reference q limit _ _ t seen

variable {q limit} (index : NativeAtomCapIndex.Compiled q limit) (ε : ℝ≥0)

def width (h : Nat) : ℝ := (ε:ℝ)/32*(index.index.windows.value (h-1):ℝ)

theorem width_eq (h : Nat) (live : h≠0) :
    width index ε h=(ε:ℝ)/32*(NativeShadowFinish.price q limit h:ℝ) := by
  have windows : index.index.windows=NativeGateIndex.table q limit := by rw [index.index_exact];rfl
  simp only [width,NativeShadowFinish.price,ite_eq_right live,windows]

theorem positive (eps : 0<ε) (t) (seen : t∈forest) (e) (atE : e∈t.links) (live : e.height≠0) :
    0<width index ε e.height := by
  rw [width_eq index ε _ live]
  have real : (0:ℝ)<ε := by exact_mod_cast eps
  have base := NativeOuterMetric.positive q limit e.height (Nat.lt_succ_of_le (bounded q limit t seen e atE)) (Nat.pos_of_ne_zero live)
  exact mul_pos (div_pos real (by norm_num)) (by exact_mod_cast base)

end UndirectedSSSP.NativeBufferedWidths
