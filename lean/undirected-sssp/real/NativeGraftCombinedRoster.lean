import NativeGraftCombinedForest
import NativeGraftSourceState

/-! Complete the finite source namespace with isolated unused center
and stub slots. The physical forest and its joined, disjoint roots
can now be fed directly to the preorder and metric compilers. -/
noncomputable section
set_option maxHeartbeats 2200000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeGraftCombinedRoster
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Bank)
open NativeGraftCombinedNames (Count)
open NativeGraftInnerSources (Shape projection)
open NativeMergeHierarchy (Tree)
variable {N : Nat} {I W : Type*}
theorem scanned (t : Tree N I W) (more) : scan t more=t.leaves++more := by
  induction t generalizing more with
  | leaf => rfl
  | join l e r il ir => simp [scan,Tree.leaves,il,ir,List.append_assoc]

theorem values (ts : List (Tree N I W)) : names ts=ts.flatMap Tree.leaves := by
  induction ts with
  | nil => rfl
  | cons t ts ih => change scan t (names ts)=_;rw [scanned,ih,List.flatMap_cons]

theorem omitted (ts : List (Tree N I W)) (x : Fin N) : x∈missing ts ↔ x∉ts.flatMap Tree.leaves := by
  have bit : (MSTTreeBuilder.flagIds N (names ts)).get x=true ↔ x∈ts.flatMap Tree.leaves := by
    rw [←values];exact MSTTreeBuilder.flagged _ _
  rw [missing,List.mem_filter]
  simp [←bit]

theorem flat (ts : List (Tree N I W)) : (complete ts).flatMap Tree.leaves=ts.flatMap Tree.leaves++missing ts := by
  simp [complete,List.flatMap_map,Tree.leaves]

theorem completed (ts : List (Tree N I W)) (clean : (ts.flatMap Tree.leaves).Nodup) :
    ((complete ts).flatMap Tree.leaves).Perm (List.finRange N) := by
  rw [flat]
  have nd : (ts.flatMap Tree.leaves++missing ts).Nodup := List.nodup_append.mpr ⟨clean,(List.nodup_finRange _).filter _,
    fun x hx y hy eq => (omitted ts y).mp hy (eq ▸ hx)⟩
  apply (List.perm_ext_iff_of_nodup nd (List.nodup_finRange _)).mpr
  intro x
  simp only [List.mem_append,omitted,List.mem_finRange,iff_true]
  exact Classical.em _

variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : Prepared q (seed q limit) (back q limit)} {index : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} (b : Bank q limit p index ε)
local notation "raw" => NativeIntegerRouting.state (NativeShadowMerge.records q limit)
local notation "parts" => NativeGraftCombinedForest.forest b
local notation "src" => NativeMergeHierarchy.forest (raw)

theorem partition (eps : 0<ε) : ((complete (parts)).flatMap Tree.leaves).Perm (List.finRange (Count q)) := by
  apply completed
  have old := (NativeForestVolume.all_names (raw) (NativeIntegerRouting.good (NativeShadowMerge.records q limit))).nodup_iff.mpr (List.nodup_finRange _)
  have law (t) (h : t∈src) : NativeGraftCombinedPockets.Law t (NativeGraftCombinedForest.tree b t) := by
    obtain ⟨r,atR⟩ := (NativeMergeHierarchy.mem_forest _ _).mp h
    exact NativeGraftCombinedForest.actual b eps r t atR
  apply List.nodup_flatMap.mpr
  constructor
  · intro t h
    obtain ⟨u,atU,rfl⟩ := List.mem_map.mp h
    exact (law u atU).unique
  · apply List.pairwise_map.mpr
    apply (List.nodup_flatMap.mp old).2.imp_of_mem
    intro u v hu hv disjoint
    exact List.disjoint_left.mpr (fun _ h k => List.disjoint_left.mp disjoint ((law u hu).contained _ h) ((law v hv).contained _ k))

theorem joined (eps : 0<ε) (t) (ht : t∈complete (parts)) : t.Joined := by
  rcases List.mem_append.mp ht with active|unused
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp active
    obtain ⟨r,atR⟩ := (NativeMergeHierarchy.mem_forest _ _).mp hu
    exact (NativeGraftCombinedForest.actual b eps r u atR).joined
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp unused
    trivial

theorem valid (eps : 0<ε) : NativeMergeHierarchy.Valid (state b) :=
  NativeGraftSourceState.valid _ (partition b eps) (joined b eps)

theorem stored (eps : 0<ε) (r) (t) : (state b).trees.get r=some t ↔
    t∈complete (parts) ∧ NativeGraftSourceComponents.tag (complete (parts)) t=r :=
  NativeGraftSourceState.stored _ ((partition b eps).nodup_iff.mpr (List.nodup_finRange _)) (joined b eps) r t

end UndirectedSSSP.NativeGraftCombinedRoster
