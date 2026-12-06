import NativeGraftCombinedPockets

/-! A single physical certificate hierarchy for outer shadow edges and
the actual positive inner atom edges. Original outer endpoints always
survive the substitution. All of its materialized numerical links have
a real leg in the original graph and distinct source leaves. -/
noncomputable section
set_option maxHeartbeats 2200000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeGraftCombinedForest
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Bank Entry)
open NativeWideDefining (Vertex)
open NativeGraftCombinedNames (Count encode)
open NativeGraftInnerSources (Shape projection old)
open NativeGraftCombinedPockets (Law)
open NativeMergeHierarchy (Tree Link)
open NativeClockGaps (Leg)
open NativeCertificateOrder (start)
open NativeRecordLegs (Outer)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : Prepared q (seed q limit) (back q limit)} {index : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} (b : Bank q limit p index ε)
local notation "state" => NativeIntegerRouting.state (NativeShadowMerge.records q limit)
local notation "native" => NativeMergeHierarchy.forest (state)
local notation "G" => NativeSelectedPaths.graph q.numerical
local notation "pts" => NativeGraftCombinedNames.points q
local notation "cut" => NativeCutComponents.cuts (native) 1
theorem combine (l r : Outer q) (z : Edge q) {L R : Shape q} (left : Law l L) (right : Law r R)
    (joined : (Tree.join l z r).Joined) (unique : (Tree.join l z r).leaves.Nodup)
    (route : NativeRecordLegs.Realizes G (NativePlanningLegs.points q) z.tail z.head (NativeRecordLegs.cost q z.id)) :
    Law (.join l z r) (.join L (outer (index:=index) (ε:=ε) z) R) := by
  obtain ⟨_,_,apart⟩ := List.nodup_append.mp unique
  have distinct : (L.leaves++R.leaves).Nodup := List.nodup_append.mpr ⟨left.unique,right.unique,fun x hx y hy eq =>
    apart _ (left.contained x hx) _ (right.contained y hy) (congrArg (projection q) eq)⟩
  refine ⟨⟨left.contains z.tail joined.1,right.contains z.head joined.2.1,left.joined,right.joined⟩,distinct,?_,?_,?_⟩
  · intro x hx
    exact (List.mem_append.mp hx).elim (fun h => List.mem_append_left _ (left.contains x h)) (fun h => List.mem_append_right _ (right.contains x h))
  · intro x hx
    exact (List.mem_append.mp hx).elim (fun h => List.mem_append_left _ (left.contained x h)) (fun h => List.mem_append_right _ (right.contained x h))
  · intro f hf
    rcases List.mem_cons.mp hf with rfl|below
    · obtain ⟨leg,price⟩ := route
      refine ⟨⟨leg.horizontal,?_,leg.vertical,?_⟩,price.le⟩
      · change NativeClockGaps.Route G ((pts).site (old q z.tail)) ((pts).site (old q z.head)) leg.horizontal
        rw [(NativeGraftCombinedPockets.origin z.tail).1,(NativeGraftCombinedPockets.origin z.head).1];exact leg.path
      · change |(pts).offset (old q z.head)-(pts).offset (old q z.tail)|≤(leg.vertical:ℝ)
        rw [(NativeGraftCombinedPockets.origin z.tail).2,(NativeGraftCombinedPockets.origin z.head).2];exact leg.shift
    · exact (List.mem_append.mp below).elim (left.edge f) (right.edge f)

theorem subtree (eps : 0<ε) (t : Outer q) (raw : ∀e∈t.links,
      NativeRecordLegs.Realizes G (NativePlanningLegs.points q) e.tail e.head (NativeRecordLegs.cost q e.id))
    (joined : t.Joined) (unique : t.leaves.Nodup) (pockets : t.cutSubtrees (fun k => decide (k<1))⊆cut) :
    Law t (tree b t) := by
  induction t with
  | leaf x => exact NativeGraftCombinedPockets.actual b eps (.leaf x) (pockets List.mem_cons_self) joined unique
  | join l e r il ir =>
    by_cases zero : e.height=0
    · rw [tree,ite_eq_left zero]
      apply NativeGraftCombinedPockets.actual b eps _ (pockets ?_) joined unique
      simp [Tree.cutSubtrees,zero]
    · rw [tree,ite_eq_right zero]
      have split : (l.join e r).cutSubtrees (fun k => decide (k<1))=l.cutSubtrees (fun k => decide (k<1))++r.cutSubtrees (fun k => decide (k<1)) := by simp [Tree.cutSubtrees,zero]
      rw [split] at pockets
      obtain ⟨left,right,_⟩ := List.nodup_append.mp unique
      apply combine (index:=index) (ε:=ε) l r e
      · exact il (fun z hz => raw z (List.mem_cons_of_mem _ (List.mem_append_left _ hz))) joined.2.2.1 left
          (fun x hx => pockets (List.mem_append_left _ hx))
      · exact ir (fun z hz => raw z (List.mem_cons_of_mem _ (List.mem_append_right _ hz))) joined.2.2.2 right
          (fun x hx => pockets (List.mem_append_right _ hx))
      · exact joined
      · exact unique
      · exact raw e List.mem_cons_self

theorem actual (eps : 0<ε) (r : Fin (NativeMemoryGraft.sourceCount q)) (t : Outer q) (stored : (state).trees.get r=some t) :
    Law t (tree b t) := by
  let valid := NativeIntegerRouting.good (NativeShadowMerge.records q limit)
  have listed := (NativeMergeHierarchy.mem_forest _ _).mpr ⟨r,stored⟩
  exact subtree b eps t (NativeRecordLegs.link q limit r t stored) (valid.joined r t stored) (valid.unique r t stored)
    (fun _ inside => List.mem_flatMap.mpr ⟨t,listed,inside⟩)

end UndirectedSSSP.NativeGraftCombinedForest
