import NativeGraftCombinedSupport

/-! Every scheduled positive outer threshold component is supported by
one actual combined source subtree. Its membership test for old source
addresses is exact after zero pockets receive their inner certificates. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2000000
namespace UndirectedSSSP.NativeGraftOuterSupport
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Bank)
open NativeGraftCombinedPockets (Law)
open NativeGraftCombinedForest (tree)
open NativeGraftInnerSources (Shape old)
open NativeCertificateRestrictions (Node)
open NativeCutComponents (cuts)
open NativeMergeHierarchy (Tree)
open NativeRecordLegs (Outer)
variable {N : Nat} {I W : Type*}
theorem unique {T : Tree N I W} (u : Node T) (clean : T.leaves.Nodup) : u.tree.leaves.Nodup := by
  induction u with
  | root => exact clean
  | left _ ih => exact ih (List.nodup_append.mp clean).1
  | right _ ih => exact ih (List.nodup_append.mp clean).2.1

theorem nested (t z : Tree N I Nat) (h : Nat) (pos : 0<h) (found : z∈t.cutSubtrees (fun k => decide (k<h))) :
    z.cutSubtrees (fun k => decide (k<1))⊆t.cutSubtrees (fun k => decide (k<1)) := by
  induction t with
  | leaf x => obtain rfl := List.mem_singleton.mp found;exact fun _ a => a
  | join l e r il ir =>
    by_cases hit : e.height<h
    · have eq : z=.join l e r := by simpa [Tree.cutSubtrees,hit] using found
      exact eq ▸ (fun _ a => a)
    · have nz : e.height≠0 := by omega
      have rest : z∈l.cutSubtrees (fun k => decide (k<h))++r.cutSubtrees (fun k => decide (k<h)) := by
        simpa [Tree.cutSubtrees,hit] using found
      have split : (l.join e r).cutSubtrees (fun k => decide (k<1))=
          l.cutSubtrees (fun k => decide (k<1))++r.cutSubtrees (fun k => decide (k<1)) := by simp [Tree.cutSubtrees,nz]
      rw [split]
      rcases List.mem_append.mp rest with left|right
      · exact fun _ a => List.mem_append_left _ (il left a)
      · exact fun _ a => List.mem_append_right _ (ir right a)

variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : Prepared q (seed q limit) (back q limit)} {index : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} (b : Bank q limit p index ε) (eps : 0<ε)
local notation "raw" => NativeIntegerRouting.state (NativeShadowMerge.records q limit)
local notation "state" => NativeGraftCombinedRoster.state b
local notation "buffered" => NativeBufferedForest.run q limit

include eps in
theorem selected (h : Nat) (pos : 0<h) (r) (t : Outer q) (stored : (raw).trees.get r=some t)
    (u : Node t) (found : u.tree∈t.cutSubtrees (fun k => decide (k<h))) : Law u.tree (tree b u.tree) := by
  let good := NativeIntegerRouting.good (NativeShadowMerge.records q limit)
  have held := (NativeMergeHierarchy.mem_forest _ _).mpr ⟨r,stored⟩
  exact NativeGraftCombinedForest.subtree b eps u.tree
    (fun e member => NativeRecordLegs.link q limit r t stored e (NativeLocalShoulders.links u member))
    (u.joined (good.joined r t stored)) (unique u (good.unique r t stored))
    (fun _ member => List.mem_flatMap.mpr ⟨t,held,nested t u.tree h pos found member⟩)

include eps in
theorem cover (h : Nat) (pos : 0<h) (z : NativeAtomPockets.Pocket q) (found : z∈cuts (buffered) h) :
    ∃r,∃t : Shape q,(state).trees.get r=some t ∧ ∃u : Node t,
      ∀x,x∈z.leaves ↔ old q x∈u.tree.leaves := by
  obtain ⟨r,t,stored,u,sub,law⟩ := NativeGraftCertificateCuts.support q limit h z found
    (NativeCertificateOrder.start z).val (NativeCertificateOrder.start z).property
  obtain ⟨v,eq⟩ := NativeGraftCombinedSupport.cut b h pos t u.tree sub
  have real := selected b eps h pos r t stored u sub
  have hit := (NativeMergeHierarchy.mem_forest _ _).mpr ⟨r,stored⟩
  refine ⟨_,tree b t,(NativeGraftCombinedRoster.stored b eps _ _).mpr
    ⟨List.mem_append_left _ (List.mem_map_of_mem hit),rfl⟩,v,?_⟩
  intro x
  rw [eq,law x]
  exact ⟨real.contains x,fun inside => by simpa only [NativeGraftInnerSources.old_proj] using real.contained (old q x) inside⟩

end UndirectedSSSP.NativeGraftOuterSupport
