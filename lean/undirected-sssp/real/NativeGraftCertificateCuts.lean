import NativeGraftPocketSources
import NativeMemoryCertificateOrigins
import NativeBufferedCuts

/-! Every full cut of the numerical shadow schedule has the same source
set as one actual native certificate subtree. In particular, callbacks
in any occupied zero pocket share a local certificate, before either
of the two real-port relocations. -/
noncomputable section
set_option maxHeartbeats 1600000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeGraftCertificateCuts
open scoped NNReal
open NativeMergeHierarchy (Tree)
open NativeCertificateRestrictions (Node)
open ExecutableFrontend (InputEdges SourceMask)
open NativeCutComponents (cuts component relation)
open NativeShadowSeeds (seed back)
open NativeGraftedClocks (Zone Root)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Bank)
open NativeGraftedNames (Book)
open NativeMemoryGraft (Fees)
open MarkTree (Site)
open NativeZeroGraft (plain item)
open NativeWideDefining (Vertex)
open NativeShadowGroups (embed)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (limit : Nat)
local notation "state" => NativeIntegerRouting.state (NativeShadowMerge.records q limit)
local notation "native" => NativeMergeHierarchy.forest (state)
local notation "rebuilt" => NativeBufferedForest.run q limit

theorem node {I W : Type*} (accept : W→Bool) (t sub : Tree n I W) (inside : sub∈t.cutSubtrees accept) :
    ∃u : Node t,u.tree=sub := by
  induction t with
  | leaf x => exact ⟨.root,(List.mem_singleton.mp inside).symm⟩
  | join l e r il ir =>
    cases yes : accept e.height with
    | true =>
      have eq : sub=.join l e r := by simpa [Tree.cutSubtrees,yes] using inside
      exact ⟨.root,eq.symm⟩
    | false =>
      rcases List.mem_append.mp (show sub∈l.cutSubtrees accept++r.cutSubtrees accept by simpa [Tree.cutSubtrees,yes] using inside) with left|right
      · obtain ⟨u,eq⟩ := il left;exact ⟨.left u,eq⟩
      · obtain ⟨u,eq⟩ := ir right;exact ⟨.right u,eq⟩

theorem support (h : Nat) (z : NativeAtomPockets.Pocket q) (listed : z∈cuts (rebuilt) h)
    (x : Fin (NativeMemoryGraft.sourceCount q)) (atX : x∈z.leaves) :
    ∃root, ∃t : NativeRecordLegs.Outer q, (state).trees.get root=some t ∧
      ∃u : Node t,u.tree∈t.cutSubtrees (fun k => decide (k<h)) ∧
        ∀y, y∈z.leaves ↔ y∈u.tree.leaves := by
  have fresh := (NativeBufferedForest.partition q limit).nodup_iff.mpr (List.nodup_finRange _)
  have old := (NativeForestVolume.all_names (state) (NativeIntegerRouting.good (NativeShadowMerge.records q limit))).nodup_iff.mpr (List.nodup_finRange _)
  have same (y) : y∈z.leaves ↔ ∃t∈(native),t.Cut (·<h) x y := by
    rw [←component (rebuilt) fresh h z listed x atX y,NativeBufferedCuts.actual q limit (·<h) (fun le lt => lt_of_le_of_lt le lt),NativeMergeHierarchy.class_in_forest]
  obtain ⟨sub,kept,seat,_⟩ := (relation (native) h x x).mpr ((same x).mp atX)
  obtain ⟨t,inForest,atT⟩ := List.mem_flatMap.mp kept
  obtain ⟨root,stored⟩ := (NativeMergeHierarchy.mem_forest (state) t).mp inForest
  obtain ⟨u,eq⟩ := node _ t sub atT
  exact ⟨root,t,stored,u,eq ▸ atT,fun y => (same y).trans (eq ▸ component (native) old h sub kept x seat y)⟩

variable {q limit} {p : Prepared q (seed q limit) (back q limit)} {index : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} {b : Bank q limit p index ε}

theorem pocket (r : Root b) (present : r.raw∈NativeBufferedForest.run q limit) (x : Site (plain r.shell))
    (v : Vertex q) (seen : embed q v∈(item r.shell x).raw.leaves) :
    ∃root, ∃t : NativeRecordLegs.Outer q, (state).trees.get root=some t ∧
      ∃u : Node t,u.tree∈t.cutSubtrees (fun k => decide (k<1)) ∧
        ∀y,y∈(item r.shell x).raw.leaves ↔ y∈u.tree.leaves :=
  support q limit 1 _ (r.kept present x) _ seen

end UndirectedSSSP.NativeGraftCertificateCuts
