import NativeGraftAtomCoordinates

/-! A residual zero pocket contains only zero-cost structural records.
A defining atom row would require a strictly positive gate at its tail.
Consequently every residual callback in the pocket has the same hard
host and vertical phase. -/
noncomputable section
set_option maxHeartbeats 2400000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeGraftResidualCoordinates
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Bank)
open NativeShadowGroups (embed)
open NativePlanningLegs (points)
open NativeMergeHierarchy (Tree Link)
open NativeAtomPockets (Pocket)
open NativeRecordLegs (Outer)
open NativeCertificateRestrictions (Node)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : Prepared q (seed q limit) (back q limit)} {index : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} {b : Bank q limit p index ε}
local notation "state" => NativeIntegerRouting.state (NativeShadowMerge.records q limit)
local notation "rows" => NativeShadowMerge.records q limit
local notation "src" => NativeMemoryGraft.sourceCount q

theorem zero {I : Type*} (t z : Tree n I Nat) (order : t.Ordered) (kept : z∈t.cutSubtrees (fun k => decide (k<1)))
    (e : Link n I Nat) (present : e∈z.links) : e.height<1 := by
  induction t with
  | leaf x =>
    obtain rfl := List.mem_singleton.mp kept
    cases present
  | join l f r il ir =>
    by_cases small : f.height<1
    · have eq : z=.join l f r := by simpa [Tree.cutSubtrees,small] using kept
      subst z
      rcases List.mem_cons.mp present with rfl|left
      · exact small
      · exact (order.2.2 _ left).trans_lt small
    · rcases List.mem_append.mp (show z∈l.cutSubtrees (fun k => decide (k<1))++r.cutSubtrees (fun k => decide (k<1)) by simpa [Tree.cutSubtrees,small] using kept) with left|right
      · exact il order.1 left
      · exact ir order.2.1 right

theorem tail {I W : Type*} (t : Tree n I W) (joined : t.Joined) {e : Link n I W} (seen : e∈t.links) : e.tail∈t.leaves := by
  induction t with
  | leaf x => cases seen
  | join l f r il ir =>
    rcases List.mem_cons.mp seen with rfl|below
    · exact List.mem_append_left _ joined.1
    · rcases List.mem_append.mp below with left|right
      · exact List.mem_append_left _ (il joined.2.2.1 left)
      · exact List.mem_append_right _ (ir joined.2.2.2 right)

theorem price (z : Pocket q) (kept : z∈NativeCutComponents.cuts (NativeBufferedForest.run q limit) 1)
    (empty : NativeAtomPockets.chosen b z=none) (t : Outer q) (root : Fin src) (stored : (state).trees.get root=some t)
    (u : Node t) (cut : u.tree∈t.cutSubtrees (fun k => decide (k<1))) (same : ∀y,y∈z.leaves ↔ y∈u.tree.leaves)
    (e : Link src (NativeShadowMerge.Id q) Nat) (held : e∈u.tree.links) : NativeRecordLegs.cost q e.id=0 := by
  let lv := NativeBucketQueries.levels ((NativeGateIndex.table q limit).values.size+1)
  have listed := (NativeMergeHierarchy.mem_forest _ _).mpr ⟨root,stored⟩
  have atTail := (same e.tail).mpr (tail u.tree (u.joined ((NativeIntegerRouting.good rows).joined _ _ stored)) held)
  have low := zero t u.tree (NativeIntegerRouting.ordered rows t listed) cut e held
  have origin : e∈NativeIntegerMerge.ordered lv (rows) :=
    NativeMergeHierarchy.forest_link (NativeIntegerMerge.sorted _ _ NativeIntegerRouting.ascending) listed (NativeLocalShoulders.links u held)
  obtain ⟨raw,actual,rfl⟩ := (NativeIntegerMerge.ordered_mem lv (rows) e).mp origin
  rcases List.mem_append.mp actual with atom|shadow
  · obtain ⟨f,keptF,rfl⟩ := List.mem_map.mp atom
    have free := NativeAtomPockets.residual b z kept empty f.tail atTail
    have small := of_decide_eq_true (List.mem_filter.mp keptF).2
    change (f.height:NativeShadowGeometry.Price)<ShadowCompiler.price (NativeShadowSeeds.input q limit) f.tail at small
    rw [free] at small
    exact (not_lt_of_ge (by exact_mod_cast (show (0:ℝ≥0)≤f.height from zero_le)) small).elim
  · obtain ⟨row,_,rfl⟩ := List.mem_map.mp shadow
    have lower : NativeShadowBuckets.key q limit row.val<1 := by
      simpa only [lv,NativeIntegerMerge.inflate,NativeBucketQueries.levels_read,NativeShadowMerge.shadow,NativeShadowBuckets.bucket] using low
    rcases NativeShadowBuckets.key_cases q limit row.val row.property with ⟨free,_⟩|⟨pos,_,height,_⟩
    · exact free
    · omega

theorem actual (z : Pocket q) (kept : z∈NativeCutComponents.cuts (NativeBufferedForest.run q limit) 1)
    (empty : NativeAtomPockets.chosen b z=none) (x y : Fin src) (hx : x∈z.leaves) (hy : y∈z.leaves) :
    (points q).site x=(points q).site y ∧ (points q).offset x=(points q).offset y := by
  obtain ⟨root,t,stored,u,cut,same⟩ := NativeGraftCertificateCuts.support q limit 1 z kept x hx
  let cert := u.certificate (NativeRecordLegs.tree q limit root t stored)
  have bounds := NativeCertificateBounds.subtree u (NativeRecordLegs.tree q limit root t stored) (fun e => (NativeRecordLegs.cost q e.id:ℝ))
    (NativeCertificateBounds.attach t _ _ (fun e mem => (Classical.choose_spec (NativeRecordLegs.link q limit root t stored e mem)).le))
  have mass : (u.tree.links.map (fun e => (NativeRecordLegs.cost q e.id:ℝ))).sum=0 := by
    apply List.sum_eq_zero
    intro w inside
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp inside
    rw [price z kept empty t root stored u cut same e he,NNReal.coe_zero]
  let joined := u.joined ((NativeIntegerRouting.good rows).joined root t stored)
  let leg := cert.route joined x y ((same x).mp hx) ((same y).mp hy)
  have free : leg.cost=0 := le_antisymm ((cert.route_cost joined x y _ _).trans (bounds.trans_eq mass)) (NativeCertificateTrace.nonneg leg)
  exact ⟨NativeLegCoordinates.site NativeGraftAtomCoordinates.positive leg free,NativeLegCoordinates.phase leg free⟩

end UndirectedSSSP.NativeGraftResidualCoordinates
