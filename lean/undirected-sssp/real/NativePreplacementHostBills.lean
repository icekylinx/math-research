import NativePreplacementForkSupport
import NativePreplacementInnerPortSupport
import NativeAssignedFallbackSource

/-! One actual combined-source certificate pays the ordered gaps of all copies
held by a positive physical fork. The roster may repeat an original vertex.
The mass charged here is that of the recovered subtree, with its physical
link weights, so isolated and collapsed regions contribute their true cost. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1400000
namespace UndirectedSSSP.NativePreplacementHostBills
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativePreplacementForkSupport (Owner)
open NativeWideDefining (Vertex)
open NativeCertificateRestrictions (Node)
open NativeCertificateCachedBills (selected bill)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {prep : NativeVariableCenters.Prepared q (seed q limit) (back q limit)} {idx : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} (b : NativeAtomBank.Bank q limit prep idx ε) (eps : 0<ε) (C : Nat) (cp : 0<C)
local notation "roots" => NativeCatalogBoundaries.trees (NativeShadowMerge.records q limit)
local notation "source" => NativeGraftCombinedForest.tree b
local notation "addr" => fun v => NativeGraftInnerSources.old q (NativeShadowGroups.embed q v)
local notation "state" => NativeGraftCombinedRoster.state b
local notation "good" => NativeGraftCombinedRoster.valid b eps
local notation "mass" => fun t : NativeGraftInnerSources.Shape q => (t.links.map (fun e => (e.id:ℝ))).sum
local notation "fare" => fun z : NativeGraftPositiveScale.Edge (NativeGraftCombinedNames.Count q) => z.id

theorem issued (o : Owner b C cp) (positive : 0<o.unit) (occupied : ∃ v, o.original eps v) :
    ∃ t∈roots, ∃h∈NativePreplacementClocks.hosts C cp (source t),h.level.now.tape.unit=o.unit ∧
      ∀ v, o.original eps v → addr v ∈ h.source.tree.leaves := by
  cases o with
  | exterior t listed h stock => exact ⟨t,listed,h,stock,rfl,fun _ covered => covered⟩
  | atom z c =>
    obtain ⟨_,taken⟩ := occupied
    obtain ⟨t,on,h,stock,unit,covers⟩ := NativePreplacementInnerPortSupport.issued b eps C cp z taken.1 c positive
    exact ⟨t,on,h,stock,unit,fun v covered => covers v covered.2.1 covered.2.2⟩

theorem subtree (o : Owner b C cp) (positive : 0<o.unit) (occupied : ∃ v, o.original eps v) :
    ∃ t∈roots, ∃ u : Node (source t), ∀ v, o.original eps v → addr v ∈ u.tree.leaves := by
  obtain ⟨t,on,h,_,_,cover⟩ := issued b eps C cp o positive occupied
  exact ⟨t,on,h.source,cover⟩

include eps in
theorem stored (t : NativeRecordLegs.Outer q) (listed : t∈roots) :
    ∃ r, (state).trees.get r=some (source t) := by
  refine ⟨_, (NativeGraftCombinedRoster.stored b eps _ _).mpr ⟨?_,rfl⟩⟩
  apply List.mem_append_left
  exact List.mem_map_of_mem (f:=source) listed

/-- Consecutive cached prices in the actual shared source preorder pay at
most two traversals of this single node. All supplied original occurrences
are present after restriction, even when several copies carry the same name. -/
theorem funded (o : Owner b C cp) (positive : 0<o.unit) (occupied : ∃ v, o.original eps v) :
    ∃ r, ∃ t : NativeGraftInnerSources.Shape q, (state).trees.get r=some t ∧ ∃ u : Node t,
      (∀ v, o.original eps v → addr v ∈ u.tree.leaves) ∧
      (∀ {A : Type} (origin : A → Vertex q) (xs : List A), (∀ a∈xs, o.original eps (origin a)) →
        let native := fun a => addr (origin a)
        let order := selected state t native xs (fun _ => true) u
        order.Perm xs ∧ bill state good fare native order ≤ 2 * mass u.tree) ∧
      ∀ v w, o.original eps v → o.original eps w →
        (NativeCertificateMetricCache.query state good fare (addr v) (addr w):ℝ) ≤ 2 * mass u.tree := by
  obtain ⟨t,on,u,contains⟩ := subtree b eps C cp o positive occupied
  obtain ⟨r,registered⟩ := stored b eps t on
  refine ⟨r,source t,registered,u,contains,?_,?_⟩
  · intro A origin xs all native order
    have same : xs.filter (fun a => decide (native a ∈ u.tree.leaves)) = xs := by
      apply List.filter_eq_self.mpr
      intro a ha
      exact decide_eq_true (contains _ (all a ha))
    have perm := NativeCertificateCachedBills.selected_perm state good fare (source t) native xs (fun _ => true) u
    rw [same,List.filter_true] at perm
    exact ⟨perm, NativeCertificateCachedBills.local_budget state good fare r (source t) registered native xs (fun _ => true) u⟩
  · intro v w hv hw
    exact NativeAssignedFallbackSource.diameter state good fare r (source t) registered u _ _ (contains _ hv) (contains _ hw)

end UndirectedSSSP.NativePreplacementHostBills
