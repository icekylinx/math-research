import NativeGraftGateHeight

/-! Monotone heights on the installed physical certificate. When a
positive outer record enters an occupied pocket, its own gate pays
the cap of that particular pocket. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1600000
namespace UndirectedSSSP.NativeGraftSourceHierarchy
open scoped NNReal
open NativeMergeHierarchy (Tree Link)
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Bank Entry)
open NativeRecordLegs (Outer)
open NativeGraftCombinedForest (Edge tree outer)
open NativeGraftInnerSources (Shape)
open NativeGraftCombinedPockets (build residual)

theorem mapped {N M : Nat} {I J W V : Type*} [LinearOrder W] [LinearOrder V]
    (f : Fin N→Fin M) (d : Link N I W→J) (w : Link N I W→V)
    (mono_ : ∀ e z,e.height≤z.height → w e≤w z) (t : Tree N I W) (ok : t.Ordered) :
    (NativeGraftSourceMap.map f d w t).Ordered := by
  induction t with
  | leaf => trivial
  | join l e r il ir =>
    refine ⟨il ok.1,ir ok.2.1,?_⟩
    intro z hz
    rw [NativeGraftSourceMap.links,NativeGraftSourceMap.links,←List.map_append] at hz
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
    exact mono_ _ _ (ok.2.2 _ hu)

theorem under {N : Nat} {I W : Type*} [LinearOrder W] {l r : Tree N I W} {e : Link N I W}
    (ok : (l.join e r).Ordered) {f} (hf : f∈(l.join e r).links) : f.height≤e.height := by
  rcases List.mem_cons.mp hf with rfl|h
  · rfl
  · exact ok.2.2 _ h

variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : Prepared q (seed q limit) (back q limit)} {index : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} (b : Bank q limit p index ε)
local notation "raw" => NativeIntegerRouting.state (NativeShadowMerge.records q limit)
local notation "src" => NativeMergeHierarchy.forest (raw)
local notation "cuts" => NativeCutComponents.cuts (src) 1

theorem pocket (t : Outer q) (ord : t.Ordered) : (build b t).Ordered := by
  unfold build
  split
  · exact mapped (NativeGraftInnerSources.old q) (fun _ => (0:ℝ≥0)) (fun _ => (0:ℝ)) (fun _ _ _ => le_rfl) t ord
  · rename_i e he
    exact mapped _ _ _ (fun _ _ h => min_le_min_right _ h) _ (NativeAtomRoot.ordered e.out.base.cache)

theorem width_mono (i j : Nat) (hi : i<(NativeGateIndex.table q limit).values.size+1)
    (hj : j<(NativeGateIndex.table q limit).values.size+1) (ipos : i≠0) (jpos : j≠0) (ij : i≤j) :
    NativeBufferedWidths.width index ε i≤NativeBufferedWidths.width index ε j := by
  rw [NativeBufferedWidths.width_eq index ε i ipos,NativeBufferedWidths.width_eq index ε j jpos]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply NNReal.coe_le_coe.mpr
  have h := NativeShadowBuckets.ascending q limit ⟨i,hi⟩ ⟨j,hj⟩ ij
  simpa [NativeShadowBuckets.heights_read,NativeShadowFinish.price] using h

theorem below_pocket (root) (t : Outer q) (read : (raw).trees.get root=some t)
    (e : Edge q) (on : e∈t.links) (pos : e.height≠0) (z : Outer q) (cut : z∈cuts)
    (x) (atX : x∈z.leaves) (touch : e.tail=x ∨ e.head=x)
    {f} (hf : f∈(build b z).links) : f.height≤NativeBufferedWidths.width index ε e.height := by
  obtain ⟨u,kept,same,selected⟩ := NativeGraftCutLookup.actual b z cut
  unfold build at hf
  rw [selected] at hf
  cases pick : NativeAtomPockets.chosen b u with
  | none =>
    rw [pick] at hf
    change f∈(residual z).links at hf
    rw [residual,NativeGraftSourceMap.links] at hf
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hf
    change 0≤(ε:ℝ)/32*(index.index.windows.value (e.height-1):ℝ)
    positivity
  | some atom =>
    rw [pick] at hf
    change f∈(NativeGraftInnerSources.shape atom).links at hf
    rw [NativeGraftInnerSources.shape,NativeGraftSourceMap.links] at hf
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hf
    obtain ⟨v,member,eq⟩ := (NativeGraftCutLookup.complete b kept pick x).mp ((same x).mpr atX)
    have cap := NativeGraftGateHeight.cap atom root t read e on pos v member (by rwa [eq])
    exact (min_le_right _ _).trans cap.le

theorem below_child (root) (t : Outer q) (read : (raw).trees.get root=some t)
    (e : Edge q) (on : e∈t.links) (pos : e.height≠0) (z : Outer q)
    (sub : ∀f∈z.links,f∈t.links) (low : ∀f∈z.links,f.height≤e.height)
    (admitted : z.cutSubtrees (fun k => decide (k<1))⊆cuts) (ord : (tree b z).Ordered)
    (x) (atX : x∈z.leaves) (touch : e.tail=x ∨ e.head=x)
    {f} (hf : f∈(tree b z).links) : f.height≤NativeBufferedWidths.width index ε e.height := by
  cases z with
  | leaf y => exact below_pocket b root t read e on pos _ (admitted List.mem_cons_self) x atX touch hf
  | join l a r =>
    by_cases nil : a.height=0
    · rw [tree,ite_eq_left nil] at hf
      exact below_pocket b root t read e on pos _ (admitted (by simp [Tree.cutSubtrees,nil])) x atX touch hf
    · rw [tree,ite_eq_right nil] at hf ord
      have bound {g} (held : g∈t.links) : g.height<(NativeGateIndex.table q limit).values.size+1 := by
        obtain ⟨record,_,_,h⟩ := NativeOuterMetric.numbered q limit root t read g held
        exact h ▸ record.height.isLt
      exact (under ord hf).trans (width_mono _ _ (bound (sub a List.mem_cons_self)) (bound on) nil pos (low a List.mem_cons_self))

theorem subtree (root) (t : Outer q) (read : (raw).trees.get root=some t) (z : Outer q)
    (sub : ∀f∈z.links,f∈t.links) (ord : z.Ordered) (joined : z.Joined)
    (admitted : z.cutSubtrees (fun k => decide (k<1))⊆cuts) : (tree b z).Ordered := by
  induction z with
  | leaf x => exact pocket b (.leaf x) (by trivial)
  | join l e r il ir =>
    by_cases nil : e.height=0
    · rw [tree,ite_eq_left nil];exact pocket b _ ord
    · rw [tree,ite_eq_right nil]
      have split : (l.join e r).cutSubtrees (fun k => decide (k<1))=l.cutSubtrees (fun k => decide (k<1))++r.cutSubtrees (fun k => decide (k<1)) := by simp [Tree.cutSubtrees,nil]
      rw [split] at admitted
      have ls (f) (h : f∈l.links) := sub f (List.mem_cons_of_mem _ (List.mem_append_left _ h))
      have rs (f) (h : f∈r.links) := sub f (List.mem_cons_of_mem _ (List.mem_append_right _ h))
      have lc : l.cutSubtrees (fun k => decide (k<1))⊆cuts := fun _ h => admitted (List.mem_append_left _ h)
      have rc : r.cutSubtrees (fun k => decide (k<1))⊆cuts := fun _ h => admitted (List.mem_append_right _ h)
      have lo := il ls ord.1 joined.2.2.1 lc
      have ro := ir rs ord.2.1 joined.2.2.2 rc
      refine ⟨lo,ro,?_⟩
      intro f atF
      rcases List.mem_append.mp atF with left|right
      · exact below_child b root t read e (sub e List.mem_cons_self) nil l ls
          (fun z h => ord.2.2 z (List.mem_append_left _ h)) lc lo e.tail joined.1 (Or.inl rfl) left
      · exact below_child b root t read e (sub e List.mem_cons_self) nil r rs
          (fun z h => ord.2.2 z (List.mem_append_right _ h)) rc ro e.head joined.2.1 (Or.inr rfl) right

theorem actual (eps : 0<ε) {r t} (read : (NativeGraftCombinedRoster.state b).trees.get r=some t) : t.Ordered := by
  obtain ⟨listed,_⟩ := (NativeGraftCombinedRoster.stored b eps r t).mp read
  rcases List.mem_append.mp listed with old|extra
  · obtain ⟨u,seen,rfl⟩ := List.mem_map.mp old
    obtain ⟨i,held⟩ := (NativeMergeHierarchy.mem_forest _ _).mp seen
    exact subtree b i u held u (fun _ h => h) (NativeMergeHierarchy.forest_ordered _
      (NativeIntegerMerge.sorted _ _ NativeIntegerRouting.ascending) seen)
      ((NativeIntegerRouting.good _).joined i u held) (fun _ h => List.mem_flatMap.mpr ⟨u,seen,h⟩)
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp extra
    trivial

end UndirectedSSSP.NativeGraftSourceHierarchy
