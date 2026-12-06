import NativeGraftCombinedMetric

/-! At a positive outer join, an endpoint belonging to an occupied
atom can only use its own finite gate record. Its cached atom cap and
the outer width read the same numerical predecessor, even when their
rows were routed through different finite lookup windows. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1600000
namespace UndirectedSSSP.NativeGraftGateHeight
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Entry)
open NativeWideDefining (Vertex)
open NativeGraftCombinedForest (Edge)
open NativeShadowMerge (number ends)
open NativeShadowGroups (embed)
open NativeMergeHierarchy (Tree)
open NativeRecordLegs (Outer)
open ReferenceGateWindows (GlobalPred Windows)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} (q : mask.Quotient) (limit : Nat)
local notation "rows" => NativeShadowMerge.records q limit
local notation "raw" => NativeIntegerRouting.state (rows)
local notation "levels" => NativeBucketQueries.levels ((NativeGateIndex.table q limit).values.size+1)

theorem record (r) (t : Outer q) (held : (raw).trees.get r=some t) (e : Edge q) (atE : e∈t.links)
    (positive : e.height≠0) :
    ∃row∈NativeShadowBuckets.sources q limit,e.tail=row.tail ∧ e.head=row.head ∧
      e.height=NativeShadowBuckets.key q limit row := by
  have saved : e∈NativeIntegerMerge.ordered (levels) (rows) := NativeMergeHierarchy.forest_link
    (NativeIntegerMerge.sorted _ _ NativeIntegerRouting.ascending) ((NativeMergeHierarchy.mem_forest _ _).mpr ⟨r,held⟩) atE
  obtain ⟨old,found,rfl⟩ := (NativeIntegerMerge.ordered_mem _ _ _).mp saved
  have level := NativeBucketQueries.levels_read old.height
  rcases List.mem_append.mp found with a|b
  · obtain ⟨edge,_,rfl⟩ := List.mem_map.mp a
    exact (positive level).elim
  · obtain ⟨row,_,rfl⟩ := List.mem_map.mp b
    exact ⟨row.val,row.property,rfl,rfl,level⟩

theorem gate (r) (t : Outer q) (held : (raw).trees.get r=some t) (e : Edge q) (atE : e∈t.links)
    (positive : e.height≠0) (v : Vertex q) (touch : e.tail=embed q v ∨ e.head=embed q v) :
    ∃g∈NativeShadowForest.gates q limit,g.state=v ∧
      e.height=NativeShadowBuckets.key q limit (.gate g) := by
  obtain ⟨row,atRow,tails,heads,height⟩ := record q limit r t held e atE positive
  have where_ : (ends q row).1=.inr v ∨ (ends q row).2=.inr v :=
    touch.imp (fun x => (NativeShadowMerge.numbering q).injective ((NativeShadowMerge.tail_number q row).trans (tails.symm.trans x)))
      (fun x => (NativeShadowMerge.numbering q).injective ((NativeShadowMerge.head_number q row).trans (heads.symm.trans x)))
  cases row with
  | gate g =>
    have state : g.state=v := by simpa [ends] using where_
    have stored : g∈NativeShadowForest.gates q limit := by
      simpa [NativeShadowBuckets.sources] using atRow
    exact ⟨g,stored,state,height⟩
  | corridor c => simp [ends] at where_
  | inherited c => simp [ends] at where_

theorem unique {names : Nat} {table : Windows names} {i j : Nat} {v : ℝ≥0}
    (left : GlobalPred table i v) (right : GlobalPred table j v) : i=j := by
  exact Nat.le_antisymm (right.2.2.2 ⟨i,by have := left.1;omega⟩ left.2.1)
    (left.2.2.2 ⟨j,by have := right.1;omega⟩ right.2.1)

variable {q limit} {p : Prepared q (seed q limit) (back q limit)} {index : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} (atom : Entry q limit p index ε)
theorem cap (root) (t : Outer q) (held : (raw).trees.get root=some t) (edge : Edge q) (on : edge∈t.links)
    (positive : edge.height≠0) (v : Vertex q) (member : v∈atom.tree.leaves)
    (touch : edge.tail=embed q v ∨ edge.head=embed q v) :
    (atom.out.value:ℝ)=NativeBufferedWidths.width index ε edge.height := by
  obtain ⟨g,mem,state,level⟩ := gate q limit root t held edge on positive v touch
  have atRow : (.gate g : NativeShadowBuckets.Row q)∈NativeShadowBuckets.sources q limit :=
    List.mem_append_left _ (List.mem_map_of_mem mem)
  have warm : 0<g.price := by
    rcases NativeShadowBuckets.key_cases q limit (.gate g) atRow with h|h
    · exact (positive (level.trans h.2)).elim
    · obtain ⟨_,_,_,_,rounded⟩ := h
      by_contra! low
      have nil : g.price=0 := le_antisymm low zero_le
      have free : (.gate g : NativeShadowBuckets.Row q).price=0 := nil
      exact positive (level.trans (by simp [NativeShadowBuckets.key,free]))
  obtain ⟨bound,_,key,prev,_⟩ := (NativeShadowBuckets.key_cases q limit (.gate g) atRow).resolve_left
    (fun z => positive (level.trans z.2))
  have got := (ReferenceShadows.gate_link_iff _ _ g).mp mem
  rcases atom with ⟨id,u,saved,o,eq⟩
  subst o
  let anchor := NativeVariableCaps.anchor q limit p id u saved
  have anchorAt := NativeVariableCaps.anchor_mem q limit p id u saved
  have same : index.gate anchor=index.gate v := congrArg NativeShadowForest.finite
    ((index.actual anchor).trans ((NativeVariableGates.common q (seed q limit) (back q limit)
      (NativeVariableCenters.actual_read q p saved) anchorAt member).trans (index.actual v).symm))
  have gateV : NativeShadowForest.gate q limit v=some g.price := state ▸ got.2
  have actual : index.gate anchor=some g.price := same.trans ((index.gate_exact v).trans gateV)
  obtain ⟨loc,pos,pred,_,_⟩ := NativeGateIndex.finite_gate q limit anchor g.price ((index.gate_exact anchor).symm.trans actual) warm
  have idx : loc.index=bound.index := unique pred prev
  have read : ((index.index.gates.get 0).get anchor)=some loc := by rw [index.index_exact];exact pos
  have windows : index.index.windows=NativeGateIndex.table q limit := by rw [index.index_exact];rfl
  change (NativeVariableCaps.value q limit p index id u saved ε:ℝ)=_
  rw [NativeVariableCaps.value,show index.gate (NativeVariableCaps.anchor q limit p id u saved)=some g.price from actual]
  simp only [ite_eq_right (ne_of_gt warm)]
  change (((ε/32)*index.bottom anchor:ℝ≥0):ℝ)=_
  rw [NativeAtomCapIndex.Compiled.bottom,read,Option.map_some,Option.getD_some,windows,idx,NativeBufferedWidths.width,
    level,key,Nat.add_sub_cancel_right,NNReal.coe_mul,NNReal.coe_div]
  norm_num [windows]

end UndirectedSSSP.NativeGraftGateHeight
