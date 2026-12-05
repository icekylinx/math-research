import NativeAssignedWeightedShortcut
import NativeSoftBodySubtreeTape

/-! The actual adjacency stream has the same weighted cost as the DFS
tape carrying its physical sites. Completing a partial directory of real
callbacks in place can only increase this cost. -/
noncomputable section
namespace UndirectedSSSP.NativeAssignedAnchorShortcuts
open scoped NNReal
open NativeCappedForest (ClockTree)
open NativeVirtualRosters (lca)
open BarrierOrder (HeightOrdered)
open CompleteNativeGrid (PositiveWidths)
open MarkTree (Site)
open OrderedCuts (rank)
open NativeAdjacentBoundaries (edges boundary)
open NativeReserveMetricBounds (span names)
open NativeAssignedWeightedShortcut (normalized)

variable {A B : Type}

def dated {t : ClockTree} (label : Site t→Option A) (x : Site t) :=
  (label x).map (x,·)

theorem word (t : ClockTree) (label : Site t→Option A) :
    names t label=(NativeOldFibers.leaves t).filterMap label := by
  simp only [names,NativeSoftBodySubtreeTape.mapped,List.filterMap_map,Function.comp_def,id_eq]

theorem ordered (t : ClockTree) (label : Site t→Option A) :
    (names t (dated label)).Pairwise (fun a b => rank a.1<rank b.1) := by
  rw [word]
  apply (NativeOldFibers.leaves_ordered t).filterMap
  intro x y before a left b right
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp left
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp right
  exact before

private theorem kept {α β : Type} (s r : α→Option β) (covers : ∀x a,s x=some a → r x=some a) (xs : List α) :
    (xs.filterMap s).Sublist (xs.filterMap r) := by
  induction xs with
  | nil => exact .slnil
  | cons x xs ih =>
    cases read : s x with
    | none =>
      cases more : r x with
      | none => simpa only [List.filterMap_cons_none read,List.filterMap_cons_none more] using ih
      | some a => simpa only [List.filterMap_cons_none read,List.filterMap_cons_some more] using ih.cons a
    | some a => simpa only [List.filterMap_cons_some read,List.filterMap_cons_some (covers x a read)] using ih.cons_cons a

theorem edge_sites (t : ClockTree) (label : Site t→Option A) (e : ℝ×A×A) (hit : e∈edges t label) :
    ∃x y, label x=some e.2.1 ∧ label y=some e.2.2 ∧ e.1=(lca x y).height := by
  induction t with
  | vertex => simp [edges] at hit
  | join l w r il ir =>
    simp only [edges,List.mem_append] at hit
    rcases hit with (left|join)|right
    · obtain ⟨x,y,xon,yon,fare⟩ := il _ left
      exact ⟨.left x,.left y,xon,yon,fare⟩
    · unfold boundary at join
      split at join
      next a b low high =>
        simp only [List.map_cons,List.map_nil,List.mem_singleton] at join
        subst e
        have leftMem := List.mem_of_getLast? low
        have rightMem := List.mem_of_head? high
        rw [word] at leftMem rightMem
        obtain ⟨x,_,xon⟩ := List.mem_filterMap.mp leftMem
        obtain ⟨y,_,yon⟩ := List.mem_filterMap.mp rightMem
        exact ⟨.left x,.right y,xon,yon,rfl⟩
      next => simp at join
    · obtain ⟨x,y,xon,yon,fare⟩ := ir _ right
      exact ⟨.right x,.right y,xon,yon,fare⟩

private theorem map_names (t : ClockTree) (label : Site t→Option A) (f : A→B) :
    (names t label).map f=names t (fun x => (label x).map f) := by
  simp only [word,List.map_filterMap]

private theorem map_boundary (xs ys : List A) (f : A→B) :
    (boundary xs ys).map (fun z => (f z.1,f z.2))=boundary (xs.map f) (ys.map f) := by
  cases left : xs.getLast? <;> cases right : ys.head? <;> simp [boundary,left,right]

theorem map_edges (t : ClockTree) (label : Site t→Option A) (f : A→B) :
    (edges t label).map (fun e => (e.1,f e.2.1,f e.2.2))=edges t (fun x => (label x).map f) := by
  induction t with
  | vertex => rfl
  | join l w r il ir =>
    simp only [edges,List.map_append,il,ir,List.map_map,Function.comp_def]
    rw [←map_names l (fun x => label (.left x)) f,←map_names r (fun x => label (.right x)) f,←map_boundary]
    simp only [List.map_map,Function.comp_def]

def cost (metric : A→A→ℝ≥0) (t : ClockTree) (label : Site t→Option A) :=
  ((edges t label).map (fun e => metric e.2.1 e.2.2/e.1.toNNReal)).sum

theorem exact_cost (metric : A→A→ℝ≥0) (t : ClockTree) (label : Site t→Option A) :
    cost metric t label=span (normalized metric) (names t (dated label)) := by
  have plain : (fun x => (dated label x).map Prod.snd)=label := by
    funext x
    cases h : label x <;> simp [dated,h]
  rw [cost,←plain,←map_edges,plain,NativeReserveMetricBounds.zipped,←NativeAdjacentBoundaries.partition]
  simp only [List.map_map,Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e hit
  obtain ⟨x,y,one,two,unit⟩ := edge_sites t _ e hit
  obtain ⟨_,_,same⟩ := Option.map_eq_some_iff.mp one
  obtain ⟨_,_,also⟩ := Option.map_eq_some_iff.mp two
  have left := congrArg Prod.fst same
  have right := congrArg Prod.fst also
  change x=e.2.1.1 at left
  change y=e.2.2.1 at right
  simp only [normalized,unit,left,right]

theorem completed (metric : A→A→ℝ≥0) (triangle : ∀a b c,metric a c≤metric a b+metric b c)
    (t : ClockTree) (shape : HeightOrdered t) (pos : PositiveWidths t)
    (s r : Site t→Option A) (covers : ∀x a,s x=some a → r x=some a) :
    cost metric t s≤cost metric t r := by
  rw [exact_cost,exact_cost]
  apply NativeAssignedWeightedShortcut.ordered metric triangle shape pos _ (ordered t r)
  rw [word,word]
  apply kept
  intro x a h
  obtain ⟨b,hit,rfl⟩ := Option.map_eq_some_iff.mp h
  simp only [dated,covers _ _ hit,Option.map_some]

end UndirectedSSSP.NativeAssignedAnchorShortcuts
