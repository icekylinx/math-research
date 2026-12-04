import NativeGroupKeys

/-! Every pair first connected at a bucket has both endpoints in actual
child descriptors at that height. This supplies the sparse dictionary
coverage from the input merger, rather than as a compiler premise. -/
namespace UndirectedSSSP.NativeMeetingChildren
open NativeMergeHierarchy (Tree Link)
open NativeHeightRosters (nodes)
variable {n b : Nat} {I : Type*}

theorem frontier (t : Tree n I Nat) (order : t.Ordered) (h : Nat) (bound : ∀e∈t.links,e.height≤h) :
    nodes t (some h) h=t.cutSubtrees (fun x => decide (x<h)) := by
  induction t with
  | leaf x => simp [nodes,Tree.cutSubtrees]
  | join l e r il ir =>
    have root := bound e List.mem_cons_self
    by_cases same : e.height=h
    · have left := il order.1 (fun f seen => bound f (List.mem_cons_of_mem _ (List.mem_append_left _ seen)))
      have right := ir order.2.1 (fun f seen => bound f (List.mem_cons_of_mem _ (List.mem_append_right _ seen)))
      simp [nodes,same,Tree.cutSubtrees,left,right]
    · have low : e.height<h := lt_of_le_of_ne root same
      have different : some e.height≠some h := by simpa using same
      have left := NativeHeightRosters.below l (some e.height) h
        (fun f seen => (order.2.2 f (List.mem_append_left _ seen)).trans_lt low) different
      have right := NativeHeightRosters.below r (some e.height) h
        (fun f seen => (order.2.2 f (List.mem_append_right _ seen)).trans_lt low) different
      simp [nodes,Ne.symm same,Tree.cutSubtrees,low,left,right]

theorem cover (t : Tree n I Nat) (order : t.Ordered) (p : Option Nat) (h : Nat) (x y : Fin n)
    (together : t.Cut (·<h+1) x y) (apart : ¬t.Cut (·<h) x y) :
    ∃u∈nodes t p h,x∈u.leaves := by
  induction t generalizing p with
  | leaf z => exact (apart together).elim
  | join l e r il ir =>
    by_cases eq : e.height=h
    · have inside := Tree.cut_inside _ _ together
      have left := frontier l order.1 h (fun f seen => eq ▸ order.2.2 f (List.mem_append_left _ seen))
      have right := frontier r order.2.1 h (fun f seen => eq ▸ order.2.2 f (List.mem_append_right _ seen))
      have mem : x∈((nodes l (some e.height) h++nodes r (some e.height) h).flatMap Tree.leaves) := by
        rw [eq,left,right,List.flatMap_append,NativeForestVolume.cut_names,NativeForestVolume.cut_names]
        exact inside.1
      obtain ⟨u,seen,present⟩ := List.mem_flatMap.mp mem
      refine ⟨u,?_,present⟩
      simpa [nodes,eq] using seen
    · rcases together with left|right|cross
      · obtain ⟨u,seen,present⟩ := il order.1 (some e.height) left (fun cut => apart (.inl cut))
        exact ⟨u,List.mem_append_left _ (List.mem_append_right _ seen),present⟩
      · obtain ⟨u,seen,present⟩ := ir order.2.1 (some e.height) right (fun cut => apart (.inr (.inl cut)))
        exact ⟨u,List.mem_append_right _ seen,present⟩
      · have low : e.height<h := by omega
        exact (apart (.inr (.inr ⟨low,cross.2⟩))).elim

theorem descriptor (rows : List (Link n I (Fin b))) (h : Nat) (x y : Fin n)
    (together : NativeMergeHierarchy.Class (NativeIntegerRouting.state rows) (·<h+1) x y)
    (apart : ¬NativeMergeHierarchy.Class (NativeIntegerRouting.state rows) (·<h) x y) :
    ∃a : NativeGroupKeys.Member rows,a.val.parent.map Prod.snd=some h ∧ x∈a.val.tree.leaves := by
  obtain ⟨t,root,connected⟩ := (NativeMergeHierarchy.class_in_forest _ _ x y).mp together
  have separate : ¬t.Cut (·<h) x y := fun cut => apart
    ((NativeMergeHierarchy.class_in_forest _ _ x y).mpr ⟨t,root,cut⟩)
  obtain ⟨u,seen,present⟩ := cover t (NativeIntegerRouting.ordered rows t root) none h x y connected separate
  have all : u∈(NativeCatalogBoundaries.trees rows).flatMap (fun t => nodes t none h) :=
    List.mem_flatMap.mpr ⟨t,root,seen⟩
  have selected : u∈NativeHeightRosters.selected h (NativeCatalogBoundaries.catalog rows).entries := by
    change u∈NativeHeightRosters.selected h (NativeForestCatalog.run (NativeCatalogBoundaries.trees rows) 0 []).entries
    rw [NativeHeightRosters.forest]
    simpa only [NativeHeightRosters.selected,List.filter_nil,List.map_nil,List.append_nil,List.mem_reverse] using all
  obtain ⟨a,mem,eq⟩ := List.mem_map.mp selected
  obtain ⟨atA,height⟩ := List.mem_filter.mp mem
  exact ⟨⟨a,atA⟩,of_decide_eq_true height,eq ▸ present⟩

theorem routed (rows : List (Link n I (Fin b))) (x y : Fin n) (different : x≠y)
    (h : Nat) (read : NativeIntegerRouting.locate rows x y=some h) :
    ∃a : NativeGroupKeys.Member rows,(NativeCatalogBoundaries.cut rows a).val=h ∧ x∈a.val.tree.leaves := by
  obtain ⟨apart,together⟩ := NativeIntegerRouting.meeting rows x y different h read
  obtain ⟨a,parent,inside⟩ := descriptor rows h x y together apart
  cases pa : a.val.parent with
  | none => simp [pa] at parent
  | some p =>
    have height : p.2=h := by simpa [pa] using parent
    exact ⟨a,(NativeCatalogBoundaries.cut_child rows a p pa).trans height,inside⟩

end UndirectedSSSP.NativeMeetingChildren
