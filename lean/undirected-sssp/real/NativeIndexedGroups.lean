import NativeChildBuckets

/-! Rebuild the clock shape through actual numbered child lists. The
shared directory is an input of the recursion, and the original native
trees remain the physical certificate pointers. -/
namespace UndirectedSSSP.NativeIndexedGroups
open NativeMergeHierarchy (Tree Link)
open NativeForestCatalog (Catalog Member)
open NativeChildBuckets (Index)
open NativeLevelGroups (size bundle children)
variable {n : Nat} {I : Type*} {c : Catalog n I}

def rebuild (index : Index c) (a : Member c) : Tree n Unit Nat :=
  match _atTree : a.val.tree with
  | .leaf x => .leaf x
  | .join _l e _r =>
    let ts := (index.children a e.height).attach.map (fun x => rebuild index x.val)
    bundle e.height (.leaf e.tail) ts
termination_by size a.val.tree
decreasing_by exact index.smaller a _l _r e _atTree x.val x.property

theorem leaf (index : Index c) (a : Member c) (x : Fin n) (atTree : a.val.tree=.leaf x) :
    rebuild index a=.leaf x := by rw [rebuild,atTree]

theorem join (index : Index c) (a : Member c) (l r : Tree n I Nat) (e : Link n I Nat)
    (atTree : a.val.tree=.join l e r) : rebuild index a=
      bundle e.height (.leaf e.tail) ((index.children a e.height).attach.map (fun x => rebuild index x.val)) := by
  rw [rebuild,atTree]

theorem two (index : Index c) (a : Member c) (l r : Tree n I Nat) (e : Link n I Nat)
    (atTree : a.val.tree=.join l e r) : 2≤(index.children a e.height).length := by
  have length := (index.proper a l e r atTree).length_eq
  rw [List.length_map] at length
  change 2≤(NativeChildBuckets.lookup c index.table a e.height).length
  rw [length]
  exact NativeLevelGroups.children_two l r e

theorem leaves (index : Index c) (a : Member c) : (rebuild index a).leaves.Perm a.val.tree.leaves := by
  cases atTree : a.val.tree with
  | leaf x => rw [leaf index a x atTree];exact List.Perm.refl _
  | join l e r =>
    let ts := (index.children a e.height).attach.map (fun x => rebuild index x.val)
    have many : 2≤ts.length := by
      simpa only [ts,List.length_map,List.length_attach] using two index a l r e atTree
    have nonempty : ts≠[] := by intro eq;rw [eq] at many;contradiction
    rw [join index a l r e atTree,NativeLevelGroups.bundle_leaves _ _ _ nonempty]
    have localPerm : (ts.flatMap Tree.leaves).Perm
        ((index.children a e.height).flatMap (fun x => x.val.tree.leaves)) := by
      unfold ts
      rw [List.flatMap_map]
      have p : ((index.children a e.height).attach.flatMap (fun x => (rebuild index x.val).leaves)).Perm
          ((index.children a e.height).attach.flatMap (fun x => x.val.val.tree.leaves)) := by
        apply List.Perm.flatMap_left
        intro x _
        exact leaves index x.val
      have erase := congrArg (List.flatMap (fun y : Member c => y.val.tree.leaves))
        (List.attach_map_subtype_val (index.children a e.height))
      rw [List.flatMap_map] at erase
      rw [erase] at p
      exact p
    have parents := List.Perm.flatMap_right Tree.leaves (index.proper a l e r atTree)
    rw [List.flatMap_map] at parents
    exact (localPerm.trans parents).trans (List.Perm.of_eq (NativeLevelGroups.children_leaves l r e))
termination_by size a.val.tree
decreasing_by exact index.smaller a l r e atTree x.val x.property

theorem cuts (index : Index c) (a : Member c) (allow : Nat → Prop)
    (down : ∀ {u v},u≤v → allow v → allow u) (x y : Fin n) :
    (rebuild index a).Cut allow x y ↔ a.val.tree.Cut allow x y := by
  cases atTree : a.val.tree with
  | leaf z => rw [leaf index a z atTree];rfl
  | join l e r =>
    let ts := (index.children a e.height).attach.map (fun z => rebuild index z.val)
    have many : 2≤ts.length := by
      simpa only [ts,List.length_map,List.length_attach] using two index a l r e atTree
    have nonempty : ts≠[] := by intro eq;rw [eq] at many;contradiction
    by_cases yes : allow e.height
    · rw [join index a l r e atTree,NativeLevelGroups.bundle_high _ _ yes _ _ many]
      have names := leaves index a
      rw [join index a l r e atTree,atTree] at names
      rw [names.mem_iff,names.mem_iff]
      exact ⟨fun both => .inr (.inr ⟨yes,both⟩),Tree.cut_inside allow _⟩
    · rw [join index a l r e atTree,NativeLevelGroups.bundle_low _ _ yes _ _ nonempty]
      have lifted : (∃t∈ts,t.Cut allow x y) ↔ ∃t∈children (.join l e r),t.Cut allow x y := by
        constructor
        · rintro ⟨t,seen,cut⟩
          obtain ⟨old,_,rfl⟩ := List.mem_map.mp seen
          have member : old.val.val.tree∈children (.join l e r) :=
            (index.proper a l e r atTree).mem_iff.mp (List.mem_map.mpr ⟨old.val,old.property,rfl⟩)
          exact ⟨old.val.val.tree,member,(cuts index old.val allow down x y).mp cut⟩
        · rintro ⟨t,seen,cut⟩
          obtain ⟨old,present,rfl⟩ := List.mem_map.mp ((index.proper a l e r atTree).mem_iff.mpr seen)
          refine ⟨rebuild index old,List.mem_map.mpr ⟨⟨old,present⟩,by simp,rfl⟩,?_⟩
          exact (cuts index old allow down x y).mpr cut
      have cover (w : Nat) (allowed : allow w) : decide (w<e.height)=true :=
        decide_eq_true (lt_of_not_ge (fun ge => yes (down ge allowed)))
      rw [lifted]
      simp only [children,List.mem_append,or_and_right,exists_or,
        NativeLevelGroups.refined_cuts _ allow cover,Tree.Cut,yes,false_and,or_false]
termination_by size a.val.tree
decreasing_by
  · exact index.smaller a l r e atTree old.val old.property
  · exact index.smaller a l r e atTree old present

theorem bound (index : Index c) (a : Member c) (cap : Nat)
    (bounded : ∀e∈a.val.tree.links,e.height≤cap) :
    ∀e∈(rebuild index a).links,e.height≤cap := by
  cases atTree : a.val.tree with
  | leaf x => rw [leaf index a x atTree];simp [Tree.links]
  | join l e r =>
    let ts := (index.children a e.height).attach.map (fun x => rebuild index x.val)
    have many : 2≤ts.length := by
      simpa only [ts,List.length_map,List.length_attach] using two index a l r e atTree
    have nonempty : ts≠[] := by intro eq;rw [eq] at many;contradiction
    rw [atTree] at bounded
    rw [join index a l r e atTree]
    apply NativeLevelGroups.bundle_bound _ _ (bounded e List.mem_cons_self) _ ts nonempty
    intro t seen
    obtain ⟨old,_,rfl⟩ := List.mem_map.mp seen
    apply bound index old.val cap
    intro f present
    apply bounded f
    apply List.mem_cons_of_mem
    apply NativeLevelGroups.children_links l r e old.val.val.tree
    · exact (index.proper a l e r atTree).mem_iff.mp (List.mem_map.mpr ⟨old.val,old.property,rfl⟩)
    · exact present
termination_by size a.val.tree
decreasing_by
  subst_vars
  exact index.smaller a l r e atTree old.val old.property

theorem ordered (index : Index c) (a : Member c) (order : a.val.tree.Ordered) :
    (rebuild index a).Ordered := by
  cases atTree : a.val.tree with
  | leaf x => rw [leaf index a x atTree];trivial
  | join l e r =>
    let ts := (index.children a e.height).attach.map (fun x => rebuild index x.val)
    have many : 2≤ts.length := by
      simpa only [ts,List.length_map,List.length_attach] using two index a l r e atTree
    have nonempty : ts≠[] := by intro eq;rw [eq] at many;contradiction
    rw [atTree] at order
    have each : ∀t∈ts,t.Ordered := by
      intro t seen
      obtain ⟨old,_,rfl⟩ := List.mem_map.mp seen
      apply ordered index old.val
      exact NativeLevelGroups.children_ordered _ _ order
        ((index.proper a l e r atTree).mem_iff.mp (List.mem_map.mpr ⟨old.val,old.property,rfl⟩))
    have small : ∀t∈ts,∀f∈t.links,f.height≤e.height := by
      intro t seen
      obtain ⟨old,_,rfl⟩ := List.mem_map.mp seen
      apply bound index old.val e.height
      intro f present
      exact order.2.2 f (NativeLevelGroups.children_links l r e old.val.val.tree
        ((index.proper a l e r atTree).mem_iff.mp (List.mem_map.mpr ⟨old.val,old.property,rfl⟩)) present)
    rw [join index a l r e atTree]
    change (bundle e.height (.leaf e.tail) ts).Ordered
    cases shape : ts with
    | nil => exact (nonempty shape).elim
    | cons head tail =>
      exact NativeLevelGroups.weld_ordered e.height head tail
        (by simpa only [shape] using each) (by simpa only [shape] using small)
termination_by size a.val.tree
decreasing_by
  subst_vars
  exact index.smaller a l r e atTree old.val old.property

end UndirectedSSSP.NativeIndexedGroups
