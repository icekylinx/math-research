import NativeCutComponents

/-! The catalog keeps the original ordered, joined and unique-leaf tree
pointers. In particular its constant-time anchor is a real member of the
corresponding physical component. -/
namespace UndirectedSSSP.NativeCatalogTrees
open NativeMergeHierarchy (Tree Link)
open NativeGroupRosters (Entry Parent walk)
variable {n : Nat} {I : Type*}

theorem inherited (test : Tree n I Nat → Prop)
    (descend : ∀l e r,test (.join l e r) → test l ∧ test r)
    (t : Tree n I Nat) (good : test t) (p : Option Parent) (start : Nat) (tail : List (Entry n I))
    (prior : ∀a∈tail,test a.tree) : ∀a∈(walk t p start tail).entries,test a.tree := by
  induction t generalizing p start tail with
  | leaf x =>
    intro a seen
    rcases List.mem_cons.mp seen with rfl|old
    · exact good
    · exact prior a old
  | join l e r il ir =>
    let own := NativeGroupRosters.owner p start e.height
    let saved := if NativeGroupRosters.shared p e.height then tail else (⟨start,p,.join l e r⟩ : Entry n I)::tail
    have initial : ∀a∈saved,test a.tree := by
      intro a seen
      unfold saved at seen
      split at seen
      · exact prior a seen
      · rcases List.mem_cons.mp seen with rfl|old
        · exact good
        · exact prior a old
    obtain ⟨left,right⟩ := descend l e r good
    exact ir right (some own) _ _ (il left (some own) (start+1) saved initial)

theorem forest (test : Tree n I Nat → Prop)
    (descend : ∀l e r,test (.join l e r) → test l ∧ test r)
    (ts : List (Tree n I Nat)) (good : ∀t∈ts,test t) (start : Nat) (tail : List (Entry n I))
    (prior : ∀a∈tail,test a.tree) : ∀a∈(NativeForestCatalog.run ts start tail).entries,test a.tree := by
  induction ts generalizing start tail with
  | nil => exact prior
  | cons t ts ih =>
    exact ih (fun u seen => good u (List.mem_cons_of_mem _ seen)) _ _
      (inherited test descend t (good t List.mem_cons_self) none start tail prior)

theorem ordered (ts : List (Tree n I Nat)) (order : ∀t∈ts,t.Ordered)
    (a : NativeForestCatalog.Member (NativeForestCatalog.build ts order)) : a.val.tree.Ordered :=
  forest Tree.Ordered (fun _ _ _ good => ⟨good.1,good.2.1⟩) ts order 0 [] (by simp) a.val a.property

theorem joined (ts : List (Tree n I Nat)) (order : ∀t∈ts,t.Ordered)
    (joins : ∀t∈ts,t.Joined) (a : NativeForestCatalog.Member (NativeForestCatalog.build ts order)) : a.val.tree.Joined :=
  forest Tree.Joined (fun _ _ _ good => good.2.2) ts joins 0 [] (by simp) a.val a.property

theorem anchor (ts : List (Tree n I Nat)) (order : ∀t∈ts,t.Ordered)
    (joins : ∀t∈ts,t.Joined) (a : NativeForestCatalog.Member (NativeForestCatalog.build ts order)) :
    NativeGroupRosters.anchor a.val.tree∈a.val.tree.leaves :=
  NativeGroupRosters.anchor_mem _ (joined ts order joins a)

theorem unique (ts : List (Tree n I Nat)) (order : ∀t∈ts,t.Ordered)
    (distinct : (ts.flatMap Tree.leaves).Nodup)
    (a : NativeForestCatalog.Member (NativeForestCatalog.build ts order)) : a.val.tree.leaves.Nodup := by
  apply forest (fun t => t.leaves.Nodup) _ ts _ 0 [] (by simp) a.val a.property
  · intro l e r good
    obtain ⟨left,right,_⟩ := List.nodup_append.mp good
    exact ⟨left,right⟩
  · exact (List.nodup_flatMap.mp distinct).1

theorem at_height (ts : List (Tree n I Nat)) (order : ∀t∈ts,t.Ordered)
    (distinct : (ts.flatMap Tree.leaves).Nodup) (h : Nat) :
    ((NativeHeightRosters.selected h (NativeForestCatalog.build ts order).entries).flatMap Tree.leaves).Nodup := by
  have direct : ((NativeCutComponents.cuts ts h).flatMap Tree.leaves).Nodup := by
    rwa [NativeCutComponents.names]
  have reverse : ((NativeCutComponents.cuts ts h).reverse.flatMap Tree.leaves).Nodup :=
    (List.Perm.flatMap_right Tree.leaves (List.reverse_perm _)).nodup_iff.mpr direct
  exact reverse.sublist ((NativeHeightRosters.sublist ts order h).flatMap Tree.leaves)

end UndirectedSSSP.NativeCatalogTrees
