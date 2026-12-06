import NativePostRosters
import NativeSparseGroupGraph

/-! The two actual strict components of one LCA request are siblings in
the same real parent group, or both roots. Thus the global cheap graph is
a disjoint union of the very rosters used by the physical gap compiler. -/
namespace UndirectedSSSP.NativeSiblingParents
open NativeMergeHierarchy (Tree Link Class)
open NativeCatalogBoundaries (catalog cut trees)
open NativeGroupKeys (Member)
open NativeGroupRosters (Parent)
variable {n b d : Nat} {I : Type*}

theorem post (rows : List (Link n I (Fin b))) (a : Member rows) (l r : Tree n I Nat) (e : Link n I Nat)
    (atTree : a.val.tree=.join l e r) : a.val.tree∈NativeCutComponents.cuts (trees rows) (e.height+1) := by
  have selected : a.val.tree∈NativePostRosters.selected e.height (catalog rows).entries :=
    List.mem_map.mpr ⟨a.val,List.mem_filter.mpr ⟨a.property,by simp [atTree,NativePostRosters.height]⟩,rfl⟩
  exact List.mem_reverse.mp ((NativePostRosters.roster (trees rows) (NativeIntegerRouting.ordered rows) e.height).subset selected)

theorem parent_equal (rows : List (Link n I (Fin b))) (a z : Member rows) (p q : Parent)
    (atA : a.val.parent=some p) (atZ : z.val.parent=some q) (height : p.2=q.2)
    (x y : Fin n) (left : x∈a.val.tree.leaves) (right : y∈z.val.tree.leaves)
    (connected : Class (NativeIntegerRouting.state rows) (·<p.2+1) x y) : p=q := by
  obtain ⟨u,idU,l,e,r,treeU,levelU⟩ := NativeGroupParents.exists_parent rows a p atA
  obtain ⟨v,idV,ll,f,rr,treeV,levelV⟩ := NativeGroupParents.exists_parent rows z q atZ
  have parentA : a.val.parent=some (u.val.node,e.height) := by rw [idU,levelU];exact atA
  have parentZ : z.val.parent=some (v.val.node,f.height) := by rw [idV,levelV];exact atZ
  have xin := NativeGroupParents.inside rows a u l r e parentA treeU x left
  have yin := NativeGroupParents.inside rows z v ll rr f parentZ treeV y right
  have uPost : u.val.tree∈NativeCutComponents.cuts (trees rows) (p.2+1) := by
    rw [←levelU];exact post rows u l r e treeU
  have distinct : ((trees rows).flatMap Tree.leaves).Nodup :=
    (NativeForestVolume.all_names _ (NativeIntegerRouting.good rows)).nodup_iff.mpr (List.nodup_finRange n)
  have shared : y∈u.val.tree.leaves :=
    (NativeCutComponents.component (trees rows) distinct (p.2+1) u.val.tree uPost x xin y).mp
      ((NativeMergeHierarchy.class_in_forest _ _ x y).mp connected)
  have nd := NativePostRosters.unique (trees rows) (NativeIntegerRouting.ordered rows) distinct p.2
  simp only [NativePostRosters.selected,List.flatMap_map] at nd
  have equal : u.val=v.val := NativeGroupKeys.same_leaf (fun t => t.tree.leaves) _ nd u.val v.val
    (List.mem_filter.mpr ⟨u.property,by simp [treeU,NativePostRosters.height,levelU]⟩)
    (List.mem_filter.mpr ⟨v.property,by simp [treeV,NativePostRosters.height,levelV,height]⟩) y shared yin
  apply Prod.ext _ height
  exact idU.symm.trans ((congrArg NativeGroupRosters.Entry.node equal).trans idV)

theorem root (rows : List (Link n I (Fin b))) (a : Member rows) :
    (cut rows a).val=b ↔ a.val.parent=none := by
  cases pa : a.val.parent with
  | none => simp [NativeCatalogBoundaries.cut_root rows a pa]
  | some p =>
    have less := NativeCatalogBoundaries.bounded rows a.val a.property p pa
    rw [NativeCatalogBoundaries.cut_child rows a p pa]
    simp [Nat.ne_of_lt less]

theorem query_connected (rows : List (Link n I (Fin b))) (rs : List (NativeIntegerRouting.Request n (Fin d)))
    (q : NativeBucketQueries.Ask n b (Fin d)) (present : q∈NativePreQueries.queries rows rs) :
    q.cut.val=b ∨ Class (NativeIntegerRouting.state rows) (·<q.cut.val+1) q.tail q.head := by
  obtain ⟨r,_,made⟩ := List.mem_filterMap.mp present
  by_cases eq : r.tail=r.head
  · simp [NativePreQueries.ask,eq] at made
  · cases found : NativeForestLCA.query (NativeIntegerRouting.index rows) r.tail r.head with
    | none =>
      have exact_ : (⟨r.id,⟨b,by omega⟩,r.tail,r.head⟩ : NativeBucketQueries.Ask n b (Fin d))=q :=
        by simpa [NativePreQueries.ask,eq,found] using made
      subst q
      exact .inl rfl
    | some h =>
      have exact_ : (⟨r.id,NativeIntegerRouting.boundary h b,r.tail,r.head⟩ : NativeBucketQueries.Ask n b (Fin d))=q :=
        by simpa [NativePreQueries.ask,eq,found] using made
      subst q
      have bounded := NativeIntegerRouting.bounded rows r.tail r.head eq h found
      have atH : (NativeIntegerRouting.boundary h b).val=h := Nat.min_eq_left bounded.le
      right
      change Class _ (·<(NativeIntegerRouting.boundary h b).val+1) _ _
      rw [atH]
      exact (NativeIntegerRouting.meeting rows r.tail r.head eq h found).2

theorem together (rows : List (Link n I (Fin b))) (rs : List (NativeIntegerRouting.Request n (Fin d)))
    (q : NativeBucketQueries.Ask n b (Fin d)) (present : q∈NativePreQueries.queries rows rs)
    (a z : Member rows) (cutA : cut rows a=q.cut) (cutZ : cut rows z=q.cut)
    (left : q.tail∈a.val.tree.leaves) (right : q.head∈z.val.tree.leaves) : a.val.parent=z.val.parent := by
  rcases query_connected rows rs q present with final_|connected
  · have ra := (root rows a).mp ((congrArg Fin.val cutA).trans final_)
    have rz := (root rows z).mp ((congrArg Fin.val cutZ).trans final_)
    exact ra.trans rz.symm
  · cases pa : a.val.parent with
    | none =>
      have last := (root rows a).mpr pa
      have value : (cut rows z).val=b := (congrArg Fin.val (cutZ.trans cutA.symm)).trans last
      exact ((root rows z).mp value).symm
    | some p =>
      cases pz : z.val.parent with
      | none =>
        have last := (root rows z).mpr pz
        have value : (cut rows a).val=b := (congrArg Fin.val (cutA.trans cutZ.symm)).trans last
        cases pa.symm.trans ((root rows a).mp value)
      | some t =>
        have hp : p.2=q.cut.val := (NativeCatalogBoundaries.cut_child rows a p pa).symm.trans (congrArg Fin.val cutA)
        have ht : t.2=q.cut.val := (NativeCatalogBoundaries.cut_child rows z t pz).symm.trans (congrArg Fin.val cutZ)
        have eq := parent_equal rows a z p t pa pz (hp.trans ht.symm) q.tail q.head left right (by simpa only [hp] using connected)
        exact congrArg some eq

theorem retained {v : Nat} {D : Type*} [LinearOrder D] (rows : List (Link n I (Fin b)))
    (embed : Fin v → Fin n) (height : Fin (b+1) → D) (data : Vector (ShadowCompiler.Row (Fin v) D) d)
    (a : NativeSparseGroupGraph.Arc rows d) (present : a∈NativeSparseGroupGraph.run rows embed height data) :
    a.tail.val.parent=a.head.val.parent := by
  obtain ⟨q,mem,made⟩ := List.mem_filterMap.mp present
  obtain ⟨left,right,readL,readR,cutL,cutR,leafL,leafR⟩ := NativeGroupMatch.complete rows
    (NativeSparseGroupGraph.requests embed data) (NativeSparseGroupGraph.numbered embed data) q mem
  have same := together rows (NativeSparseGroupGraph.requests embed data) q mem left right cutL cutR leafL leafR
  by_cases low : (data.get q.id).cost<height q.cut
  · by_cases eq : NativeGroupProjection.address rows left=NativeGroupProjection.address rows right
    · simp [NativeSparseGroupGraph.emit,low,readL,readR,eq] at made
    · have exact_ : (⟨q.id,q.cut,left,right⟩ : NativeSparseGroupGraph.Arc rows d)=a := by
        simpa [NativeSparseGroupGraph.emit,low,readL,readR,eq] using made
      subst a
      exact same
  · simp [NativeSparseGroupGraph.emit,low] at made

end UndirectedSSSP.NativeSiblingParents
