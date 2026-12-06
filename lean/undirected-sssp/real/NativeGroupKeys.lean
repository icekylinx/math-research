import NativeCatalogBoundaries

/-! A real child is uniquely identified by its parent height and the
native representative observed at that boundary. Root descriptors share
the final boundary. The key ranges are linear; their product is never
allocated. -/
namespace UndirectedSSSP.NativeGroupKeys
open NativeMergeHierarchy (Tree Link)
open NativeCatalogBoundaries (catalog trees cut)
variable {n b : Nat} {I Q : Type*}

abbrev Member (rows : List (Link n I (Fin b))) := NativeForestCatalog.Member (catalog rows)

def anchor (rows : List (Link n I (Fin b))) (a : Member rows) := NativeGroupRosters.anchor a.val.tree

theorem anchored (rows : List (Link n I (Fin b))) (a : Member rows) : anchor rows a∈a.val.tree.leaves := by
  apply NativeCatalogTrees.anchor (trees rows) (NativeIntegerRouting.ordered rows) _ a
  intro t seen
  obtain ⟨r,atR⟩ := (NativeMergeHierarchy.mem_forest _ _).mp seen
  exact (NativeIntegerRouting.good rows).joined r t atR

theorem at_cut (rows : List (Link n I (Fin b))) (a : Member rows) :
    a.val.tree∈NativeCutComponents.cuts (trees rows) (cut rows a).val := by
  cases pa : a.val.parent with
  | none =>
    rw [NativeCatalogBoundaries.cut_root rows a pa]
    have named : a.val.tree∈NativeGroupChildren.selected none (catalog rows).entries :=
      List.mem_map.mpr ⟨a.val,List.mem_filter.mpr ⟨a.property,decide_eq_true pa⟩,rfl⟩
    change a.val.tree∈NativeGroupChildren.selected none (NativeForestCatalog.run (trees rows) 0 []).entries at named
    rw [NativeCatalogBoundaries.roots] at named
    simp only [NativeGroupChildren.selected,List.filter_nil,List.map_nil,List.append_nil,List.mem_reverse] at named
    apply List.mem_flatMap.mpr
    refine ⟨a.val.tree,named,?_⟩
    have small := NativeCatalogBoundaries.small rows a.val.tree named
    cases atTree : a.val.tree with
    | leaf x => simp [Tree.cutSubtrees]
    | join l e r =>
      have low : e.height<b := small e (by rw [atTree];exact List.mem_cons_self)
      simp [Tree.cutSubtrees,low]
  | some p =>
    rw [NativeCatalogBoundaries.cut_child rows a p pa]
    exact NativeCutComponents.roster (trees rows) (NativeIntegerRouting.ordered rows) p.2 a.val a.property (by simp [pa])

def name (rows : List (Link n I (Fin b))) (qs : List (NativeBucketQueries.Ask n b Q)) (a : Member rows) :=
  NativeBucketReceipts.representative rows qs (cut rows a).val (anchor rows a)

def key (rows : List (Link n I (Fin b))) (qs : List (NativeBucketQueries.Ask n b Q)) (a : Member rows) :=
  (cut rows a,name rows qs a)

theorem identifies (rows : List (Link n I (Fin b))) (qs : List (NativeBucketQueries.Ask n b Q))
    (a : Member rows) (x : Fin n) :
    name rows qs a=NativeBucketReceipts.representative rows qs (cut rows a).val x ↔ x∈a.val.tree.leaves :=
  NativeCutComponents.native rows qs _ _ (at_cut rows a) _ (anchored rows a) x

theorem same_leaf {A : Type*} (leaves : A → List (Fin n)) (as : List A) (distinct : (as.flatMap leaves).Nodup)
    (a d : A) (atA : a∈as) (atD : d∈as) (x : Fin n) (left : x∈leaves a) (right : x∈leaves d) : a=d := by
  induction as with
  | nil => contradiction
  | cons v vs ih =>
    obtain ⟨_,rest,apart⟩ := List.nodup_append.mp distinct
    rcases List.mem_cons.mp atA with rfl|inA
    · rcases List.mem_cons.mp atD with rfl|inD
      · rfl
      · exact (apart _ left _ (List.mem_flatMap.mpr ⟨d,inD,right⟩) rfl).elim
    · rcases List.mem_cons.mp atD with rfl|inD
      · exact (apart _ right _ (List.mem_flatMap.mpr ⟨a,inA,left⟩) rfl).elim
      · exact ih rest inA inD

theorem unique (rows : List (Link n I (Fin b))) (qs : List (NativeBucketQueries.Ask n b Q)) :
    Function.Injective (key rows qs) := by
  intro a d same
  have height : cut rows a=cut rows d := congrArg Prod.fst same
  have names : name rows qs a=name rows qs d := congrArg Prod.snd same
  have shared : anchor rows d∈a.val.tree.leaves := by
    apply (identifies rows qs a (anchor rows d)).mp
    rw [height]
    exact names
  have origin := anchored rows d
  have distinct : ((trees rows).flatMap Tree.leaves).Nodup :=
    (NativeForestVolume.all_names _ (NativeIntegerRouting.good rows)).nodup_iff.mpr (List.nodup_finRange n)
  have valHeight := congrArg Fin.val height
  apply Subtype.ext
  cases pa : a.val.parent with
  | none =>
    rw [NativeCatalogBoundaries.cut_root rows a pa] at valHeight
    cases pd : d.val.parent with
    | none =>
      have nd := NativeCatalogBoundaries.root_unique (trees rows) (NativeIntegerRouting.ordered rows) distinct
      simp only [NativeGroupChildren.selected,List.flatMap_map] at nd
      exact same_leaf (fun e => e.tree.leaves) _ nd a.val d.val
        (List.mem_filter.mpr ⟨a.property,decide_eq_true pa⟩)
        (List.mem_filter.mpr ⟨d.property,decide_eq_true pd⟩) _ shared origin
    | some q =>
      rw [NativeCatalogBoundaries.cut_child rows d q pd] at valHeight
      have less := NativeCatalogBoundaries.bounded rows d.val d.property q pd
      omega
  | some p =>
    rw [NativeCatalogBoundaries.cut_child rows a p pa] at valHeight
    cases pd : d.val.parent with
    | none =>
      rw [NativeCatalogBoundaries.cut_root rows d pd] at valHeight
      have less := NativeCatalogBoundaries.bounded rows a.val a.property p pa
      omega
    | some q =>
      rw [NativeCatalogBoundaries.cut_child rows d q pd] at valHeight
      have nd := NativeCatalogTrees.at_height (trees rows) (NativeIntegerRouting.ordered rows) distinct p.2
      simp only [NativeHeightRosters.selected,List.flatMap_map] at nd
      exact same_leaf (fun e => e.tree.leaves) _ nd a.val d.val
        (List.mem_filter.mpr ⟨a.property,by simp [pa]⟩)
        (List.mem_filter.mpr ⟨d.property,by simp [pd,valHeight]⟩) _ shared origin

end UndirectedSSSP.NativeGroupKeys
