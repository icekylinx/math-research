import NativeRosterDirectory
import NativeCertificateOrder

/-! The compact arrays contain precisely the actual strict children.
The original physical subtree witnesses are proof data; the numerical
consumer uses the already stored arrays and global ordinal lookup. -/
noncomputable section
namespace UndirectedSSSP.NativeRosterChildren
open NativeMergeHierarchy (Tree Link)
open NativeCatalogBoundaries (catalog)
open NativeGroupKeys (Member)
open NativeGroupProjection (address)
open NativeRosterDirectory (Parent Compiled arrays lists)
variable {n b : Nat} {I : Type*}

theorem get_mem {A : Type*} {k : Nat} (v : Vector A k) (i : Fin k) : v.get i∈v.toList := by
  rcases v with ⟨xs,size⟩
  subst k
  simp [Vector.get,Vector.toList]

theorem parent_value (rows : List (Link n I (Fin b))) (a : Member rows) :
    (NativeForestCatalog.parent (catalog rows) a).val=(a.val.parent.map Prod.fst).getD (catalog rows).slots := by
  unfold NativeForestCatalog.parent
  split <;> simp_all

def root (rows : List (Link n I (Fin b))) : Parent rows := ⟨(catalog rows).slots,by omega⟩

theorem root_parent (rows : List (Link n I (Fin b))) (a : Member rows) :
    NativeForestCatalog.parent (catalog rows) a=root rows ↔ a.val.parent=none := by
  rw [Fin.ext_iff,parent_value]
  cases pa : a.val.parent with
  | none => simp [root]
  | some p =>
    have lt := ((catalog rows).parents a.val a.property p pa).trans ((catalog rows).bounded a.val a.property)
    simp [root,Nat.ne_of_lt lt]

theorem roots (rows : List (Link n I (Fin b))) :
    (((arrays rows).get (root rows)).toList.map (fun a => a.val.tree)).Perm (NativeCatalogBoundaries.trees rows) := by
  rw [NativeRosterDirectory.arrays_at,List.toList_toArray,lists,NativeChildBuckets.bins,BusinessIndex.bucketed_at]
  have filter_ : ((catalog rows).entries.attach.filter (fun a => decide (some (NativeForestCatalog.parent (catalog rows) a)=some (root rows))))=
      ((catalog rows).entries.attach.filter (fun a => decide (a.val.parent=none))) := by
    apply List.filter_congr
    intro a _
    simp only [Option.some.injEq,root_parent rows a]
  rw [filter_,NativeChildBuckets.erase,List.attach_map_subtype_val]
  change (NativeGroupChildren.selected none (NativeForestCatalog.run (NativeCatalogBoundaries.trees rows) 0 []).entries).Perm _
  rw [NativeCatalogBoundaries.roots]
  simp [NativeGroupChildren.selected]

theorem Compiled.roots {rows : List (Link n I (Fin b))} (index : Compiled rows) :
    ((index.kids (root rows)).toList.map (fun a => a.val.tree)).Perm (NativeCatalogBoundaries.trees rows) := by
  change ((index.data.get (root rows)).toList.map (fun a => a.val.tree)).Perm _
  rw [index.proper]
  exact NativeRosterChildren.roots rows

theorem parent_group (rows : List (Link n I (Fin b))) (a z : Member rows)
    (l r : Tree n I Nat) (e : Link n I Nat) (atTree : z.val.tree=.join l e r) :
    NativeForestCatalog.parent (catalog rows) a=address rows z ↔ a.val.parent=some (z.val.node,e.height) := by
  constructor
  · intro encoded
    have ids := congrArg Fin.val encoded
    rw [parent_value] at ids
    cases pa : a.val.parent with
    | none =>
      have size := (catalog rows).bounded z.val z.property
      have bad : (catalog rows).slots=z.val.node := by simpa [pa,address,NativeForestCatalog.node] using ids
      omega
    | some p =>
      have parentId : p.1=z.val.node := by simpa [pa,address,NativeForestCatalog.node] using ids
      obtain ⟨u,idU,ll,f,rr,treeU,levelU⟩ := NativeGroupParents.exists_parent rows a p pa
      have same : u=z := by
        apply NativeForestCatalog.node_injective (catalog rows)
        apply Fin.ext
        exact idU.trans parentId
      subst u
      have level : f.height=e.height := Option.some.inj (congrArg NativePostRosters.height (treeU.symm.trans atTree))
      have pair : p=(z.val.node,e.height) := Prod.ext parentId (levelU.symm.trans level)
      exact congrArg some pair
  · intro parent
    exact NativeChildBuckets.encoded (catalog rows) z a e.height parent

theorem compact (rows : List (Link n I (Fin b))) (z : Member rows)
    (l r : Tree n I Nat) (e : Link n I Nat) (atTree : z.val.tree=.join l e r) :
    (((arrays rows).get (address rows z)).toList.map (fun a => a.val.tree)).Perm
      (NativeLevelGroups.children (.join l e r)) := by
  rw [NativeRosterDirectory.arrays_at,List.toList_toArray,lists,NativeChildBuckets.bins,BusinessIndex.bucketed_at]
  have filter_ : ((catalog rows).entries.attach.filter (fun a => decide (some (NativeForestCatalog.parent (catalog rows) a)=some (address rows z))))=
      ((catalog rows).entries.attach.filter (fun a => decide (a.val.parent=some (z.val.node,e.height)))) := by
    apply List.filter_congr
    intro a _
    simp only [Option.some.injEq,parent_group rows a z l r e atTree]
  rw [filter_,NativeChildBuckets.erase,List.attach_map_subtype_val,(catalog rows).complete z.val z.property l e r atTree]
  exact List.reverse_perm _

theorem Compiled.children {rows : List (Link n I (Fin b))} (index : Compiled rows) (z : Member rows)
    (l r : Tree n I Nat) (e : Link n I Nat) (atTree : z.val.tree=.join l e r) :
    ((index.kids (address rows z)).toList.map (fun a => a.val.tree)).Perm
      (NativeLevelGroups.children (.join l e r)) := by
  change ((index.data.get (address rows z)).toList.map (fun a => a.val.tree)).Perm _
  rw [index.proper]
  exact compact rows z l r e atTree

theorem Compiled.child {rows : List (Link n I (Fin b))} (index : Compiled rows) (z : Member rows)
    (l r : Tree n I Nat) (e : Link n I Nat) (atTree : z.val.tree=.join l e r)
    (i : Fin (index.data.get (address rows z)).size) :
    ((index.kids (address rows z)).get i).val.tree∈z.val.tree.cutSubtrees (fun h => decide (h<e.height)) := by
  have inside := (Compiled.children index z l r e atTree).mem_iff.mp
    (List.mem_map.mpr ⟨(index.kids (address rows z)).get i,get_mem _ i,rfl⟩)
  simpa [atTree,Tree.cutSubtrees,NativeLevelGroups.children] using inside

def Compiled.node {rows : List (Link n I (Fin b))} (index : Compiled rows) (z : Member rows)
    (l r : Tree n I Nat) (e : Link n I Nat) (atTree : z.val.tree=.join l e r)
    (i : Fin (index.data.get (address rows z)).size) : NativeCertificateRestrictions.Node z.val.tree :=
  Classical.choose (NativeCertificateOrder.cut_node (fun h => decide (h<e.height)) z.val.tree
    ((index.kids (address rows z)).get i).val.tree (Compiled.child index z l r e atTree i))

theorem Compiled.node_tree {rows : List (Link n I (Fin b))} (index : Compiled rows) (z : Member rows)
    (l r : Tree n I Nat) (e : Link n I Nat) (atTree : z.val.tree=.join l e r)
    (i : Fin (index.data.get (address rows z)).size) :
    (Compiled.node index z l r e atTree i).tree=((index.kids (address rows z)).get i).val.tree :=
  Classical.choose_spec (NativeCertificateOrder.cut_node (fun h => decide (h<e.height)) z.val.tree
    ((index.kids (address rows z)).get i).val.tree (Compiled.child index z l r e atTree i))

end UndirectedSSSP.NativeRosterChildren
