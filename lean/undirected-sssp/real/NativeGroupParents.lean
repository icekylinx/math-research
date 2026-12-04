import NativeGroupProjection

/-! Every stored parent pointer resolves to an actual catalog entry, and
its child is one of the complete strict children of that entry. -/
namespace UndirectedSSSP.NativeGroupParents
open NativeMergeHierarchy (Tree Link)
open NativeGroupRosters (Parent Entry walk owner shared)
open NativeCatalogBoundaries (catalog)
open NativeGroupKeys (Member)
variable {n b : Nat} {I : Type*}

def Present (es : List (Entry n I)) (p : Option Parent) :=
  ∀q,p=some q → ∃a∈es,a.node=q.1 ∧ ∃l e r,a.tree=Tree.join l e r ∧ e.height=q.2

theorem kept (t : Tree n I Nat) (p : Option Parent) (start : Nat) (tail : List (Entry n I)) :
    tail⊆(walk t p start tail).entries := by
  induction t generalizing p start tail with
  | leaf => exact fun _ mem => List.mem_cons_of_mem _ mem
  | join l e r il ir =>
    intro a seen
    apply ir
    apply il
    split
    · exact seen
    · exact List.mem_cons_of_mem _ seen

theorem walk_parent (t : Tree n I Nat) (p : Option Parent) (start : Nat) (tail es : List (Entry n I))
    (contains : (walk t p start tail).entries⊆es) (above : Present es p)
    (a : Entry n I) (seen : a∈(walk t p start tail).entries) : a∈tail ∨ Present es a.parent := by
  induction t generalizing p start tail with
  | leaf x =>
    rcases List.mem_cons.mp seen with rfl|old
    · exact .inr above
    · exact .inl old
  | join l e r il ir =>
    let own := owner p start e.height
    let saved := if shared p e.height then tail else (⟨start,p,.join l e r⟩ : Entry n I)::tail
    let left := walk l (some own) (start+1) saved
    have leftIn : left.entries⊆es := fun _ mem => contains (kept r (some own) left.next left.entries mem)
    have savedIn : saved⊆es := fun _ mem => leftIn (kept l (some own) (start+1) saved mem)
    have next : Present es (some own) := by
      intro q eq
      obtain rfl := Option.some.inj eq
      cases p with
      | none =>
        refine ⟨⟨start,none,.join l e r⟩,?_,rfl,l,e,r,rfl,rfl⟩
        apply savedIn
        simp [saved,shared]
      | some parent =>
        by_cases same : parent.2=e.height
        · have eq : own=parent := by simp [own,owner,same]
          rw [eq]
          exact above parent rfl
        · refine ⟨⟨start,some parent,.join l e r⟩,?_,?_,l,e,r,rfl,?_⟩
          · apply savedIn
            simp [saved,shared,same]
          · simp [own,owner,same]
          · simp [own,owner,same]
    rcases ir (some own) left.next left.entries contains next seen with inLeft|done
    · rcases il (some own) (start+1) saved leftIn next inLeft with inSaved|done
      · unfold saved at inSaved
        split at inSaved
        · exact .inl inSaved
        · rcases List.mem_cons.mp inSaved with rfl|old
          · exact .inr above
          · exact .inl old
      · exact .inr done
    · exact .inr done

theorem forest_kept (ts : List (Tree n I Nat)) (start : Nat) (tail : List (Entry n I)) :
    tail⊆(NativeForestCatalog.run ts start tail).entries := by
  induction ts generalizing start tail with
  | nil => exact fun _ mem => mem
  | cons t ts ih => exact fun _ mem => ih _ _ (kept t none start tail mem)

theorem forest_parent (ts : List (Tree n I Nat)) (start : Nat) (tail es : List (Entry n I))
    (contains : (NativeForestCatalog.run ts start tail).entries⊆es)
    (a : Entry n I) (seen : a∈(NativeForestCatalog.run ts start tail).entries) :
    a∈tail ∨ Present es a.parent := by
  induction ts generalizing start tail with
  | nil => exact .inl seen
  | cons t ts ih =>
    let first := walk t none start tail
    rcases ih first.next first.entries contains seen with inFirst|done
    · exact walk_parent t none start tail es (fun _ mem => contains (forest_kept ts first.next first.entries mem))
        (by simp [Present]) a inFirst
    · exact .inr done

theorem exists_parent (rows : List (Link n I (Fin b))) (a : Member rows) (p : Parent)
    (parent : a.val.parent=some p) :
    ∃z : Member rows,z.val.node=p.1 ∧ ∃l e r,z.val.tree=Tree.join l e r ∧ e.height=p.2 := by
  have found := forest_parent (NativeCatalogBoundaries.trees rows) 0 [] (catalog rows).entries
    (fun _ mem => mem) a.val a.property
  have atParent := found.resolve_left (by simp)
  obtain ⟨z,present,id,l,e,r,treeAt,height⟩ := atParent p parent
  exact ⟨⟨z,present⟩,id,l,e,r,treeAt,height⟩

theorem child (rows : List (Link n I (Fin b))) (a z : Member rows) (l r : Tree n I Nat) (e : Link n I Nat)
    (parent : a.val.parent=some (z.val.node,e.height)) (atTree : z.val.tree=.join l e r) :
    a.val.tree∈NativeLevelGroups.children (.join l e r) := by
  have selected : a.val.tree∈NativeGroupChildren.selected (some (z.val.node,e.height)) (catalog rows).entries :=
    List.mem_map.mpr ⟨a.val,List.mem_filter.mpr ⟨a.property,decide_eq_true parent⟩,rfl⟩
  rw [(catalog rows).complete z.val z.property l e r atTree] at selected
  exact List.mem_reverse.mp selected

theorem inside (rows : List (Link n I (Fin b))) (a z : Member rows) (l r : Tree n I Nat) (e : Link n I Nat)
    (parent : a.val.parent=some (z.val.node,e.height)) (atTree : z.val.tree=.join l e r)
    (x : Fin n) (present : x∈a.val.tree.leaves) : x∈z.val.tree.leaves := by
  have all : x∈(NativeLevelGroups.children (.join l e r)).flatMap Tree.leaves :=
    List.mem_flatMap.mpr ⟨a.val.tree,child rows a z l r e parent atTree,present⟩
  rw [NativeLevelGroups.children_leaves] at all
  simpa only [atTree,Tree.leaves] using all

end UndirectedSSSP.NativeGroupParents
