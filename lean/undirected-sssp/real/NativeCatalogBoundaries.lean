import NativeCatalogTrees

/-! Every child descriptor uses its real parent's bounded bucket key;
root descriptors use the single final boundary. -/
namespace UndirectedSSSP.NativeCatalogBoundaries
open NativeMergeHierarchy (Tree Link)
open NativeGroupRosters (Parent Entry walk)
variable {n b : Nat} {I : Type*}

def ParentBound (b : Nat) (p : Option Parent) := ∀q,p=some q → q.2<b
def EntriesBound (b : Nat) (es : List (Entry n I)) := ∀a∈es,ParentBound b a.parent

theorem walk_bound (t : Tree n I Nat) (small : ∀e∈t.links,e.height<b)
    (p : Option Parent) (start : Nat) (tail : List (Entry n I))
    (above : ParentBound b p) (prior : EntriesBound b tail) : EntriesBound b (walk t p start tail).entries := by
  induction t generalizing p start tail with
  | leaf x =>
    intro a seen
    rcases List.mem_cons.mp seen with rfl|old
    · exact above
    · exact prior a old
  | join l e r il ir =>
    let own := NativeGroupRosters.owner p start e.height
    let saved := if NativeGroupRosters.shared p e.height then tail else (⟨start,p,.join l e r⟩ : Entry n I)::tail
    have next : ParentBound b (some own) := by
      rintro q eq
      obtain rfl := Option.some.inj eq
      rw [NativeHeightRosters.owner_height]
      exact small e List.mem_cons_self
    have savedGood : EntriesBound b saved := by
      intro a seen
      unfold saved at seen
      split at seen
      · exact prior a seen
      · rcases List.mem_cons.mp seen with rfl|old
        · exact above
        · exact prior a old
    have left := il (fun f seen => small f (List.mem_cons_of_mem _ (List.mem_append_left _ seen)))
      (some own) (start+1) saved next savedGood
    exact ir (fun f seen => small f (List.mem_cons_of_mem _ (List.mem_append_right _ seen))) (some own) _ _ next left

theorem forest_bound (ts : List (Tree n I Nat)) (small : ∀t∈ts,∀e∈t.links,e.height<b)
    (start : Nat) (tail : List (Entry n I)) (prior : EntriesBound b tail) :
    EntriesBound b (NativeForestCatalog.run ts start tail).entries := by
  induction ts generalizing start tail with
  | nil => exact prior
  | cons t ts ih =>
    exact ih (fun u seen => small u (List.mem_cons_of_mem _ seen)) _ _
      (walk_bound t (small t List.mem_cons_self) none start tail (by simp [ParentBound]) prior)

theorem roots (ts : List (Tree n I Nat)) (start : Nat) (tail : List (Entry n I)) :
    NativeGroupChildren.selected none (NativeForestCatalog.run ts start tail).entries=
      ts.reverse++NativeGroupChildren.selected none tail := by
  induction ts generalizing start tail with
  | nil => simp [NativeForestCatalog.run]
  | cons t ts ih =>
    simp only [NativeForestCatalog.run]
    rw [ih,NativeGroupChildren.parent t none start tail (by simp [NativeGroupChildren.Earlier])]
    have root : NativeGroupChildren.frontier t none=[t] := by cases t <;> rfl
    simp [root,List.append_assoc]

theorem root_unique (ts : List (Tree n I Nat)) (order : ∀t∈ts,t.Ordered)
    (distinct : (ts.flatMap Tree.leaves).Nodup) :
    ((NativeGroupChildren.selected none (NativeForestCatalog.build ts order).entries).flatMap Tree.leaves).Nodup := by
  change ((NativeGroupChildren.selected none (NativeForestCatalog.run ts 0 []).entries).flatMap Tree.leaves).Nodup
  rw [roots]
  simp only [NativeGroupChildren.selected,List.filter_nil,List.map_nil,List.append_nil]
  exact (List.Perm.flatMap_right Tree.leaves (List.reverse_perm _)).nodup_iff.mpr distinct

def trees (rows : List (Link n I (Fin b))) := NativeMergeHierarchy.forest (NativeIntegerRouting.state rows)

theorem small (rows : List (Link n I (Fin b))) (t : Tree n I Nat) (seen : t∈trees rows) :
    ∀e∈t.links,e.height<b := by
  intro e atE
  have present := NativeMergeHierarchy.forest_link
    (NativeIntegerMerge.sorted (NativeBucketQueries.levels b) rows NativeIntegerRouting.ascending) seen atE
  obtain ⟨raw,_,rfl⟩ := (NativeIntegerMerge.ordered_mem _ rows e).mp present
  simpa only [NativeIntegerMerge.inflate,NativeBucketQueries.levels_read] using raw.height.isLt

def catalog (rows : List (Link n I (Fin b))) :=
  NativeForestCatalog.build (trees rows) (NativeIntegerRouting.ordered rows)

theorem bounded (rows : List (Link n I (Fin b))) : EntriesBound b (catalog rows).entries :=
  forest_bound (trees rows) (small rows) 0 [] (by simp [EntriesBound])

def cut (rows : List (Link n I (Fin b))) (a : NativeForestCatalog.Member (catalog rows)) : Fin (b+1) :=
  match at_ : a.val.parent with
  | none => ⟨b,by omega⟩
  | some p => ⟨p.2,(bounded rows a.val a.property p at_).trans (Nat.lt_succ_self _)⟩

theorem cut_root (rows : List (Link n I (Fin b))) (a : NativeForestCatalog.Member (catalog rows))
    (none_ : a.val.parent=none) : (cut rows a).val=b := by
  unfold cut
  split <;> simp_all

theorem cut_child (rows : List (Link n I (Fin b))) (a : NativeForestCatalog.Member (catalog rows)) (p : Parent)
    (some_ : a.val.parent=some p) : (cut rows a).val=p.2 := by
  unfold cut
  split <;> simp_all

end UndirectedSSSP.NativeCatalogBoundaries
