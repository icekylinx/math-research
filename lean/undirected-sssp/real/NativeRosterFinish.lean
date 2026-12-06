import NativeRosterChildren
import NativeFinishSelected
import NativeCatalogTours

/-! Consume the already compiled shared child and inverse arrays.
The geometric subtree witness, used to prove the sweep budget, is
associated with the same child descriptor read by the runtime. -/

noncomputable section
set_option maxHeartbeats 1300000
namespace UndirectedSSSP.NativeRosterFinish
open scoped NNReal BigOperators
open NativeMergeHierarchy (Tree Link)
open NativeGroupKeys (Member)
open NativeGroupProjection (address)
open NativeRosterDirectory (Parent Compiled)
open NativeClockGaps (Anchors)
open NativeCertificateTour (Certificate)
open NativeCertificateRestrictions (Node)
open OriginalOutput (Graph)
variable {n b : Nat} {I : Type*} (rows : List (Link n I (Fin b))) (idx : Compiled rows)

def lookup (p : Parent rows) (a : Member rows) : Option (Fin (idx.data.get p).size) :=
  match idx.back.get (address rows a) with
  | none => none
  | some ⟨u,i⟩ => if eq : u=p then some (eq ▸ i) else none

theorem lookup_at (p : Parent rows) (a : Member rows) (i : Fin (idx.data.get p).size) :
    lookup rows idx p a=some i ↔ a=(idx.kids p).get i := by
  constructor
  · intro seen
    obtain ⟨⟨g,j⟩,read,entry,_⟩ := idx.covered a
    unfold lookup at seen
    rw [read] at seen
    change (if eq : g=p then some (eq ▸ j) else none)=some i at seen
    split at seen
    next same =>
      subst g
      obtain rfl := Option.some.inj seen
      exact entry.symm
    next => contradiction
  · rintro rfl
    simp [lookup,idx.read p i]

variable (a : Member rows) (l r : Tree n I Nat) (e : Link n I Nat) (atTree : a.val.tree=.join l e r)

def directory : NativeFinishSelected.Directory rows a.val.tree (idx.data.get (address rows a)).size where
  children := NativeRosterChildren.Compiled.node idx a l r e atTree
  member := (idx.kids (address rows a)).get
  read := lookup rows idx (address rows a)
  lookup := lookup_at rows idx (address rows a)
  child_tree := NativeRosterChildren.Compiled.node_tree idx a l r e atTree

include atTree in
theorem child_level (i : Fin (idx.data.get (address rows a)).size) :
    (NativeCatalogBoundaries.cut rows ((idx.kids (address rows a)).get i)).val=e.height := by
  let u := (idx.kids (address rows a)).get i
  have same := idx.covered u
  have atChild := idx.read (address rows a) i
  obtain ⟨j,load,_,parent⟩ := same
  have label := Option.some.inj (load.symm.trans atChild)
  have eq : NativeForestCatalog.parent (NativeCatalogBoundaries.catalog rows) u=address rows a :=
    parent.symm.trans (congrArg Sigma.fst label)
  have stored := (NativeRosterChildren.parent_group rows u a l r e atTree).mp eq
  exact NativeCatalogBoundaries.cut_child rows u _ stored

include atTree in
theorem partition : ((idx.kids (address rows a)).toList.map (fun a => a.val.tree)).Perm
    (a.val.tree.cutSubtrees (fun x => decide (x<e.height))) := by
  have all := NativeRosterChildren.Compiled.children idx a l r e atTree
  simpa [atTree,NativeLevelGroups.children,Tree.cutSubtrees] using all

include atTree in
theorem size_positive : 0<(idx.data.get (address rows a)).size := by
  have len := (partition rows idx a l r e atTree).length_eq
  rw [←NativeFinishGroups.node_trees (fun x => decide (x<e.height)) a.val.tree,List.length_map,List.length_map] at len
  have old := NativeFinishGroups.positive (fun x => decide (x<e.height)) a.val.tree
  have eq : (idx.kids (address rows a)).toList.length=(idx.data.get (address rows a)).size := Vector.length_toList
  omega

variable {V J : Type*} {G : Graph V ℝ≥0 J} {pts : Anchors (Fin n) V}

theorem budgets (cert : Certificate G pts a.val.tree) (charge : Link n I Nat→ℝ) (prices : NativeCertificateOrder.Costs cert charge) :
    let D := directory rows idx a l r e atTree
    (∑i,4*((D.children i).certificate cert).mass)≤4*cert.mass := by
  let keys := idx.kids (address rows a)
  let D := directory rows idx a l r e atTree
  let cost (t : Tree n I Nat) := (t.links.map charge).sum
  let accept (h : Nat) := decide (h<e.height)
  have structural (t : _) (branch : Node t) (c : Certificate G pts t) (hc : NativeCertificateOrder.Costs c charge) :
      (branch.certificate c).mass=cost branch.tree :=
    NativeCertificateOrder.sum_cost _ _ (NativeCatalogTours.subcosts branch c charge hc)
  have one (i : Fin (idx.data.get (address rows a)).size) :
      ((D.children i).certificate cert).mass=cost (keys.get i).val.tree :=
    (structural _ _ _ prices).trans (congrArg cost (D.child_tree i))
  change (∑i,4*((D.children i).certificate cert).mass)≤_
  simp only [one,←Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have values : (∑i, cost (keys.get i).val.tree)=(keys.toList.map (fun m => cost m.val.tree)).sum := by
    have quote := NativeFinishTimeline.sum_array keys.toList (Vector.length_toList (xs:=keys)) (fun m => cost m.val.tree)
    exact quote
  rw [values]
  have grouped := (partition rows idx a l r e atTree).map cost
  have same : ((keys.toList.map (fun m => cost m.val.tree))).sum=
      ((NativeFinishGroups.nodes accept a.val.tree).map (fun u => (u.certificate cert).mass)).sum := by
    have eq := grouped.sum_eq
    rw [←NativeFinishGroups.node_trees accept a.val.tree,List.map_map,List.map_map] at eq
    simpa only [Function.comp_def,structural _ _ cert prices] using eq
  exact same.le.trans (NativeFinishGroups.mass accept a.val.tree cert)

end UndirectedSSSP.NativeRosterFinish
