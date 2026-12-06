import NativeForestCatalog
import NativeIntegerBuckets

/-! A shared direct-address table contains the complete child lists of
every actual group. Sorting the catalog once by an integer vertex rank
orders all sibling lists at once. The table has one linear key range;
it does not allocate a separate global workspace for each group. -/
noncomputable section
namespace UndirectedSSSP.NativeChildBuckets
open NativeMergeHierarchy (Tree Link)
open NativeForestCatalog (Catalog Member node parent)
open NativeGroupRosters (Entry)
open NativeLevelGroups (children size)
open scoped BigOperators
variable {n : Nat} {I : Type*}

def bins (c : Catalog n I) (xs : List (Member c)) :=
  BusinessIndex.bucketed (fun x => some (parent c x)) xs

def lookup (c : Catalog n I) (table : Vector (List (Member c)) (c.slots+1))
    (a : Member c) (h : Nat) :=
  (table.get (node c a).castSucc).filter
    (fun x => decide (x.val.parent=some (a.val.node,h)))

def kids (c : Catalog n I) (xs : List (Member c)) (a : Member c) (h : Nat) :=
  lookup c (bins c xs) a h

theorem encoded (c : Catalog n I) (a x : Member c) (h : Nat)
    (atParent : x.val.parent=some (a.val.node,h)) : parent c x=(node c a).castSucc := by
  apply Fin.ext
  unfold parent
  split
  · rename_i absent
    rw [atParent] at absent
    contradiction
  · rename_i p found
    have same := Option.some.inj (found.symm.trans atParent)
    subst p
    rfl

theorem exact (c : Catalog n I) (xs : List (Member c)) (a : Member c) (h : Nat) :
    kids c xs a h=xs.filter (fun x => decide (x.val.parent=some (a.val.node,h))) := by
  rw [kids,lookup,bins,BusinessIndex.bucketed_at,List.filter_filter]
  apply List.filter_congr
  intro x _
  by_cases atParent : x.val.parent=some (a.val.node,h)
  · simp [atParent,encoded c a x h atParent]
  · simp [atParent]

theorem erase (c : Catalog n I) (xs : List (Member c)) (p : Option NativeGroupRosters.Parent) :
    ((xs.filter (fun x => decide (x.val.parent=p))).map (fun x => x.val.tree))=
      NativeGroupChildren.selected p (xs.map Subtype.val) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases atParent : x.val.parent=p
    · simpa [NativeGroupChildren.selected,atParent] using congrArg (List.cons x.val.tree) ih
    · simpa [NativeGroupChildren.selected,atParent] using ih

theorem proper (c : Catalog n I) (xs : List (Member c)) (all : xs.Perm c.entries.attach)
    (a : Member c) (l r : Tree n I Nat) (e : Link n I Nat) (atTree : a.val.tree=.join l e r) :
    ((kids c xs a e.height).map (fun x => x.val.tree)).Perm (children (.join l e r)) := by
  rw [exact,erase]
  have old : (xs.map Subtype.val).Perm c.entries := by simpa using all.map Subtype.val
  have filtered := (old.filter (fun x => decide (x.parent=some (a.val.node,e.height)))).map Entry.tree
  change (NativeGroupChildren.selected (some (a.val.node,e.height)) (xs.map Subtype.val)).Perm
    (NativeGroupChildren.selected (some (a.val.node,e.height)) c.entries) at filtered
  rw [c.complete a.val a.property l e r atTree] at filtered
  exact filtered.trans (List.reverse_perm _)

theorem smaller (c : Catalog n I) (xs : List (Member c)) (all : xs.Perm c.entries.attach)
    (a : Member c) (l r : Tree n I Nat) (e : Link n I Nat) (atTree : a.val.tree=.join l e r)
    (x : Member c) (seen : x∈kids c xs a e.height) : size x.val.tree<size a.val.tree := by
  rw [atTree]
  apply NativeLevelGroups.children_size
  exact (proper c xs all a l r e atTree).mem_iff.mp (List.mem_map.mpr ⟨x,seen,rfl⟩)

theorem volume (c : Catalog n I) (xs : List (Member c)) :
    (∑ i : Fin (c.slots+1),((bins c xs).get i).length)=xs.length :=
  NativeBucketQueries.bucket_volume (parent c) xs

def ordered (c : Catalog n I) (rank : Vector (Fin (c.slots+1)) (c.slots+1)) :=
  NativeIntegerBuckets.order (fun x => rank.get (node c x).castSucc) c.entries.attach

theorem ordered_perm (c : Catalog n I) (rank : Vector (Fin (c.slots+1)) (c.slots+1)) :
    (ordered c rank).Perm c.entries.attach := NativeIntegerBuckets.perm _ _

theorem sorted (c : Catalog n I) (rank : Vector (Fin (c.slots+1)) (c.slots+1))
    (a : Member c) (h : Nat) :
    (kids c (ordered c rank) a h).Pairwise
      (fun x y => rank.get (node c x).castSucc≤rank.get (node c y).castSucc) := by
  rw [exact]
  exact (NativeIntegerBuckets.sorted _ _).filter _

theorem storage (c : Catalog n I) (rank : Vector (Fin (c.slots+1)) (c.slots+1)) :
    c.slots+1+(∑ i : Fin (c.slots+1),((bins c (ordered c rank)).get i).length)=
      c.slots+1+c.entries.length := by
  rw [volume,(ordered_perm c rank).length_eq,List.length_attach]

/-- The arrays are constructed once and passed to the recursive consumer.
The completeness proof is erased; lookups do not rebuild the buckets. -/
structure Index (c : Catalog n I) where
  table : Vector (List (Member c)) (c.slots+1)
  proper : ∀a l e r,a.val.tree=Tree.join l e r →
    ((lookup c table a e.height).map (fun x => x.val.tree)).Perm (children (.join l e r))

def build (c : Catalog n I) (rank : Vector (Fin (c.slots+1)) (c.slots+1)) : Index c :=
  ⟨bins c (ordered c rank),fun a l e r atTree => proper c _ (ordered_perm c rank) a l r e atTree⟩

def Index.children {c : Catalog n I} (index : Index c) (a : Member c) (h : Nat) :=
  lookup c index.table a h

theorem Index.smaller {c : Catalog n I} (index : Index c) (a : Member c)
    (l r : Tree n I Nat) (e : Link n I Nat) (atTree : a.val.tree=.join l e r)
    (x : Member c) (seen : x∈index.children a e.height) : size x.val.tree<size a.val.tree := by
  rw [atTree]
  apply NativeLevelGroups.children_size
  exact (index.proper a l e r atTree).mem_iff.mp (List.mem_map.mpr ⟨x,seen,rfl⟩)

end UndirectedSSSP.NativeChildBuckets
