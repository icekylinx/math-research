import NativeIndexedGroups
import NativeShadowLeafOrder
import NativeBufferedForest

/-! Ordering siblings in an actual indexed catalog orders every pair
of leaves they contain. The proof follows stored parent pointers to
the physical root and preserves the reconstructed child sequence. -/
noncomputable section
namespace UndirectedSSSP.NativeCatalogLeafOrder
open NativeMergeHierarchy (Tree Link)
open NativeForestCatalog (Catalog Member)
open NativeChildBuckets (Index)
open NativeShadowLeafOrder (span cross)
open NativeGroupRosters (Entry)
variable {n : Nat} {I : Type*} (cat : Catalog n I) (idx : Index cat) (roots : List (Member cat))

def part (a : Member cat) := (NativeIndexedGroups.rebuild idx a).leaves
def order := roots.flatMap (part cat idx)

theorem flattened (a : Member cat) (l r : Tree n I Nat) (e : Link n I Nat) (stored : a.val.tree=.join l e r) :
    part cat idx a=(idx.children a e.height).flatMap (part cat idx) := by
  let children := idx.children a e.height
  have count := NativeIndexedGroups.two idx a l r e stored
  have many : (children.attach.map (fun x => NativeIndexedGroups.rebuild idx x.val))≠[] := by
    intro eq
    have len := congrArg List.length eq
    simp only [List.length_map,List.length_attach,List.length_nil] at len
    change 2≤children.length at count
    omega
  unfold part
  rw [NativeIndexedGroups.join idx a l r e stored,NativeLevelGroups.bundle_leaves _ _ _ many,List.flatMap_map]
  have same := congrArg (List.flatMap (part cat idx)) (List.attach_map_subtype_val children)
  rw [List.flatMap_map] at same
  exact same

def Mounted : Prop := ∀a : Member cat, a.val.parent=none → a∈roots
def Placed : Prop := ∀a : Member cat,∀ p,a.val.parent=some p →
  ∃z : Member cat,∃l e r,z.val.tree=.join l e r ∧ z.val.node=p.1 ∧ e.height=p.2 ∧ a∈idx.children z e.height

variable (mounted : Mounted cat roots) (placed : Placed cat idx)
include mounted placed in
theorem inside (a : Member cat) : (part cat idx a).Sublist (order cat idx roots) := by
  have go (i : Nat) : ∀a : Member cat,a.val.node=i → (part cat idx a).Sublist (order cat idx roots) := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro a name
      cases p : a.val.parent with
      | none => exact span _ roots a (mounted a p)
      | some q =>
        obtain ⟨z,l,e,r,stored,atZ,_,listed⟩ := placed a q p
        have child := span (part cat idx) _ a listed
        rw [←flattened cat idx z l r e stored] at child
        exact child.trans (ih z.val.node (atZ ▸ name ▸ cat.parents a.val a.property q p) z rfl)
  exact go _ a rfl

variable {E : Member cat→Member cat→Prop}
theorem across (xs : List (Member cat)) (sorted : xs.Pairwise (fun a b => ¬E b a)) {a b : Member cat}
    (different : a≠b) (edge : E a b) (inA : a∈xs) (inB : b∈xs) (x y : Fin n)
    (atX : x∈a.val.tree.leaves) (atY : y∈b.val.tree.leaves) : [x,y].Sublist (xs.flatMap (part cat idx)) := by
  obtain ⟨i,h⟩ := List.mem_iff_get.mp inA
  obtain ⟨j,v⟩ := List.mem_iff_get.mp inB
  have ord : i<j := by
    rcases lt_trichotomy i j with is|eq|rev
    · exact is
    · exact (different (h.symm.trans (eq ▸ v))).elim
    · have wrong := sorted.rel_get_of_lt rev
      rw [h,v] at wrong
      exact (wrong edge).elim
  apply cross _ xs i j ord
  · rw [h];exact (NativeIndexedGroups.leaves idx a).mem_iff.mpr atX
  · rw [v];exact (NativeIndexedGroups.leaves idx b).mem_iff.mpr atY

end UndirectedSSSP.NativeCatalogLeafOrder
