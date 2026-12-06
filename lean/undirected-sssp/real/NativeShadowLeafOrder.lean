import NativeShadowChildren
import NativeShadowRootOrder
import Mathlib.Data.List.Flatten

/-! The final global leaf roster visits each parent packet in its own
physical clock order. Forcing a cheap edge forward at its original parent
therefore forces every chosen leaf in its two children forward globally. -/

noncomputable section
set_option maxHeartbeats 1700000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeShadowLeafOrder
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupKeys (Member)
open NativeGroupProjection (address)
open NativeRosterDirectory (Compiled)
open NativeCatalogBoundaries (catalog)
open NativeShadowChildren (Bank rebuild)
open NativeMergeHierarchy (Tree)

theorem span {A B : Type*} (part : A→List B) (list : List A) (x : A) (seen : x∈list) :
    (part x).Sublist (list.flatMap part) := by
  have included := (List.singleton_sublist.mpr seen).flatMap part
  simpa using included

theorem cross {A B : Type*} (part : A→List B) (list : List A) (i j : Fin list.length)
    (earlier : i<j) (x y : B) (hx : x∈part (list.get i)) (hy : y∈part (list.get j)) :
    [x,y].Sublist (list.flatMap part) := by
  have order : list.Pairwise (fun a b => [a,b].Sublist list) := List.pairwise_of_forall_sublist (fun h => h)
  have selected := (order.rel_get_of_lt earlier).flatMap part
  have both := (List.singleton_sublist.mpr hx).append (List.singleton_sublist.mpr hy)
  exact both.trans (by simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil] using selected)

variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} (q : mask.Quotient) (limit : Nat)
local notation "rows" => NativeShadowMerge.records q limit
local notation "T" => NativeRecordLegs.Outer q
variable (idx : Compiled (NativeShadowMerge.records q limit)) (bank : Bank q limit idx)

def forest := (NativeShadowRootOrder.roots q limit).map (fun a => rebuild q limit idx a bank)
def leaves := (forest q limit idx bank).flatMap Tree.leaves

variable (a : Member (NativeShadowMerge.records q limit)) (l r : NativeRecordLegs.Outer q)
  (e : NativeMergeHierarchy.Link ((NativeRadialCompiler.referenceGraph q).reference.index.size+4*(8*q.addresses.size)+4*(8*q.addresses.size)) (NativeShadowMerge.Id q) Nat)
  (read : a.val.tree=.join l e r)
local notation "siblings" => idx.kids (address rows a)
local notation "out" => NativeShadowFinish.build q limit idx a l r e read
local notation "parts" => NativeFinishRoster.children out siblings

theorem flatten : (rebuild q limit idx a bank).leaves=(parts).flatMap (fun x => (rebuild q limit idx x bank).leaves) := by
  rw [NativeShadowChildren.join q limit idx a bank l r e read]
  let children := (parts).map (fun x => rebuild q limit idx x bank)
  have nonempty : children≠[] := by
    have slots := NativeRosterFinish.size_positive rows idx a l r e read
    intro empty
    have zero := congrArg List.length empty
    simp only [children,NativeFinishRoster.children,List.length_map,Vector.length_toList,List.length_nil] at zero
    omega
  rw [NativeLevelGroups.bundle_leaves _ _ _ nonempty,List.flatMap_map]

theorem slot (x : Member rows) (parent : NativeForestCatalog.parent (catalog rows) x=address rows a) :
    ∃i,(siblings).get i=x := by
  obtain ⟨⟨p,i⟩,_,entry,name⟩ := idx.covered x
  have convert (p z : NativeRosterDirectory.Parent rows) (eq : p=z) (i : Fin (idx.data.get p).size) :
      ∃j,(idx.kids z).get j=(idx.kids p).get i := by subst z;exact ⟨i,rfl⟩
  obtain ⟨j,jx⟩ := convert p (address rows a) (name.trans parent) i
  exact ⟨j,jx.trans entry⟩

include read in
theorem local_forward (i j : Fin (idx.data.get (address rows a)).size) (edge : NativeShadowFinish.actual q limit idx a i j)
    (x y) (left : x∈((siblings).get i).val.tree.leaves) (right : y∈((siblings).get j).val.tree.leaves) :
    [x,y].Sublist (rebuild q limit idx a bank).leaves := by
  have positive := NativeRosterFinish.size_positive rows idx a l r e read
  obtain ⟨u,ui⟩ := NativeFinishRoster.all out positive i
  obtain ⟨v,vj⟩ := NativeFinishRoster.all out positive j
  have before := NativeFinishRoster.edge out u v (ui ▸ vj ▸ edge)
  have length : (parts).length=(idx.data.get (address rows a)).size-1+1 := by simp [NativeFinishRoster.children]
  let f (p : Fin ((idx.data.get (address rows a)).size-1+1)) : Fin (parts).length := p.cast length.symm
  have atF (p) : (parts).get (f p)=(siblings).get (NativeFinishRoster.child out p) :=
    NativeFinishRoster.at_position out siblings p
  rw [flatten q limit idx bank a l r e read]
  apply cross _ _ (f u) (f v) before
  · rw [atF,ui]
    exact (NativeShadowChildren.names q limit idx _ bank).mem_iff.mpr left
  · rw [atF,vj]
    exact (NativeShadowChildren.names q limit idx _ bank).mem_iff.mpr right

theorem inside (a : Member (NativeShadowMerge.records q limit)) : (rebuild q limit idx a bank).leaves.Sublist (leaves q limit idx bank) := by
  let claims (k : Nat) := ∀a : Member rows,a.val.node=k →
    (rebuild q limit idx a bank).leaves.Sublist (leaves q limit idx bank)
  have each (k : Nat) : claims k := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro a node
      cases parent : a.val.parent with
      | none =>
        have root := (NativeShadowRootOrder.root_iff q limit a).mpr parent
        have part := span (fun u => (rebuild q limit idx u bank).leaves) _ a root
        simpa only [leaves,forest,List.flatMap_map,Function.comp_def] using part
      | some p =>
        obtain ⟨z,tag,L,cut,R,zTree,height⟩ := NativeGroupParents.exists_parent rows a p parent
        have same : a.val.parent=some (z.val.node,cut.height) := by rw [tag,height];exact parent
        have parentCode := (NativeRosterChildren.parent_group rows a z L R cut zTree).mpr same
        obtain ⟨i,atI⟩ := slot q limit idx z a parentCode
        have raw : a∈(idx.kids (address rows z)).toList := atI ▸ NativeRosterChildren.get_mem _ i
        have ordered := (NativeFinishRoster.perm (NativeShadowFinish.build q limit idx z L R cut zTree)
          (NativeRosterFinish.size_positive rows idx z L R cut zTree) (idx.kids (address rows z))).mem_iff.mpr raw
        have local_ := span (fun u => (rebuild q limit idx u bank).leaves) _ a ordered
        rw [←flatten q limit idx bank z L R cut zTree] at local_
        have smaller : z.val.node<k := by
          rw [tag,←node]
          exact (catalog rows).parents a.val a.property p parent
        exact local_.trans (ih z.val.node smaller z rfl)
  exact each a.val.node a rfl

end UndirectedSSSP.NativeShadowLeafOrder
