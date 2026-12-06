import NativeForestLCA
import NativeLevelGroups
import NativeGraftSourceMap

/-! An LCA across distinct members of a buffered multi-child bundle
recovers its common catalogue owner, including in a proper suffix. -/
namespace UndirectedSSSP.NativeBufferedMeet
open NativeMergeHierarchy (Tree Link)
open NativeLevelGroups (weld bundle)
open NativeMergeLCA (shape name key)
open NativeVirtualRosters (lca)
open MarkTree (Site)
variable {n : Nat}
abbrev Tagged (n : Nat) := Tree n Unit (Nat×Nat)
def label (t : Tagged n) : Tree n Unit Nat :=
  NativeGraftSourceMap.map id (fun _ => ()) (fun e => e.height.2) t
def Meet (t : Tagged n) (x y : Fin n) (h : Nat) : Prop :=
  ∃ u v : Site (shape (label t)),name (label t) u=x ∧ name (label t) v=y ∧ key (label t) (lca u v)=h

private theorem mem_label (t : Tagged n) (x : Fin n) (hx : x∈t.leaves) : x∈(label t).leaves := by
  simpa [label,NativeGraftSourceMap.leaves] using hx

private theorem left {l r : Tagged n} {x y : Fin n} {h : Nat} (e : Link n Unit (Nat×Nat))
    (m : Meet l x y h) : Meet (.join l e r) x y h := by
  obtain ⟨u,v,a,b,k⟩ := m
  exact ⟨u.left,v.left,a,b,k⟩

private theorem right {l r : Tagged n} {x y : Fin n} {h : Nat} (e : Link n Unit (Nat×Nat))
    (m : Meet r x y h) : Meet (.join l e r) x y h := by
  obtain ⟨u,v,a,b,k⟩ := m
  exact ⟨u.right,v.right,a,b,k⟩

private theorem cross {l r : Tagged n} {x y : Fin n} (h : Nat×Nat) (hx : x∈l.leaves) (hy : y∈r.leaves) :
    Meet (NativeLevelGroups.join h l r) x y h.2 := by
  obtain ⟨u,a⟩ := NativeMergePointers.name_surj _ (mem_label _ _ hx)
  obtain ⟨v,b⟩ := NativeMergePointers.name_surj _ (mem_label _ _ hy)
  exact ⟨u.left,v.right,a,b,rfl⟩

private theorem swap {t : Tagged n} {x y : Fin n} {h : Nat} (m : Meet t x y h) : Meet t y x h := by
  obtain ⟨u,v,hu,hv,eq⟩ := m
  exact ⟨v,u,hv,hu,by rwa [NativeVirtualRosters.lca_comm]⟩

variable {A : Type*} (tree : A→Tagged n) (h : Nat×Nat)

private theorem member (a : A) (as : List A) (b : A) (found : b∈a::as) (x : Fin n) (hx : x∈(tree b).leaves) :
    x∈(weld h (tree a) (as.map tree)).leaves := by
  rw [NativeLevelGroups.weld_leaves]
  rcases List.mem_cons.mp found with rfl|mem
  · exact List.mem_append_left _ hx
  · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨tree b,List.mem_map_of_mem mem,hx⟩)

private theorem different (a : A) (as : List A) {b c : A} (hb : b∈a::as) (hc : c∈a::as) (ne : b≠c)
    {x y : Fin n} (hx : x∈(tree b).leaves) (hy : y∈(tree c).leaves) :
    Meet (weld h (tree a) (as.map tree)) x y h.2 := by
  induction as generalizing a with
  | nil =>
    have ub := List.mem_singleton.mp hb
    have uc := List.mem_singleton.mp hc
    exact False.elim (ne (ub.trans uc.symm))
  | cons d ds ih =>
    rcases List.mem_cons.mp hb with rfl|bIn <;> rcases List.mem_cons.mp hc with rfl|cIn
    · contradiction
    · exact cross h hx (member tree h d ds c cIn y hy)
    · exact swap (cross h hy (member tree h d ds b bIn x hx))
    · exact right _ (ih d bIn cIn)

theorem across (fallback : Tagged n) (as : List A) {b c : A} (hb : b∈as) (hc : c∈as) (ne : b≠c)
    {x y : Fin n} (hx : x∈(tree b).leaves) (hy : y∈(tree c).leaves) :
    Meet (bundle h fallback (as.map tree)) x y h.2 := by
  cases as with
  | nil => contradiction
  | cons a as => exact different tree h a as hb hc ne hx hy

private theorem inheritWeld (a : A) (as : List A) {b : A} (hb : b∈a::as) {x y : Fin n} {k : Nat}
    (m : Meet (tree b) x y k) : Meet (weld h (tree a) (as.map tree)) x y k := by
  induction as generalizing a with
  | nil => obtain rfl := List.mem_singleton.mp hb;exact m
  | cons d ds ih =>
    rcases List.mem_cons.mp hb with rfl|mem
    · exact left _ m
    · exact right _ (ih d mem)

theorem lift (fallback : Tagged n) (as : List A) {b : A} (hb : b∈as) {x y : Fin n} {k : Nat}
    (m : Meet (tree b) x y k) : Meet (bundle h fallback (as.map tree)) x y k := by
  cases as with
  | nil => contradiction
  | cons a as => exact inheritWeld tree h a as hb m

end UndirectedSSSP.NativeBufferedMeet
