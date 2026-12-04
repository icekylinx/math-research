import NativeWideBlocks
import NativeMergeHierarchy

/-! Retain a spanning tree of the actual ordinary rows inside every wide
SCC. The SCC pass supplies dense positions. A scan of its internal arcs
uses uniform union priorities and preserves each numbered physical arc
or administrative turn as its own defining link. -/

noncomputable section

namespace UndirectedSSSP.NativeSCCAtoms

open scoped NNReal
open NativeWideBlocks (index decode position ordinary net Step)
open NativeMergeHierarchy (Tree Link)
open LocalCopies (Copy Arc Mesh)
open OriginalSSSP (Edges)
open Bottleneck (Path)

variable {n m : Nat} (es : Edges n m) (g : Mesh n) (mac : Fin m → Bool) (keep : Arc n m → Bool)
local notation "rank" => position es g mac keep

def positions := (NativeRadialSCC.components (net es g mac keep)).2.owner.map Fin.rev

theorem positions_read (c : Copy n) : (positions es g mac keep).get (index c)=rank c :=
  Vector.getElem_map _ (index c).isLt

def interior :=
  let pos := positions es g mac keep
  (ordinary es g mac keep).filter (fun a => pos.get (index a.tail)==pos.get (index a.head))

theorem mem_interior (a : Arc n m) : a ∈ interior es g mac keep ↔ a∈ordinary es g mac keep ∧ rank a.tail=rank a.head := by
  simp only [interior,List.mem_filter,positions_read,beq_iff_eq]

def link (a : Arc n m) : Link (4*n) (Arc n m) Nat := ⟨index a.tail,index a.head,a,0⟩

def links := (interior es g mac keep).map link
def state := NativeMergeHierarchy.build (links es g mac keep)

theorem ordered : (links es g mac keep).Pairwise (fun a b => a.height≤b.height) := by
  unfold links
  rw [List.pairwise_map]
  generalize interior es g mac keep = rows
  induction rows with
  | nil => exact .nil
  | cons a rest ih => exact .cons (fun _ _ => le_rfl) ih

theorem original {r : Fin (4*n)} {t : Tree (4*n) (Arc n m) Nat}
    (read : (state es g mac keep).trees.get r=some t) {e : Link (4*n) (Arc n m) Nat} (member : e∈t.links) :
    ∃ a∈interior es g mac keep,link a=e := by
  have found := (NativeMergeHierarchy.mem_forest _ _).2 ⟨_,read⟩
  exact List.mem_map.1 (NativeMergeHierarchy.forest_link (ordered es g mac keep) found member)

theorem ordinary_le {x y : Copy n} (edge : Step es g mac keep x y) : rank x ≤ rank y := by
  obtain ⟨a,inside,rfl,rfl⟩ := edge
  obtain ⟨stored,key⟩ := List.mem_filter.mp inside
  have both : NativeWideBlocks.reset mac a=false ∧ keep a=true := by simpa using key
  exact NativeWideBlocks.ordered es g mac keep stored both.1 both.2

private theorem along {x y : Copy n} (path : Path (Step es g mac keep) x y) : rank x ≤ rank y := by
  induction path with
  | nil => exact le_rfl
  | cons edge _ ih => exact (ordinary_le es g mac keep edge).trans ih

private theorem inside_path {x y : Copy n} (path : Path (Step es g mac keep) x y) (equal : rank x=rank y) :
    Path (NativeMergeHierarchy.Arc (links es g mac keep) (fun _ => True)) (index x) (index y) := by
  induction path with
  | nil => exact .nil _
  | @cons x v y first rest ih =>
    have left := ordinary_le es g mac keep first
    have right := along es g mac keep rest
    have same : rank x=rank v := le_antisymm left (equal ▸ right)
    obtain ⟨a,member,rfl,rfl⟩ := first
    have stored := (mem_interior es g mac keep a).2 ⟨member,same⟩
    exact .cons ⟨link a,List.mem_map.2 ⟨a,stored,rfl⟩,trivial,.inl ⟨rfl,rfl⟩⟩ (ih (same.symm.trans equal))

private theorem one_atom {x y : Fin (4*n)}
    (edge : NativeMergeHierarchy.Arc (links es g mac keep) (fun _ => True) x y) : rank (decode x)=rank (decode y) := by
  obtain ⟨e,member,_,ends⟩ := edge
  obtain ⟨a,inside,rfl⟩ := List.mem_map.1 member
  have same := ((mem_interior es g mac keep a).1 inside).2
  rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp only [link,NativeWideBlocks.decode_index] <;> first | exact same | exact same.symm

/-- The retained component tree is exactly one ordinary wide SCC, also
for isolated copies and SCCs consisting only of zero-cost turns. -/
theorem same_tree (x y : Copy n) :
    rank x=rank y ↔ ∃ r t, (state es g mac keep).trees.get r=some t ∧ index x∈t.leaves ∧ index y∈t.leaves := by
  have exactCut := NativeMergeHierarchy.build_exact (links es g mac keep) (ordered es g mac keep)
      (fun _ => True) (fun _ _ => trivial) (index x) (index y)
  constructor
  · intro same
    have path := ((NativeWideBlocks.exact_classes es g mac keep x y).1 same).1
    obtain ⟨r,t,read,cut⟩ := exactCut.2 (inside_path es g mac keep path same)
    exact ⟨r,t,read,t.cut_inside _ cut⟩
  · rintro ⟨r,t,read,a,b⟩
    have p := exactCut.1 ⟨r,t,read,t.cut_whole _ (fun _ _ => trivial) a b⟩
    have constant {i j : Fin (4*n)} (path : Path (NativeMergeHierarchy.Arc (links es g mac keep) (fun _ => True)) i j) :
        rank (decode i)=rank (decode j) := by
      induction path with
      | nil => rfl
      | cons first _ ih => exact (one_atom es g mac keep first).trans ih
    simpa only [NativeWideBlocks.decode_index] using constant p

end UndirectedSSSP.NativeSCCAtoms
