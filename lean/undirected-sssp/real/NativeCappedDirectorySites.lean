import NativeCappedPhysicalOrigins
import NativeCappedBankReads
import NativeColdAtlas

/-! Exact child ordinals in the single global directory. The lookup
works for every real rank in the physical child, including interior
leaves, and the sentinel stores the first real rank of child zero. -/

namespace UndirectedSSSP.NativeCappedDirectorySites

open NativeColdAuxiliary (Aux Key)
open NativeCappedAuxRoster (cell row In spine)
open NativeCappedAuxNames (labels)
open NativeColdFrontier (Head Child children)
open NativeColdGeometry (Tree View Segment Fits)
open NativeColdDirectory (erase tag)
open NativeVirtualRosters (lca)
open NativeClockLCA (offset)
open NativeColdRegistration (Valid)
open NativeColdRanks (Roster segment)
open NativeColdOffsets (build)
open NativeSplitBlocks (Index)
open MarkTree (Site)

theorem branches {l r : Tree} (w : ℝ) (pos : 0<w) (rad : ℝ) (id : Nat) (span : Segment)
    (left : View A (some w) l) (right : View A (some w) r)
    (xs : Vector (Child A w (.join l w r)) (m+1)) (sorted : xs.toList=children left right) :
    let parent := cell (Head.clock w pos rad id span left right)
    ∃stop : Site (erase parent.tree),parent.key stop=.sentinel id span.first ∧ ∀i : Fin (m+1),
      ∃p : In parent (cell (xs.get i).head),∀x,tag parent.tree (lca (p.place x) stop)=some i.val := by
  dsimp only
  rw [NativeCappedAuxRoster.joined,←sorted]
  let tree := spine 0 (xs.toList.map row) (.tip (.sentinel id span.first))
  obtain ⟨stop,at_,child⟩ := NativeCappedAuxRoster.branch 0 (xs.toList.map row) (.sentinel id span.first)
  refine ⟨stop,at_,?_⟩
  intro i
  let j : Fin (xs.toList.map row).length := ⟨i.val,by simp⟩
  have eq : (xs.toList.map row).get j=cell (xs.get i).head := by change (xs.toList.map row)[i.val]=_;rw [List.getElem_map,Vector.getElem_toList];rfl
  have prop := child j
  rw [eq] at prop
  simpa only [Nat.zero_add] using prop

theorem leader {read : Nat → Option A} {lo hi : Nat} {span : Segment} (fit : Fits read lo hi (some span))
    (xs : Vector B (m+1)) (seg : B → Segment) (rows : Roster seg read lo hi xs.toList) :
    (seg (xs.get 0)).first=span.first := by
  have ea := rows.each (xs.get 0) (Vector.mem_toList_iff.mpr (Vector.getElem_mem (0 : Fin (m+1)).isLt))
  have lower := (fit.2.2.2.2.2 _ ea.1 (ea.2.1.trans_lt ea.2.2.1) ea.2.2.2.1).1
  obtain ⟨b,mem,inside⟩ := rows.cover span.first fit.1 (fit.2.1.trans_lt fit.2.2.1) fit.2.2.2.1
  obtain ⟨j,lt,rfl⟩ := List.mem_iff_getElem.mp mem
  cases j with
  | zero => exact Nat.le_antisymm inside.1 lower
  | succ j =>
    have line := rows.sorted.rel_getElem_of_lt (i:=0) (j:=j+1) (by simp) lt (Nat.zero_lt_succ _)
    exact Nat.le_antisymm (ea.2.1.trans (line.le.trans inside.1)) lower

structure Sites (whole : Aux) {t : Tree} (xs : Vector (Child A w t) (m+1)) (id : Nat) (span : Segment) where
  stop : Site (erase whole.tree)
  key : whole.key stop=.sentinel id span.first
  place : ∀i,In whole (cell (xs.get i).head)
  select : ∀i x,tag whole.tree (lca ((place i).place x) stop)=some i.val

noncomputable def sites {l r : Tree} (w : ℝ) (pos : 0<w) (rad : ℝ) (id : Nat) (span : Segment)
    (left : View A (some w) l) (right : View A (some w) r)
    (xs : Vector (Child A w (.join l w r)) (m+1)) (sorted : xs.toList=children left right)
    (whole : Aux) (path : In whole (cell (Head.clock w pos rad id span left right))) : Sites whole xs id span := by
  let all := branches w pos rad id span left right xs sorted
  let s := Classical.choose all
  let inside := (Classical.choose_spec all).2
  let child := fun i => Classical.choose (inside i)
  exact ⟨path.place s,(path.key _).trans (Classical.choose_spec all).1,fun i => path.then (child i),
    fun i x => (path.tag _ _).trans (Classical.choose_spec (inside i) x)⟩

theorem lookup {id : Nat} {read : Nat → Option A} (whole : Aux) (uniq : (labels whole).Nodup) {t : Tree} (xs : Vector (Child A w t) (m+1))
    (s : Sites whole xs id span) (i : Fin (m+1)) (j : Index h) (n : Nat)
    (ok : Valid read reserve subId lo ((xs.get i).head.view (p:=p))) (inside : (xs.get i).head.segment.first≤j.val ∧ j.val≤(xs.get i).head.segment.last)
    (named : (read j.val).isSome) :
    NativeColdDirectory.lookup (build h n whole).index ((build h n whole).leaves.get j) (offset s.stop)=some i.val := by
  obtain ⟨x,atX⟩ := NativeCappedPhysicalOrigins.rankSite (xs.get i).head ok j.val inside named
  have off := NativeCappedBankReads.leaf whole uniq h n j ((s.place i).place x) (((s.place i).key _).trans atX)
  rw [off]
  exact (NativeColdDirectory.resolves _ _ _).trans (s.select i x)

end UndirectedSSSP.NativeCappedDirectorySites
