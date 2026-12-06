import NativeCappedCompiledDirectory

/-! Which names can be seen at a real split--findmin query. Padded
runtime intervals may contain silent leaves outside their physical
extent, but every named position in them is a genuine descendant.
The global LCA lookup is therefore used only inside its actual cell. -/

namespace UndirectedSSSP.NativeCappedScopedRanks

open NativeColdFrontier (Child)
open NativeColdGeometry (Tree Fits Segment)
open NativeColdAtlas (Holds)
open NativeColdOffers (Handles)
open NativeColdIntervals (Range Includes Within)
open NativeColdRanks (Roster segment)
open NativeSplitBlocks (Index)
open NativeCappedPhysicalOrigins (Origin)
open NativeCappedDirectorySites (Sites)
open NativeColdAuxiliary (Aux)
open NativeCappedAuxNames (labels)
open NativeCappedCompiledDirectory (directory)
open NativeColdPivot (Directory)
open OrderedCuts (rank)

def Scoped (slots : Handles A h) (r : Range h) (span : Segment) :=
  ∀x a,slots.names.get x=some a → (Includes r x ↔ span.first≤x.val ∧ x.val≤span.last)

theorem within {r : Range h} (c : NativeColdBands.Children r m) (i : Fin (m+1)) : Within r (c.row i) := by
  have one := NativeCappedBands.members c (0:Fin (m+1)) (Fin.last m) i (Nat.zero_le _)
  rw [NativeCappedBands.full] at one
  exact one.mpr ⟨Nat.zero_le _,Nat.le_of_lt_succ i.isLt⟩

theorem disjoint {r : Range h} (c : NativeColdBands.Children r m) (i j : Fin (m+1)) (x : Index h)
    (first : Includes (c.row i) x) (second : Includes (c.row j) x) : i=j := by
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with lt|eq|gt
  · exact False.elim ((c.separated lt).not_ge (second.1.trans first.2))
  · exact eq
  · exact False.elim ((c.separated gt).not_ge (first.1.trans second.2))

variable {A : Type} {t : Tree} (slots : Handles A h) (xs : Vector (Child A w t) (m+1))
variable {lo : Nat} {span : Segment}
variable (rows : Roster segment (NativeColdGeometry.read slots.names) lo (lo+rank.lpack t) xs.toList)
variable (fit : Fits (NativeColdGeometry.read slots.names) lo (lo+rank.lpack t) (some span))
variable (r : Range h) (room : ∀i,Holds r (segment (xs.get i))) (scope : Scoped slots r span)
local notation "bands" => NativeColdAtlas.bands segment xs rows r room

include fit scope in
theorem classified (x : Index h) (a : A) (inside : Includes r x) (named : slots.names.get x=some a) :
    ∃i,(xs.get i).head.segment.first≤x.val ∧ x.val≤(xs.get i).head.segment.last ∧ Includes ((bands).row i) x := by
  have covered := (scope x a named).mp inside
  have shows := (NativeCappedCompiledDirectory.get x slots.names).trans named
  obtain ⟨b,mem,left,right⟩ := rows.cover x.val (fit.1.trans covered.1) (covered.2.trans_lt fit.2.2.1) (by simp [shows])
  obtain ⟨j,lt,read⟩ := List.mem_iff_getElem.mp mem
  let i : Fin (m+1) := ⟨j,by simpa using lt⟩
  have at_ : xs.get i=b := read
  have local_ := NativeColdAtlas.covers segment xs rows r room i
  exact ⟨i,at_ ▸ left,at_ ▸ right,local_.1.trans (at_ ▸ left),(at_ ▸ right).trans local_.2⟩

include fit scope in
theorem next (i : Fin (m+1)) : Scoped slots ((bands).row i) (xs.get i).head.segment := by
  intro x a name
  constructor
  · intro hit
    have within_ := within bands i
    obtain ⟨j,left,right,where_⟩ := classified slots xs rows fit r room scope x a ⟨within_.1.trans hit.1,hit.2.trans within_.2⟩ name
    obtain rfl := disjoint bands i j x hit where_
    exact ⟨left,right⟩
  · rintro ⟨before,after_⟩
    have bounds := NativeColdAtlas.covers segment xs rows r room i
    exact ⟨bounds.1.trans before,after_.trans bounds.2⟩

include fit scope in
theorem child {id : Nat} (whole : Aux) (uniq : (labels whole).Nodup) (s : Sites whole xs id span) (n : Nat)
    (bounds : Vector (Range h) (m+1)) (indexed : ∀i,bounds.get i=(bands).row i)
    (ori : ∀i,Origin (read:=NativeColdGeometry.read slots.names) (reserve:=reserve) lo stop (xs.get i))
    (x : Index h) (a : A) (inside : Includes r x) (name : slots.names.get x=some a) :
    ∃i,NativeColdPivot.child (directory whole xs s n bounds) x=some i ∧ Includes (bounds.get i) x ∧
      (xs.get i).head.segment.first≤x.val ∧ x.val≤(xs.get i).head.segment.last := by
  obtain ⟨i,before,after_,here⟩ := classified slots xs rows fit r room scope x a inside name
  obtain ⟨u,valid,_⟩ := ori i
  have selected := NativeCappedDirectorySites.lookup whole uniq xs s i x n valid ⟨before,after_⟩ (by rw [NativeCappedCompiledDirectory.get,name];rfl)
  exact ⟨i,by simp [NativeColdPivot.child,directory,selected,i.isLt],indexed i ▸ here,before,after_⟩

end UndirectedSSSP.NativeCappedScopedRanks
