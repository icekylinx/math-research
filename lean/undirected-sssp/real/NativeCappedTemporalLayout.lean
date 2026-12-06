import NativeCappedScopedRanks
import NativeCappedShape
import NativePhysicalPackets

/-! Physical child order, accepted integer lookups and confinement of
administrative offers. These are the static facts needed to advance
pending prices across a sparse parent frame. -/

noncomputable section
namespace UndirectedSSSP.NativeCappedTemporalLayout

open scoped NNReal
open NativeColdGeometry (Tree)
open NativeColdFrontier (Child)
open NativeColdIntervals (Range Includes)
open NativeColdOffers (Handles)
open NativeCappedOwnedRanks (Numbered)
open NativeCappedPhysicalOrigins (Origin offset position)
open NativeColdAtlas (Holds)
open NativeColdRanks (Roster segment)
open NativeColdProgram (Program Group)
open NativeCappedShape (Own embed)
open NativeClockGaps (Anchors)
open NativeSplitBlocks (Index)
open MarkTree (Site)
open OrderedCuts (rank)
open OriginalOutput (Graph)
variable {A V I : Type} {G : Graph V ℝ≥0 I} {pts : Anchors A V}

structure GroupData (slots : Handles A h) (g : Group G pts h (Program G pts h k) t) (name : Site t → Option A) : Prop where
  directory : ∀x a,Includes g.range x → slots.names.get x=some a →
    ∃i,NativeColdPivot.child g.directory x=some i ∧ Includes (g.directory.bounds.get i) x
  owned : ∀i a,Own (name ∘ embed (g.route i)) a ↔ ∃x,Includes (g.directory.bounds.get i) x ∧ slots.names.get x=some a
  anchor : ∀i,Own (name ∘ embed (g.route i)) (g.gaps.anchor.get i)
  order : ∀i j,i.val<j.val → ∀x y,(name (embed (g.route i) x)).isSome → (name (embed (g.route j) y)).isSome →
    rank (embed (g.route i) x)<rank (embed (g.route j) y)

def Layout (slots : Handles A h) : (k : Nat) → {t : Tree} → Program G pts h k t → (Site t → Option A) → Prop
  | 0,_,_,_ => True
  | _+1,_,.inl _,_ => True
  | k+1,_,.inr g,name => GroupData slots g name ∧ ∀i,Layout slots k (g.child i) (name ∘ embed (g.route i))

variable {t : Tree} (slots : Handles A h) (xs : Vector (Child A w t) (m+1)) (base : Nat)
variable (name : Site t → Option A) (num : Numbered (NativeColdGeometry.read slots.names) base name)
variable (ori : ∀i,Origin (read:=NativeColdGeometry.read slots.names) (reserve:=reserve) base endId (xs.get i))
variable (rows : Roster segment (NativeColdGeometry.read slots.names) base (base+rank.lpack t) xs.toList)

include num ori in
theorem member (i : Fin (m+1)) (scope : Range h) (scopeOK : NativeCappedScopedRanks.Scoped slots scope (xs.get i).head.segment) (a : A) :
    Own (name ∘ embed (xs.get i).route) a ↔ ∃x,Includes scope x ∧ slots.names.get x=some a := by
  rw [NativeCappedOwnedRanks.owns num _ (ori i) a]
  constructor
  · rintro ⟨j,lower,upper,at_⟩
    have valid : j<2^h := by
      by_contra no;rw [NativeColdGeometry.read,dite_eq_right no] at at_;contradiction
    let x : Index h := ⟨j,valid⟩
    have named : slots.names.get x=some a := (NativeCappedCompiledDirectory.get x _).symm.trans at_
    exact ⟨x,(scopeOK x a named).mpr ⟨lower,upper⟩,named⟩
  · rintro ⟨x,inside,named⟩
    obtain ⟨first,last⟩ := (scopeOK x a named).mp inside
    exact ⟨x.val,first,last,(NativeCappedCompiledDirectory.get x _).trans named⟩

include num ori rows in
theorem anchor (i : Fin (m+1)) (fallback : A) :
    Own (name ∘ embed (xs.get i).route) (NativePhysicalPackets.anchor (NativeColdGeometry.read slots.names) fallback (xs.get i).head) := by
  let head := (xs.get i).head
  have present : xs.get i∈xs.toList := Vector.mem_toList_iff.mpr (Vector.getElem_mem i.isLt)
  have order := (rows.each _ present).2.1
  obtain ⟨a,at_⟩ := Option.isSome_iff_exists.mp (rows.each _ present).2.2.2.1
  change NativeColdGeometry.read slots.names (xs.get i).head.segment.first=some a at at_
  apply (NativeCappedOwnedRanks.owns num _ (ori i) _).mpr
  exact ⟨_,le_rfl,order,by simp [NativePhysicalPackets.anchor,at_]⟩

include num ori rows in
theorem ordered (i j : Fin (m+1)) (early : i.val<j.val) (x : Site (xs.get i).tree) (y : Site (xs.get j).tree)
    (first : (name (embed (xs.get i).route x)).isSome) (second : (name (embed (xs.get j).route y)).isSome) :
    rank (embed (xs.get i).route x)<rank (embed (xs.get j).route y) := by
  have bounds (u : Fin (m+1)) (v : Site (xs.get u).tree) (named : (name (embed (xs.get u).route v)).isSome) :
      (xs.get u).head.segment.first≤base+rank (embed (xs.get u).route v) ∧ base+rank (embed (xs.get u).route v)≤(xs.get u).head.segment.last := by
    obtain ⟨_,good,_⟩ := ori u
    have fit := NativeCappedPhysicalOrigins.band (xs.get u).head good
    rw [num] at named
    apply fit.2.2.2.2.2 _ _ _ named
    · rw [position];omega
    · rw [position,Nat.add_assoc];exact Nat.add_lt_add_left (Nat.add_lt_add_left (OrderedCuts.rank_lt v) _) _
  have sep := rows.sorted.rel_getElem_of_lt (i:=i.val) (j:=j.val) (by simp) (by simp) early
  change (segment (xs.get i)).last<(segment (xs.get j)).first at sep
  have le1 := (bounds i x first).2
  have le2 := (bounds j y second).1
  exact Nat.lt_of_add_lt_add_left (le1.trans_lt (sep.trans_le le2))

end UndirectedSSSP.NativeCappedTemporalLayout
