import NativeCappedPhysicalOrigins
import NativeColdRanks

/-! Interpret the route-local ownership predicate directly on the original
registered leaf tape. Distinct actual child extents cannot own the same
handle and every physical handle is owned by a child. -/

namespace UndirectedSSSP.NativeCappedOwnedRanks

open NativeColdFrontier (Head Child)
open NativeColdGeometry (View Tree read)
open NativeColdRegistration (Valid)
open NativeCappedShape (embed Own)
open NativeCappedPhysicalOrigins (offset position Origin)
open NativeColdOffers (Handles)
open OrderedCuts (rank)
open MarkTree (Site)

def Numbered {t : Tree} (lookup : Nat → Option A) (base : Nat) (name : Site t → Option A) :=
  ∀x,name x=lookup (base+rank x)

theorem descend {t : Tree} {lookup : Nat → Option A} {base : Nat} {name : Site t → Option A}
    (num : Numbered lookup base name) (c : Child A w t) :
    Numbered lookup (base+offset c.route) (name ∘ embed c.route) := by
  intro x;simpa [Numbered,Function.comp_apply,position,Nat.add_assoc] using num (embed c.route x)

theorem owns {A : Type} {t : Tree} {lookup : Nat → Option A} {base : Nat} {name : Site t → Option A}
    (num : Numbered lookup base name) (c : Child A w t) (ori : Origin (read:=lookup) (reserve:=reserve) base endId c) (a : A) :
    Own (name ∘ embed c.route) a ↔ ∃j,c.head.segment.first≤j ∧ j≤c.head.segment.last ∧ lookup j=some a := by
  obtain ⟨id,ok,_⟩ := ori
  have fit := NativeCappedPhysicalOrigins.band c.head ok
  have sub := descend num c
  let start := base+offset c.route
  constructor
  · rintro ⟨x,exact_⟩
    have seen : lookup (start+rank x)=some a := (sub x).symm.trans exact_
    have at_ := fit.2.2.2.2.2 (start+rank x) (Nat.le_add_right ..)
      (Nat.add_lt_add_left (OrderedCuts.rank_lt x) start) (by simp [seen])
    exact ⟨_,at_.1,at_.2,seen⟩
  · rintro ⟨j,lower,upper,found⟩
    have lo : start≤j := fit.1.trans lower
    have hi : j<start+rank.lpack c.tree := upper.trans_lt fit.2.2.1
    let i : Fin (rank.lpack c.tree) := ⟨j-start,by omega⟩
    refine ⟨NativeColdLeaves.decode c.tree i,?_⟩
    rw [sub,NativeColdLeaves.numbered]
    change lookup (start+(j-start))=some a
    rwa [Nat.add_sub_of_le lo]

theorem uniqueRank (slots : Handles A h) {i j : Nat} {a : A} (x : read slots.names i=some a)
    (y : read slots.names j=some a) : i=j := by
  unfold NativeColdGeometry.read at x y
  split at x <;> try contradiction
  split at y <;> try contradiction
  exact congrArg Fin.val ((slots.inverse _ a x).symm.trans (slots.inverse _ a y))

variable {A : Type} {t : Tree} (slots : Handles A h) (cs : Vector (Child A w t) (m+1)) (base : Nat)
variable (name : Site t → Option A) (num : Numbered (read slots.names) base name)
variable (ori : ∀i,Origin (read:=read slots.names) (reserve:=reserve) base endId (cs.get i))
variable (rows : NativeColdRanks.Roster NativeColdRanks.segment (read slots.names) base (base+rank.lpack t) cs.toList)

include num ori rows in
theorem separate (i j : Fin (m+1)) (different : i≠j) (a : A)
    (left : Own (name ∘ embed (cs.get i).route) a) (right : Own (name ∘ embed (cs.get j).route) a) : False := by
  obtain ⟨u,ul,uh,uv⟩ := (owns num _ (ori i) a).mp left
  obtain ⟨v,vl,vh,vv⟩ := (owns num _ (ori j) a).mp right
  obtain rfl := uniqueRank slots uv vv
  let ii : Fin cs.toList.length := ⟨i.val,by simp⟩
  let jj : Fin cs.toList.length := ⟨j.val,by simp⟩
  exact different (Fin.ext (congrArg (fun q : Fin cs.toList.length => q.val) (NativeColdRanks.unique rows ii jj u ⟨ul,uh⟩ ⟨vl,vh⟩)))

include num ori rows in
theorem cover (a : A) (owned : Own name a) : ∃i,Own (name ∘ embed (cs.get i).route) a := by
  obtain ⟨x,found⟩ := owned
  have known := (num x).symm.trans found
  obtain ⟨c,listed,inside⟩ := rows.cover (base+rank x) (Nat.le_add_right ..)
    (Nat.add_lt_add_left (OrderedCuts.rank_lt x) base) (by simp [known])
  obtain ⟨j,lt,at_⟩ := List.mem_iff_getElem.mp listed
  let i : Fin (m+1) := ⟨j,by simpa using lt⟩
  have eq : cs.get i=c := at_
  exact ⟨i,(owns num _ (ori i) a).mpr ⟨_,eq ▸ inside.1,eq ▸ inside.2,known⟩⟩

end UndirectedSSSP.NativeCappedOwnedRanks
