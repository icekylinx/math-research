import NativeCappedOwnedRanks
import NativeMergePointers
import NativeClockVolume
import NativeFiberJobs

/-! Enumerate ordinary handles into a shared RAM tape by consing into
one continuation. The inverse vector stores integer ranks, so a decrease
does not walk its destination's tree path. The structural site is needed
only for the inherited physical cut map. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryAddresses
open NativeMergeHierarchy (Tree)
open MarkTree (Site)
open OrderedCuts (rank)
open NativeColdOffers (Handles)
variable {n : Nat} {I : Type} (t : Tree n I ℝ)
abbrev mark (_ : Fin n) := true

def emit : Tree n I ℝ → List (Fin n) → List (Fin n)
  | .leaf a,tail => a::tail
  | .join l _ r,tail => emit l (emit r tail)

theorem emitted (xs : List (Fin n)) : emit t xs=t.leaves++xs := by
  induction t generalizing xs with
  | leaf => rfl
  | join l e r il ir => simp [emit,Tree.leaves,il,ir,List.append_assoc]

theorem named (x : Site (t.erase mark)) : t.leaves[rank x]?=some (t.name mark x) := by
  induction t with
  | leaf a => cases x;rfl
  | join l e r il ir =>
    cases x with
    | left u =>
      change (l.leaves++r.leaves)[rank u]?=_
      rw [List.getElem?_append_left (by rw [← NativeClockVolume.erase_size l mark];exact OrderedCuts.rank_lt u)]
      exact il u
    | right u =>
      change (l.leaves++r.leaves)[rank.lpack (l.erase mark)+rank u]?=_
      rw [NativeClockVolume.erase_size,List.getElem?_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left]
      exact ir u

def positions (xs : List (Fin n)) := NativeMergePointers.scatter xs.zipIdx

theorem stored {xs : List (Fin n)} (unique : xs.Nodup) (i : Fin xs.length) :
    (positions xs).get (xs.get i)=some i.val := by
  apply NativeMergePointers.scatter_read
  · exact List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem i.isLt)
  · intro j seen
    have within : j<xs.length := by simpa using List.snd_lt_of_mem_zipIdx seen
    have same : xs.get ⟨j,within⟩=xs.get i :=
      Option.some.inj ((List.getElem?_eq_getElem within).symm.trans (List.mk_mem_zipIdx_iff_getElem?.mp seen))
    exact congrArg Fin.val (unique.get_inj_iff.mp same)

abbrev h (n : Nat) := Accounting.bits n
def index (table : Vector (Option Nat) n) (a : Fin n) : Fin (2^h n) :=
  ⟨min ((table.get a).getD 0) (2^h n-1),by have := Nat.two_pow_pos (h n);omega⟩

structure Tape (n : Nat) where
  names : Vector (Option (Fin n)) (2^h n)
  ranks : Vector (Option Nat) n

def tape : Tape n :=
  let xs := emit t []
  let raw := xs.toArray
  ⟨Vector.ofFn (fun i => raw[i.val]?),positions xs⟩

theorem lookup (i : Fin (2^h n)) : (tape t).names.get i=t.leaves[i.val]? := by
  change (Vector.ofFn _).get i=_
  rw [show (Vector.ofFn _).get i=_ from Vector.getElem_ofFn i.isLt]
  simp [emitted]

variable (full : t.leaves.Perm (List.finRange n))
include full in
theorem size : rank.lpack (t.erase mark)=n :=
  (NativeClockVolume.erase_size t mark).trans (full.length_eq.trans List.length_finRange)

include full in
theorem positioned (i : Fin t.leaves.length) :
    (index (tape t).ranks (t.leaves.get i)).val=i.val := by
  have inj := full.nodup_iff.mpr (List.nodup_finRange _)
  have equal : (tape t).ranks=positions t.leaves := by simp [tape,emitted]
  have small : i.val<n := i.isLt.trans_eq (full.length_eq.trans List.length_finRange)
  have bound : i.val<2^h n := small.trans Nat.lt_log2_self
  change min _ _=_
  rw [equal,stored inj,Option.getD_some,min_eq_left (by omega)]

def slots (full : t.leaves.Perm (List.finRange n)) : Handles (Fin n) (h n) :=
  let tab := tape t
  ⟨tab.names,index tab.ranks,by
    intro i a found
    rw [lookup] at found
    have legit : i.val<t.leaves.length := by
      by_contra! bad
      rw [List.getElem?_eq_none bad] at found
      contradiction
    let j : Fin t.leaves.length := ⟨i.val,legit⟩
    have name : t.leaves.get j=a := Option.some.inj ((List.getElem?_eq_getElem legit).symm.trans found)
    rw [← name]
    exact Fin.ext (positioned t full j)⟩

def address (a : Fin n) : Site (t.erase mark) :=
  let j := (slots t full).position a
  NativeColdLeaves.decode _ ⟨min j.val (rank.lpack (t.erase mark)-1),by
    have pos := NativeClockVolume.tree_positive t
    rw [← NativeClockVolume.erase_size t mark] at pos
    omega⟩

theorem numerical (x : Site (t.erase mark)) :
    ((slots t full).position (t.name mark x)).val=rank x := by
  have hit : rank x<t.leaves.length := by rw [← NativeClockVolume.erase_size t mark];exact OrderedCuts.rank_lt x
  let i : Fin t.leaves.length := ⟨rank x,hit⟩
  have eq : t.leaves.get i=t.name mark x := Option.some.inj ((List.getElem?_eq_getElem hit).symm.trans (named t x))
  exact eq ▸ positioned t full i

theorem inverse (x : Site (t.erase mark)) : address t full (t.name mark x)=x := by
  apply NativeFiberJobs.rank_injective
  rw [address,NativeColdLeaves.numbered]
  exact min_eq_left (by have := OrderedCuts.rank_lt x;rw [numerical];omega) |>.trans (numerical t full x)

theorem numbered : NativeCappedOwnedRanks.Numbered (NativeColdGeometry.read (slots t full).names) 0 (some ∘ t.name mark) := by
  intro x
  have within : rank x<2^h n := (OrderedCuts.rank_lt x).trans (by rw [size t full];exact Nat.lt_log2_self)
  simp only [Function.comp_apply,Nat.zero_add,NativeColdGeometry.read,dite_eq_left within]
  exact ((lookup t ⟨rank x,within⟩).trans (named t x)).symm

end UndirectedSSSP.NativeOrdinaryAddresses
