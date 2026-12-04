import NativeCappedDirectorySites
import NativeCappedOwnedRanks

/-! Construct the final-frame directory service solely from the global
auxiliary tree, physical view, and registered tape. -/

noncomputable section
namespace UndirectedSSSP.NativeCappedCompiledDirectory

open NativeColdAuxiliary (Aux)
open NativeCappedAuxNames (labels)
open NativeCappedDirectorySites (Sites)
open NativeColdFrontier (Child)
open NativeColdGeometry (Tree Fits)
open NativeColdAtlas (Holds)
open NativeColdOffers (Handles)
open NativeColdIntervals (Range)
open NativeColdRanks (Roster segment)
open NativeCappedPhysicalOrigins (Origin)
open NativeCappedOwnedRanks (Numbered)
open NativeColdOffsets (build)
open NativeClockLCA (offset)
open NativeColdPivot (Directory)
open NativeCappedShape (Own embed)
open MarkTree (Site)

variable {A : Type} {t : Tree} (slots : Handles A h) (whole : Aux) (uniq : (labels whole).Nodup)
variable (xs : Vector (Child A w t) (m+1)) {id : Nat} (s : Sites whole xs id span)
variable {lo endId : Nat} {reserve : Nat → ℝ}
variable (ori : ∀i,Origin (read:=(NativeColdGeometry.read slots.names)) (reserve:=reserve) lo endId (xs.get i))
variable (rows : Roster segment (NativeColdGeometry.read slots.names) lo (lo+OrderedCuts.rank.lpack t) xs.toList)
variable (r : Range h) (room : ∀i,Holds r (segment (xs.get i)))
local notation "bands" => NativeColdAtlas.bands segment xs rows r room

def directory (n : Nat) (bounds : Vector (Range h) (m+1)) : Directory h m :=
  ⟨(build h n whole).index,(build h n whole).leaves,offset s.stop,bounds⟩

theorem get {n : Nat} (i : Fin n) (v : Vector (Option X) n) : NativeColdGeometry.read v i.val=v.get i := by
  simp [NativeColdGeometry.read,i.isLt,Vector.get]

def places (fit : Fits (NativeColdGeometry.read slots.names) lo (lo+OrderedCuts.rank.lpack t) (some span)) (n : Nat)
    (bounds : Vector (Range h) (m+1)) (indexed : ∀i,bounds.get i=(bands).row i) :
    NativeCappedBands.Located bands slots (build h n whole).leaders (directory whole xs s n bounds) := by
  have member (i : Fin (m+1)) : xs.get i∈xs.toList := Vector.mem_toList_iff.mpr (Vector.getElem_mem i.isLt)
  have first (i : Fin (m+1)) : ((bands).first.get i).val=(xs.get i).head.segment.first :=
    NativeColdAtlas.position segment xs rows r room i
  have named (i : Fin (m+1)) : (slots.names.get ((bands).first.get i)).isSome := by
    rw [←get,first];exact (rows.each _ (member i)).2.2.2.1
  refine ⟨fun i => (slots.names.get ((bands).first.get i)).get (named i),indexed,?_,fun i => (Option.some_get (named i)).symm,?_⟩
  · have eq : ((bands).first.get 0).val=span.first := (first 0).trans (NativeCappedDirectorySites.leader fit xs segment rows)
    exact NativeCappedBankReads.head whole h n id ((bands).first.get 0) s.stop (eq.symm ▸ s.key)
  · intro i
    obtain ⟨subId,ok,_⟩ := ori i
    have extent := rows.each (xs.get i) (member i)
    have val := NativeCappedDirectorySites.lookup whole uniq xs s i ((bands).first.get i) n ok
      (by rw [first];exact ⟨le_rfl,extent.2.1⟩) (by rw [first];exact extent.2.2.2.1)
    simp [NativeColdPivot.child,directory,val,i.isLt]

theorem named (fit : Fits (NativeColdGeometry.read slots.names) lo (lo+OrderedCuts.rank.lpack t) (some span)) (n : Nat)
    (bounds : Vector (Range h) (m+1)) (indexed : ∀i,bounds.get i=(bands).row i)
    (name : Site t → Option A) (num : Numbered (NativeColdGeometry.read slots.names) lo name) (i : Fin (m+1)) :
    Own (name ∘ embed (xs.get i).route) ((places slots whole uniq xs s ori rows r room fit n bounds indexed).names i) := by
  let real := places slots whole uniq xs s ori rows r room fit n bounds indexed
  have first := NativeColdAtlas.position segment xs rows r room i
  have member : xs.get i∈xs.toList := Vector.mem_toList_iff.mpr (Vector.getElem_mem i.isLt)
  exact (NativeCappedOwnedRanks.owns num _ (ori i) _).mpr ⟨((bands).first.get i).val,first.ge,
    first.le.trans (rows.each _ member).2.1,(get _ _).trans (real.present i)⟩

end UndirectedSSSP.NativeCappedCompiledDirectory
