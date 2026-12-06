import NativeLargeServiceLedger

/-! Bucket the retained exterior arcs of the sixty-fourth-power shell at every local copy of their actual tail. Each physical arc has four entries across the stored subatoms. -/
noncomputable section
namespace UndirectedSSSP.NativeLargeExteriorRows
open scoped NNReal BigOperators
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeLargePivots (Stage)
open NativeLargeSubatoms (state batches Node directory)
open NativeLargeSubatomGraph (block graph connected)
open NativeLargeGateGeometry (bank)
open NativeLargeInternalRows (owner)
open NativeWideBlocks (index)
open LocalCopies (Copy Arc)
set_option quotPrecheck false
set_option maxHeartbeats 950000
variable {n m j : Nat} {es : Edges n m} {conn : Connected (OriginalLocal.tagged es)} {s : Fin n}
variable (p : Stage es conn s j) (pos : ∀i,0<(es.get i).weight)
variable (out : NativeSmallBranchInput.Result (NativeAuxiliaryForest.input p pos))
local notation "boss" => owner p pos out

def crossings (r : Fin (4*n)) := ((batches p pos out).get r).filter (fun a => decide (boss (index a.head)≠r))

theorem routed (r : Fin (4*n)) (a : Arc n m) : a∈crossings p pos out r ↔
    a∈bank p pos out ∧ boss (index a.tail)=r ∧ boss (index a.head)≠r := by
  rw [crossings,List.mem_filter,decide_eq_true_eq]
  rw [show a∈(batches p pos out).get r ↔ _ from NativeAtomRouting.listed _ _ _ r a]
  exact and_assoc

theorem mass : (∑r : Fin (4*n),(crossings p pos out r).length)≤8*m+4*n := by
  calc _ ≤ ∑r : Fin (4*n),((batches p pos out).get r).length := Finset.sum_le_sum (fun _ _ => List.length_filter_le ..)
       _ = (bank p pos out).length := NativeLargeSubatoms.row_volume p pos out
       _ ≤ _ := NativeLargeShellBank.size p pos out

variable {r : Fin (4*n)} {t : Node n m} (stored : (state p pos out).trees.get r=some t)
local notation "part" => block p pos out stored
local notation "edges" => graph p pos out stored
local notation "con" => connected p pos out stored
local notation "start" => (⟨0,(part).positive⟩ : Fin (part).size)
local notation "handle" => NativeSubatomBusinessRows.handle edges con start j
local notation "K" => NativeLargeServiceLedger.Handles p pos out stored
local notation "cross" => crossings p pos out r

def ports (a : Arc n m) : List (Copy (part).size × Arc n m) :=
  (LocalCopies.copies ((part).index (index a.tail))).map (fun x => (x,a))

def entries := (cross).flatMap (ports p pos out stored)
def table := BusinessIndex.bucketed (fun e : Copy (part).size × Arc n m => some (handle e.1)) (entries p pos out stored)

theorem listed (tag : K) (c : Copy (part).size) (a : Arc n m) :
    (c,a)∈(table p pos out stored).get tag ↔
      a∈bank p pos out ∧ boss (index a.tail)=r ∧ boss (index a.head)≠r ∧ c.site=(part).index (index a.tail) ∧ handle c=tag := by
  rw [table,BusinessIndex.bucketed_at,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨written,named⟩
    obtain ⟨dart,external,at_⟩ := List.mem_flatMap.mp written
    obtain ⟨copy,inside,eq⟩ := List.mem_map.mp at_
    have dartEq : dart=a := congrArg Prod.snd eq
    have copyEq : copy=c := congrArg Prod.fst eq
    subst dart
    subst copy
    obtain ⟨physical,src,dst⟩ := (routed p pos out r a).mp external
    exact ⟨physical,src,dst,(LocalCopies.copies_mem _ _).mp inside,Option.some.inj named⟩
  · rintro ⟨physical,src,dst,site,tagged⟩
    refine ⟨List.mem_flatMap.mpr ⟨a,(routed p pos out r a).mpr ⟨physical,src,dst⟩,?_⟩,congrArg some tagged⟩
    exact List.mem_map.mpr ⟨c,(LocalCopies.copies_mem _ _).mpr site,rfl⟩

theorem count : (entries p pos out stored).length=4*(cross).length := by
  have go (xs : List (Arc n m)) : (xs.flatMap (ports p pos out stored)).length=4*xs.length := by
    induction xs with
    | nil => rfl
    | cons a as ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
      have four : (ports p pos out stored a).length=4 := by simp [ports,LocalCopies.copies]
      omega
  exact go _

def number (r : Fin (4*n)) := match read : (state p pos out).trees.get r with
  | none => 0
  | some _ => (entries p pos out read).length

theorem total : (∑r : Fin (4*n),number p pos out r)≤32*m+16*n := by
  have each (r : Fin (4*n)) : number p pos out r≤4*(crossings p pos out r).length := by
    unfold number
    split
    · exact Nat.zero_le _
    next t found => exact (count p pos out found).le
  have all := Finset.sum_le_sum (s:=Finset.univ) (fun r _ => each r)
  rw [←Finset.mul_sum] at all
  have size := mass p pos out
  omega

end UndirectedSSSP.NativeLargeExteriorRows
