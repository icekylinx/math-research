import NativeOrdinaryWriters
import NativeOrdinaryCommitLedger
import NativeGroupedSlots

/-! Charge the actual indexed writer selections, including empty
direct donors, against the registered directed wire occurrences.
Persistent exterior calls share one history, so a sender's bucket
is debited at most once in their entire execution. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryWriterScans
open scoped NNReal BigOperators
open NativeSubatomBusinessRows (Wire)
open NativeOrdinaryWriters (dispatch ports writers graph)
open NativeOrdinaryCommitLedger (history Valid)
open NativeClockGaps (Anchors)
open NativeColdPhysical (State)
open NativeClockPhysical (Path)
open NativeColdOffers (Handles)
open NativeSplitBlocks (Index)
open NativeColdProgram (Program Window Saved)
open OriginalOutput (Graph)
variable {k m w : Nat} {V I : Type} (G : Graph V ℝ≥0 I) (sites : Fin k→V) (rows : Vector (Wire (Fin k) m) w)
variable (root : Fin k→Nat) (active : Nat) (fallback : Fin k)
set_option quotPrecheck false
local notation "writer" => dispatch G sites rows root active fallback
local notation "batches" => (writers G sites rows root).batches
local notation "ids" => (batches).zipIdx

def picked (x : Fin k) := IndexedNativeCalendar.pick (writer).table ((writer).physical x) ((writer).ready x)

theorem bucket (x : Fin k) :
    picked G sites rows root active fallback x=(BusinessIndex.bucketed (fun z => BusinessIndex.addressIndex k z.1) ids).get x := by
  change (List.merge _ [] _)=_
  rw [List.merge_right]
  rfl

def scans (x : Fin k) := ((picked G sites rows root active fallback x).map (fun b => b.1.rows.length)).sum

theorem per (x : Fin k) : scans G sites rows root active fallback x=2*(picked G sites rows root active fallback x).length := by
  let ls := picked G sites rows root active fallback x
  have each (e) (mem : e∈ls) : e.1.rows.length=2 := by
    rw [show ls=_ from bucket G sites rows root active fallback x,BusinessIndex.bucketed_at] at mem
    have original := List.fst_mem_of_mem_zipIdx (List.mem_of_mem_filter mem)
    obtain ⟨i,_,eq⟩ := List.mem_map.mp original
    rw [← eq]
    rfl
  change (ls.map _).sum=2*ls.length
  generalize ls=ys at each ⊢
  induction ys with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,each e List.mem_cons_self]
    rw [ih (fun v h => each v (List.mem_cons_of_mem _ h))]
    omega

theorem all (xs : List (Fin k)) (distinct : xs.Nodup) :
    (xs.map (scans G sites rows root active fallback)).sum≤2*w := by
  let size := fun x => (picked G sites rows root active fallback x).length
  have total : (∑x,size x)≤w := by
    have bound := NativeGroupedSlots.bucket_mass (fun z => BusinessIndex.addressIndex k z.1) ids
    have num : (ids).length=w := by simp [NativeOrdinaryWriters.writers]
    rw [num] at bound
    simpa only [size,bucket] using bound
  have part := Finset.sum_le_sum_of_subset_of_nonneg (f:=size) (Finset.subset_univ xs.toFinset) (fun _ _ _ => Nat.zero_le _)
  rw [←List.sum_toFinset _ distinct]
  simp only [per,←Finset.mul_sum]
  exact Nat.mul_le_mul_left 2 (part.trans total)

variable {g : MarkTree.Tree ℝ} (slots : Handles (Fin k) h) (leaders : Array (Index h))
  (name : MarkTree.Site g→Option (Fin k)) (address : Fin k→MarkTree.Site g)
local notation "location" => (⟨ports root active fallback,name,address⟩:NativePhysicalCalendar.Addressing (Fin k) (Fin k) g)
variable {pts : Anchors (Fin k) V}

theorem actual (k' : Nat) {t} (p : Program (graph G sites rows) pts h k' t) (win : Window) (path : Path g t) (mem : Saved k' p)
    (s : State (Fin k) (Fin k) g h) (old : Valid s) :
    let out := NativeCappedKernel.run slots leaders (NativeCappedIndexedJob.visitor slots location writer) k' p win path mem s
    ((history out.1).map (scans G sites rows root active fallback)).sum≤2*w :=
  all G sites rows root active fallback _
    (NativeOrdinaryCommitLedger.indexed slots leaders location (writers G sites rows root) writer k' p win path mem s old).1

end UndirectedSSSP.NativeOrdinaryWriterScans
