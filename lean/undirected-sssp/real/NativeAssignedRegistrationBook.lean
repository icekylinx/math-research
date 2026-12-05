import NativeAssignedRegularRows
import NativeClockOffsets
import NativeMarkedFiberJobs

/-! Numerical old-clock permission tests for the first physical adjustment.
The same bucket pass supplies copied offsets and live counts. On either
side of every operation or hook the runtime uses only integer indices. -/
noncomputable section
namespace UndirectedSSSP.NativeAssignedRegistrationBook
open scoped NNReal
open MarkTree (Site)
open OrderedCuts (Location)
open NativeCappedForest (ClockTree)
open NativeCopiedRows (Copy Registered)
open NativeRoles (Table Edges)
open NativeMarkedFiberJobs (Anchors marks slots location)
open NativeClockQueries (encode)
open NativeClockLCA (offset)
open NativeSoftBodyEulerWords (Word)
open NativeSoftBodyEulerQueries (Index query)
open NativeOldRegistration (base)

structure Book (n c count : Nat) where
  roots : Vector Index count
  lengths : Vector Nat (8*n)
  coordinates : Vector (Vector (Nat×Nat) c) (8*n)

private def cell (xs : Array (Nat×Nat)) (outside : Nat×Nat) (i : Nat) :=
  if h : 0<xs.size then xs[min i (xs.size-1)]'(by omega) else outside

def build (count : Nat) {trees : Nat→ClockTree} (A : Anchors n trees) (fallback : Location trees) :
    Book n (slots count A) count :=
  let entries := NativeClockOffsets.buckets count (marks A)
  let outside := encode fallback
  ⟨NativeAssignedRegularRows.bank trees count,entries.map Array.size,
   Vector.ofFn fun a => Vector.ofFn fun i => cell (entries.get a) outside i.val⟩

def Book.live (B : Book n c count) (a : Copy n c) : Bool :=
  decide (a.slot.val<B.lengths.get (base a.role).index)

def Book.point (B : Book n c count) (a : Copy n c) := (B.coordinates.get (base a.role).index).get a.slot

def Book.fee (B : Book n c count) (w : ℝ) (x y : Nat×Nat) : Bool :=
  if x.1=y.1 then
    if valid : x.1<count then
      if x.2≤y.2 then true else decide ((query (B.roots.get ⟨x.1,valid⟩) x.2 y.2).unit≤w)
    else false
  else decide (x.1<y.1)

def Book.permits {edges : Edges n m} (B : Book n c count) (δ : ℝ) (factor : ℝ≥0) (cache : Table n b)
    (row : Registered edges c) : Bool :=
  B.fee (NativeDelays.operation δ factor cache row.op).barrier (B.point row.tail) (B.point row.head)

variable {trees : Nat→ClockTree} (count : Nat) (A : Anchors n trees) (fallback : Location trees)

theorem points : (build count A fallback).coordinates=NativeClockOffsets.pointers count (marks A) fallback (slots count A) := rfl

theorem live_exact (a : Copy n (slots count A)) :
    (build count A fallback).live a=NativeMarkedFiberJobs.live count A a := by
  have row : (build count A fallback).lengths.get (base a.role).index=
      ((NativeClockOffsets.buckets count (marks A)).get (base a.role).index).size := Vector.getElem_map _ _
  unfold Book.live
  rw [row,NativeClockOffsets.bucket_exact,Array.size_map]

theorem point_exact (a : Copy n (slots count A)) :
    (build count A fallback).point a=encode (location count A fallback a) := by
  unfold Book.point
  rw [points]
  exact NativeClockOffsets.pointers_read count (marks A) fallback _ (NativeOldFibers.capacity_bound count (marks A)) _ _

private theorem local_eq (t : ClockTree) (w : ℝ) (x y : Site t) :
    (if offset x≤offset y then true else decide ((query (NativeSoftBodyEulerQueries.build t) (offset x) (offset y)).unit≤w))=
      NativeOldRegistration.localTest w x y := by
  rw [NativeSoftBodyEulerQueries.query_exact]
  have old := NativeClockQueries.localFee_exact w x y
  rw [NativeClockQueries.localFee,NativeClockLCA.query_correct] at old
  exact old

private theorem bounded_cell (B : Book n c count) (w : ℝ) (i k l : Nat) (bound : i<count) :
    B.fee w (i,k) (i,l)=
      (if k≤l then true else decide ((query (B.roots.get ⟨i,bound⟩) k l).unit≤w)) := by
  calc
    _=(if valid : i<count then
      (if k≤l then true else decide ((query (B.roots.get ⟨i,valid⟩) k l).unit≤w)) else false) :=
      ite_eq_left (show i=i from rfl)
    _=_ := dite_eq_left bound

theorem fee_exact (w : ℝ) (x y : Location trees) (bounded : x.tree<count) :
    (build count A fallback).fee w (encode x) (encode y)=NativeOldRegistration.test w x y := by
  obtain ⟨i,x⟩ := x
  obtain ⟨j,y⟩ := y
  change i<count at bounded
  by_cases same : i=j
  · subst j
    calc
      _=_ := bounded_cell (count:=count) (build count A fallback) w i (offset x) (offset y) bounded
      _=NativeOldRegistration.localTest w x y := by
        change (if offset x≤offset y then true else decide ((query
          ((NativeAssignedRegularRows.bank trees count).get ⟨i,bounded⟩) (offset x) (offset y)).unit≤w))=_
        rw [NativeAssignedRegularRows.bank_read]
        exact local_eq _ _ _ _
      _=_ := by simp only [NativeOldRegistration.test,dite_true] <;> rfl
  · simp [Book.fee,encode,NativeOldRegistration.test,same] <;> rfl

private theorem outside_cell (B : Book n c count)
    (roots : NativeClockQueries.Bank (fun i : Fin count => trees i.val)) (w : ℝ) (x y : Nat×Nat)
    (outside : ¬x.1<count) :
    B.fee w x y=NativeClockQueries.forestFee roots w x y := by
  unfold Book.fee NativeClockQueries.forestFee
  apply congrArg (fun test : Bool=>if x.1=y.1 then test else decide (x.1<y.1))
  calc
    _=false := dite_eq_right outside
    _=_ := by
      symm
      exact dite_eq_right outside

/-- The old typed query exists only in this equality specification. -/
theorem fee_legacy (w : ℝ) (x y : Location trees) :
    (build count A fallback).fee w (encode x) (encode y)=
      NativeClockQueries.forestFee (NativeClockQueries.makeBank (fun i : Fin count => trees i.val)) w (encode x) (encode y) := by
  by_cases root : x.tree<count
  · exact (fee_exact count A fallback w x y root).trans (NativeClockQueries.forestFee_exact count w x y root).symm
  · exact outside_cell (count:=count) _ _ _ _ _ root

theorem permits_legacy {edges : Edges n m} (δ : ℝ) (factor : ℝ≥0) (cache : Table n b) (row : Registered edges (slots count A)) :
    (build count A fallback).permits δ factor cache row=
      NativeClockQueries.permits (NativeClockQueries.makeBank (fun i : Fin count => trees i.val))
        (NativeClockOffsets.pointers count (marks A) fallback (slots count A)) δ factor cache row := by
  unfold Book.permits NativeClockQueries.permits
  have point (a : Copy n (slots count A)) :
      ((NativeClockOffsets.pointers count (marks A) fallback (slots count A)).get (base a.role).index).get a.slot=
        encode (location count A fallback a) :=
        NativeClockOffsets.pointers_read count (marks A) fallback _ (NativeOldFibers.capacity_bound count (marks A)) _ _
  change (build count A fallback).fee _ ((build count A fallback).point row.tail) ((build count A fallback).point row.head)=
    NativeClockQueries.forestFee _ _ (((NativeClockOffsets.pointers count (marks A) fallback (slots count A)).get (base row.tail.role).index).get row.tail.slot)
      (((NativeClockOffsets.pointers count (marks A) fallback (slots count A)).get (base row.head.role).index).get row.head.slot)
  rw [point_exact,point_exact,point row.tail,point row.head]
  exact fee_legacy _ _ _ _ _ _

end UndirectedSSSP.NativeAssignedRegistrationBook
