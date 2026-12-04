import NativeFrameRun
import NativeDonorLedger

/-! An initial donor sweep and each later transferred decrease use the *current*
native snapshot for final readiness. A linear DFS-offset array serves all receipt
handles; no leaf or owner path is traversed by a ticket eligibility test. -/

noncomputable section

namespace UndirectedSSSP.NativeReceiptDispatch

open NativeCuts (Cut)
open NativePassiveDeltas (leaves ordinal admitted)
open NativeCutPatches (Width Index Visit)
open NativeCutTable (Face extent)
open NativeFrameRun (Snapshot Located)
open NativeClockLCA (offset)
open HandledHeap (Queue)
open HeapOfferReadiness (Invariant)
open HeapDegreeHistory (Certified)

local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

variable {g : MarkTree.Tree ℝ} {n : Nat}

/-- One integer Euler offset is written per leaf, in native DFS order.
The parent's cached width suffices to find its right child's base. -/
def emit : {g : MarkTree.Tree ℝ} → Index g → Nat → List Nat → List Nat
  | _,.leaf _,base,tail => base::tail
  | _,.node lw _ l r,base,tail => emit l (base+1) (emit r (base+extent lw+2) tail)

private def positions : (g : MarkTree.Tree ℝ) → Nat → List Nat
  | .vertex _,base => [base]
  | .join l _ r,base => positions l (base+1) ++ positions r (base+NativeClockLCA.size l+2)

private theorem emits (idx : Index g) (base : Nat) (tail : List Nat) :
    emit idx base tail = positions g base ++ tail := by
  induction idx generalizing base tail with
  | leaf => rfl
  | node lw rw li ri il ir => simp only [emit,positions,il,ir,NativeCutTable.extent_exact,List.append_assoc]

private theorem length (g : MarkTree.Tree ℝ) (base : Nat) : (positions g base).length = leaves g := by
  induction g generalizing base with
  | vertex => rfl
  | join l w r il ir => simp only [positions,leaves,List.length_append,il,ir]

private theorem at_site (site : MarkTree.Site g) (base : Nat) :
    (positions g base)[ordinal site]? = some (base+offset site) := by
  induction site generalizing base with
  | vertex => simp [positions,ordinal,offset]
  | @left l r w x ih =>
    have inside : ordinal x < (positions l (base+1)).length := (length l _).symm ▸ NativePassiveDeltas.ordinal_lt x
    simp [positions,ordinal,offset,List.getElem?_append_left inside,ih,Nat.add_assoc]
  | @right l r w x ih =>
    have enough : (positions l (base+1)).length ≤ leaves l + ordinal x := (length l _).symm ▸ Nat.le_add_right _ _
    simp [positions,ordinal,offset,List.getElem?_append_right enough,length,ih,Nat.add_assoc]

def directory (idx : Index g) : Array Nat := (emit idx 0 []).toArray

theorem directory_exact (idx : Index g) (site : MarkTree.Site g) :
    (directory idx)[ordinal site]? = some (offset site) := by simp [directory,emits,at_site]

theorem directory_size (idx : Index g) : (directory idx).size = leaves g := by simp [directory,emits,length]

/-- The receipt carries an integer leaf ordinal. On this path the lookup uses two
integer offsets, the static RMQ, the live frame and the open/closed comparison. -/
def test (compare : DecidableLE ℝ) (oracle : NativeClockLCA.Index g) (addresses : Array Nat)
    (snap : Snapshot) (where_ : Nat) (k : ℝ) : Bool :=
  match addresses[where_]? with
  | none => false
  | some i => (NativeCutTable.query oracle snap.data snap.address i).any (fun cut => admitted compare cut k)

theorem test_exact (compare : DecidableLE ℝ) (idx : Index g) {s : Snapshot} {v : Visit g} {prior : Array Face}
    (now : Located 0 prior s v) (target : MarkTree.Site g) (k : ℝ) :
    test compare (NativeClockLCA.prepare g) (directory idx) s (ordinal target) k = true ↔
      (v.reading.cut target).Admits k := by
  simp only [test,directory_exact,now.query,Option.any_some]
  exact NativePassiveDeltas.admitted_iff compare _ _

private theorem downward (compare : DecidableLE ℝ) (c : Cut ℝ) : HeapThresholdReport.Downward (admitted compare c) := by
  intro a b ordered pass
  exact (NativePassiveDeltas.admitted_iff compare c a).mpr
    (c.downward ordered ((NativePassiveDeltas.admitted_iff compare c b).mp pass))

structure Receipt (n : Nat) where
  ticket : Fin n
  value : ℝ
  ready : Bool

def classify (compare : DecidableLE ℝ) (oracle : NativeClockLCA.Index g) (addresses : Array Nat)
    (site : Fin n → Nat) (snap : Snapshot) (x : Fin n) (k : ℝ) : Receipt n :=
  ⟨x,k,test compare oracle addresses snap (site x) k⟩

def first (compare : DecidableLE ℝ) (oracle : NativeClockLCA.Index g) (addresses : Array Nat)
    (site : Fin n → Nat) (snap : Snapshot) (q : Queue n ℝ) (result : HeapDonorOccurrence.Initial n ℝ) :
    List (Receipt n) :=
  result.released.filterMap fun x => (q.key.get x).map (classify compare oracle addresses site snap x)

/-- Read the actual candidate of each issued first-batch handle. The dispatch cut
of the donor determines membership; the finer current true-LCA cut determines readiness. -/
theorem first_exact (compare : DecidableLE ℝ) (idx : Index g) {s : Snapshot} {v : Visit g} {prior : Array Face}
    (now : Located 0 prior s v) (target : Fin n → MarkTree.Site g) {q : Queue n ℝ}
    (valid : Invariant q) (cert : Certified q.forest) (P : Nat) (bound : (HandledHeap.liveSet q.forest).card ≤ P)
    (cut : Cut ℝ) (marks : Vector Bool n) (free : ∀ x, marks.get x = false) (x : Fin n) (k : ℝ) (ready : Bool) :
    let batch := HeapDonorOccurrence.start P q (admitted compare cut) marks
    (⟨x,k,ready⟩ : Receipt n) ∈ first compare (NativeClockLCA.prepare g) (directory idx)
        (fun t => ordinal (target t)) s q batch ↔
      q.key.get x=some k ∧ cut.Admits k ∧ (ready=true ↔ (v.reading.cut (target x)).Admits k) := by
  let site := fun t => ordinal (target t)
  let batch := HeapDonorOccurrence.start P q (admitted compare cut) marks
  obtain ⟨_,_,hits⟩ := HeapDonorOccurrence.start_holds valid cert (downward compare cut) P bound marks free
  constructor
  · intro seen
    obtain ⟨y,found,entry⟩ := List.mem_filterMap.mp seen
    cases value : q.key.get y with
    | none => simp [value] at entry
    | some w =>
      have equal : classify compare (NativeClockLCA.prepare g) (directory idx) site s y w = ⟨x,k,ready⟩ := by
        simpa [value] using entry
      obtain rfl : y=x := congrArg Receipt.ticket equal
      obtain rfl : w=k := congrArg Receipt.value equal
      obtain rfl : test compare (NativeClockLCA.prepare g) (directory idx) s (site y) w=ready :=
        congrArg Receipt.ready equal
      obtain ⟨k,old,admit⟩ := (hits y).mp found
      obtain rfl : w=k := Option.some.inj (value.symm.trans old)
      exact ⟨value,(NativePassiveDeltas.admitted_iff compare cut w).mp admit,test_exact compare idx now _ _⟩
  · rintro ⟨key,admit,should⟩
    have seen := (hits x).mpr ⟨k,key,(NativePassiveDeltas.admitted_iff compare cut k).mpr admit⟩
    have flag := Bool.eq_iff_iff.mpr ((test_exact compare idx now (target x) k).trans should.symm)
    apply List.mem_filterMap.mpr
    refine ⟨x,seen,?_⟩
    simp [key,classify,flag]

def later (compare : DecidableLE ℝ) (oracle : NativeClockLCA.Index g) (addresses : Array Nat)
    (site : Fin n → Nat) (snap : Snapshot) (result : HeapDonorOccurrence.Update n ℝ) : Option (Receipt n) :=
  result.moved.map fun (x,k) => classify compare oracle addresses site snap x k

/-- A later decrease is classified at its own native callback, even if the same
fixed donor occurrence was initially swept at a different native callback. -/
theorem later_exact (compare : DecidableLE ℝ) (idx : Index g) {s : Snapshot} {v : Visit g} {prior : Array Face}
    (now : Located 0 prior s v) (target : Fin n → MarkTree.Site g) (update : HeapDonorOccurrence.Update n ℝ)
    (x : Fin n) (k : ℝ) (ready : Bool) :
    later compare (NativeClockLCA.prepare g) (directory idx) (fun t => ordinal (target t)) s update =
        some (⟨x,k,ready⟩ : Receipt n) ↔
      update.moved=some (x,k) ∧ (ready=true ↔ (v.reading.cut (target x)).Admits k) := by
  cases moved : update.moved with
  | none => simp [later,moved]
  | some pair =>
    obtain ⟨t,w⟩ := pair
    constructor
    · intro issued
      have same : classify compare (NativeClockLCA.prepare g) (directory idx)
          (fun t => ordinal (target t)) s t w = ⟨x,k,ready⟩ := by simpa [later,moved] using issued
      obtain rfl : t=x := congrArg Receipt.ticket same
      obtain rfl : w=k := congrArg Receipt.value same
      obtain rfl : test compare (NativeClockLCA.prepare g) (directory idx) s (ordinal (target t)) w = ready :=
        congrArg Receipt.ready same
      exact ⟨rfl,test_exact compare idx now _ _⟩
    · rintro ⟨eq,should⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
      have flag := Bool.eq_iff_iff.mpr ((test_exact compare idx now (target t) w).trans should.symm)
      simp [later,moved,classify,flag]

end UndirectedSSSP.NativeReceiptDispatch
