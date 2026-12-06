import NativeSoftBodyGrowingInput
import NativeSoftBodyExpiryGate

/-! Feed one real body inbox to its physical master and suspended donor bank.
The physical closure runs once after the fold, with every terminal vote already
present in its retained inbox. Unplaced inputs are returned with their price. -/

noncomputable section
namespace UndirectedSSSP.NativeSoftBodyGrowingHook
open scoped NNReal
open NativeSoftBodyGrowingInput (State Held)
open NativeSoftBodyFusedOccurrence (At)
open NativeSoftBodyFusedRoster (Directory)
open NativeSoftBodyFrontierTransaction (Valid Carry Scope Detailed)
open NativeDonorBank (set read_set)
open IndexedPassiveRetirement (Addressing TicketOrder Storage)
open ClosedPhysicalRoot (Book Ports)
open NativeCuts (Cut)
open OriginalOutput (Graph)
open PhysicalBusiness (GraphRows)

variable {T A V I : Type} [DecidableEq T] {g : MarkTree.Tree ℝ} {v : NativeVirtualTree.View g}
variable {p : NativeWarmPaths.Spine v.tree} {physical : NativeColdGeometry.View A none g}
variable (addr : Addressing T n) (body : Fin n→Option (Fin b)) (home : Fin n→Nat) (degree : T→Nat)
variable (compare : DecidableLE ℝ) (src : NativeSoftBodyEulerQueries.Index) (owners : Array Nat)
    (headers : NativeSoftBodyWarmProgram.Page room) (dir : Directory n p.width) (cursor : WarmCursor.Cursor)

def Ready (book : Book A T) (s : State n m b) :=
  Held s.bank ∧ Valid addr body home degree book s.bank.shared.carry

theorem one (at_ : At v p physical) (book : Book A T) (s : State n p.width b)
    (ok : Ready addr body home degree book s) (x : Fin n) (z : ℝ) :
    Ready addr body home degree book
      (NativeSoftBodyGrowingInput.offer body compare src owners headers dir cursor at_ s x z).state := by
  let bank := {s.bank with work:=s.bank.work+2}
  let w := {s with bank:=bank}
  cases chosen : (s.bank.shared.owners.position.get x).orElse (fun _ => dir.membership.get x) with
  | none =>
    simpa only [NativeSoftBodyGrowingInput.offer,chosen,Ready,Held] using ok
  | some i =>
    cases entry : s.bank.active.get i with
    | none =>
      let has := (s.bank.shared.owners.position.get x).isSome
      have holds := NativeSoftBodyGrowingInput.resting_held owners headers dir cursor w ok.1 i entry x z has
      have same := NativeSoftBodyGrowingInput.resting_carry owners headers dir cursor w i x z has
      simp only [NativeSoftBodyGrowingInput.offer,chosen,entry]
      exact ⟨holds,same.symm ▸ ok.2⟩
    | some active =>
      let test := NativeSoftBodyGrowingAt.frame owners at_
      let out := NativeSoftBodyGrowingDelivery.offer body bank.shared active.target i active.local_ x z
        compare src dir.donor.slots test
      let new_ : NativeSoftBodyGrowingAt.Session n := ⟨active.target,out.1⟩
      have after_ := NativeSoftBodyGrowingTransaction.offered addr body home degree book
        bank.shared ok.2 (bank.base.get i) active.local_ (ok.1 i active entry) active.target i x z compare src dir.donor.slots test
      simp only [NativeSoftBodyGrowingInput.offer,chosen,entry]
      refine ⟨?_,after_.2⟩
      intro j busy seen
      change (set bank.active i (some new_)).get j=some busy at seen
      rw [read_set] at seen
      by_cases same : j=i
      · subst j
        have eq : new_=busy := Option.some.inj (by simpa using seen)
        subst busy
        exact after_.1
      · exact ok.1 j busy (by simpa only [ite_eq_right same] using seen)

structure Batch (n m b : Nat) where
  state : State n m b
  unplaced : List (Fin n × ℝ)
  rawReads : Nat

variable (ports : Ports A T)
def feed (at_ : At v p physical) (raw : Storage n ℝ≥0) (s : State n p.width b) :
    List (Fin n) → Batch n p.width b
  | [] => ⟨s,[],0⟩
  | x::xs =>
    match raw.raw.get x with
    | none =>
      let next := feed at_ raw s xs
      {next with rawReads:=next.rawReads+1}
    | some price =>
      let out := NativeSoftBodyGrowingInput.offer body compare src owners headers dir cursor at_ s x
        (ports.adjust (addr.decode x) price)
      let next := feed at_ raw out.state xs
      ⟨next.state,out.unplaced.toList++next.unplaced,next.rawReads+1⟩

theorem fed (at_ : At v p physical) (raw : Storage n ℝ≥0) (book : Book A T) (s : State n p.width b)
    (ok : Ready addr body home degree book s) (xs : List (Fin n)) :
    let out := feed addr body compare src owners headers dir cursor ports at_ raw s xs
    Ready addr body home degree book out.state ∧ out.rawReads=xs.length ∧
      out.unplaced.length≤xs.length := by
  induction xs generalizing s with
  | nil => exact ⟨ok,rfl,le_rfl⟩
  | cons x xs ih =>
    cases stored : raw.raw.get x with
    | none =>
      obtain ⟨good,reads,size⟩ := ih s ok
      exact ⟨by simpa only [feed,stored] using good,by simpa only [feed,stored,List.length_cons,reads],
        by simpa only [feed,stored,List.length_cons] using Nat.le_succ_of_le size⟩
    | some z =>
      let edit := NativeSoftBodyGrowingInput.offer body compare src owners headers dir cursor at_ s x (ports.adjust (addr.decode x) z)
      obtain ⟨good,reads,size⟩ := ih edit.state (one addr body home degree compare src owners headers dir cursor at_ book s ok x _)
      have short : edit.unplaced.toList.length≤1 := by cases edit.unplaced <;> first | exact (by decide : 0≤1) | exact (by decide : 1≤1)
      simp only [feed,stored]
      refine ⟨good,?_,?_⟩
      · exact congrArg (·+1) reads
      · change (edit.unplaced.toList++_).length≤xs.length+1
        rw [List.length_append]
        change edit.unplaced.toList.length+(feed addr body compare src owners headers dir cursor ports at_ raw edit.state xs).unplaced.length≤xs.length+1
        omega

variable {G : Graph V ℝ≥0 I} {pt : T→V} {rows : GraphRows G pt}
variable (dispatch : IndexedNativeCalendar.Dispatch ports rows ra rr)

def run (at_ : At v p physical) (s : State n p.width b) (order : TicketOrder T)
    (q : NativeSoftBodyReadyHeap.Heap order) (which : Fin b) (cuts : A→Cut ℝ)
    (handle : A) (key : ℝ) (book : Book A T) :=
  let c := s.bank.shared.carry
  let inputs := feed addr body compare src owners headers dir cursor ports at_ c.storage s (c.inbox.pending.get which)
  let tx := NativeSoftBodyFrontierTransaction.transactFor addr body home dispatch order q (some which) (some which)
    cuts handle key book inputs.state.bank.shared.carry
  let bank := inputs.state.bank
  let next := {inputs.state with bank:={bank with shared:={bank.shared with carry:=tx.carry}}}
  (next,inputs.unplaced,inputs.rawReads,tx)

theorem checked (at_ : At v p physical) (s : State n p.width b) (order : TicketOrder T)
    (q : NativeSoftBodyReadyHeap.Heap order) (empty : NativeSoftBodyHeapClosure.Empty order q)
    (which : Fin b) (scope : Scope addr body order (some which)) (cuts : A→Cut ℝ)
    (handle : A) (key : ℝ) (book : Book A T) (ok : Ready addr body home degree book s)
    (widths : ∀t,degree t=(rows.internal t).length) (ordered : order.entries.toList=rows.tickets)
    (narrow : ∀t,(order.positions t).length≤1) (mono : ∀t,Monotone (ports.adjust t))
    (rooted : ∀t,home (addr.slot t)≤ports.ticketRoot t) :
    let out := run addr body home compare src owners headers dir cursor ports dispatch at_ s order q which cuts handle key book
    let tx := out.2.2.2
    (tx.book,tx.offers)=ClosedPhysicalRoot.work ports rows cuts handle key book ∧
      Ready addr body home degree tx.book out.1 ∧ out.2.2.1=(s.bank.shared.carry.inbox.pending.get which).length := by
  let c := s.bank.shared.carry
  let inputs := feed addr body compare src owners headers dir cursor ports at_ c.storage s (c.inbox.pending.get which)
  obtain ⟨ready,reads,_⟩ := fed addr body home degree compare src owners headers dir cursor ports at_ c.storage book s ok (c.inbox.pending.get which)
  let before := inputs.state.bank.shared.carry
  have coverage := NativeSoftBodyFrontierTransaction.frontier addr body home degree before ready.2 order (some which) scope cuts
    (ClosedPhysicalRoot.event ports handle key book.next) rooted
  have checked := NativeSoftBodyFrontierTransaction.onFrontierFor addr body home degree dispatch widths order q empty
    ordered (some which) (some which) narrow mono cuts handle key book before ready.2 coverage
  exact ⟨checked.1,⟨ready.1,checked.2⟩,reads⟩

end UndirectedSSSP.NativeSoftBodyGrowingHook
