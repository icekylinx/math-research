import NativeSoftBodyOwnerOffers
import NativeSoftBodyLocalTemplates
import NativeSoftBodyChildStack
import NativeSoftBodyChildFinish

/-! The donor bank is indexed by the size of its body's dated row. The raw
store and physical inbox stay global. A native release first reaches a
coalesced local mailbox, then its inverse row posts the same actual ticket
to the global transaction. Unmapped and declined prices remain priced. -/

noncomputable section
namespace UndirectedSSSP.NativeSoftBodyLocalBank
open scoped NNReal
open NativeSoftBodyLocalTemplates (Body)
open NativeSoftBodyLocalNumbers (Index)
open NativeSoftBodyFrontierTransaction (Carry)
open NativeSoftBodyGrowingCallback (Resident)
open NativeSoftBodyGrowingInput (State)
open NativeSoftBodyFusedOccurrence (At)
open IndexedPassiveRetirement (Storage Addressing)
open MarkTree (Site)

def mailbox (keys : Vector (Fin n) k) (raw : Storage n ℝ≥0) : Carry k 1 :=
  let snap : Storage k ℝ≥0 := ⟨keys.map raw.raw.get,keys.map raw.done.get⟩
  ⟨⟨snap,NativeSoftBodyPending.empty k 1,0,0⟩,NativeSoftBodySplitWake.blank k 1,
    0,0,0,0,0,0,0,0,0,NativeSoftBodyWarmArchive.empty,0⟩

def one (_ : Fin k) : Option (Fin 1) := some 0

def start (row : Body n g) (depths : List Nat) (actual : Storage n ℝ≥0) :
    Resident row.global.size row.plan.spine.width 1 :=
  let t := row.plan
  let bank := NativeSoftBodyGrowingAt.start t.view.tree t.tickets.get t.base t.spine.width
    (mailbox row.global.toVector actual)
  ⟨⟨bank,HandledHeap.blank t.spine.width ℝ,0⟩,WarmCursor.prepare t.spine.width depths,[],0,0,0,0⟩

def position (keys : Array (Fin n)) (idx : Index n) (x : Fin n) : Option (Fin keys.size) :=
  let i := idx.ordinal.get x
  if h : i<keys.size then
    if keys[i]=x then some ⟨i,h⟩ else none
  else none

theorem back (keys : Array (Fin n)) (idx : Index n) (x : Fin n) (i : Fin keys.size)
    (hit : position keys idx x=some i) : keys[i.val]=x := by
  unfold position at hit
  dsimp only at hit
  split at hit
  · split at hit
    · rename_i eq
      cases hit
      exact eq
    · contradiction
  · contradiction

structure Batch (n k m : Nat) where
  state : State k m 1
  residual : List (Fin n × ℝ)
  reads : Nat

variable {A T : Type} {g : MarkTree.Tree ℝ} {physical : NativeColdGeometry.View A none g}
variable (compare : DecidableLE ℝ) (src : NativeSoftBodyEulerQueries.Index)
variable (owners : Array Nat) (headers : NativeSoftBodyWarmProgram.Page room)
variable (row : Body n g) (idx : Index n) (addr : Addressing T n) (ports : ClosedPhysicalRoot.Ports A T)
variable (p : At row.plan.view row.plan.spine physical)

def feed (cur : WarmCursor.Cursor) (raw : Storage n ℝ≥0) (s : State row.global.size row.plan.spine.width 1) :
    List (Fin n) → Batch n row.global.size row.plan.spine.width
  | [] => ⟨s,[],0⟩
  | x::tail =>
    match raw.raw.get x with
    | none =>
      let out := feed cur raw s tail
      {out with reads:=out.reads+1}
    | some v =>
      let z := ports.adjust (addr.decode x) v
      match position row.global idx x with
      | none =>
        let out := feed cur raw s tail
        {out with residual:=(x,z)::out.residual,reads:=out.reads+1}
      | some k =>
        let one_ := NativeSoftBodyOwnerOffers.offer one compare src owners headers row.plan.directory cur p s k z
        let after_ := feed cur raw one_.state tail
        let left := one_.unplaced.map (fun item => (row.global[item.1.val],item.2))
        ⟨after_.state,left.toList++after_.residual,after_.reads+1⟩

theorem inspected (cur : WarmCursor.Cursor) (raw : Storage n ℝ≥0) (s : State row.global.size row.plan.spine.width 1)
    (xs : List (Fin n)) :
    (feed compare src owners headers row idx addr ports p cur raw s xs).reads=xs.length := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    cases rawAt : raw.raw.get x with
    | none => simpa only [feed,rawAt,List.length_cons,ih]
    | some v => cases key : position row.global idx x <;> simp only [feed,rawAt,key,ih,List.length_cons]

def drain (keys : Vector (Fin n) k) (owner : Fin n→Option (Fin b)) (s : State k m 1) (raw : Carry n b) :=
  let old := s.bank.shared.carry
  let taken := NativeSoftBodyPending.take old.inbox 0
  let next := taken.1.foldl (fun c x => NativeSoftBodyGrowingDelivery.note owner c (keys.get x)) raw
  let mailbox := {old with inbox:=taken.2,drained:=old.drained+taken.1.length}
  ({s with bank:={s.bank with shared:={s.bank.shared with carry:=mailbox}}},next,taken.1.length)

theorem delivered (keys : Vector (Fin n) k) (owner : Fin n→Option (Fin b)) (s : State k m 1) (raw : Carry n b)
    (P : Carry n b→Prop) (add : ∀c,P c→∀x,P (NativeSoftBodyGrowingDelivery.note owner c x)) (ok : P raw) :
    let out := drain keys owner s raw
    P out.2.1 ∧ out.2.1.arrivals=raw.arrivals+out.2.2 ∧ out.2.2=(s.bank.shared.carry.inbox.pending.get 0).length := by
  let post := fun c x => NativeSoftBodyGrowingDelivery.note owner c (keys.get x)
  have all (xs : List (Fin k)) (st : Carry n b) (h : P st) :
      P (xs.foldl post st) ∧ (xs.foldl post st).arrivals=st.arrivals+xs.length := by
    induction xs generalizing st with
    | nil => exact ⟨h,rfl⟩
    | cons x xs ih =>
      have got := ih (post st x) (add _ h _)
      refine ⟨got.1,?_⟩
      change (xs.foldl post (post st x)).arrivals=st.arrivals+(xs.length+1)
      rw [got.2]
      change st.arrivals+1+xs.length=st.arrivals+(xs.length+1)
      omega
  have sent := all (s.bank.shared.carry.inbox.pending.get 0) raw ok
  exact ⟨sent.1,sent.2,rfl⟩

end UndirectedSSSP.NativeSoftBodyLocalBank
