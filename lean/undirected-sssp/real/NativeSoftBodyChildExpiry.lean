import NativeSoftBodyChildPrune
import NativeSoftBodyHomeCrossings
import NativeSoftBodyGrowingSupply
import NativeSoftBodyChildPotential

/-! A physical close consumes the pending prices of its own child occurrence
once. The retained transaction rechecks each forwarded key against its true
current cut. Both untouched donor sessions and queues of siblings stay in place. -/

noncomputable section
namespace UndirectedSSSP.NativeSoftBodyChildExpiry
open NativeSoftBodyGrowingInput (State Held)
open NativeSoftBodyGrowingAt (Bank)
open NativeSoftBodyGrowingDelivery (Shared note)
open NativeSoftBodyFusedRoster (Directory)
open NativeSoftBodyGrowingService (Good)
open NativeSoftBodyFrontierTransaction (Carry)
open NativeDonorBank (read_set)
open IndexedPassiveRetirement (Addressing)
open ClosedPhysicalRoot (Book)
variable (owner : Fin n→Option (Fin b))

def stopTicket (s : Shared n m b) (id : Nat) (x : Fin n) : Shared n m b :=
  let r := s.owners.routes.get x
  if r.ready || r.owner != id then s else
    let route := {r with ready:=true,history:=NativeOwnerLedger.Stop.ready id::r.history}
    let bank := {s.owners with routes:=NativeDonorBank.set s.owners.routes x route,
      position:=NativeDonorBank.set s.owners.position x none}
    {s with owners:=bank,carry:=note owner s.carry x}

def sweep (s : Shared n m b) (id : Nat) (xs : List (NativeSoftBodyChildInbox.Item n)) :=
  xs.foldl (fun w item=>stopTicket owner w id item.ticket) s

theorem stable (s : Shared n m b) (id : Nat) (x : Fin n)
    (stale : (s.owners.routes.get x).ready=true ∨ (s.owners.routes.get x).owner≠id) : stopTicket owner s id x=s := by
  rcases stale with ready | away
  · simp [stopTicket,ready]
  · simp [stopTicket,away]

theorem terminal (s : Shared n m b) (id : Nat) (x : Fin n) (live : (s.owners.routes.get x).ready=false)
    (owned : (s.owners.routes.get x).owner=id) :
    let out := stopTicket owner s id x
    (out.owners.routes.get x).ready=true ∧ out.owners.position.get x=none ∧ out.carry=note owner s.carry x ∧
      stopTicket owner out id x=out := by
  have ready : ((stopTicket owner s id x).owners.routes.get x).ready=true := by
    simp [stopTicket,live,owned,read_set]
  exact ⟨ready,by simp [stopTicket,live,owned,read_set],by simp [stopTicket,live,owned],stable owner _ id x (.inl ready)⟩

theorem kept (s : Shared n m b) (id : Nat) (xs : List (NativeSoftBodyChildInbox.Item n)) :
    (sweep owner s id xs).children=s.children := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    apply (ih (stopTicket owner s id x.ticket)).trans
    unfold stopTicket
    dsimp only
    split <;> rfl

def flush (s : Shared n m b) (id : Nat) : Shared n m b :=
  let out := NativeSoftBodyChildInbox.take s.children id
  let sent := sweep owner s id out.1
  {sent with children:=out.2,checks:=s.checks+out.1.length}

theorem flushed (P : Carry n b→Prop) (add : ∀s,P s→∀x,P (note owner s x)) (s : Shared n m b) (id : Nat) (ok : P s.carry) :
    P (flush owner s id).carry := by
  have one (w : Shared n m b) (x : Fin n) (h : P w.carry) : P (stopTicket owner w id x).carry := by
    unfold stopTicket
    dsimp only
    split
    · exact h
    · exact add _ h _
  have fold (xs : List (NativeSoftBodyChildInbox.Item n)) (w : Shared n m b) (init : P w.carry) :
      P (sweep owner w id xs).carry := by
    induction xs generalizing w with
    | nil => exact init
    | cons x xs ih => exact ih _ (one w x.ticket init)
  exact fold _ s ok

theorem empty_after (s : Shared n m b) (id : Nat) (xs : List (NativeSoftBodyChildInbox.Item n)) (found : s.children.queues[id]?=some xs) :
    let out := flush owner s id
    (NativeSoftBodyChildInbox.take out.children id).1=[] ∧ out.checks=s.checks+xs.length ∧
      ∀j,j≠id→out.children.queues[j]?=s.children.queues[j]? := by
  have done_ := NativeSoftBodyChildInbox.consumed s.children id xs found
  exact ⟨done_.2.1,congrArg (fun ys : List (NativeSoftBodyChildInbox.Item n)=>s.checks+ys.length) done_.1,done_.2.2.2⟩

def deep (s : Shared n m b) (id : Nat) : Shared n m b :=
  let gone := NativeSoftBodyChildPrune.prune s.children.rack id
  let start := {s with children:={s.children with rack:=gone.rack}}
  gone.owners.foldl (flush owner) start

theorem deep_carry (P : Carry n b→Prop) (add : ∀s,P s→∀x,P (note owner s x)) (s : Shared n m b) (id : Nat)
    (ok : P s.carry) : P (deep owner s id).carry := by
  have all (ids : List Nat) (start : Shared n m b) (ready : P start.carry) :
      P (ids.foldl (flush owner) start).carry := by
    induction ids generalizing start with
    | nil => exact ready
    | cons j js ih => exact ih _ (flushed owner P add start j ready)
  exact all _ _ ok

def stage (s : State n m b) (i : Fin m) : State n m b :=
  match s.bank.active.get i with
  | none => s
  | some held => {s with bank:={s.bank with shared:=deep owner s.bank.shared held.target.child}}

structure Context (owner : Fin n→Option (Fin b)) where
  accept : Carry n b→Prop
  note_ : ∀s,accept s→∀x,accept (note owner s x)

variable (owners : Array Nat) (page : NativeSoftBodyWarmProgram.Page room) (dir : Directory n m) (cursor : WarmCursor.Cursor)
variable {A T : Type} [DecidableEq T] (addr : Addressing T n) (home : Fin n→Nat) (degree : T→Nat) (book : Book A T)
variable (extra : Context owner)

private theorem staged (s : State n m b) (i : Fin m) (ready : Good addr owner home degree book s.bank)
    (ok : extra.accept s.bank.shared.carry) :
    Good addr owner home degree book (stage owner s i).bank ∧ extra.accept (stage owner s i).bank.shared.carry := by
  cases held : s.bank.active.get i with
  | none => simpa only [stage,held] using And.intro ready ok
  | some a =>
    simp only [stage,held]
    refine ⟨⟨ready.locals,ready.held,?_⟩,deep_carry owner extra.accept extra.note_ _ _ ok⟩
    exact deep_carry owner (NativeSoftBodyFrontierTransaction.Valid addr owner home degree book)
      (NativeSoftBodyGrowingDelivery.noted owner addr home degree book) _ _ ready.carry

def close (s : State n m b) (i : Fin m) :=
  NativeSoftBodyGrowingRestore.closeOne owners page dir cursor (stage owner s i) i

def closeList (s : State n m b) (xs : List (Fin m)) := xs.foldl (close owner owners page dir cursor) s

theorem closed (s : State n m b) (xs : List (Fin m)) (ready : Good addr owner home degree book s.bank)
    (ok : extra.accept s.bank.shared.carry) :
    let out := closeList owner owners page dir cursor s xs
    Good addr owner home degree book out.bank ∧ extra.accept out.bank.shared.carry := by
  induction xs generalizing s with
  | nil => exact ⟨ready,ok⟩
  | cons i xs ih =>
    let staged_ := stage owner s i
    have have_ := staged owner addr home degree book extra s i ready ok
    let next := close owner owners page dir cursor s i
    have done_ := NativeSoftBodyGrowingService.closed addr owner home degree owners page cursor book staged_ dir i have_.1
    have keep : extra.accept next.bank.shared.carry := by
      change extra.accept (NativeSoftBodyGrowingRestore.closeOne owners page dir cursor staged_ i).bank.shared.carry
      rw [(NativeSoftBodyGrowingRestore.closed owners page dir cursor staged_ i).2.1]
      exact have_.2
    exact ih next done_ keep

def cross (enter : Bool) (s : State n m b) (depth : Nat) : State n m b :=
  match NativeSoftBodyCursorInstall.group m depth with
  | none => {s with bank:={s.bank with work:=s.bank.work+1}}
  | some i =>
    let supply := if enter then s else stage owner s i
    NativeSoftBodyGrowingCrossings.change owners page dir cursor enter i supply

def visit (v : WarmCursor.Step) (s : State n m b) :=
  let cold := v.visit.leaving.foldl (cross owner owners page dir v.cursor false) s
  v.visit.entering.foldl (cross owner owners page dir v.cursor true) cold

theorem crossed (enter : Bool) (s : State n m b) (xs : List Nat) (ready : Good addr owner home degree book s.bank)
    (ok : extra.accept s.bank.shared.carry) :
    let out := xs.foldl (cross owner owners page dir cursor enter) s
    Good addr owner home degree book out.bank ∧ extra.accept out.bank.shared.carry := by
  induction xs generalizing s with
  | nil => exact ⟨ready,ok⟩
  | cons x xs ih =>
    apply ih (cross owner owners page dir cursor enter s x)
    · cases slot : NativeSoftBodyCursorInstall.group m x with
      | none => exact (by simpa only [cross,slot] using (show Good addr owner home degree book
          {s.bank with work:=s.bank.work+1} from ⟨ready.locals,ready.held,ready.carry⟩))
      | some i =>
        have keep := staged owner addr home degree book extra s i ready ok
        simp only [cross,slot]
        apply NativeSoftBodyGrowingCrossings.changed owners page dir cursor addr owner home degree book
        cases enter <;> first | exact ready | exact keep.1
    · cases slot : NativeSoftBodyCursorInstall.group m x with
      | none => simpa only [cross,slot] using ok
      | some i =>
        simp only [cross,slot]
        rw [NativeSoftBodyHomeCrossings.changed]
        cases enter <;> first | exact ok | exact (staged owner addr home degree book extra s i ready ok).2

theorem visited (v : WarmCursor.Step) (s : State n m b) (ready : Good addr owner home degree book s.bank)
    (ok : extra.accept s.bank.shared.carry) :
    let out := visit owner owners page dir v s
    Good addr owner home degree book out.bank ∧ extra.accept out.bank.shared.carry := by
  have cold := crossed owner owners page dir v.cursor addr home degree book extra false s v.visit.leaving ready ok
  exact crossed owner owners page dir v.cursor addr home degree book extra true _ v.visit.entering cold.1 cold.2

end UndirectedSSSP.NativeSoftBodyChildExpiry
