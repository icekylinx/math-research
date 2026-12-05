import NativeOrdinaryWorldSweep
import NativeCappedWaitingScan
import NativeOrdinaryDistributedHistory

/-! All probes, writer deposits, and callbacks of the distributed agenda
can only decrease the exterior split-bank keys. This holds for each piece,
including while a different packet is executing. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryWorldEffects
open scoped NNReal
open NativeOrdinaryWorldSweep (Driver Acc hot scan sweep)
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (Packet rows)
open NativeOrdinaryDistributedSweep (Shared Cache Memo)
open NativeOrdinaryDistributedAgenda (Runtime entry registered plans offsets)
open NativeCappedWaitingScan (Drop)
set_option quotPrecheck false
set_option maxHeartbeats 600000
variable {A S M : Type} {h k : Nat} (d : Driver A S M h k) (rel : S → S → Prop)
variable (unchanged : ∀s,rel s s) (compose : ∀{a b c},rel a b → rel b c → rel a c)
variable (probe : ∀r tags s,rel s (d.probe r tags s).1)
variable (visit : ∀i mem s,rel s (d.visit i mem s).1)
include visit in
private theorem hot_ (i : Fin (k+1)) (m : M) (s : Acc S M h k) : rel s.state (hot d i m s).state :=
  visit i m s.state

include unchanged compose probe visit in
theorem scan_ (fuel : Nat) (r : NativeColdIntervals.Range h) (s : Acc S M h k) :
    rel s.state (scan d fuel r s).state := by
  induction fuel generalizing r s with
  | zero => exact unchanged _
  | succ fuel ih =>
    let found := d.probe r s.opened s.state
    let next := {s with state:=found.1,opened:=found.2.1,probes:=s.probes+1}
    have first : rel s.state next.state := probe _ _ _
    cases answer : found.2.2 with
    | none =>
      simp only [scan,show (d.probe r s.opened s.state).2.2=none from answer]
      exact first
    | some p =>
      let c := d.child.bounds.get p.index
      let opened := {next with starts:=s.starts+1}
      let left := if before : r.first.val<c.first.val then scan d fuel (NativeColdIntervals.left r c before) opened else opened
      have earlier : rel opened.state left.state := by unfold left;split <;> first | apply ih | apply unchanged
      let middle := hot d p.index (d.start p) left
      have called : rel s.state middle.state := compose first (compose earlier (hot_ d rel visit _ _ left))
      simp only [scan,show (d.probe r s.opened s.state).2.2=some p from answer]
      change rel s.state (if later : c.last.val<r.last.val then scan d fuel (NativeColdIntervals.right r c later) middle else middle).state
      split
      · exact compose called (ih _ middle)
      · exact called

include unchanged compose probe visit in
theorem swept (xs : List (NativeColdOrder.Item M h k)) (s : Acc S M h k) :
    rel s.state (sweep d xs s).state := by
  induction xs generalizing s with
  | nil => exact unchanged _
  | cons x xs ih =>
    cases x with
    | cold r => exact compose (scan_ d rel unchanged compose probe visit _ r s) (ih _)
    | hot i m => exact compose (hot_ d rel visit i m s) (ih _)

variable {n m b : Nat} (P : Input n m b)
def Drops (before after : NativeOrdinaryWorldBanks.Banks P) := ∀a,Drop (before.read a) (after.read a)

theorem write (old : NativeOrdinaryWorldBanks.Banks P) (a : NativeBranchPieces.Piece P)
    (value : NativeOrdinaryWorldBanks.Physical P a) (drop : Drop (old.read a) value) : Drops P old (old.write a value) := by
  intro k
  by_cases same : a=k
  · subst k;rw [NativeOrdinaryWorldBanks.written];exact drop
  · rw [NativeOrdinaryWorldBanks.other _ _ _ _ same];exact Drop.id _

theorem mail (o : NativeOrdinaryMailbox.Deposit P) (old : NativeOrdinaryWorldBanks.Banks P) : Drops P old (NativeOrdinaryWorldBanks.offer P o old) := by
  let i := NativeBranchPieces.piece P o.head
  let st := old.read i
  let ptr := NativeBranchPieceAccess.handles P i
  have local_ : Drop st (NativeOrdinaryService.offer ptr st ⟨o.head,o.price,0⟩) := by
    let body := st.store.machine.body
    let updated := PhysicalBusiness.put body.physical o.head .direct o.price
    let warm := {st.store with machine:={st.store.machine with body:={body with physical:=updated}}}
    let msg : WindowExhaustion.Offer (Fin n) := ⟨o.head,(o.price:ℝ),0⟩
    have original := NativeColdOffers.machine ptr warm msg
    have facts := NativeCappedOfferBook.delivered warm.machine [msg]
    exact ⟨fun x => (congrArg (fun z => z.key x) original).le.trans (facts.2.1 x), (congrArg (·.reached) original).trans facts.1⟩
  intro a
  by_cases same : i=a
  · subst a;rw [NativeOrdinaryWorldBanks.decreased];exact local_
  · rw [NativeOrdinaryWorldBanks.apart _ _ _ _ same];exact Drop.id _

theorem deposits (xs : List (NativeOrdinaryMailbox.Deposit P)) (old : NativeOrdinaryWorldBanks.Banks P) :
    Drops P old (xs.foldl (fun banks d => NativeOrdinaryWorldBanks.offer P d banks) old) := by
  induction xs generalizing old with
  | nil => exact fun _ => Drop.id _
  | cons o xs ih => exact fun a => (mail P o old a).then (ih _ a)

variable (r : Packet P) (saved : r∈rows P)
local notation "plan" => NativeBranchPieceScan.compile P r saved
local notation "driver" => NativeOrdinaryDistributedSweep.driver P r saved
local notation "task" => NativeOrdinaryDistributedSweep.compile P r saved

theorem probed (j : Nat) (range : NativeColdIntervals.Range (NativeBranchPieceAccess.height P r.1))
    (tags : Vector Bool (r.2.tail.length+1)) (st : Shared P) :
    Drops P st.banks (((driver j).probe range tags st).1.banks) := by
  let f := NativeOrdinaryExteriorHistory.frame P r saved j
  let out := NativeColdForce.step (plan).slots #[] (plan).gaps (plan).child f range tags (st.banks.read r.1)
  have drops := NativeCappedKeyDrops.step (plan).slots (plan).gaps (plan).child f #[] range tags (st.banks.read r.1)
  exact write P st.banks r.1 out.physical ⟨drops.keys,drops.reached⟩

theorem tick (j : Nat) (cache : Cache P r saved) (s : Shared P) :
    Drops P s.banks (((task).tick j cache s).2.banks) := by
  let d := driver j
  let rel := fun (u v : Shared P) => Drops P u.banks v.banks
  have checked (range : NativeColdIntervals.Range (NativeBranchPieceAccess.height P r.1)) (tags : Vector Bool (r.2.tail.length+1)) (st : Shared P) : rel st (d.probe range tags st).1 :=
    probed P r saved j range tags st
  have called (i : Fin (r.2.tail.length+1)) (mem : Memo P r saved) (st : Shared P) : rel st (d.visit i mem st).1 := deposits P _ _
  let stop := sweep d cache.items ⟨s,cache.opened,[],0,0,0,0⟩
  have all : rel s stop.state := swept d rel (fun _ a => Drop.id _) (fun u v a => (u a).then (v a)) checked called cache.items ⟨s,cache.opened,[],0,0,0,0⟩
  have admin := write P stop.state.banks r.1
    (NativeColdProgram.fee (stop.state.banks.read r.1) (1+cache.items.length+stop.served+stop.reverse.reverse.length))
    (⟨fun _ => le_rfl,rfl⟩)
  exact fun a => (all a).then (admin a)

local notation "A" => Fin (NativeBranchAgenda.rows (NativeBranchCalendarGeometry.ofInput P)).length
local notation "I" => Fin (rows P).length
local notation "visit_" => NativeOrdinaryDistributedAgenda.visit P (plans P) (offsets P)

theorem ticket (a : A) (slot : Nat) (state : Runtime P) :
    Drops P state.shared.banks (visit_ a slot state).shared.banks := by
  unfold NativeOrdinaryDistributedAgenda.visit
  split
  · rename_i ok
    let k : I := ⟨slot,ok⟩
    have compiled : (plans P).read k=NativeOrdinaryDistributedSweep.compile P (entry P k) (registered P k) := NativeOrdinaryWorldBanks.prepared _ k
    dsimp only
    rw [compiled]
    exact tick P (entry P k) (registered P k) _ _ _
  · exact fun _ => Drop.id _

theorem prefix_ (xs : List (A×Nat)) (start : Runtime P) :
    Drops P start.shared.banks (xs.foldl (fun st z => visit_ z.1 z.2 st) start).shared.banks := by
  induction xs generalizing start with
  | nil => exact fun _ => Drop.id _
  | cons a xs ih => exact fun i => (ticket P a.1 a.2 start i).then (ih (visit_ a.1 a.2 start) i)

theorem reached (seen : List (A×Nat)) (piece : NativeBranchPieces.Piece P) (x : Fin n) :
    let physical := (NativeOrdinaryDistributedHistory.execute P seen).shared.banks.read piece
    physical.store.machine.reached x=0 ∧ physical.store.machine.key x≤NativeSmallBranchMetrics.length P x := by
  let initial := NativeOrdinaryDistributedAgenda.initial P (plans P)
  have old := deposits P (NativeOrdinaryZeroIngress.deposits P) (NativeOrdinaryWorldBanks.initial P) piece
  have all := old.then (prefix_ P seen initial piece)
  have tags : ((NativeOrdinaryWorldBanks.initial P).read piece).store.machine.reached x=0 := by
    rw [NativeOrdinaryWorldBanks.machine];simp only [NativeOrdinaryWorldBanks.mounted,NativeOrdinaryWorldBanks.prepared];rfl
  have bound : ((NativeOrdinaryWorldBanks.initial P).read piece).store.machine.key x=(NativeSmallBranchMetrics.length P x:ℝ) := by
    rw [NativeOrdinaryWorldBanks.machine];simp only [NativeOrdinaryWorldBanks.mounted,NativeOrdinaryWorldBanks.prepared];rfl
  exact ⟨(congrFun all.reached x).trans tags,(all.keys x).trans_eq bound⟩

end UndirectedSSSP.NativeOrdinaryWorldEffects
