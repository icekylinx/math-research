import NativeOrdinaryFinalProbe
import NativeOrdinaryColdMiss
import NativeOrdinaryWorldVacancy
import NativeOrdinaryDistributedWaiting

/-! At the last real ticket, every atom of the packet has been opened.
An alleged residual cold interval would have a named, unopened first
child in the final mask and a genuine earlier unsuccessful probe. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryFinalMasks
open scoped NNReal
open NativeOrdinaryWorldSweep (Acc)
open NativeCappedFinalRoster (Piece raw)
open NativeCappedSpatial (read projected)
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (Packet rows horizon)
open NativeOrdinaryDistributedAgenda (entry registered offsets)
open NativeColdOrder (Item)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
set_option quotPrecheck false
set_option maxHeartbeats 750000

private theorem coldBit {A M : Type} {k : Nat} {owns : Fin (k+1)→A→Prop} {ok : NativeCappedSpatial.MemoOK A M k}
    {flags : Vector Bool (k+1)} {fin : A→Bool} {parts : List (Piece M k)}
    (form : ∀v,NativeCappedCheckpoint.Form owns ok v (read parts v) (flags.get v) fin)
    {i l : Fin (k+1)} {cmp : i.val≤l.val} (held : Piece.cold i l cmp∈parts) : flags.get i=false := by
  have live := NativeCappedSavedRoster.read_mem parts held i (show projected i (.cold i l cmp : Piece M k)=[none]
    from ite_eq_left ⟨le_rfl,cmp⟩)
  have law := form i
  cases what : read parts i with
  | nil => rw [what] at live;cases live
  | cons x xs =>
    rw [what] at law live
    cases xs with
    | nil => obtain rfl := List.mem_singleton.mp live;exact law.1
    | cons y ys => cases x <;> exact False.elim law

private theorem hotBit {A M : Type} {k : Nat} {owns : Fin (k+1)→A→Prop} {ok : NativeCappedSpatial.MemoOK A M k}
    {flags : Vector Bool (k+1)} {fin : A→Bool} {parts : List (Piece M k)}
    (form : ∀v,NativeCappedCheckpoint.Form owns ok v (read parts v) (flags.get v) fin)
    (warm : ∀ i l order,Piece.cold i l order∉parts) (v : Fin (k+1)) : flags.get v=true := by
  have none_ : none∉read parts v := by
    rintro present
    obtain ⟨w,mem,there⟩ := List.mem_flatMap.mp present
    cases w with
    | cold i l ord => exact warm i l ord mem
    | hot i m => by_cases eq : v=i <;> simp [projected,eq] at there
  have law := form v
  cases eq : read parts v with
  | nil => rw [eq] at law;exact law.1
  | cons x xs =>
    rw [eq] at law none_
    cases xs with
    | nil =>
      cases x with
      | none => exact (none_ List.mem_cons_self).elim
      | some v => exact law.1
    | cons y ys => cases x <;> exact False.elim law

variable {n m h : Nat} (P : Input n m h) (k : Fin (rows P).length)
local notation "packet" => entry P k
local notation "ok" => registered P k
local notation "plan" => NativeBranchPieceScan.compile P packet ok
local notation "band" => NativeOrdinaryPieceGeometry.bands P packet ok
local notation "tick" => NativeOrdinaryDistributedSweep.compile P packet ok
local notation "driver" => NativeOrdinaryDistributedSweep.driver P packet ok
local notation "A" => Fin (NativeBranchAgenda.rows (NativeBranchCalendarGeometry.ofInput P)).length
local notation "st" => NativeOrdinaryDistributedHistory.execute P
local notation "ticks" => NativeBranchPayments.count (NativeBranchCalendarGeometry.ofInput P) (horizon P packet)

theorem opened (past : List (A×Nat)) (a : A) (last : a.val-(offsets P).get k=ticks-1) :
    let s := st past
    let j := a.val-(offsets P).get k
    let out := (tick).tick j (s.caches.read k) s.shared
    ∀i,out.1.opened.get i=true := by
  let j := a.val-(offsets P).get k
  let s := st past
  let cache := s.caches.read k
  let d := driver j
  let base : Acc (NativeOrdinaryDistributedSweep.Shared P) (NativeOrdinaryDistributedSweep.Memo P packet ok)
      (NativeBranchPieceAccess.height P packet.1) packet.2.tail.length := ⟨s.shared,cache.opened,[],0,0,0,0⟩
  let end_ := NativeOrdinaryWorldSweep.sweep d cache.items base
  let anyWorld := fun (w : NativeOrdinaryDistributedSweep.Shared P) => NativeOrdinaryWorldVacancy.Unused P w.banks
  have empty : NativeOrdinaryColdMiss.Known d anyWorld base :=
    ⟨NativeOrdinaryWorldVacancy.current P past,fun _ h => by cases h⟩
  have calls : NativeOrdinaryColdMiss.Known d anyWorld end_ := NativeOrdinaryColdMiss.actual d anyWorld
    (NativeOrdinaryDistributedProbeLedger.valid P packet ok j) (NativeOrdinaryWorldVacancy.probe P packet ok j)
    (NativeOrdinaryWorldVacancy.visit P packet ok j) cache.items base empty
  have final := NativeOrdinaryResumeExhaustion.finalCell P packet ok j last
  have closes : NativeColdForce.finalCell (NativeOrdinaryExteriorHistory.frame P packet ok j)=true := by
    simpa [NativeColdForce.finalCell] using final
  have done_ := (NativeOrdinaryDistributedWaiting.current P packet ok j cache s.shared
    (NativeOrdinaryDistributedCallBounds.once P past a k) (NativeOrdinaryDistributedWaiting.history P past k)
    (fun x => (NativeOrdinaryWorldEffects.reached P past _ x).1)).1
  obtain ⟨parts,held,form⟩ := done_
  change end_.reverse.reverse=parts.map (raw band) at held
  have warm (i l : Fin (packet.2.tail.length+1)) (cmp : i.val≤l.val) (mem : Piece.cold i l cmp∈parts) : False := by
    let span := (NativeOrdinaryPieceGeometry.bands P packet ok).span i l cmp
    have listed : Item.cold span∈end_.reverse.reverse := by
      rw [held]
      exact List.mem_map.mpr ⟨_,mem,rfl⟩
    obtain ⟨world,bits,valid,miss,mono⟩ := calls.cold span (List.mem_reverse.mp listed)
    have unused : bits.get i=false := by
      cases eq : bits.get i with
      | false => rfl
      | true =>
        have yes := mono i eq
        have no : end_.opened.get i=false := coldBit form mem
        exact False.elim (Bool.noConfusion (yes.symm.trans no))
    have refutes := NativeOrdinaryFinalProbe.responds P k j closes i l cmp bits (world.banks.read packet.1) (valid packet.1) unused
    change ((d.probe span bits world).2.2).isSome at refutes
    rw [miss] at refutes
    contradiction
  exact hotBit form warm

end UndirectedSSSP.NativeOrdinaryFinalMasks
