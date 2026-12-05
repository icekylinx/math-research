import NativeOrdinaryWaitingDebits
import NativeOrdinaryDistributedProbeLedger

/-! At a ticket's position in the SCC stream its local ordinal is the
length of this packet's actual prior history. Other packet updates may
decrease prices and preserve the pending packet's waiting account. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryWaitingTickets
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (Packet rows)
open NativeOrdinaryDistributedAgenda (entry registered offsets plans Runtime)
open NativeOrdinaryDistributedWaiting (balance)
open NativeOrdinaryDistributedTickets (read)
open NativeOrdinaryWorldReplay (view)
open NativeCappedWaitingPotential (atCap total)
set_option quotPrecheck false
set_option maxHeartbeats 700000
variable {n m h : Nat} (P : Input n m h)
local notation "A" => Fin (NativeBranchAgenda.rows (NativeBranchCalendarGeometry.ofInput P)).length
local notation "I" => Fin (rows P).length
local notation "st" => NativeOrdinaryDistributedHistory.execute P
local notation "visit_" => NativeOrdinaryDistributedAgenda.visit P (plans P) (offsets P)
local notation "queue" => NativeOrdinaryTicketDispatch.stream P
variable (i : Fin (rows P).length)
local notation "r" => entry P i
local notation "saved" => registered P i
local notation "plan" => NativeBranchPieceScan.compile P r saved
local notation "tick" => NativeOrdinaryDistributedSweep.compile P r saved
local notation "late" => NativeOrdinaryWaitingDebits.late P r saved
local notation "credit" => balance P r saved

def clock (xs : List (A×Nat)) := (xs.filterMap (read P i)).length

theorem clock_at (xs ys : List (A×Nat)) (a : A) (literal : xs++(a,i.val)::ys=queue) :
    clock P i xs=a.val-(offsets P).get i := by
  let j := a.val-(offsets P).get i
  let as_ := xs.filterMap (read P i)
  let bs_ := ys.filterMap (read P i)
  let count := NativeBranchPayments.count (NativeBranchCalendarGeometry.ofInput P) (NativeBranchPieceCalendars.horizon P r)
  have sequence := NativeOrdinaryDistributedTickets.history P i
  rw [←literal,List.filterMap_append,List.filterMap_cons,show read P i (a,i.val)=some j by simp [NativeOrdinaryDistributedTickets.read,j]] at sequence
  change as_++j::bs_=List.range count at sequence
  have within : as_.length<count := by have eq := congrArg List.length sequence;simp only [List.length_append,List.length_cons,List.length_range] at eq;omega
  have hit := congrArg (fun v : List Nat => v[as_.length]?) sequence
  simp only [List.getElem?_append_right le_rfl,Nat.sub_self,List.getElem?_cons_zero,List.getElem?_range,within,Option.some.injEq] at hit
  exact hit.symm

def stock (xs : List (A×Nat)) (s : Runtime P) :=
  credit (clock P i xs) (s.caches.read i) s.shared/(plan).width

def overdue (a : A) (slot : Nat) (s : Runtime P) :=
  if slot=i.val then late (a.val-(offsets P).get i) (s.caches.read i) s.shared else 0

private theorem renormalize {w c u v t d : ℝ} (pos : 0<w) (changed : t≤v) (charge : c*w+u≤t+d*w) :
    c+u/w≤v/w+d := by
  calc
    _ = (c*w+u)/w := by field_simp
    _ ≤ (v+d*w)/w := (div_le_div_iff_of_pos_right pos).mpr (by linarith)
    _ = _ := by field_simp

theorem tick_bill (past rest : List (A×Nat)) (a : A) (slot : Nat) (literal : past++(a,slot)::rest=queue) :
    let old := st past
    let next := visit_ a slot old
    ((next.caches.read i).probes:ℝ)+stock P i (past++[(a,slot)]) next+(old.caches.read i).starts≤
      (old.caches.read i).probes+stock P i past old+(next.caches.read i).starts+overdue P i a slot next := by
  intro old after_
  let j := a.val-(offsets P).get i
  have pos := (plan).positive
  by_cases selected : slot=i.val
  · subst slot
    let before := old.caches.read i
    let o := (tick).tick j before old.shared
    have ptr : after_.caches.read i=o.1 ∧ after_.shared=o.2 := by
      dsimp only [after_,NativeOrdinaryDistributedAgenda.visit]
      rw [dif_pos i.isLt]
      rw [NativeOrdinaryWorldBanks.written,show (plans P).read i=tick from NativeOrdinaryWorldBanks.prepared _ i]
      exact ⟨rfl,rfl⟩
    have time := clock_at P i past rest a literal
    have pushed : clock P i (past++[(a,i.val)])=j+1 := by
      calc
        _ = clock P i past+1 := by simp [clock,List.filterMap_append,NativeOrdinaryDistributedTickets.read]
        _ = _ := congrArg (·+1) time
    have probes := (NativeOrdinaryDistributedProbeLedger.tick P r saved j before old.shared).1
    have paid := NativeOrdinaryDistributedWaiting.charged P past a i
    change credit j o.1 o.2≤credit j before old.shared at paid
    have debit := NativeOrdinaryWaitingDebits.next P r saved j o.1 o.2
    have net : (NativeCappedProbeCounts.cold o.1.items:ℝ)+credit (j+1) o.1 o.2/(plan).width≤
        credit j before old.shared/(plan).width+(late j o.1 o.2:ℝ) := renormalize pos paid debit
    have exact_ : (o.1.probes:ℝ)+before.starts=(before.probes:ℝ)+o.1.starts+NativeCappedProbeCounts.cold o.1.items := by exact_mod_cast probes
    simp only [stock,overdue,ptr.1,ptr.2,pushed,time]
    change (o.1.probes:ℝ)+credit (j+1) o.1 o.2/(plan).width+before.starts≤before.probes+credit j before old.shared/(plan).width+o.1.starts+late j o.1 o.2
    linarith only [net,exact_]
  · have unchanged : after_.caches.read i=old.caches.read i := by
      dsimp only [after_,NativeOrdinaryDistributedAgenda.visit]
      split
      · rename_i ok
        exact NativeOrdinaryWorldBanks.other _ ⟨slot,ok⟩ i _ (fun eq => selected (congrArg Fin.val eq))
      · rfl
    have time : clock P i (past++[(a,slot)])=clock P i past := by simp [clock,List.filterMap_append,NativeOrdinaryDistributedTickets.read,selected]
    have decreases := NativeOrdinaryWorldEffects.ticket P a slot old r.1
    have stockDrop : stock P i (past++[(a,slot)]) after_≤stock P i past old := by
      unfold stock
      rw [time,unchanged]
      apply div_le_div_of_nonneg_right _ pos.le
      apply add_le_add _ le_rfl
      apply NativeCappedWaitingPotential.mono
      · exact decreases.capped _
      · exact le_rfl
    rw [unchanged,show overdue P i a slot after_=0 from ite_eq_right selected,Nat.cast_zero,add_zero]
    linarith only [stockDrop]

end UndirectedSSSP.NativeOrdinaryWaitingTickets
