import NativeOrdinaryWaitingTickets
import NativeOrdinaryWaitingStock

/-! The actual distributed probe counter is bounded by the initial packet
balances, one unit per new opening, and the literal surviving overdue
intervals observed in the physical ticket trace. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryWaitingTotal
open scoped NNReal BigOperators
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (Packet rows)
open NativeOrdinaryDistributedAgenda (entry registered offsets plans Runtime)
open NativeOrdinaryWaitingTickets (clock stock overdue)
open NativeCappedWaitingPotential (total value endpoints)
set_option quotPrecheck false
set_option maxHeartbeats 500000
variable {n m h : Nat} (P : Input n m h)
local notation "A" => Fin (NativeBranchAgenda.rows (NativeBranchCalendarGeometry.ofInput P)).length
local notation "I" => Fin (rows P).length
local notation "st" => NativeOrdinaryDistributedHistory.execute P
local notation "visit_" => NativeOrdinaryDistributedAgenda.visit P (plans P) (offsets P)
local notation "queue" => NativeOrdinaryTicketDispatch.stream P
local notation "boot" => NativeOrdinaryDistributedAgenda.initial P (plans P)
local notation "done_" => NativeOrdinaryDistributedAgenda.run P
variable (i : Fin (rows P).length)
local notation "r" => entry P i
local notation "saved" => registered P i
local notation "plan" => NativeBranchPieceScan.compile P r saved
local notation "geom" => NativeOrdinaryPieceGeometry.bands P r saved

def spent : List (A×Nat)→Runtime P→Nat
  | [],_ => 0
  | (a,j)::rest,s =>
    let next := visit_ a j s
    overdue P i a j next+spent rest next

private theorem funded {X V EdgeId M : Type} {G : OriginalOutput.Graph V ℝ≥0 EdgeId} {pts : NativeClockGaps.Anchors X V}
    {h k : Nat} {zone : NativeColdIntervals.Range h} (b : NativeColdBands.Children zone k) (c : NativeGapRelease.Children G pts k)
    (price : X→ℝ) {w : ℝ} (pos : 0<w) (t : ℝ) (items : List (NativeColdOrder.Item M h k)) (bits : Vector Bool (k+1)) :
    0≤(total b c price w t items+NativeGapRelease.bank c w bits)/w := by
  apply div_nonneg _ pos.le
  apply add_nonneg
  · apply List.sum_nonneg
    intro x hx
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
    cases y with
    | hot => exact le_rfl
    | cold u =>
      cases at_ : endpoints b u with
      | none => simp [value,at_]
      | some e => simpa only [value,at_,Option.map_some,Option.getD_some] using NativeCappedWaitingPotential.unit_nonneg c price w t e.1 e.2
  · apply Finset.sum_nonneg
    intro k _
    split
    · exact le_rfl
    · exact add_nonneg (NativeCappedWaitingBirth.left_nonneg c pos.le k) (NativeCappedWaitingBirth.right_nonneg c pos.le k)

theorem nonneg (past : List (A×Nat)) (s : Runtime P) : 0≤stock P i past s :=
  funded geom (plan).gaps _ (plan).positive _ (s.caches.read i).items (s.caches.read i).opened

theorem history (past todo rest : List (A×Nat)) (literal : past++todo++rest=queue) :
    let old := st past
    let out := st (past++todo)
    ((out.caches.read i).probes:ℝ)+stock P i (past++todo) out+(old.caches.read i).starts≤
      (old.caches.read i).probes+stock P i past old+(out.caches.read i).starts+(spent P i todo old:ℝ) := by
  induction todo generalizing past with
  | nil => simp only [List.append_nil,spent,Nat.cast_zero,add_zero,le_refl]
  | cons z zs ih =>
    rcases z with ⟨a,k⟩
    have step := NativeOrdinaryWaitingTickets.tick_bill P i past (zs++rest) a k (by simpa only [List.append_assoc,List.cons_append] using literal)
    have tail := ih (past++[(a,k)]) (by simpa only [List.append_assoc,List.singleton_append] using literal)
    have one : st (past++[(a,k)])=visit_ a k (st past) := by simp only [NativeOrdinaryDistributedHistory.execute,List.foldl_append,List.foldl_cons,List.foldl_nil]
    dsimp only at step tail ⊢
    simp only [one,List.append_assoc,List.singleton_append] at tail
    simp only [spent,Nat.cast_add]
    linarith only [step,tail]

theorem probes : (∑ i : I,((done_).caches.read i).probes)≤842*n+∑ i : I,spent P i queue boot := by
  have finished : st queue=done_ := (NativeOrdinaryTicketDispatch.fold P visit_ boot).symm
  have packet (i : I) : (((done_).caches.read i).probes:ℝ)≤stock P i [] boot+((done_).caches.read i).starts+(spent P i queue boot:ℝ) := by
    have h := history P i [] queue [] (by simp)
    have pos := nonneg P i queue done_
    have cache : (boot).caches.read i=(NativeOrdinaryDistributedSweep.compile P (entry P i) (registered P i)).fresh := by
      rw [show (boot).caches.read i=((plans P).read i).fresh from NativeOrdinaryWorldBanks.prepared _ i,
        show (plans P).read i=NativeOrdinaryDistributedSweep.compile P (entry P i) (registered P i) from NativeOrdinaryWorldBanks.prepared _ i]
    have zero : ((boot).caches.read i).probes=0 ∧ ((boot).caches.read i).starts=0 := by rw [cache];exact ⟨rfl,rfl⟩
    dsimp only at h
    simp only [List.nil_append,finished,show st []=boot from rfl,zero.1,zero.2,Nat.cast_zero,add_zero,zero_add] at h
    linarith only [h,pos]
  have all := Finset.sum_le_sum (s:=Finset.univ) (fun (k : I) _ => packet k)
  simp only [Finset.sum_add_distrib] at all
  have initial := NativeOrdinaryWaitingStock.total_stock P
  change (∑i : I,stock P i [] boot)≤_ at initial
  have opened : (∑ i : I,(((done_).caches.read i).starts:ℝ))≤(n:ℝ) := by exact_mod_cast NativeOrdinaryDistributedProbeLedger.openings P
  have bound : (∑i : I,(((done_).caches.read i).probes:ℝ))≤842*(n:ℝ)+(∑i : I,(spent P i queue boot:ℝ)) := by linarith only [all,initial,opened]
  exact_mod_cast bound

end UndirectedSSSP.NativeOrdinaryWaitingTotal
