import NativeOrdinaryWorldProbes
import NativeOrdinaryDistributedAgenda
import NativeOrdinaryExteriorRowWork

/-! Cumulative probe and child-opening counts in the actual SCC-ordered
ordinary execution. A physical child's opening bit survives every
intervening callback and every later exterior visit to the same packet. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryDistributedProbeLedger
open scoped NNReal BigOperators
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (Packet rows)
open NativeOrdinaryDistributedSweep (Shared)
open NativeSplitService (free)
open NativeCappedProbeCounts (cold)
open NativeOrdinaryWorldSweep (Acc sweep)
open NativeOrdinaryDistributedAgenda (Runtime)
set_option quotPrecheck false
set_option maxHeartbeats 400000
variable {n m h : Nat} (P : Input n m h) (r : Packet P) (saved : r∈rows P)
local notation "p" => NativeBranchPieceScan.compile P r saved
local notation "M" => NativeOrdinaryDistributedSweep.Memo P r saved
local notation "S" => Shared P
local notation "Cache" => NativeOrdinaryDistributedSweep.Cache P r saved
local notation "op" => NativeOrdinaryDistributedSweep.compile P r saved
local notation "driver" => NativeOrdinaryDistributedSweep.driver P r saved

theorem valid (j : Nat) : NativeOrdinaryWorldProbes.Valid (driver j) := by
  let cell := NativeBranchPieceScan.cell p ((j:ℝ)*(p).width)
  constructor
  · intro range flags world pivot hit
    exact NativeColdForce.position (p).slots #[] (p).gaps (p).child cell range flags (world.banks.read r.1) hit
  · intro range flags world
    let out := NativeColdForce.step (p).slots #[] (p).gaps (p).child cell range flags (world.banks.read r.1)
    have marks : NativeCappedMarks.Flags flags out :=
      (NativeCappedMarks.actual (p).slots (p).gaps (p).child cell #[] range flags (world.banks.read r.1)).2
    have tag : ((driver j).probe range flags world).2.1=out.opened := rfl
    dsimp only
    cases sel : ((driver j).probe range flags world).2.2 with
    | none =>
      have empty : out.pivot=none := sel
      rw [tag]
      simpa only [NativeCappedMarks.Flags,empty] using marks
    | some pivot =>
      have chosen : out.pivot=some pivot := sel
      rw [tag]
      simpa only [NativeCappedMarks.Flags,chosen] using marks

theorem tick (j : Nat) (before : Cache) (world : S) :
    let after := ((op).tick j before world).1
    after.probes+before.starts=before.probes+after.starts+cold after.items ∧
      after.starts+free after.opened=before.starts+free before.opened := by
  let d := driver j
  let initial : Acc S M (NativeBranchPieceAccess.height P r.1) r.2.tail.length := ⟨world,before.opened,[],0,0,0,0⟩
  let last := sweep d before.items initial
  have eq := NativeOrdinaryWorldProbes.counted d (valid P r saved j) before.items initial
  obtain ⟨checks,started⟩ := eq
  change last.probes+0+cold ([] : List (NativeColdOrder.Item M _ _))=0+last.starts+cold last.reverse at checks
  change last.starts+free last.opened=0+free before.opened at started
  change (before.probes+last.probes)+before.starts=before.probes+(before.starts+last.starts)+cold last.reverse.reverse ∧
    (before.starts+last.starts)+free last.opened=before.starts+free before.opened
  rw [NativeCappedProbeCounts.reverse]
  simp only [cold,Nat.add_zero,Nat.zero_add] at checks started
  omega

local notation "I" => Fin (rows P).length
local notation "sched" => NativeOrdinaryDistributedAgenda.plans P
local notation "at_" => NativeOrdinaryDistributedAgenda.entry P
local notation "begin_" => NativeOrdinaryDistributedAgenda.initial P sched
local notation "offsets" => NativeOrdinaryDistributedAgenda.offsets P

private theorem compiled (i : I) : (sched).read i=NativeOrdinaryDistributedSweep.compile P (at_ i) (NativeOrdinaryDistributedAgenda.registered P i) :=
  NativeOrdinaryWorldBanks.prepared _ i

private def Current (state : Runtime P) : Prop :=
  ∀k : I,let r := state.caches.read k
    r.starts+free r.opened=(at_ k).2.tail.length+1

theorem opening : Current P begin_ := by
  intro k
  rw [show (begin_).caches.read k=((sched).read k).fresh from NativeOrdinaryWorldBanks.prepared _ k,compiled]
  change 0+free (Vector.replicate ((at_ k).2.tail.length+1) false)=_
  simp [free]

private theorem preserve (a : Fin (NativeBranchAgenda.rows (NativeBranchCalendarGeometry.ofInput P)).length)
    (slot : Nat) (s : Runtime P) (active : Current P s) :
    Current P (NativeOrdinaryDistributedAgenda.visit P sched offsets a slot s) := by
  unfold NativeOrdinaryDistributedAgenda.visit
  split
  · rename_i known
    let i : I := ⟨slot,known⟩
    intro k
    by_cases eq : i=k
    · obtain rfl := eq
      have paid := (tick P (at_ i) (NativeOrdinaryDistributedAgenda.registered P i)
        (a.val-(offsets).get i) (s.caches.read i) s.shared).2
      have read := NativeOrdinaryWorldBanks.written s.caches i
        (((sched).read i).tick (a.val-(offsets).get i) (s.caches.read i) s.shared).1
      dsimp only
      rw [read,compiled]
      exact paid.trans (active i)
    · dsimp only
      rw [NativeOrdinaryWorldBanks.other _ i k _ eq]
      exact active k
  · exact active

theorem final_cursors (i : I) :
    let mem := (NativeOrdinaryDistributedAgenda.run P).caches.read i
    mem.starts+free mem.opened=(at_ i).2.tail.length+1 := by
  let all := NativeOrdinaryTicketDispatch.stream P
  have maintained (xs : List (Fin (NativeBranchAgenda.rows (NativeBranchCalendarGeometry.ofInput P)).length × Nat)) (s : Runtime P) (ok : Current P s) :
      Current P (xs.foldl (fun state z => NativeOrdinaryDistributedAgenda.visit P sched offsets z.1 z.2 state) s) := by
    induction xs generalizing s with
    | nil => exact ok
    | cons z xs ih => exact ih _ (preserve P z.1 z.2 s ok)
  unfold NativeOrdinaryDistributedAgenda.run
  rw [NativeOrdinaryTicketDispatch.fold]
  exact maintained all begin_ (opening P) i

/-- Across the complete sequence of visits, every positive ordinary child
can be opened only once, including children revisited by later mail. -/
theorem openings : (∑i : I,((NativeOrdinaryDistributedAgenda.run P).caches.read i).starts)≤n := by
  let shape := fun r : Packet P => r.2.sites.length
  have each (i : I) : ((NativeOrdinaryDistributedAgenda.run P).caches.read i).starts≤shape ((rows P).get i) := by
    have h := final_cursors P i
    change _≤(at_ i).2.tail.length+1
    omega
  refine (Finset.sum_le_sum (fun i _ => each i)).trans ?_
  let measure := fun i : I => shape ((rows P).get i)
  have all : ((List.finRange (rows P).length).map measure).sum=∑i,measure i := by
    rw [←List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]
  change (∑i,measure i)≤n
  rw [←all,List.finRange,List.map_ofFn]
  change (List.ofFn measure).sum≤n
  rw [show List.ofFn measure=(rows P).map shape from List.ofFn_getElem_eq_map (rows P) shape]
  have count (rs : List (Packet P)) : (rs.map shape).sum=(rs.flatMap (fun r => r.2.sites)).length := by
    induction rs with
    | nil => rfl
    | cons r rs ih => simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append,ih,shape]
  exact (count (rows P)).le.trans (NativeOrdinaryExteriorRowWork.children P)

end UndirectedSSSP.NativeOrdinaryDistributedProbeLedger
