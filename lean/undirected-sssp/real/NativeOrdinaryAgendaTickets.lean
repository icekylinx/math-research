import NativeOrdinaryExteriorHistory
import NativeBranchEvaluation
import Mathlib.Data.List.Sort

/-! Scatter the emitted positive-packet tickets into the actual agenda
rows. Reading the rows in the original SCC traversal gives each resident
packet exactly its consecutive physical times, even across tied rows of
other components. The per-packet projection is used only in the proof. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryAgendaTickets
open scoped NNReal
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (Packet rows horizon)
open NativeBranchCalendarGeometry (ofInput)
set_option quotPrecheck false
set_option maxHeartbeats 800000
variable {n m h : Nat} (P : Input n m h)
local notation "G" => ofInput P
local notation "agenda" => NativeBranchAgenda.rows G
local notation "A" => Fin (agenda).length
local notation "rank" => (NativeBranchSchedule.schedule G).2.owner.get
local notation "time" => NativeBranchSchedule.time G
local notation "part" => NativeBranchSchedule.region G
local notation "win" => (NativeBranchWindows.windows G).get
local notation "component" => NativeBranchComponents.comparisonAt G

def destination (p : Nat×Nat) : Option A := if fits : p.1<(agenda).length then some ⟨p.1,fits⟩ else none
def queue := (BusinessIndex.bucketed (destination P) (NativeBranchPieceEvents.tickets P)).map (List.map Prod.snd)

variable (r : Packet P)
local notation "x" => horizon P r
local notation "ticks" => NativeBranchPayments.count G x

def base := NativeBranchHandles.rawHandle (NativeBranchHandles.index G) (component x) (win x).lowRank 0

def decode (a : A) : Option Nat :=
  if base P r≤a.val ∧ a.val<base P r+ticks then some (a.val-base P r) else none

theorem decodes (a : A) (j : Nat) : decode P r a=some j ↔ a.val=base P r+j ∧ j<ticks := by
  simp only [decode]
  split <;> rename_i test
  · simp only [Option.some.injEq];omega
  · simp only [reduceCtorEq,false_iff];omega

private theorem tickets : NativeBranchPieceEvents.tickets P=(rows P).zipIdx.flatMap (fun ⟨c,id⟩ =>
    (List.range (NativeBranchPayments.count G (horizon P c))).map (fun j => (base P c+j,id))) := by
  rfl

theorem subscribed (rSlot : Nat) (stored : (rows P)[rSlot]?=some r) (a : A) :
    rSlot∈(queue P).get a ↔ ∃j,decode P r a=some j := by
  have read : (queue P).get a=((BusinessIndex.bucketed (destination P) (NativeBranchPieceEvents.tickets P)).get a).map Prod.snd :=
    Vector.getElem_map _ a.isLt
  rw [read,BusinessIndex.bucketed_at]
  constructor
  · intro member
    obtain ⟨⟨v,k⟩,inside,rfl⟩ := List.mem_map.mp member
    obtain ⟨present,hit⟩ := List.mem_filter.mp inside
    have slot := of_decide_eq_true hit
    change (if room : v<(agenda).length then some ⟨v,room⟩ else none)=some a at slot
    split at slot
    · have nr := congrArg Fin.val (Option.some.inj slot)
      rw [tickets] at present
      obtain ⟨⟨t,l⟩,row,listed⟩ := List.mem_flatMap.mp present
      obtain ⟨j,bound,eq⟩ := List.mem_map.mp listed
      obtain ⟨eqj,rfl⟩ := Prod.mk.inj eq
      have same := Option.some.inj ((List.mk_mem_zipIdx_iff_getElem?.mp row).symm.trans stored)
      subst t
      exact ⟨j,(decodes P r a j).mpr ⟨nr.symm.trans eqj.symm,List.mem_range.mp bound⟩⟩
    · contradiction
  · rintro ⟨j,yes⟩
    obtain ⟨eq,within⟩ := (decodes P r a j).mp yes
    refine List.mem_map.mpr ⟨(a.val,rSlot),List.mem_filter.mpr ⟨?_,by simp [destination]⟩,rfl⟩
    rw [tickets]
    exact List.mem_flatMap.mpr ⟨(r,rSlot),List.mk_mem_zipIdx_iff_getElem?.mpr stored,
      List.mem_map.mpr ⟨j,List.mem_range.mpr within,Prod.ext eq.symm rfl⟩⟩

variable (saved : r∈rows P)

include saved in
private theorem event (a : A) (j : Nat) (found : decode P r a=some j) :
    part a=component x ∧ time a=(j:ℝ≥0)*(win x).low := by
  obtain ⟨number,within⟩ := (decodes P r a j).mp found
  have read := NativeBranchPieceEvents.read P saved within
  dsimp only at read
  have key : a.val=NativeBranchHandles.rawHandle (NativeBranchHandles.index G) (component x) (win x).lowRank j := by
    simpa only [base,NativeBranchHandles.rawHandle,Nat.add_zero] using number
  rw [←key,List.getElem?_eq_getElem a.isLt] at read
  have eq := Option.some.inj read
  exact ⟨congrArg NativeBranchAgenda.Row.part eq,congrArg NativeBranchAgenda.Row.time eq⟩

def projection := (NativeBranchEvaluation.order P).filterMap (decode P r)

include saved in
theorem chronological : projection P r=List.range ticks := by
  have widths := NativeOrdinaryExteriorHistory.width P r saved
  have positive := (NativeBranchPieceScan.compile P r saved).positive
  rw [widths] at positive
  have wt : 0<(win x).low := by exact_mod_cast (show (0:ℝ)<((win x).low:ℝ) by linarith)
  have unique : (NativeBranchEvaluation.order P).Nodup := List.nodup_reverse.mpr
    ((NativeIntegerBuckets.perm _ _).nodup_iff.mpr (List.nodup_finRange _))
  have both := List.pairwise_and_iff.mpr ⟨NativeBranchEvaluation.descending P,unique⟩
  have ascending : (projection P r).Pairwise (·<·) := by
    apply List.pairwise_filterMap.mpr
    apply both.imp
    intro a b pair j ja k kb
    obtain ⟨ra,ta⟩ := event P r saved a j ja
    obtain ⟨rb,tb⟩ := event P r saved b k kb
    have inequal : j≠k := fun eq => pair.2 (Fin.ext (((decodes P r a j).mp ja).1.trans (eq ▸ ((decodes P r b k).mp kb).1.symm)))
    by_contra! wrong
    have rev : k<j := lt_of_le_of_ne wrong (Ne.symm inequal)
    have order : time b<time a := by rw [ta,tb];exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr rev) wt
    exact (NativeBranchSchedule.local_order G (rb.trans ra.symm) order).not_ge pair.1
  have perm := (List.perm_ext_iff_of_nodup (ascending.imp Nat.ne_of_lt) (List.nodup_range)).mpr (by
    intro j
    constructor
    · intro mem
      obtain ⟨a,_,ja⟩ := List.mem_filterMap.mp mem
      exact List.mem_range.mpr ((decodes P r a j).mp ja).2
    · intro mem
      have room := (List.getElem?_eq_some_iff.mp (NativeBranchPieceEvents.read P saved (List.mem_range.mp mem))).1
      let a : A := ⟨_,room⟩
      exact List.mem_filterMap.mpr ⟨a,NativeBranchEvaluation.covers P a,(decodes P r a j).mpr
        ⟨by simp [a,base,NativeBranchHandles.rawHandle],List.mem_range.mp mem⟩⟩)
  exact perm.eq_of_sortedLE (ascending.imp Nat.le_of_lt).sortedLE (List.sortedLT_range _).sortedLE

end UndirectedSSSP.NativeOrdinaryAgendaTickets
