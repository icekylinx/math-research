import NativeOrdinaryHandlePrices
import NativeOrdinaryRetiringCalls

/-! A real packet row containing a true original label is the branch schedule cell at that original site. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryCalendarCells
open scoped NNReal
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (rows horizon sites)
open NativeOrdinaryDistributedAgenda (entry registered offsets)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
set_option quotPrecheck false
set_option maxHeartbeats 1300000
variable {n m h : Nat} (P : Input n m h)
local notation "geom" => NativeBranchCalendarGeometry.ofInput P
local notation "A" => Fin (NativeBranchAgenda.rows geom).length
local notation "I" => Fin (rows P).length
local notation "agenda" => NativeOrdinaryTicketDispatch.stream P
local notation "dist" => NativeBranchDispatch.distance P
local notation "comp" => NativeBranchComponents.comparisonAt geom
local notation "win" => (NativeBranchWindows.windows geom).get

theorem cell (k : Fin (NativeBranchPieceCalendars.rows P).length) (past rest : List (A×Nat)) (a : A) (whole : past++(a,k.val)::rest=agenda)
    (x : Fin n) (inside : x∈NativeBranchPieceCalendars.sites P (NativeOrdinaryDistributedAgenda.entry P k))
    (where_ : (NativeOrdinaryExteriorHistory.frame P (entry P k) (registered P k) (a.val-(offsets P).get k)).slice.Contains (dist x:ℝ)) :
    NativeBranchServiceOrder.Cell geom x (dist x) a := by
  let packet := entry P k
  let known := registered P k
  let program := NativeBranchPieceScan.compile P packet known
  let j := a.val-(offsets P).get k
  obtain ⟨_,within⟩ := NativeOrdinaryRetiringCalls.ordinal P past rest a k whole
  have member : (a,k.val)∈agenda := whole ▸ List.mem_append_right past List.mem_cons_self
  obtain ⟨e,_,ticket⟩ := List.mem_flatMap.mp member
  obtain ⟨slot,paid,eq⟩ := List.mem_map.mp ticket
  have sameTicket : e=a := congrArg Prod.fst eq
  subst e
  have sameSlot : slot=k.val := congrArg Prod.snd eq
  subst slot
  have decode := NativeOrdinaryDistributedAgenda.ordinal P a k paid
  have base : (offsets P).get k=NativeOrdinaryAgendaTickets.base P packet := by
    exact Vector.getElem_map _ k.isLt
  have decoded : NativeOrdinaryAgendaTickets.decode P packet a=some j := by
    change NativeOrdinaryAgendaTickets.decode P packet a=some (a.val-(offsets P).get k)
    rw [base]
    exact decode
  have order := (NativeOrdinaryAgendaTickets.decodes P packet a j).mp decoded
  let end_ := horizon P packet
  let id := NativeBranchHandles.rawHandle (NativeBranchHandles.index geom) (comp end_) (win end_).lowRank j
  have pos : a.val=id := order.1.trans (by simp [id,NativeOrdinaryAgendaTickets.base,NativeBranchHandles.rawHandle,end_])
  have row := NativeBranchPieceEvents.read P known within
  change (NativeBranchAgenda.rows geom)[id]?=some _ at row
  rw [←pos,List.getElem?_eq_getElem a.isLt] at row
  have named : (NativeBranchSchedule.table geom).get a=NativeBranchAgenda.stamp n (comp end_) (win end_).lowRank j (j*(win end_).low) :=
    Option.some.inj row
  obtain ⟨xName,xPos⟩ := NativeBranchPieceCalendars.matched P known inside
  obtain ⟨endName,endPos,_⟩ := NativeBranchPieceCalendars.end_at P known
  have key := endName.trans xName.symm
  have same := NativeOrdinaryExteriorHistory.sameLow P endPos xPos key
  have part := NativeBranchPieces.compared P (congrArg Prod.fst key)
  have rank : (win end_).lowRank=(win x).lowRank := congrArg Prod.snd key
  have time : NativeBranchSchedule.time geom a=j*(win x).low :=
    (congrArg NativeBranchAgenda.Row.time named).trans (congrArg ((j:ℝ≥0)*·) same)
  have witnessed := (NativeBranchPieceScan.contains program _ _).mp where_
  have width : program.width=((win x).low:ℝ)/32 := (NativeOrdinaryExteriorHistory.width P packet known).trans (by rw [same])
  have left : (j:ℝ)*((win x).low:ℝ)≤32*(dist x:ℝ) := by
    have early := witnessed.1
    rw [width] at early
    linarith only [early]
  have right : 32*(dist x:ℝ)<(j:ℝ)*((win x).low:ℝ)+((win x).low:ℝ) := by
    have late := witnessed.2.1
    rw [width] at late
    linarith only [late]
  have charge := NativeSmallBranchMetrics.brackets P (NativeBranchDispatch.exact P x)
  have bracket := NativeBranchWindows.brackets geom xPos
  have needed : 32≤j := by
    by_contra! notEnough
    have step : (j:ℝ)+1≤32 := by exact_mod_cast (show j+1≤32 by omega)
    have now := mul_le_mul_of_nonneg_right step (NNReal.coe_nonneg (win x).low)
    have before : ((win x).low:ℝ)≤(dist x:ℝ) := by exact_mod_cast bracket.1.trans charge.1
    nlinarith only [now,before,right]
  constructor
  · exact (congrArg NativeBranchAgenda.Row.part named).trans part
  · rw [time];exact_mod_cast left
  · left;rw [time];exact_mod_cast right
  · rw [time];exact mul_le_mul_of_nonneg_right (by exact_mod_cast needed) zero_le
  · exact (time.symm ▸ (show (j:ℝ≥0)*(win x).low≤32*dist x by exact_mod_cast left)).trans
      (mul_le_mul_of_nonneg_left (charge.2.trans bracket.2.2.1.le) zero_le)
  · have bound := NativeBranchAgenda.rank_bound geom (NativeBranchBoxes.covers geom end_ endPos).1
    rw [named,←rank]
    change min (win end_).lowRank _=(win end_).lowRank
    rw [NativeBranchWindows.numbered geom endPos]
    exact Nat.min_eq_left bound

end UndirectedSSSP.NativeOrdinaryCalendarCells
