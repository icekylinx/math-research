import NativeBranchPieceScan
import NativeBranchPieceEvents
import NativeExteriorVisits
import NativeCappedContacts

/-! Recover the ordinary continuation windows from the posted tickets of
a physical piece-width packet. The agenda clock is stored at 32 times
physical time. Its last ticket visits the permanent cap itself. Skipping
inactive children retains the same exterior origin and width. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryExteriorHistory
open scoped NNReal
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (Packet rows horizon key)
open NativeClockMachine (Frame)
open NativeLocalCursor (Grid Cursor)
open NativeExteriorVisits (Windows)
open NativeExteriorCursor (Admissible)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
set_option quotPrecheck false
set_option maxHeartbeats 350000

variable {n m h : Nat} (P : Input n m h) (r : Packet P) (saved : r∈rows P)
local notation "geom" => NativeBranchCalendarGeometry.ofInput P
local notation "win" => (NativeBranchWindows.windows geom).get
local notation "lastSite" => horizon P r
local notation "plan" => NativeBranchPieceScan.compile P r saved
local notation "ticks" => NativeBranchPayments.count geom lastSite

theorem sameLow {x y : Fin n} (xpos : 0<NativeSmallBranchMetrics.radius P x) (ypos : 0<NativeSmallBranchMetrics.radius P y)
    (same : NativeBranchGapBills.name P x=NativeBranchGapBills.name P y) : (win x).low=(win y).low := by
  have part := NativeBranchPieces.compared P (congrArg Prod.fst same)
  have rank := congrArg Prod.snd same
  change (win x).lowRank=(win y).lowRank at rank
  rw [NativeBranchWindows.numbered geom xpos,NativeBranchWindows.numbered geom ypos] at rank ⊢
  change NativeBranchRanks.rIndex geom x=NativeBranchRanks.rIndex geom y at rank
  change NativeBranchTables.base geom _*2^_=NativeBranchTables.base geom _*2^_
  rw [part,rank]

theorem width : (plan).width=((win lastSite).low:ℝ)/32 := by
  have x := (NativeBranchPieceCalendars.members P saved r.2.first).mp List.mem_cons_self
  have y := NativeBranchPieceCalendars.end_at P saved
  change ((win r.2.first).low:ℝ)/32=_
  rw [sameLow P x.2.2 y.2.1 (x.2.1.trans y.1.symm)]

theorem endTime : ((ticks-1:Nat):ℝ)*(plan).width=(plan).cap := by
  have xpos := (NativeBranchPieceCalendars.end_at P saved).2.1
  let ri := NativeBranchRanks.rIndex geom lastSite
  let li := NativeBranchRanks.lIndex geom lastSite
  have le : ri≤li+1 := (NativeBranchRanks.length_places geom lastSite xpos).1.trans (Nat.le_succ _)
  have ex : li+1-ri+ri=li+1 := by omega
  rw [width]
  change (((32*2^((win lastSite).endRank-(win lastSite).lowRank)+1-1:Nat):ℝ))*((win lastSite).low/32)=(win lastSite).stop
  rw [NativeBranchWindows.numbered geom xpos]
  let b : ℝ := (NativeBranchTables.base geom (NativeBranchComponents.comparisonAt geom lastSite):ℝ)
  change ((32*2^(li+1-ri)+1-1:Nat):ℝ)*(((_*2^ri:ℝ≥0):ℝ)/32)=((_*2^(li+1):ℝ≥0):ℝ)
  simp only [Nat.add_sub_cancel,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,NNReal.coe_mul,NNReal.coe_pow,NNReal.coe_ofNat]
  change 32*2^(li+1-ri)*(b*2^ri/32)=b*2^(li+1)
  calc _=b*(2^(li+1-ri)*2^ri) := by ring
       _=_ := by rw [←pow_add,ex]

def frame (j : Nat) := NativeBranchPieceScan.cell plan ((j:ℝ)*(plan).width)

def window (j : Nat) := let f := frame P r saved j; (f.slice.lower,f.slice.rightCut)

theorem posted (ordinal j : Nat) (found : (rows P)[ordinal]?=some r) (within : j<ticks) :
    let id := NativeBranchHandles.rawHandle (NativeBranchHandles.index geom)
      (NativeBranchComponents.comparisonAt geom lastSite) (win lastSite).lowRank j
    (id,ordinal)∈NativeBranchPieceEvents.tickets P ∧
      ((NativeBranchAgenda.rows geom)[id]?.map (fun row => (row.time:ℝ)/32))=some (frame P r saved j).nominal := by
  refine ⟨NativeBranchPieceEvents.posts P found within,?_⟩
  rw [NativeBranchPieceEvents.read P saved within]
  simp only [Option.map_some,NativeBranchAgenda.stamp]
  congr 1
  change _=(j:ℝ)*(plan).width
  rw [width]
  push_cast
  ring

theorem bounds (j : Nat) (within : j<ticks) :
    (window P r saved j).1=(j:ℝ)*(plan).width ∧
    (window P r saved j).1≤(window P r saved j).2.endpoint ∧
    (window P r saved j).2.endpoint≤(j:ℝ)*(plan).width+(plan).width := by
  let time := (j:ℝ)*(plan).width
  have order : (j:ℝ)≤((ticks-1:Nat):ℝ) := by exact_mod_cast (show j≤ticks-1 by omega)
  have cap : time≤(plan).cap := (mul_le_mul_of_nonneg_right order (plan).positive.le).trans_eq (endTime P r saved)
  let f := frame P r saved j
  have lower : (window P r saved j).1=time := (NativeCappedContacts.lower f.active f.nominal f.lo f.hi).trans (max_self time)
  refine ⟨lower,?_,?_⟩
  · rw [lower]
    change time≤(NativeLocalCursor.cell f.active f.nominal f.lo f.hi).rightCut.endpoint
    rw [NativeCappedContacts.upper]
    exact le_min (le_add_of_nonneg_right (plan).positive.le) (le_min (le_add_of_nonneg_right (plan).positive.le) cap)
  · exact (NativeCappedContacts.upper f.active f.nominal f.lo f.hi).le.trans (min_le_left ..)

theorem admissible (g : Grid) (native : ℝ) (cap : g.cap≤(plan).cap) (j : Nat) :
    Admissible g native 0 (plan).width (window P r saved j).2 := by
  let w := (plan).width
  let time := (j:ℝ)*w
  have point : NativeAlignment.OnGrid 0 w (time+w) := ⟨j+1,by push_cast;dsimp [time];ring⟩
  have ordinary : Admissible g native 0 w (NativeSchedule.lowerCut (time+w)) := .inr ⟨rfl,point⟩
  change Admissible g native 0 w (NativeSchedule.meet (NativeSchedule.lowerCut (time+0*w+w))
    (NativeSchedule.meet (NativeSchedule.lowerCut (time+w)) ⟨(plan).cap,true⟩))
  rw [zero_mul,add_zero]
  exact NativeExteriorResidency.combine g _ _ _ _ _ ordinary
    (NativeExteriorResidency.combine g _ _ _ _ _ ordinary (.inl (.inl cap)))

/-- Only visits actually made need appear. The chronological order and all
upper cuts follow from their posted indices, including the closed cap. -/
theorem chronological (g : Grid) (native : ℝ) (cap : g.cap≤(plan).cap)
    (js : List Nat) (sub : js.Sublist (List.range ticks)) :
    Windows g native 0 (plan).width 0 (js.map (window P r saved)) := by
  have sorted := (List.pairwise_lt_range (n:=ticks)).sublist sub
  have bounded (j) (mem : j∈js) : j<ticks := List.mem_range.mp (sub.subset mem)
  have visit (xs : List Nat) (ordered : xs.Pairwise (·<·)) (fits : ∀i∈xs,i<ticks)
      (lo : ℝ) (before : ∀i∈xs,lo≤(i:ℝ)*(plan).width) :
      Windows g native 0 (plan).width lo (xs.map (window P r saved)) := by
    induction xs generalizing lo with
    | nil => trivial
    | cons i xs ih =>
      obtain ⟨after_,order⟩ := List.pairwise_cons.mp ordered
      obtain ⟨left,range,upper⟩ := bounds P r saved i (fits i List.mem_cons_self)
      refine ⟨(before i List.mem_cons_self).trans_eq left.symm,range,admissible P r saved g native cap i,
        ih order (fun k mem => fits k (List.mem_cons_of_mem _ mem)) _ ?_⟩
      intro k mem
      have apart : (i:ℝ)+1≤(k:ℝ) := by exact_mod_cast after_ k mem
      exact upper.trans (by simpa only [add_mul,one_mul] using mul_le_mul_of_nonneg_right apart (plan).positive.le)
  exact visit js sorted bounded 0 (fun i _ => mul_nonneg (Nat.cast_nonneg _) (plan).positive.le)

theorem emitted (g : Grid) (native : ℝ) (cap : g.cap≤(plan).cap) (wide : g.width≤(plan).width)
    (js : List Nat) (sub : js.Sublist (List.range ticks)) (c : Cursor) (kept : NativeCursorAlignment.Stored g native c) :
    (NativeLocalCursor.visit g (js.map (window P r saved)) c).emitted≤2*NativeLocalCursor.credit g c :=
  NativeExteriorVisits.twice g native 0 (plan).width wide 0 _ (chronological P r saved g native cap js sub) c kept

end UndirectedSSSP.NativeOrdinaryExteriorHistory
