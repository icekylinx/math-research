import NativeOrdinaryMailOwners
import NativeOrdinaryOrderedTickets

/-! Every positive-radius original vertex belongs to one real row and one
physical child of that row. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryPacketLocations
open NativeSmallBranchInput (Input)
open NativeBranchDispatch (atom)
open NativeOrdinaryDistributedAgenda (entry registered)
open NativeBranchPieceCalendars (rows)
set_option quotPrecheck false
set_option maxHeartbeats 1400000
variable {n m h : Nat} (P : Input n m h)
local notation "I" => Fin (rows P).length
local notation "C" => fun (k : I) => Fin ((entry P k).2.tail.length+1)
local notation "rep" => fun (k : I) (i : C k) => (NativeBranchPieceChildren.anchors P (entry P k)).get i

open scoped NNReal
open NativeBranchDispatch (representative)
open NativeBranchPieceCalendars (sites)
local notation "rad" => NativeSmallBranchMetrics.radius P
local notation "geom" => NativeBranchCalendarGeometry.ofInput P
local notation "win" => (NativeBranchWindows.windows geom).get

theorem site (k : I) (i : C k) (x : Fin n) (same : atom P x=atom P (rep k i)) : x∈sites P (entry P k) := by
  have known : rep k i∈(entry P k).2.sites := List.get_mem (entry P k).2.sites ⟨i.val,i.isLt⟩
  exact List.mem_flatMap.mpr ⟨_,known,(NativeBareComponents.group_at ..).mpr same⟩

theorem locate (x : Fin n) (positive : 0<rad x) :
    ∃(k : I) (i : C k),atom P x=atom P (rep k i) := by
  let y := representative P (atom P x)
  let carrier := NativeBranchPieces.piece P y
  have owner : atom P y=atom P x := (NativeRadialSCC.valid _).root _
  have low : 0<(win x).low := by
    by_contra! bad
    have z : (win x).low=0 := le_antisymm bad zero_le
    have lim := (NativeBranchWindows.brackets geom positive).2.1
    rw [z,mul_zero] at lim
    exact (not_lt_of_ge zero_le) lim
  have posY : 0<rad y := by
    have same := NativeBranchLightGraph.width P owner
    exact (low.trans_eq same.symm).trans_le (NativeBranchWindows.low_le geom y)
  have inInput : y∈NativeBranchPieceCalendars.input P carrier :=
    (NativeBranchPieceCalendars.input_at P carrier y).mpr ⟨congrArg (representative P) owner,rfl,posY⟩
  rw [←NativeBranchWidthRuns.expand (NativeBranchPieceCalendars.rank P) (NativeBranchPieceCalendars.input P carrier)] at inInput
  obtain ⟨part,listed,hit⟩ := List.mem_flatMap.mp inInput
  let packet : NativeBranchPieceCalendars.Packet P := ⟨carrier,part⟩
  have saved : packet∈rows P := (NativeBranchPieceCalendars.present P).mpr listed
  obtain ⟨k,read_⟩ := List.mem_iff_get.mp saved
  obtain ⟨i,name⟩ := List.mem_iff_get.mp hit
  have eq : entry P k=packet := read_
  let kid : C k := ⟨i.val,by rw [eq];exact i.isLt⟩
  have named : rep k kid=y := by
    change (entry P k).2.sites[kid.val]=y
    simpa only [kid,eq] using name
  exact ⟨k,kid,by rw [named];exact owner.symm⟩

theorem positive_edge {x y : Fin n} {id : Fin m} (edge : LocalArms.Uses P.edges x id y)
    (off : (NativeBranchDispatch.flags P).get id=false) (pos : 0<rad y) : 0<(P.edges.get id).weight := by
  by_contra! le
  have zero : (P.edges.get id).weight=0 := le_antisymm le zero_le
  have high : 0<(win y).low := by
    by_contra! empty
    have z : (win y).low=0 := le_antisymm empty zero_le
    have lim := (NativeBranchWindows.brackets geom pos).2.1
    rw [z,mul_zero] at lim;exact (not_lt_of_ge zero_le) lim
  have on := (NativeBranchDispatch.internal P edge).mpr (by rw [zero,mul_zero];exact high.trans_le (le_max_right _ _))
  exact Bool.noConfusion (on.symm.trans off)

end UndirectedSSSP.NativeOrdinaryPacketLocations
