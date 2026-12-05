import NativeOrdinarySuffixPublication
import NativeOrdinaryPacketLocations
import NativeOrdinaryArchiveEmission
import NativeOrdinaryOrderedTickets

/-! At the start of a tight light suffix, locate the real initial offer or
the earlier exterior callback. Strict induction is needed only at lower
original distances. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryDueOrigins
open scoped NNReal
open NativeSmallBranchInput (Input)
open NativeBranchDispatch (atom distance)
open NativeBranchPieceCalendars (rows)
open NativeOrdinaryDistributedAgenda (entry registered)
open NativeOrdinarySuffixPublication (Settled)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
set_option quotPrecheck false
set_option maxHeartbeats 1600000
variable {n m h : Nat} (P : Input n m h)
local notation "I" => Fin (rows P).length
local notation "kid" => fun (k : I) => Fin ((entry P k).2.tail.length+1)
local notation "rep" => fun (k : I) (i : kid k) => (NativeBranchPieceChildren.anchors P (entry P k)).get i
local notation "dist" => distance P
local notation "rad" => NativeSmallBranchMetrics.radius P
local notation "home" => NativeBranchAtomPrograms.site P

theorem zero_distance (u : Fin n) (zero : rad u=0) : dist u=0 := by
  apply le_antisymm _ (zero_le _)
  exact ((NativeBranchDispatch.metric P).seedLower u).trans_eq (NativeOrdinaryZeroIngress.zero P u zero)

theorem capture (z : Fin n) (k : I) (i : kid k) (own : atom P z=atom P (rep k i))
    (root : NativeOrdinaryLightSuffix.Beginning P z)
    (below : ∀u,dist u<dist z → Settled P u) : NativeOrdinaryEnvelopeBirth.Captured P k i z := by
  have listed := NativeOrdinaryPacketLocations.site P k i z own
  have pos := (NativeBranchPieceCalendars.matched P (registered P k) listed).2
  obtain ⟨past,b,rest,last,due⟩ := NativeOrdinaryHandlePrices.posted P k z listed
  have early (l : kid k) (v : Fin n) (atV : atom P v=atom P (rep k l)) (lt : dist v<dist z) :=
    (below v lt k l atV).1
  rcases root with seed|⟨u,id,edge,off,tight⟩
  · exact NativeOrdinaryEnvelopeRoots.tree P past rest b k i last z own seed listed due early
  · have positive := NativeOrdinaryPacketLocations.positive_edge P edge off pos
    have less : dist u<dist z := (lt_add_of_pos_right (dist u) positive).trans_eq tight
    by_cases silent : rad u=0
    · obtain ⟨letter,hit,dest,price,_⟩ := NativeOrdinaryZeroIngress.emitted P u z id silent pos edge
      subst z
      rw [zero_distance P u silent,zero_add] at tight
      exact NativeOrdinaryEnvelopeRoots.boot P past rest b k i last letter hit own (price.trans tight) listed due early
    · obtain ⟨l,slot,atU⟩ := NativeOrdinaryPacketLocations.locate P u (lt_of_le_of_ne (zero_le _) (Ne.symm silent))
      obtain ⟨book⟩ := NativeOrdinaryRetiredArchive.returned P l slot
      obtain ⟨cp,name,paid⟩ := (below u less l slot atU).2 book
      obtain ⟨before_,a,after_,first,sourceCell,c,logged,letter,sent,dest,fare⟩ :=
        NativeOrdinaryArchiveEmission.emitted P l slot book cp paid z id (name.symm ▸ edge) off
      rw [name] at sourceCell fare
      have inU := NativeOrdinaryPacketLocations.site P l slot u atU
      obtain ⟨mid,same⟩ := NativeOrdinaryOrderedTickets.deferred P before_ past a b l k after_ rest
        first last u z id edge off inU listed sourceCell due tight.le
      subst past
      subst z
      exact NativeOrdinaryEnvelopeRoots.cross P before_ mid rest a b l k i last c logged letter sent
        own (fare.trans tight) listed due early

end UndirectedSSSP.NativeOrdinaryDueOrigins
