import NativeOrdinaryLightTape
import NativeOrdinaryEnvelopeRoots

/-! A captured entrance and its tight numbered light suffix publish the
terminal copy in the very same retired packet archive. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinarySuffixPublication
open scoped NNReal
open NativeSmallBranchInput (Input)
open NativeBranchDispatch (atom distance flags)
open NativeBranchPieceCalendars (rows)
open NativeOrdinaryDistributedAgenda (entry)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
set_option quotPrecheck false
set_option maxHeartbeats 1400000
variable {n m h : Nat} (P : Input n m h)
local notation "I" => Fin (rows P).length
local notation "kid" => fun (k : I) => Fin ((entry P k).2.tail.length+1)
local notation "rep" => fun (k : I) (i : kid k) => (NativeBranchPieceChildren.anchors P (entry P k)).get i
local notation "dist" => distance P
local notation "started" => NativeOrdinaryPastOpenings.StartedBy P
local notation "vertices" => NativeBranchAtomPrograms.vertices P
local notation "idx" => NativeBranchAtomPrograms.index P
local notation "home" => NativeBranchAtomPrograms.site P

def Settled (y : Fin n) : Prop := ∀(k : I) (i : kid k),atom P y=atom P (rep k i) →
  started k i (dist y:ℝ) ∧ ∀book : NativeOrdinaryRetiredArchive.Archive P k i,
    ∃cp : LocalCopies.Copy (vertices (atom P (rep k i))),
      home (atom P (rep k i)) cp.site=y ∧ NativeOrdinaryLightWords.Reached P k i book cp

theorem finish (k : I) (i : kid k) (x y : Fin n) (w : ℝ≥0)
    (route : NativeOrdinaryLightSuffix.Light P x y w) (total : dist x+w=dist y)
    (own : atom P y=atom P (rep k i)) (capture : NativeOrdinaryEnvelopeBirth.Captured P k i x) :
    started k i (dist y:ℝ) ∧ ∀book : NativeOrdinaryRetiredArchive.Archive P k i,
    ∃cp : LocalCopies.Copy (vertices (atom P (rep k i))),
      home (atom P (rep k i)) cp.site=y ∧ NativeOrdinaryLightWords.Reached P k i book cp := by
  let a := atom P (rep k i)
  have atX : atom P x=a := (NativeOrdinaryLightSuffix.Light.owner P route).trans own
  have atY : atom P y=a := own
  have first : home a (idx a x)=x := NativeInducedParts.site_index P.edges (flags P) atX
  have last : home a (idx a y)=y := NativeInducedParts.site_index P.edges (flags P) atY
  constructor
  · obtain ⟨past,b,rest,whole,start,c,logged,slot,_⟩ := capture
    have le : dist x≤dist y := (le_add_of_nonneg_right (zero_le w)).trans_eq total
    exact ⟨past,b,rest,whole,start.trans (by exact_mod_cast le),c,logged,slot⟩
  · intro book
    have entry_ := NativeOrdinaryEnvelopeRoots.archived P k i x atX capture book
    have tape := NativeOrdinaryLightTape.compile P a route atX
    by_cases has : 0<(NativeBranchLightGraph.ids P a).length
    · obtain ⟨N,v,id,hx,hy,used,price⟩ := NativeOrdinaryLightTape.numbered ⟨0,has⟩ tape
      have tight : dist (home a (v 0))+NativeSubatomBusinessRows.weight (NativeBranchLightGraph.input P a)
            (LocalWords.slice id 0 N)=dist (home a (v N)) := by rw [hx,hy,first,last,price,total]
      obtain ⟨cp,point,paid⟩ := NativeOrdinaryLightWords.segment P k i book v id N used tight (hx.symm ▸ entry_)
      exact ⟨cp,by rw [point,hy,last],paid⟩
    · have empty := NativeOrdinaryLightTape.empty (Nat.eq_zero_of_not_pos has) tape
      exact ⟨LocalCopies.native (idx a x) .inward,(congrArg (home a) empty.1).trans last,entry_⟩

end UndirectedSSSP.NativeOrdinarySuffixPublication
