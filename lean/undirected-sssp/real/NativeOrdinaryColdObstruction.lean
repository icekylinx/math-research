import NativeOrdinaryObservedMiss
import NativeOrdinaryStaleRanges

/-! If a funded original site remains in a cold range after its due ticket,
the same failed query locates a strictly cheaper original vertex whose own
atom has no sample by that vertex's distance in any observed archive. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryColdObstruction
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (rows)
open NativeOrdinaryDistributedAgenda (entry registered offsets)
open NativeBranchDispatch (distance atom)
open NativeColdIntervals (Includes)
open NativeCappedFinalRoster (Piece raw)
open NativeOrdinaryWorldSweep (Acc sweep)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
set_option quotPrecheck false
set_option maxHeartbeats 1600000
variable {n m h : Nat} (P : Input n m h) (k : Fin (rows P).length)
local notation "r" => entry P k
local notation "saved" => registered P k
local notation "plan" => NativeBranchPieceScan.compile P r saved
local notation "band" => NativeOrdinaryPieceGeometry.bands P r saved
local notation "H" => NativeBranchPieceAccess.height P (r).1
local notation "C" => Fin ((r).2.tail.length+1)
local notation "M" => NativeOrdinaryDistributedSweep.Memo P r saved
local notation "d" => NativeOrdinaryDistributedSweep.driver P r saved
local notation "op" => NativeOrdinaryDistributedSweep.compile P r saved
local notation "f" => NativeOrdinaryExteriorHistory.frame P r saved
local notation "A" => Fin (NativeBranchAgenda.rows (NativeBranchCalendarGeometry.ofInput P)).length
local notation "st" => NativeOrdinaryDistributedHistory.execute P
local notation "queue" => NativeOrdinaryTicketDispatch.stream P
local notation "rep" => fun (c : C) => (NativeBranchPieceChildren.anchors P r).get c
local notation "jOf" => fun (a : A) => a.val-(offsets P).get k

def Attained (i : C) (v : Fin n) := ∃book : NativeOrdinaryRetiredArchive.Archive P k i,
  ∃e∈book.resident.state.samples,e.reading.event.key≤(distance P v:ℝ)

theorem blocked (past tail : List (A×Nat)) (a : A) (ticket : past++(a,k.val)::tail=queue)
    (y : Fin n) (leaf : NativeSplitBlocks.Index H) (named : (plan).slots.names.get leaf=some y)
    (due : (f (jOf a)).slice.Contains (distance P y:ℝ))
    (paid : ((st past).shared.banks.read (r).1).store.machine.key y≤(distance P y:ℝ)) :
    let s := st past
    let out := (op).tick (jOf a) (s.caches.read k) s.shared
    ∃parts,out.1.items=parts.map (raw band) ∧
      ∀(l t : C) (order : l.val≤t.val),Piece.cold l t order∈parts →
        Includes ((band).span l t order) leaf →
        ∃(c : C) (v : Fin n),l.val≤c.val ∧ c.val≤t.val ∧ atom P v=atom P (rep c) ∧
          distance P v<distance P y ∧ ¬NativeOrdinaryPastOpenings.StartedBy P k c (distance P v:ℝ) := by
  let s := st past
  let cache := s.caches.read k
  let j := jOf a
  let out := (op).tick j cache s.shared
  let base : Acc (NativeOrdinaryDistributedSweep.Shared P) M H (r).2.tail.length :=
    ⟨s.shared,cache.opened,[],0,0,0,0⟩
  have shape := (NativeOrdinaryDistributedWaiting.current P r saved j cache s.shared
    (NativeOrdinaryDistributedCallBounds.once P past a k) (NativeOrdinaryDistributedWaiting.history P past k)
    (fun x => (NativeOrdinaryWorldEffects.reached P past _ x).1)).1
  obtain ⟨parts,stored,form⟩ := shape
  refine ⟨parts,stored,?_⟩
  intro l t order present inside
  let q := (band).span l t order
  have retained : NativeColdOrder.Item.cold q∈out.1.items := by
    rw [stored]
    exact List.mem_map.mpr ⟨_,present,rfl⟩
  obtain ⟨w,bits,mask,world,bank,idle,failed,mono⟩ :=
    NativeOrdinaryObservedMiss.actual P k past a y (distance P y:ℝ) paid q retained
  have unused (c : C) (left : l.val≤c.val) (right : c.val≤t.val) : out.1.opened.get c=false :=
    NativeOrdinaryStaleRanges.cold form present left right
  have free (c : C) (left : l.val≤c.val) (right : c.val≤t.val) : bits.get c=false := by
    cases eq : bits.get c with
    | false => rfl
    | true => exact False.elim (Bool.noConfusion ((mono c eq).symm.trans (unused c left right)))
  let physical := w.banks.read (r).1
  have tested := NativeOrdinaryDeadlineProbe.winner P k j q bits physical mask bank.1 bank.2 idle
    leaf y inside named (distance P y:ℝ) due world.2.2 (world.2.1 (r).1)
    (NativeOrdinaryBandDirectory.resolve P k l t order bits free)
  rcases tested with ⟨p,chosen,_⟩|⟨v,x,located,at_,less⟩
  · change (NativeColdForce.step (plan).slots #[] (plan).gaps (plan).child (f j) q bits physical).pivot=none at failed
    exact False.elim (Option.noConfusion (failed.symm.trans chosen))
  · obtain ⟨c,left,right,inRow⟩ := NativeOrdinaryBandDirectory.cover band l t order x located
    obtain ⟨z,atZ,owner,_⟩ := NativeOrdinaryBandDirectory.resident P k c x (by
      rw [NativeOrdinaryPieceGeometry.indexed P r saved c];exact inRow)
    have equal : z=v := Option.some.inj (atZ.symm.trans at_)
    subst z
    have cheap : (distance P v:ℝ)<(j:ℝ)*(plan).width := lt_of_le_of_lt (world.1.1 (r).1 v) less
    have side := (NativeBranchPieceScan.contains plan _ _).mp due
    refine ⟨c,v,left,right,owner,by exact_mod_cast cheap.trans_le side.1,?_⟩
    intro opened
    have before : cache.opened.get c=true := by
      change ((st past).caches.read k).opened.get c=true
      rw [←NativeOrdinaryRetirementOrder.prefix P past]
      exact NativeOrdinaryPastOpenings.before P k c past tail a ticket (distance P v:ℝ) opened cheap
    have still : out.1.opened.get c=true := NativeOrdinaryStickyMasks.swept (d j)
      (NativeOrdinaryDistributedProbeLedger.valid P r saved j) cache.items base c before
    exact Bool.noConfusion (still.symm.trans (unused c left right))

theorem missing (past tail : List (A×Nat)) (a : A) (ticket : past++(a,k.val)::tail=queue)
    (y : Fin n) (leaf : NativeSplitBlocks.Index H) (named : (plan).slots.names.get leaf=some y)
    (due : (f (jOf a)).slice.Contains (distance P y:ℝ))
    (paid : ((st past).shared.banks.read (r).1).store.machine.key y≤(distance P y:ℝ)) :
    let s := st past
    let out := (op).tick (jOf a) (s.caches.read k) s.shared
    ∃parts,out.1.items=parts.map (raw band) ∧
      ∀(l t : C) (order : l.val≤t.val),Piece.cold l t order∈parts →
        Includes ((band).span l t order) leaf →
        ∃(c : C) (v : Fin n),l.val≤c.val ∧ c.val≤t.val ∧ atom P v=atom P (rep c) ∧
          distance P v<distance P y ∧ ¬Attained P k c v := by
  obtain ⟨parts,list,found⟩ := blocked P k past tail a ticket y leaf named due paid
  refine ⟨parts,list,?_⟩
  intro l t order present inside
  obtain ⟨c,v,low,high,owner,smaller,notStarted⟩ := found l t order present inside
  refine ⟨c,v,low,high,owner,smaller,?_⟩
  rintro ⟨book,e,logged,bound⟩
  exact notStarted (NativeOrdinaryPastOpenings.archive P k c book e logged (distance P v:ℝ) bound)

end UndirectedSSSP.NativeOrdinaryColdObstruction
