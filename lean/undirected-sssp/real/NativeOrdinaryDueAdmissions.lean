import NativeOrdinaryClosureTime
import NativeOrdinaryActivationCase

/-! An atom with a funded original site still due cannot have retired on a previous ticket. Conservation of its real opening credit therefore gives a current callback. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryDueAdmissions
open scoped NNReal
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (Packet rows horizon)
open NativeOrdinaryService (Receipt Seed)
open NativeBranchDispatch (atom)
open NativeBranchLightGraph (input connected)
open NativeBranchAtomPrograms (start)
open NativeOrdinaryAddresses (mark)
set_option quotPrecheck false
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
set_option maxHeartbeats 1300000
set_option pp.maxSteps 3000
variable {n m h : Nat} (P : Input n m h) (r : Packet P) (saved : r∈rows P)
local notation "Child" => Fin (r.2.tail.length+1)
variable (i : Fin (r.2.tail.length+1))
local notation "rep" => (NativeBranchPieceChildren.anchors P r).get i
local notation "child" => atom P rep
local notation "plan" => NativeBranchPieceScan.compile P r saved
local notation "local_" => input P child
local notation "conn" => connected P child
local notation "src" => start P child
local notation "pts" => NativeSubatomPositiveRoutes.anchors local_ conn src 0
local notation "point" => NativeBranchAtomPrograms.site P child ∘ (pts).site
local notation "G" => OriginalSSSP.Graph P.edges
local notation "q" => NativeOrdinaryPacketService.width P r saved
local notation "pos" => (plan).positive
local notation "span" => NativeOrdinaryPacketService.spans P r saved i
local notation "K" => (NativeBareComponents.partition (NativeSubatomZeroNames.graph local_ conn src 0) (NativeSubatomZeroNames.zero local_ conn src 0)).1
local notation "wires" => NativeSubatomBusinessRows.wires local_ conn src 0
local notation "graph" => OriginalSSSP.Graph local_
local notation "tree" => NativeClippedDiscovery.tree local_ q conn src 0 4 (by decide) pos
local notation "all_" => NativeClippedDiscovery.complete local_ q conn src 0 4 (by decide) pos
local notation "clock" => (tree).erase mark
local notation "slot" => NativeOrdinaryAddresses.slots tree all_
local notation "size" => NativeOrdinaryAddresses.h K
local notation "addr" => NativeOrdinaryAddresses.address tree all_
local notation "source_" => NativeSubatomBusinessRows.handle local_ conn src 0 (LocalCopies.native src .inward)
local notation "root" => fun _ : Fin K => (0:Nat)
local notation "names" => some ∘ (tree).name mark
local notation "ports" => NativeOrdinaryWriters.ports root 0 source_
local notation "loc" => (⟨ports,names,addr⟩ : NativePhysicalCalendar.Addressing (Fin K) (Fin K) clock)
local notation "writer" => NativeOrdinaryWriters.dispatch graph (pts).site wires root 0 source_
local notation "directory" => NativeOrdinaryMeteredJob.prepare graph (pts).site wires root 0 source_
local notation "visitor" => NativeCappedIndexedJob.visitor slot loc writer
local notation "code" => NativeOrdinaryService.compile local_ conn src 0 4 (by decide) q pos span
local notation "Rec" => Receipt G P.source point
local notation "S" => NativeColdPhysical.State (Fin K) (Fin K) clock size
local notation "Session" => NativeOrdinaryService.Session local_ conn src 0 4 (by decide) q pos span
local notation "frame" => NativeOrdinaryExteriorHistory.frame P r saved
local notation "begin_" => NativeOrdinaryService.begin local_ conn src 0 4 (by decide) q pos span
local notation "step_" => NativeOrdinaryService.step local_ conn src 0 4 (by decide) q pos span
local notation "ready" => NativeOrdinaryService.Ready local_ conn src 0 4 (by decide) q pos span

local notation "sample" => NativePhysicalCalendar.Sample (Fin K) (Fin K) clock

local notation "shape" => Classical.choice (NativeOrdinaryService.shape local_ conn src 0 4 (by decide) q pos span)
local notation "ticks" => NativeBranchPayments.count (NativeBranchCalendarGeometry.ofInput P) (horizon P r)
local notation "parent" => fun j => NativeClockMachine.Parent.localCell (frame j)
local notation "business" => NativeOrdinaryWriters.writers graph (pts).site wires root
local notation "origin" => (⟨id,id⟩ : NativeClockPhysical.Path clock clock)

local notation "valid_" => NativeOrdinaryTemporalProgram.ValidCache local_ conn src 0 4 (by decide) q pos span
local notation "execute" => NativeOrdinaryPacketService.execute P r saved i

open NativeOrdinaryDistributedAgenda (entry registered offsets)
local notation "dist" => NativeBranchDispatch.distance P
local notation "idx" => NativeBranchAtomPrograms.index P child
local notation "home" => NativeBranchAtomPrograms.site P child
local notation "handle" => NativeSubatomBusinessRows.handle local_ conn src 0
local notation "inward" => fun (y : Fin n) => handle (LocalCopies.native (idx y) .inward)

theorem price (y : Fin n) (own : atom P y=child) : dist (point (inward y))=dist y := by
  let cp := LocalCopies.native (idx y) .inward
  let leg := NativeOrdinaryPacketService.project P r i (NativeSubatomBusinessRows.approach local_ conn src 0 cp)
  have last : home (idx y)=y := NativeInducedParts.site_index P.edges (NativeBranchDispatch.flags P) own
  have fw : OriginalOutput.OriginalWalk G (point (inward y)) y 0 := by
    have at_ : OriginalOutput.OriginalWalk G (point (inward y)) (home (idx y)) 0 := leg.walk
    rwa [last] at at_
  have bw : OriginalOutput.OriginalWalk G y (point (inward y)) 0 := by
    have at_ : OriginalOutput.OriginalWalk G (home (idx y)) (point (inward y)) 0 := leg.back.walk
    rwa [last] at at_
  apply le_antisymm
  · simpa only [add_zero] using (NativeBranchDispatch.exact P (point (inward y))).2 _ ((NativeBranchDispatch.exact P y).1.append bw)
  · simpa only [add_zero] using (NativeBranchDispatch.exact P y).2 _ ((NativeBranchDispatch.exact P (point (inward y))).1.append fw)

local notation "A" => Fin (NativeBranchAgenda.rows (NativeBranchCalendarGeometry.ofInput P)).length
local notation "I" => Fin (rows P).length
local notation "stream" => NativeOrdinaryTicketDispatch.stream P
local notation "prefix_" => NativeOrdinaryPublishedLabels.prefix_ P
variable (k : I)
local notation "p" => entry P k
local notation "ok" => registered P k
local notation "C" => Fin ((p).2.tail.length+1)
local notation "rep_" => fun (c : C) => (NativeBranchPieceChildren.anchors P p).get c
local notation "clock_" => NativeOrdinaryExteriorHistory.frame P p ok
local notation "w_" => (NativeBranchPieceScan.compile P p ok).width
local notation "jOf" => fun (a : A) => a.val-(offsets P).get k
local notation "log_" => NativeOrdinaryPublishedLabels.calls P p ok
local notation "st" => NativeOrdinaryDistributedHistory.execute P

theorem closure (past rest : List (A×Nat)) (a : A) (ticket : past++(a,k.val)::rest=stream)
    (c : C) (y : Fin n) (own : atom P y=atom P (rep_ c))
    (closed : NativeOrdinaryActivationCase.ClosedAt P k c past a) :
    (dist y:ℝ)<(jOf a:ℝ)*w_+w_ := by
  obtain ⟨call,logged,idxEq,done_⟩ := closed
  subst c
  let j := jOf a
  let child_ := atom P (rep_ call.memo.1)
  let copy_ := LocalCopies.native (NativeBranchAtomPrograms.index P child_ y) .inward
  let target := NativeSubatomBusinessRows.handle (input P child_) (connected P child_) (start P child_) 0 copy_
  obtain ⟨e,seen,named⟩ := (NativeOrdinaryRetiringCalls.retired P past rest a k ticket call logged).1 done_ target
  have below := (NativeOrdinaryClosureTime.actual P past rest a k ticket call logged) e seen
  have cert := NativeOrdinaryRetainedInbox.callback P past a k call logged
  have lower := (cert.1.2.actual e seen).2.2.2.1
  rw [named] at lower
  have coincides := price P p call.memo.1 y own
  rw [coincides] at lower
  exact lower.trans_lt below

theorem visiting (past rest : List (A×Nat)) (a : A) (ticket : past++(a,k.val)::rest=stream)
    (i : C) (y : Fin n) (owned : atom P y=atom P (rep_ i)) (due : (clock_ (jOf a)).slice.Contains (dist y:ℝ))
    (paid : ((st past).shared.banks.read (p).1).store.machine.key y≤(dist y:ℝ))
    (smaller : ∀(c : C) (v : Fin n),atom P v=atom P (rep_ c) → dist v<dist y → NativeOrdinaryPastOpenings.StartedBy P k c (dist v:ℝ)) :
    ∃c∈log_ (jOf a) ((prefix_ past).caches.read k) (prefix_ past).shared,c.memo.1=i := by
  let t := prefix_ past
  let j := jOf a
  let op := NativeOrdinaryOutputSweep.compile P p ok
  have opened := NativeOrdinaryFundedOpenings.visited P k past rest a ticket i y owned due paid smaller
  rw [←NativeOrdinaryRetirementOrder.prefix P past] at opened
  have erase := congrArg Prod.fst (NativeOrdinaryOutputSweep.tick P p ok j (t.caches.read k) t.shared)
  have ran : (op.tick j (t.caches.read k) t.shared).1.opened.get i=true := by rw [erase];exact opened
  rcases NativeOrdinaryActivationCase.called P k i past a ran with early|found
  · obtain ⟨xs,b,ys,equal,finished⟩ := early
    have whole : xs++(b,k.val)::(ys++(a,k.val)::rest)=stream := by
      rw [←ticket,equal];simp only [List.append_assoc,List.cons_append]
    have strict := closure P k xs (ys++(a,k.val)::rest) b whole i y owned finished
    have head := (NativeOrdinaryRetiringCalls.ordinal P xs (ys++(a,k.val)::rest) b k whole).1
    have tail := (NativeOrdinaryRetiringCalls.ordinal P past rest a k ticket).1
    let filter_ := NativeOrdinaryDistributedTickets.read P k
    have occurs : filter_ (b,k.val)=some (jOf b) := by simp [filter_,NativeOrdinaryDistributedTickets.read]
    change (xs.filterMap filter_).length=jOf b at head
    change (past.filterMap filter_).length=j at tail
    rw [equal,List.filterMap_append,List.filterMap_cons,occurs] at tail
    simp only [List.length_append,List.length_cons] at tail
    have less : jOf b+1≤j := by omega
    have sep : (jOf b:ℝ)+1≤j := by exact_mod_cast less
    have bound := mul_le_mul_of_nonneg_right sep (NativeBranchPieceScan.compile P p ok).positive.le
    rw [add_mul,one_mul] at bound
    exact False.elim (strict.not_ge (bound.trans ((NativeBranchPieceScan.contains _ _ _).mp due).1))
  · exact found

theorem current (past rest : List (A×Nat)) (a : A) (ticket : past++(a,k.val)::rest=stream)
    (i : C) (y : Fin n) (owned : atom P y=atom P (rep_ i)) (due : (clock_ (jOf a)).slice.Contains (dist y:ℝ))
    (paid : ((st past).shared.banks.read (p).1).store.machine.key y≤(dist y:ℝ))
    (smaller : ∀(c : C) (v : Fin n),atom P v=atom P (rep_ c) → dist v<dist y → NativeOrdinaryColdObstruction.Attained P k c v) :
    ∃c∈log_ (jOf a) ((prefix_ past).caches.read k) (prefix_ past).shared,c.memo.1=i := by
  apply visiting P k past rest a ticket i y owned due paid
  intro c v who less
  obtain ⟨book,e,logged,bound⟩ := smaller c v who less
  exact NativeOrdinaryPastOpenings.archive P k c book e logged (dist v:ℝ) bound

/-- The occurrence generated by this funded ticket already suffices for every later cold-descent test. -/
theorem started (past rest : List (A×Nat)) (a : A) (ticket : past++(a,k.val)::rest=stream)
    (i : C) (y : Fin n) (owned : atom P y=atom P (rep_ i)) (due : (clock_ (jOf a)).slice.Contains (dist y:ℝ))
    (paid : ((st past).shared.banks.read (p).1).store.machine.key y≤(dist y:ℝ))
    (smaller : ∀(c : C) (v : Fin n),atom P v=atom P (rep_ c) → dist v<dist y →
      NativeOrdinaryPastOpenings.StartedBy P k c (dist v:ℝ)) :
    NativeOrdinaryPastOpenings.StartedBy P k i (dist y:ℝ) :=
  ⟨past,a,rest,ticket,((NativeBranchPieceScan.contains _ _ _).mp due).1,
    visiting P k past rest a ticket i y owned due paid smaller⟩

end UndirectedSSSP.NativeOrdinaryDueAdmissions
