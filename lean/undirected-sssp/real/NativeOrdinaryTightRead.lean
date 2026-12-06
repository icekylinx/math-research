import DirectReceipts
import NativeOrdinaryHandlePrices
import NativeOrdinaryRetirementOrder

/-! An actual numbered tight wire whose tail fired at its original distance
precedes its distinct reported head. Its direct price is present in the
head's own snapshot and thus in the fresh original-copy output. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryTightRead
open scoped NNReal
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (Packet rows)
open NativeBranchDispatch (atom)
open NativeBranchLightGraph (input connected)
open NativeBranchAtomPrograms (start)
open NativeOrdinaryAddresses (mark)
set_option quotPrecheck false
set_option maxHeartbeats 600000
section Archive

variable {V I W D : Type} {k m w : Nat} (graph : OriginalOutput.Graph V ℝ≥0 I) (sites : Fin k→V)
  (wires : Vector (NativeSubatomBusinessRows.Wire (Fin k) m) w) (owners : Fin k→Nat)
variable {ambient : OriginalOutput.Graph W ℝ≥0 D} {src : W} {point : Fin k→W}
variable (dist : W→ℝ≥0) {tree : MarkTree.Tree ℝ} (name : MarkTree.Site tree→Option (Fin k))

structure Records (b : ClosedPhysicalRoot.Book (Fin k) (Fin k))
    (ss : List (NativePhysicalCalendar.Sample (Fin k) (Fin k) tree)) : Prop where
  costs : PhysicalBusiness.Feasible ambient src point b.physical.direct
  writes : DirectReceipts.History (NativeOrdinaryWriters.writers graph sites wires owners) b
  actual : ∀ o∈ss, name o.reading.address=some o.handle ∧ o.reading.event.address=o.handle.val ∧
    o.before=o.snapshot ∧ (dist (point o.handle):ℝ)≤o.reading.event.key ∧
    PhysicalBusiness.Feasible ambient src point o.before.direct ∧ (o.reading.event,o.snapshot)∈b.samples
  order : ss.Pairwise (fun u v => v.reading.event.serial<u.reading.event.serial)

end Archive

variable {n m h : Nat} (P : Input n m h) (r : Packet P) (saved : r∈rows P)
variable (i : Fin (r.2.tail.length+1))
local notation "child" => atom P ((NativeBranchPieceChildren.anchors P r).get i)
local notation "V" => NativeBranchAtomPrograms.vertices P child
local notation "home" => NativeBranchAtomPrograms.site P child
local notation "plan" => NativeBranchPieceScan.compile P r saved
local notation "local_" => input P child
local notation "conn" => connected P child
local notation "start_" => start P child
local notation "pts" => NativeSubatomPositiveRoutes.anchors local_ conn start_ 0
local notation "siteAt_" => home ∘ (pts).site
local notation "G" => OriginalSSSP.Graph P.edges
local notation "q" => NativeOrdinaryPacketService.width P r saved
local notation "pos" => (plan).positive
local notation "span" => NativeOrdinaryPacketService.spans P r saved i
local notation "tree" => NativeClippedDiscovery.tree local_ q conn start_ 0 4 (Nat.zero_lt_succ 3) pos
local notation "clock" => (tree).erase mark
local notation "K" => (NativeBareComponents.partition (NativeSubatomZeroNames.graph local_ conn start_ 0) (NativeSubatomZeroNames.zero local_ conn start_ 0)).1
local notation "sample" => NativePhysicalCalendar.Sample (Fin K) (Fin K) clock
local notation "handle" => NativeSubatomBusinessRows.handle local_ conn start_ 0
local notation "roads" => fun j => NativeOrdinaryPacketService.project P r i (NativeSubatomBusinessRows.issued local_ conn start_ 0 j)

local notation "wire" => NativeSubatomBusinessRows.wires local_ conn start_ 0
local notation "graph" => OriginalSSSP.Graph local_
local notation "full" => NativeClippedDiscovery.complete local_ q conn start_ 0 4 (Nat.zero_lt_succ 3) pos
local notation "address" => NativeOrdinaryAddresses.address tree full
local notation "root" => fun _ : Fin K => (0:Nat)
local notation "names" => some ∘ (tree).name mark
local notation "dist" => NativeBranchDispatch.distance P
local notation "records" => Records (ambient:=G) (src:=P.source) (point:=siteAt_)
  graph (pts).site wire root dist names
local notation "barrier" => ProxyCalendar.ObservedForest.barrier
local notation "reverse" => NativeOrdinaryTemporalProgram.ReverseBound

private theorem ordered {X : Type} {R S : X → X → Prop} {xs : List X} (one : xs.Pairwise R) (two : xs.Pairwise S)
    {u v : X} (hu : u∈xs) (hv : v∈xs) (diff : u≠v) : (R u v ∧ S u v) ∨ (R v u ∧ S v u) := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨a,aa⟩ := List.pairwise_cons.mp one
    obtain ⟨b,bb⟩ := List.pairwise_cons.mp two
    rcases List.mem_cons.mp hu with rfl | past
    · rcases List.mem_cons.mp hv with equal | rest
      · exact False.elim (diff equal.symm)
      · exact .inl ⟨a _ rest,b _ rest⟩
    · rcases List.mem_cons.mp hv with rfl | rest
      · exact .inr ⟨a _ past,b _ past⟩
      · exact ih aa bb past rest

private theorem written (j : Fin (NativeSubatomProgram.rows local_ conn start_ 0).length) (f : ProxyCalendar.Fire)
    (snapshot : PhysicalBusiness.Body (Fin K)) (z : ℝ≥0) (address_ : f.address=((wire).get j).tail.val)
    (price : snapshot.direct ((wire).get j).tail=some z) :
    DirectReceipts.Written (NativeOrdinaryWriters.writers graph (pts).site wire root)
      (f,snapshot) ((wire).get j).head .direct (z+((wire).get j).weight) := by
  let batch := NativeOrdinaryWriters.batch graph (pts).site wire root j
  have installed : batch∈(NativeOrdinaryWriters.writers graph (pts).site wire root).batches :=
    List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩
  refine ⟨⟨batch,installed,z,?_,Sum.inr j,((wire).get j).weight,
    NativeOrdinaryWriters.incidence graph (pts).site wire j,List.mem_cons_self,rfl⟩⟩
  refine ExteriorWrites.direct_source batch f snapshot z ?_ price
  change PhysicalBusiness.Donor.direct ((wire).get j).tail.val=.direct f.address
  rw [address_]

theorem received (b : ClosedPhysicalRoot.Book (Fin K) (Fin K)) (ss : List sample)
    (hist : records b ss) (time : ss.Pairwise reverse)
    (j : Fin (NativeSubatomProgram.rows local_ conn start_ 0).length) (tail head : sample) (logged : tail∈ss) (seen : head∈ss)
    (from_ : tail.handle=((wire).get j).tail) (to_ : head.handle=((wire).get j).head)
    (tight : dist (siteAt_ tail.handle)+((wire).get j).weight=dist (siteAt_ head.handle))
    (priced : tail.before.direct tail.handle=some (dist (siteAt_ tail.handle)))
    (early : tail.reading.event.key≤(dist (siteAt_ tail.handle):ℝ)) :
    head.before.direct head.handle=some (dist (siteAt_ head.handle)) := by
  by_cases same : tail=head
  · subst head
    exact priced
  obtain ⟨namedA,idA,snapA,lowerA,okA,atA⟩ := hist.actual tail logged
  obtain ⟨namedB,idB,snapB,lowerB,okB,atB⟩ := hist.actual head seen
  have addrA : address tail.handle=tail.reading.address := by
    have at_ := Option.some.inj namedA
    rw [←at_]
    exact NativeOrdinaryAddresses.inverse tree full _
  have addrB : address head.handle=head.reading.address := by
    have at_ := Option.some.inj namedB
    rw [←at_]
    exact NativeOrdinaryAddresses.inverse tree full _
  obtain bad|good := ordered time hist.order logged seen same
  · have paid := NativeOrdinaryHandlePrices.paid P r saved i j
    rw [←from_,←to_,addrA,addrB] at paid
    have equal : (dist (siteAt_ tail.handle):ℝ)+(((wire).get j).weight:ℝ)=(dist (siteAt_ head.handle):ℝ) := by exact_mod_cast tight
    have late := lt_of_lt_of_le bad.1 (add_le_add early paid)
    exact False.elim ((not_lt_of_ge lowerB) (late.trans_eq equal))
  · have addressed : tail.reading.event.address=((wire).get j).tail.val := idA.trans (congrArg Fin.val from_)
    have original : tail.snapshot.direct ((wire).get j).tail=some (dist (siteAt_ tail.handle)) := by
      rw [←from_,←snapA]
      exact priced
    have note := written P r i j tail.reading.event tail.snapshot _ addressed original
    obtain ⟨v,read,cheap⟩ := hist.writes.thenRead _ atA _ atB good.2 _ .direct _ note
    change head.snapshot.direct ((wire).get j).head=some v at read
    rw [←snapB,←to_] at read
    have valid := (NativeBranchDispatch.exact P _).2 _ (okB _ _ read)
    rw [tight] at cheap
    exact le_antisymm cheap valid ▸ read

theorem published (old ss : List sample) (head : sample)
    (fresh : head∈NativeOrdinaryArchiveReceipts.fresh old ss)
    (price : head.before.direct head.handle=some (dist (siteAt_ head.handle)))
    (c : LocalCopies.Copy V) (alias_ : handle c=head.handle) :
    (home c.site,dist (siteAt_ head.handle))∈NativeOrdinaryOriginalReadings.prepare P r saved i old ss :=
  (NativeOrdinaryOriginalReadings.issued P r saved i old ss _ _).mpr ⟨head,fresh,price,c,alias_,rfl⟩

end UndirectedSSSP.NativeOrdinaryTightRead
