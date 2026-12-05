import NativeOrdinaryService
import NativeCappedArchiveInvariant

/-! Every price in an ordinary resident's physical bank expands to a
walk from the original global source. Deposits can originate outside
the local induced graph. Internal hard rows extend these walks by
their actual numbered routes, including the zero-copy connectors. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryServiceSound
open scoped NNReal
open NativeClockGaps (Route)
open NativeOrdinaryService (Receipt Seed offer begin Session Ready)
open PhysicalBusiness (Body Feasible)
open OriginalOutput (Graph OriginalWalk)
open ProxyCalendar (Fire)
set_option quotPrecheck false
set_option maxHeartbeats 60000
set_option pp.maxSteps 1800
variable {V I W D : Type} {k m w : Nat} (G : Graph V ℝ≥0 I) (sites : Fin k→V)
  (rows : Vector (NativeSubatomBusinessRows.Wire (Fin k) m) w) (root : Fin k→Nat)
variable {ambient : Graph W ℝ≥0 D} {src : W} {point : Fin k→W}
variable (witness : ∀i,Route ambient (point (rows.get i).tail) (point (rows.get i).head) (rows.get i).weight)
local notation "bank" => NativeOrdinaryWriters.writers G sites rows root
local notation "batch" => NativeOrdinaryWriters.batch G sites rows root
local notation "good" => Feasible ambient src point

include witness in
theorem send (f : Fire) (snapshot : Body (Fin k)) (front : Fire→NativeCuts.Cut ℝ)
    (acc : BusinessIndex.Accumulator (Fin k)) (seen : good snapshot.direct) (valid : good acc.1.direct)
    (i : Fin w) : good (PhysicalBusiness.send f snapshot front acc (batch i)).1.direct := by
  let wire := rows.get i
  by_cases atSite : f.address=wire.tail.val
  · cases read : snapshot.direct wire.tail with
    | none =>
      simpa [PhysicalBusiness.send,PhysicalBusiness.source,NativeOrdinaryWriters.batch,wire,atSite,read] using valid
    | some z =>
      have walk := (seen wire.tail z read).append (witness i).walk
      have ok := PhysicalBusiness.writes valid wire.head walk
      simpa only [PhysicalBusiness.send,PhysicalBusiness.source,NativeOrdinaryWriters.batch,wire,
        atSite,ite_true,read,Option.map_some,List.foldl_cons,List.foldl_nil,PhysicalBusiness.row,PhysicalBusiness.put] using ok
  · simpa [PhysicalBusiness.send,PhysicalBusiness.source,NativeOrdinaryWriters.batch,wire,atSite] using valid

include witness in
theorem deliver (f : Fire) (snap : Body (Fin k)) (front : Fire→NativeCuts.Cut ℝ) (valid : good snap.direct) :
    good ((bank).deliver f front snap).1.direct := by
  have all (xs : List (Fin w)) (acc : BusinessIndex.Accumulator (Fin k)) (ok : good acc.1.direct) :
      good ((xs.map batch).foldl (PhysicalBusiness.send f snap front) acc).1.direct := by
    induction xs generalizing acc with
    | nil => exact ok
    | cons i xs ih => exact ih _ (send G sites rows root witness f snap front acc valid ok i)
  exact all (List.finRange w) (snap,[]) valid

variable {n e : Nat} (es : OriginalSSSP.Edges n e) (conn : TruncatedPrim.Connected (OriginalLocal.tagged es))
  (s : Fin n) (j C : Nat) (pos : 0<C) (q : ℝ≥0) (qp : 0<q)
  (light : NativeOrdinarySpanningHeader.Spans es q)
local notation "K" => (NativeBareComponents.partition (NativeSubatomZeroNames.graph es conn s j) (NativeSubatomZeroNames.zero es conn s j)).1
local notation "pts" => NativeSubatomPositiveRoutes.anchors es conn s j
local notation "wires" => NativeSubatomBusinessRows.wires es conn s j
local notation "graph" => OriginalSSSP.Graph es
local notation "tree" => NativeClippedDiscovery.tree es q conn s j C pos qp
local notation "all" => NativeClippedDiscovery.complete es q conn s j C pos qp
local notation "clock" => (tree).erase NativeOrdinaryAddresses.mark
local notation "names" => some ∘ (tree).name NativeOrdinaryAddresses.mark
local notation "slots" => NativeOrdinaryAddresses.slots tree all
local notation "address" => NativeOrdinaryAddresses.address tree all
local notation "fallback" => NativeSubatomBusinessRows.handle es conn s j (LocalCopies.native s .inward)
local notation "owners" => fun _ : Fin K => (0:Nat)
local notation "port" => NativeOrdinaryWriters.ports owners 0 fallback
local notation "location" => (⟨port,names,address⟩ : NativePhysicalCalendar.Addressing (Fin K) (Fin K) clock)
local notation "concrete" => NativeOrdinaryWriters.writers graph (pts).site wires owners
local notation "session" => Session es conn s j C pos q qp light
local notation "code" => NativeOrdinaryService.compile es conn s j C pos q qp light
variable {A : Graph W ℝ≥0 D} {source : W} {place : Fin (NativeBareComponents.partition (NativeSubatomZeroNames.graph es conn s j) (NativeSubatomZeroNames.zero es conn s j)).1 → W}
variable (roads : ∀i,Route A (place ((NativeSubatomBusinessRows.wires es conn s j).get i).tail) (place ((NativeSubatomBusinessRows.wires es conn s j).get i).head) ((NativeSubatomBusinessRows.wires es conn s j).get i).weight)
local notation "attained" => Feasible A source place

theorem offers (xs : List (Receipt A source place)) (st : NativeColdPhysical.State (Fin K) (Fin K) clock (NativeOrdinaryAddresses.h K))
    (old : attained st.store.machine.body.physical.direct) :
    attained ((xs.map Receipt.toSeed).foldl (offer slots) st).store.machine.body.physical.direct := by
  induction xs generalizing st with
  | nil => exact old
  | cons z xs ih =>
    apply ih
    simp only [offer,NativeColdOffers.machine,WindowExhaustion.update]
    exact PhysicalBusiness.writes old z.target z.attained

include roads in
theorem step (st : session) (f : NativeClockMachine.Frame (q:ℝ)) (xs : List (Receipt A source place))
    (valid : Ready es conn s j C pos q qp light st) (prior : attained st.state.store.machine.body.physical.direct) :
    attained (NativeOrdinaryService.step es conn s j C pos q qp light st f (xs.map Receipt.toSeed)).state.store.machine.body.physical.direct := by
  let live := (xs.map Receipt.toSeed).foldl (offer slots) st.state
  have on := offers es conn s j C pos q qp xs st.state prior
  have samples (ls : List (Seed K)) (state : NativeColdPhysical.State (Fin K) (Fin K) clock (NativeOrdinaryAddresses.h K)) :
      (ls.foldl (offer slots) state).samples=state.samples := by
    induction ls generalizing state with
    | nil => rfl
    | cons z ls ih => exact ih _
  have pay := valid.2
  rw [←samples (xs.map Receipt.toSeed) st.state] at pay
  unfold NativeOrdinaryService.step NativeOrdinaryService.advance
  split
  · exact on
  next cache _ =>
    let win : NativeColdProgram.Window := ⟨some (q:ℝ),.localCell f⟩
    let job := NativeOrdinaryMeteredJob.action graph (pts).site wires owners 0 fallback names address slots (NativeOrdinaryMeteredJob.prepare graph (pts).site wires owners 0 fallback) (code).leaders (code).program win cache live
    have result := job.correct st.counts pay trivial
    change attained (job.eval st.counts).1.1.store.machine.body.physical.direct
    rw [result.1]
    let P (book : ClosedPhysicalRoot.Book (Fin K) (Fin K)) (_ : List (NativePhysicalCalendar.Sample (Fin K) (Fin K) clock)) :=
      attained book.physical.direct
    apply NativeCappedArchiveInvariant.run slots (code).leaders location concrete P _ _ _ _ _ _ _ on
    intro site a cuts fire state old
    change attained (NativePhysicalCalendar.act location concrete site a cuts fire state).book.physical.direct
    rw [NativePhysicalCalendar.act_book]
    exact deliver graph (pts).site wires owners roads _ _ _ old

include roads in
theorem executed (lo upper : ℝ) (xs : List (NativeClockMachine.Frame (q:ℝ) × List (Receipt A source place))) :
    attained (NativeOrdinaryService.run es conn s j C pos q qp light lo upper xs).state.store.machine.body.physical.direct := by
  let tick (st : session) (row : NativeClockMachine.Frame (q:ℝ) × List (Receipt A source place)) :=
    NativeOrdinaryService.step es conn s j C pos q qp light st row.1 (row.2.map Receipt.toSeed)
  have loop (st : session) (ready : Ready es conn s j C pos q qp light st)
      (old : attained st.state.store.machine.body.physical.direct) :
      attained (xs.foldl tick st).state.store.machine.body.physical.direct := by
    induction xs generalizing st with
    | nil => exact old
    | cons row rows ih =>
      exact ih _ (NativeOrdinaryService.step_valid es conn s j C pos q qp light st row.1 _ ready)
        (step es conn s j C pos q qp light roads st row.1 row.2 ready old)
  unfold NativeOrdinaryService.run NativeOrdinaryService.eraseReceipts NativeOrdinaryService.runRows
  rw [List.foldl_map]
  exact loop _ ⟨⟨List.nodup_nil,fun _ h => by cases h⟩,rfl,rfl⟩ (fun _ _ h => by cases h)

theorem localRun (lo upper : ℝ) (xs : List (NativeClockMachine.Frame (q:ℝ) × List (Receipt graph s (pts).site))) :
    Feasible graph s (pts).site (NativeOrdinaryService.run es conn s j C pos q qp light lo upper xs).state.store.machine.body.physical.direct :=
  executed es conn s j C pos q qp light (NativeSubatomBusinessRows.issued es conn s j) lo upper xs

end UndirectedSSSP.NativeOrdinaryServiceSound
