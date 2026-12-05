import NativeLargeBaseService
import NativeOrdinaryArchiveReceipts

/-! Original-path receipts enter the real base evaluator, and newly retired base handles export only physically attained original offers. -/
noncomputable section
namespace UndirectedSSSP.NativeLargeBaseArchive
open NativeLargeBaseService (Session Ready step compile)
open NativeOrdinaryService (Receipt)
open NativeClockGaps (Route)
open PhysicalBusiness (Feasible)
open scoped NNReal
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeClockMachine (Frame)
open NativeColdProgram (Saved Window)
open NativeColdPhysical (State)
open NativeOrdinaryService (Resident Seed offer)
open NativeOrdinaryCommitLedger (Valid)
open NativeOrdinaryAddresses (mark)
variable {n m w : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n)
variable (positive : ∀i,0<(es.get i).weight) (q : ℝ≥0) (qp : 0<q)
variable (rows : Vector (NativeSubatomBusinessRows.Wire (Fin n) m) w)
set_option quotPrecheck false
set_option maxHeartbeats 1400000
local notation "G" => OriginalSSSP.Graph es
local notation "net" => NativeOrdinaryWriters.graph G id rows
local notation "points" => NativeLargeBaseMetric.anchor (n:=n)
local notation "tree" => NativeLargeBaseRoot.tree es s (q:ℝ)
local notation "complete" => NativeLargeBaseRoot.complete es s conn (q:ℝ)
local notation "widths" => NativeLargeBaseRoot.widths es s positive (q:ℝ) (by exact_mod_cast qp)
local notation "clock" => (tree).erase mark
local notation "h" => NativeOrdinaryAddresses.h n
local notation "tape" => NativeOrdinaryAddresses.slots tree complete
local notation "names" => some ∘ (tree).name mark
local notation "address" => NativeOrdinaryAddresses.address tree complete
local notation "owners" => fun _ : Fin n => (0:Nat)
local notation "where_" => (⟨NativeOrdinaryWriters.ports owners 0 s,names,address⟩ :
  NativePhysicalCalendar.Addressing (Fin n) (Fin n) clock)
local notation "writer" => NativeOrdinaryWriters.dispatch G id rows owners 0 s

local notation "session" => Session es conn s positive q qp rows
local notation "code" => compile es conn s positive q qp rows
local notation "concrete" => NativeOrdinaryWriters.writers G id rows owners
variable {V E : Type} {A : OriginalOutput.Graph V ℝ≥0 E} {source : V} {place : Fin n→V}
variable (roads : ∀i,Route A (place (rows.get i).tail) (place (rows.get i).head) (rows.get i).weight)
local notation "attained" => Feasible A source place

theorem offers (xs : List (Receipt A source place)) (st : State (Fin n) (Fin n) clock h)
    (old : attained st.store.machine.body.physical.direct) :
    attained ((xs.map Receipt.toSeed).foldl (offer tape) st).store.machine.body.physical.direct := by
  induction xs generalizing st with
  | nil => exact old
  | cons z xs ih =>
    apply ih
    simp only [offer,NativeColdOffers.machine,WindowExhaustion.update]
    exact PhysicalBusiness.writes old z.target z.attained

include roads in
theorem advance (st : session) (f : NativeClockMachine.Frame (q:ℝ)) (xs : List (Receipt A source place))
    (valid : Ready es conn s positive q qp rows st) (prior : attained st.state.store.machine.body.physical.direct) :
    let out := step es conn s positive q qp rows st f (xs.map Receipt.toSeed)
    (∃batch,out.state.samples=batch++st.state.samples ∧ ∀p∈batch,attained p.before.direct) ∧
      attained out.state.store.machine.body.physical.direct := by
  dsimp only
  let live := (xs.map Receipt.toSeed).foldl (offer tape) st.state
  have on := offers es conn s q xs st.state prior
  have samples (ls : List (Seed n)) (state : NativeColdPhysical.State (Fin n) (Fin n) clock (NativeOrdinaryAddresses.h n)) :
      (ls.foldl (offer tape) state).samples=state.samples := by
    induction ls generalizing state with
    | nil => rfl
    | cons z ls ih => exact ih _
  have pay := valid.2
  rw [←samples (xs.map Receipt.toSeed) st.state] at pay
  unfold NativeLargeBaseService.step NativeOrdinaryService.advance
  split
  · exact ⟨⟨[],samples _ _,by simp⟩,on⟩
  next cache _ =>
    let win : NativeColdProgram.Window := ⟨some (q:ℝ),.localCell f⟩
    let job := NativeOrdinaryMeteredJob.action G id rows owners 0 s names address tape (NativeOrdinaryMeteredJob.prepare G id rows owners 0 s) (code).leaders (code).program win cache live
    have result := job.correct st.counts pay trivial
    let guard (book : ClosedPhysicalRoot.Book (Fin n) (Fin n)) (log : List (NativePhysicalCalendar.Sample (Fin n) (Fin n) clock)) :=
      (∃batch,log=batch++st.state.samples ∧ ∀p∈batch,attained p.before.direct) ∧ attained book.physical.direct
    change guard (job.eval st.counts).1.1.store.machine.body (job.eval st.counts).1.1.samples
    rw [result.1]
    apply NativeCappedArchiveInvariant.run tape (code).leaders where_ concrete guard _ _ _ _ _ _ _ ⟨⟨[],samples _ _,by simp⟩,on⟩
    intro site a cuts fire state old
    obtain ⟨⟨ds,posted,safe⟩,before⟩ := old
    let actual := NativePhysicalCalendar.act where_ concrete site a cuts fire state
    let head := actual.samples.head (by exact List.cons_ne_nil _ _)
    have records : actual.samples=head::state.samples := rfl
    constructor
    · refine ⟨head::ds,?_,?_⟩
      · exact records.trans (congrArg (List.cons head) posted)
      · intro sample seen
        rcases List.mem_cons.mp seen with rfl|earlier
        · exact before
        · exact safe _ earlier
    · change attained (NativePhysicalCalendar.act where_ concrete site a cuts fire state).book.physical.direct
      rw [NativePhysicalCalendar.act_book]
      exact NativeOrdinaryServiceSound.deliver G id rows owners roads _ _ _ before

include roads in
theorem read (st : session) (f : Frame (q:ℝ)) (xs : List (Receipt A source place))
    (valid : Ready es conn s positive q qp rows st) (prior : attained st.state.store.machine.body.physical.direct) :
    let next := step es conn s positive q qp rows st f (xs.map Receipt.toSeed)
    let fresh := NativeOrdinaryArchiveReceipts.fresh st.state.samples next.state.samples
    attained next.state.store.machine.body.physical.direct ∧ next.state.samples=fresh++st.state.samples ∧
      ∀e∈fresh,attained e.before.direct := by
  let next := step es conn s positive q qp rows st f (xs.map Receipt.toSeed)
  obtain ⟨⟨ds,posted,safe⟩,funded⟩ := advance es conn s positive q qp rows roads st f xs valid prior
  have good := NativeLargeBaseService.resumed es conn s positive q qp rows st f (xs.map Receipt.toSeed) valid
  have unique : (next.state.samples.map NativePhysicalCalendar.Sample.handle).Nodup := good.1.1
  change next.state.samples=ds++st.state.samples at posted
  rw [posted] at unique
  refine ⟨funded,?_⟩
  change next.state.samples=NativeOrdinaryArchiveReceipts.fresh st.state.samples next.state.samples++st.state.samples ∧ _
  rw [posted,NativeOrdinaryArchiveReceipts.prepended _ _ unique]
  exact ⟨rfl,safe⟩

end UndirectedSSSP.NativeLargeBaseArchive
