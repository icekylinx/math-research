import NativeOrdinaryServiceSound

/-! A retained ordinary call prepends only newly committed samples to its
archive. Every physical direct price in a pre-callback snapshot is
attained from the original source, including exterior deposits. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryArchiveReceipts
open scoped NNReal
open NativeClockGaps (Route)
open NativeOrdinaryService (Receipt Seed offer Session Ready)
open PhysicalBusiness (Feasible)
open OriginalOutput (Graph)
set_option quotPrecheck false
set_option maxHeartbeats 420000
variable {W D : Type}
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

include roads in
theorem advance (st : session) (f : NativeClockMachine.Frame (q:ℝ)) (xs : List (Receipt A source place))
    (valid : Ready es conn s j C pos q qp light st) (prior : attained st.state.store.machine.body.physical.direct) :
    let out := NativeOrdinaryService.step es conn s j C pos q qp light st f (xs.map Receipt.toSeed)
    (∃batch,out.state.samples=batch++st.state.samples ∧ ∀p∈batch,attained p.before.direct) ∧
      attained out.state.store.machine.body.physical.direct := by
  dsimp only
  let live := (xs.map Receipt.toSeed).foldl (offer slots) st.state
  have on := NativeOrdinaryServiceSound.offers es conn s j C pos q qp xs st.state prior
  have samples (ls : List (Seed K)) (state : NativeColdPhysical.State (Fin K) (Fin K) clock (NativeOrdinaryAddresses.h K)) :
      (ls.foldl (offer slots) state).samples=state.samples := by
    induction ls generalizing state with
    | nil => rfl
    | cons z ls ih => exact ih _
  have pay := valid.2
  rw [←samples (xs.map Receipt.toSeed) st.state] at pay
  unfold NativeOrdinaryService.step NativeOrdinaryService.advance
  split
  · exact ⟨⟨[],samples _ _,by simp⟩,on⟩
  next cache _ =>
    let win : NativeColdProgram.Window := ⟨some (q:ℝ),.localCell f⟩
    let job := NativeOrdinaryMeteredJob.action graph (pts).site wires owners 0 fallback names address slots (NativeOrdinaryMeteredJob.prepare graph (pts).site wires owners 0 fallback) (code).leaders (code).program win cache live
    have result := job.correct st.counts pay trivial
    let guard (book : ClosedPhysicalRoot.Book (Fin K) (Fin K)) (log : List (NativePhysicalCalendar.Sample (Fin K) (Fin K) clock)) :=
      (∃batch,log=batch++st.state.samples ∧ ∀p∈batch,attained p.before.direct) ∧ attained book.physical.direct
    change guard (job.eval st.counts).1.1.store.machine.body (job.eval st.counts).1.1.samples
    rw [result.1]
    apply NativeCappedArchiveInvariant.run slots (code).leaders location concrete guard _ _ _ _ _ _ _ ⟨⟨[],samples _ _,by simp⟩,on⟩
    intro site a cuts fire state old
    obtain ⟨⟨ds,posted,safe⟩,before⟩ := old
    let actual := NativePhysicalCalendar.act location concrete site a cuts fire state
    let head := actual.samples.head (by exact List.cons_ne_nil _ _)
    have records : actual.samples=head::state.samples := rfl
    constructor
    · refine ⟨head::ds,?_,?_⟩
      · exact records.trans (congrArg (List.cons head) posted)
      · intro sample seen
        rcases List.mem_cons.mp seen with rfl|earlier
        · exact before
        · exact safe _ earlier
    · change attained (NativePhysicalCalendar.act location concrete site a cuts fire state).book.physical.direct
      rw [NativePhysicalCalendar.act_book]
      exact NativeOrdinaryServiceSound.deliver graph (pts).site wires owners roads _ _ _ before

private def gather {X Key : Type} [DecidableEq Key] (key : X→Key) (previous current : List X) : List X :=
  match previous with
  | [] => current
  | stop::_ => current.takeWhile (fun x => decide (key x≠key stop))

private theorem gathered {X Key : Type} [DecidableEq Key] (key : X→Key) (previous batch : List X)
    (unique : ((batch++previous).map key).Nodup) : gather key previous (batch++previous)=batch := by
  cases previous with
  | nil => simp [gather]
  | cons stop rest =>
    rw [List.map_append] at unique
    have disjoint := (List.nodup_append.mp unique).2.2
    have away (x : X) (hx : x∈batch) : key x≠key stop :=
      disjoint _ (List.mem_map_of_mem hx) _ (List.mem_map_of_mem List.mem_cons_self)
    change (batch++stop::rest).takeWhile (fun x => decide (key x≠key stop))=batch
    clear disjoint unique
    induction batch with
    | nil => simp
    | cons x xs ih =>
      simp only [List.cons_append,List.takeWhile_cons,decide_eq_true_eq,ite_eq_left (away x List.mem_cons_self)]
      exact congrArg (List.cons x) (ih (fun y h => away y (List.mem_cons_of_mem _ h)))

def fresh {A T : Type} {t : MarkTree.Tree ℝ} [DecidableEq A] (before after_ : List (NativePhysicalCalendar.Sample A T t)) :=
  gather NativePhysicalCalendar.Sample.handle before after_

theorem prepended {A T : Type} {t : MarkTree.Tree ℝ} [DecidableEq A]
    (old batch : List (NativePhysicalCalendar.Sample A T t))
    (unique : ((batch++old).map NativePhysicalCalendar.Sample.handle).Nodup) :
    fresh old (batch++old)=batch := gathered _ _ _ unique

include roads in
theorem read (st : session) (f : NativeClockMachine.Frame (q:ℝ)) (xs : List (Receipt A source place))
    (valid : Ready es conn s j C pos q qp light st) (prior : attained st.state.store.machine.body.physical.direct) :
    let out := NativeOrdinaryService.step es conn s j C pos q qp light st f (xs.map Receipt.toSeed)
    let news := fresh st.state.samples out.state.samples
    out.state.samples=news++st.state.samples ∧ ∀p∈news,attained p.before.direct := by
  let out := NativeOrdinaryService.step es conn s j C pos q qp light st f (xs.map Receipt.toSeed)
  have good := NativeOrdinaryService.step_valid es conn s j C pos q qp light st f (xs.map Receipt.toSeed) valid
  obtain ⟨⟨ds,posted,safe⟩,_⟩ := advance es conn s j C pos q qp light roads st f xs valid prior
  have unique : (out.state.samples.map NativePhysicalCalendar.Sample.handle).Nodup := good.1.1
  change out.state.samples=ds++st.state.samples at posted
  rw [posted] at unique
  dsimp only
  change out.state.samples=fresh st.state.samples out.state.samples++st.state.samples ∧ _
  rw [posted,show fresh st.state.samples (ds++st.state.samples)=ds from gathered _ _ _ unique]
  exact ⟨rfl,safe⟩

end UndirectedSSSP.NativeOrdinaryArchiveReceipts
