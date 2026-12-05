import NativeOrdinaryTemporalProgram

/-! Every physical reading retains its positioned cut vector from the exterior cell which issued it. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinarySamplePositions
open scoped NNReal
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeOrdinaryAddresses (mark)
open NativeOrdinaryService (Seed Ready Session offer)
open NativeCappedCutSpans (Span Window)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option pp.maxSteps 2400
variable {n m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es))
  (s : Fin n) (j C : Nat) (pos : 0<C) (q : ℝ≥0) (qp : 0<q)
  (light : NativeOrdinarySpanningHeader.Spans es q)

local notation "K" => (NativeBareComponents.partition (NativeSubatomZeroNames.graph es conn s j) (NativeSubatomZeroNames.zero es conn s j)).1
local notation "pts" => NativeSubatomPositiveRoutes.anchors es conn s j
local notation "wires" => NativeSubatomBusinessRows.wires es conn s j
local notation "graph" => OriginalSSSP.Graph es
local notation "net" => NativeOrdinaryWriters.graph graph (pts).site wires
local notation "tree" => NativeClippedDiscovery.tree es q conn s j C pos qp
local notation "all" => NativeClippedDiscovery.complete es q conn s j C pos qp
local notation "widths" => NativeClippedDiscovery.widths es q conn s j C pos qp
local notation "clock" => (tree).erase mark
local notation "names" => some ∘ (tree).name mark
local notation "slots" => NativeOrdinaryAddresses.slots tree all
local notation "size" => NativeOrdinaryAddresses.h K
local notation "address" => NativeOrdinaryAddresses.address tree all
local notation "start" => NativeSubatomBusinessRows.handle es conn s j (LocalCopies.native s .inward)
local notation "metric" => NativeOrdinaryBoundaryMetric.build es q conn s j C pos qp light
local notation "paths" => (fun a b => ((metric).road a b).leg)
local notation "quote" => (metric).amount
local notation "root" => fun _ : Fin K => (0:Nat)
local notation "port" => NativeOrdinaryWriters.ports root 0 start
local notation "location" => (⟨port,names,address⟩ : NativePhysicalCalendar.Addressing (Fin K) (Fin K) clock)
local notation "writer" => NativeOrdinaryWriters.dispatch graph (pts).site wires root 0 start


local notation "radius" => NativeOrdinaryService.spare es conn s j C pos q qp light
local notation "life" => NativeOrdinaryService.reserve es conn s j C pos q qp light
local notation "code" => NativeOrdinaryService.compile es conn s j C pos q qp light
local notation "session" => Session es conn s j C pos q qp light
local notation "concrete" => NativeOrdinaryWriters.writers graph (pts).site wires root
local notation "origin" => (⟨id,id⟩ : NativeClockPhysical.Path clock clock)

local notation "sample" => NativePhysicalCalendar.Sample (Fin K) (Fin K) clock
local notation "step_" => NativeOrdinaryService.step es conn s j C pos q qp light
local notation "ready_" => NativeOrdinaryService.Ready es conn s j C pos q qp light
local notation "valid_" => NativeOrdinaryTemporalProgram.ValidCache es conn s j C pos q qp light

def Placed {A T : Type} {g : MarkTree.Tree ℝ} (ss : List (NativePhysicalCalendar.Sample A T g)) :=
  ∀x∈ss,∃ (lo : ℝ) (hi : NativeCuts.Cut ℝ),NativeSchedule.Positioned lo hi x.reading

theorem run (opening cap : ℝ) (xs : List (NativeClockMachine.Frame (q:ℝ) × List (Seed K))) :
    Placed (NativeOrdinaryService.runRows es conn s j C pos q qp light opening cap xs).state.samples := by
  let act := fun (st : session) (row : NativeClockMachine.Frame (q:ℝ) × List (Seed K)) => step_ st row.1 row.2
  have go (ys : List (NativeClockMachine.Frame (q:ℝ) × List (Seed K))) (st : session) (ready : ready_ st)
      (cache : valid_ st) (old : Placed st.state.samples) : Placed (ys.foldl act st).state.samples := by
    induction ys generalizing st with
    | nil => exact old
    | cons row ys ih =>
      obtain ⟨span,valid⟩ := NativeOrdinaryTemporalProgram.step es conn s j C pos q qp light st row.1 row.2 ready cache
      obtain ⟨batch,same,placed,_⟩ := span.pieces
      apply ih _ (NativeOrdinaryService.step_valid es conn s j C pos q qp light st row.1 row.2 ready) valid
      intro x mem
      rw [same] at mem
      rcases List.mem_append.mp mem with next|past
      · obtain ⟨reading,where_,eq⟩ := placed x next
        refine ⟨row.1.slice.lower,row.1.slice.rightCut,?_⟩
        rw [eq]
        exact where_
      · exact old x past
  exact go xs _ ⟨⟨List.nodup_nil,fun _ h => by cases h⟩,rfl,rfl⟩
    (NativeOrdinaryTemporalProgram.initialized es conn s j C pos q qp light opening cap) (fun _ h => by cases h)

end UndirectedSSSP.NativeOrdinarySamplePositions
