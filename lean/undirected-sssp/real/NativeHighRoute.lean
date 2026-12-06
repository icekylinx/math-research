import NativeReadyIds
import NativeRawSelection
import NativeSoftBudgets

/-! Reconstruct the finite registered sentinel sequence edge by edge
from the chosen original high suffix. Native role IDs and matching
metadata are produced by the same context that actually runs it. -/

noncomputable section

namespace UndirectedSSSP.NativeHighRoute

open scoped NNReal
open NativeRoles (Address Role)
open NativeSelectedPaths (Context Seen CoversSite graph)
open NativeExteriorWriters (Writer cache input)
open NativeSoftDemand (Classification Metric Owners RawLayout Start ReadyHop ReadyMove ReadyChain HighEpisode RawDeadline)
open NativeReadyActivation (J receipt Served ReadySend)
open NativePassiveReceipts (Program)
open NativeBodyPaths (BodySite BodyWalk)
open NativeReadyRegistration (OwnedHandles)
open NativeSoftBudgets (EnvelopeCaps RawGap sentinelLimit)
open NativeActivePropagation (ClockPlacement ActiveHead)
open NativeShortestDependencies (Crossing)
open OriginalOutput (OriginalWalk Incident IsDistance)
open RawRetirement (Protected)
open ProxyCalendar.ObservedForest (Nonnegative barrier)

variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
variable {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
variable {dist : Fin n → ℝ≥0} {j : Fin g.bodyCount}

/-- Strictly positive original tight edges record their own source
and destination and their attached high proof. -/
inductive Route (g : HardeningPipeline.Geometry es p) (dist : Fin n → ℝ≥0)
    (classify : Classification g dist) (j : Fin g.bodyCount) : Fin n → Fin n → Type
  | stop (v : Fin n) : Route g dist classify j v v
  | snoc {u x y : Fin n} (before : Route g dist classify j u x) (id : Fin m)
      (tail : BodySite g j x) (head : BodySite g j y) (high : classify.low y = false)
      (edge : Incident (graph es) id x ((input es).get id).weight y)
      (tight : dist x + ((input es).get id).weight = dist y) : Route g dist classify j u y

def Route.targets {classify : Classification g dist} {u v : Fin n} : Route g dist classify j u v → List (Address n)
  | .stop _ => []
  | .snoc before _ _ _ _ _ _ => before.targets ++ [receipt v]

def Route.cost {classify : Classification g dist} {u v : Fin n} : Route g dist classify j u v → ℝ≥0
  | .stop _ => 0
  | .snoc before id _ _ _ _ _ => before.cost + ((input es).get id).weight

theorem Route.walk {classify : Classification g dist} {u v : Fin n} (route : Route g dist classify j u v) :
    BodyWalk g j u v route.cost ∧ dist u + route.cost = dist v := by
  induction route with
  | stop => exact ⟨.nil,add_zero _⟩
  | snoc before id tail head high edge tight ih =>
    refine ⟨.snoc ih.1 edge ⟨tail,head⟩,?_⟩
    change dist u + (before.cost + ((input es).get id).weight) = _
    rw [← add_assoc,ih.2,tight]

/-- Every later high site requests a concrete passive J receipt.
Its checked predecessor path starts at the same exterior I. -/
theorem Route.checkpoints {classify : Classification g dist} {u v dest : Fin n}
    (route : Route g dist classify j u v) (cross : Crossing g dist j dest)
    (positive : ∀ i, 0 < (es i).cost) {a : ℝ≥0} (begun : BodyWalk g j cross.head u a)
    (price : dist cross.head + a = dist u) :
    ∀ ticket ∈ route.targets, NativeRawSelection.Checkpoint cross ticket := by
  induction route with
  | stop =>
    intro _ found
    exact (List.not_mem_nil found).elim
  | @snoc y z before id tail head high edge tight ih =>
    intro ticket found
    rcases List.mem_append.mp found with earlier | last
    · exact ih ticket earlier
    · obtain rfl := List.mem_singleton.mp last
      have weight : 0 < ((input es).get id).weight := by
        simpa only [input,HardeningPipeline.edges_get] using positive id
      have toTail := begun.append before.walk.1
      have through := toTail.snoc edge ⟨tail,head⟩
      refine ⟨.inl rfl,⟨_,through,by positivity,?_⟩⟩
      change dist cross.head + ((a+before.cost)+((input es).get id).weight) = dist z
      rw [← add_assoc,← add_assoc,price,before.walk.2,tight]

def Route.tickets {classify : Classification g dist} {first last : Fin n}
    (route : Route g dist classify j first last) (terminal : Address n) : List (Address n) :=
  receipt first :: (route.targets ++ [terminal])

theorem Route.ticket_checkpoints {classify : Classification g dist} {first last v : Fin n}
    (route : Route g dist classify j first last) (cross : Crossing g dist j v) (owners : Owners g)
    (positive : ∀ i, 0 < (es i).cost) {a : ℝ≥0} (begun : BodyWalk g j cross.head first a)
    (price : dist cross.head+a = dist first) (continued : 0 < a) (suffix : 0 < cross.rest)
    {clone : Role} (terminal : NativeBodyPaths.IsTerminalClone clone) :
    ∀ ticket ∈ route.tickets ⟨v,clone⟩, NativeRawSelection.Checkpoint cross ticket := by
  intro ticket present
  rcases List.mem_cons.mp present with rfl | later
  · exact ⟨.inl rfl,⟨a,begun,continued,price⟩⟩
  · rcases List.mem_append.mp later with sentinel | last
    · exact route.checkpoints cross positive begun price ticket sentinel
    · obtain rfl := List.mem_singleton.mp last
      exact NativeRawSelection.terminal_checkpoint owners cross terminal suffix

/-- The starting receipt, all intermediate J receipts, and the final
clone are imported together from the original shortest path. The
price checks range only over the finitely selected raw rows. -/
theorem common_program (C : Context g) (metric : Metric (s := s) (es := es) dist) (owners : Owners g)
    {classify : Classification g dist} {first last v : Fin n} (route : Route g dist classify j first last)
    (cross : Crossing g dist j v) (writer : Writer C cross.tail (dist cross.tail))
    (positive : ∀ i, 0 < (es i).cost) {a : ℝ≥0} (begun : BodyWalk g j cross.head first a)
    (price : dist cross.head+a = dist first) (continued : 0 < a) (suffix : 0 < cross.rest)
    {clone : Role} (terminal : NativeBodyPaths.IsTerminalClone clone)
    (release : NativeEntryRelease.EntryPlacement C writer.seen cross.head (dist cross.head))
    (nonnegative : ∀ job ∈ C.jobs, Nonnegative job.tree)
    (pay : ∀ job ∈ C.jobs, ∀ x w y,
      (x,w,y) ∈ NativeRawSelection.selected cross metric (route.tickets ⟨v,clone⟩)
        (route.ticket_checkpoints cross owners positive begun price continued suffix terminal) →
      let loc := job.location
      loc.ports.ticketRoot x < loc.ports.ticketRoot y ∨
        (loc.ports.ticketRoot x = loc.ports.ticketRoot y ∧
          loc.ports.adjust x (dist x.site) + barrier (loc.address (loc.ports.ticket x))
            (loc.address (loc.ports.ticket y)) ≤ loc.ports.adjust y (dist y.site))) :
    ∃ raw : RawLayout C cross writer,
      let program := raw.program metric owners
      Protected program.seed program.leg (receipt first) ∧
      (∀ ticket ∈ route.targets, Protected program.seed program.leg ticket) ∧
      Protected program.seed program.leg ⟨v,clone⟩ := by
  let selected := route.tickets ⟨v,clone⟩
  let found := route.ticket_checkpoints cross owners positive begun price continued suffix terminal
  refine ⟨NativeRawSelection.layout C cross metric writer selected found release nonnegative pay,?_,?_,?_⟩
  · exact NativeRawSelection.layout_protected C cross metric owners writer selected found release nonnegative pay List.mem_cons_self
  · intro ticket recorded
    exact NativeRawSelection.layout_protected C cross metric owners writer selected found release nonnegative pay
      (List.mem_cons_of_mem _ (List.mem_append_left _ recorded))
  · exact NativeRawSelection.layout_protected C cross metric owners writer selected found release nonnegative pay
      (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))

private theorem indexed_weight {i : Fin m} {x y : Fin n} {w : ℝ≥0} (edge : Incident (graph es) i x w y) :
    ((input es).get i).weight = w := by
  obtain ⟨row,stored,price,_⟩ := edge
  exact (congrArg OriginalOutput.Edge.weight (Option.some.inj stored)).trans price

/-- The reference shortest suffix itself certifies the local
tightness of each numbered edge used by ready propagation. -/
theorem of_high_run (metric : Metric (s := s) (es := es) dist) {classify : Classification g dist}
    {u v : Fin n} {w : ℝ≥0} (route : NativeSoftDemand.HighRun g classify.low j u v w)
    (entered : OriginalWalk (graph es) s u (dist u)) (paid : dist u+w=dist v) :
    Nonempty (Route g dist classify j u v) := by
  induction route with
  | nil => exact ⟨.stop _⟩
  | @snoc x y a b id earlier edge typed ih =>
    have whole : IsDistance (graph es) s y ((dist u+a)+b) := by rw [add_assoc,paid]; exact metric y
    have last : OriginalWalk (graph es) x y b := by
      simpa only [zero_add] using (show OriginalWalk (graph es) x y (0+b) from .snoc .nil edge trivial)
    have old := entered.append earlier.forget
    have best := BodyAssembly.shortest_prefix old last whole
    have exactTail : dist u+a=dist x := le_antisymm (best.2 _ (metric x).1) ((metric x).2 _ old)
    have tight : dist x+b=dist y := by rw [← exactTail,add_assoc,paid]
    have weight := indexed_weight edge
    obtain ⟨prefixPath⟩ := ih exactTail
    exact ⟨.snoc prefixPath id typed.1 typed.2.1 typed.2.2 (weight.symm ▸ edge) (weight.symm ▸ tight)⟩

structure Placement (C : Context g) (metric : Metric (s := s) (es := es) dist) (limit : Fin n → ℝ)
    (program : Program C.rows s) (j : Fin g.bodyCount) : Prop where
  handles : OwnedHandles C
  scalar : ∀ y, sentinelLimit g dist y ≤ limit y
  cover : ∀ y, BodySite g j y → CoversSite C (J y)
  receiptDue : ∀ y, BodySite g j y → RawDeadline C metric program (J y) (receipt y)
  movement : ∀ {x y} (step : ReadySend C dist x (J y)),
    BodySite g j x → BodySite g j y →
    ∀ current : Served C dist limit x, ReadyMove (metric := metric) (program := program) step current

/-- Compile every selected numbered edge to its exact configured
ready send. The only remaining inputs are chosen raw paths and typed
geometry of the receiver positions. -/
theorem chain (C : Context g) (ready : C.ready = NativeReadyIds.placements g C.placed)
    (metric : Metric (s := s) (es := es) dist) (positive : ∀ i, 0 < (es i).cost)
    {classify : Classification g dist} {program : Program C.rows s} {limit : Fin n → ℝ}
    (layout : Placement C metric limit program j) {x y : Fin n} (route : Route g dist classify j x y)
    (protectedRows : ∀ q ∈ route.targets, Protected program.seed program.leg q) :
    ReadyChain C metric limit program x y := by
  induction route with
  | stop => exact .empty x
  | @snoc x y earlier id tail head high edge tight ih =>
    have prefixRows : ∀ q ∈ earlier.targets, Protected program.seed program.leg q :=
      fun q found => protectedRows q (List.mem_append_left _ found)
    have selected := protectedRows (receipt y) (List.mem_append_right _ List.mem_cons_self)
    obtain ⟨send,_,root,body,container⟩ := NativeReadyIds.selected_send C ready dist tail head
      id edge (positive id) tight (.inl rfl)
    have scalar : send.price ≤ limit y := send.price_at_head.trans_le (layout.scalar y)
    exact .snoc (ih prefixRows) ⟨send,selected,scalar,layout.cover y head,layout.receiptDue y head,
      fun current => NativeReadyRegistration.dispatch C layout.handles send current root body container,
      layout.movement send tail head⟩

/-- A fully registered sentinel route and its original last edge
produce a high terminal episode without stipulating a ready item,
matching event, archived sample, or fired terminal. -/
theorem terminal (C : Context g) (ready : C.ready = NativeReadyIds.placements g C.placed)
    (metric : Metric (s := s) (es := es) dist) (positive : ∀ i, 0 < (es i).cost)
    {classify : Classification g dist} {program : Program C.rows s} {limit : Fin n → ℝ}
    (layout : Placement C metric limit program j) {beginning first last v : Fin n}
    (writer : Writer C beginning (dist beginning)) (start : Start C metric limit program j writer first)
    (route : Route g dist classify j first last)
    (protectedRows : ∀ q ∈ route.targets, Protected program.seed program.leg q)
    (id : Fin m) (tail : BodySite g j last) (head : BodySite g j v)
    (edge : Incident (graph es) id last ((input es).get id).weight v)
    (tight : dist last + ((input es).get id).weight = dist v)
    {role clone : Role} (active : ActiveHead role) (bound : ℝ)
    (price : (dist v : ℝ) + (NativeRoles.phase (cache g) ⟨v,role⟩).offset ≤ bound)
    (clock : ∀ current : Served C dist limit last, ClockPlacement C current.event ⟨v,role⟩ bound)
    (covered : CoversSite C ⟨v,role⟩) (chosen : Protected program.seed program.leg ⟨v,clone⟩)
    (due : RawDeadline C metric program ⟨v,role⟩ ⟨v,clone⟩) :
    HighEpisode C metric program j writer role clone bound (v := v) := by
  obtain ⟨send,_,root,body,container⟩ := NativeReadyIds.selected_send C ready dist tail head
    id edge (positive id) tight active
  exact .ready limit first last start (chain C ready metric positive layout route protectedRows) send
    (send.price_at_head.trans_le price)
    (fun current => NativeReadyRegistration.dispatch C layout.handles send current root body container)
    clock covered chosen due

end UndirectedSSSP.NativeHighRoute
