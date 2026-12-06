import NativeOrdinaryService
import NativeCappedMemoryLayout
import NativeCappedCutExecution

/-! The clipped ordinary program uses its actual compact-address layout.
Every indexed continuation emits a separated interval of observations. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryTemporalProgram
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

theorem layout : NativeCappedTemporalLayout.Layout slots (code).depth (code).program names := by
  have live (i : Nat) : 0 ≤ life i := mul_nonneg (by norm_num) (NNReal.coe_nonneg _)
  have support (i : NativeSplitBlocks.Index size) (a : Fin K) (hit : (slots).names.get i=some a) :
      i.val < OrderedCuts.rank.lpack clock := by
    change (NativeOrdinaryAddresses.tape tree).names.get i=some a at hit
    rw [NativeOrdinaryAddresses.lookup] at hit
    rw [NativeClockVolume.erase_size]
    by_contra! outside
    rw [List.getElem?_eq_none outside] at hit
    contradiction
  exact NativeCappedMemoryLayout.build slots start radius paths life live clock widths
    (NativeOrdinaryService.tape_size es conn s j C pos q qp) names (NativeOrdinaryAddresses.numbered tree all)
    support code (Option.some_get _).symm

def ValidCache (st : session) := ∀ cache, st.cache=some cache →
  NativeCappedCutExecution.Valid (code).depth (code).program cache

theorem initialized (lo upper : ℝ) :
    ValidCache es conn s j C pos q qp light (NativeOrdinaryService.begin es conn s j C pos q qp light lo upper) := by
  intro cache stored
  obtain rfl := Option.some.inj stored
  exact NativeCappedCutExecution.first _ _ _

theorem step (st : session) (f : NativeClockMachine.Frame (q:ℝ)) (xs : List (Seed K))
    (ready : Ready es conn s j C pos q qp light st)
    (valid : ValidCache es conn s j C pos q qp light st) :
    let out := NativeOrdinaryService.step es conn s j C pos q qp light st f xs
    Span (Window origin f.slice.lower f.slice.rightCut) st.state.samples out.state.samples ∧
      ValidCache es conn s j C pos q qp light out := by
  let live := xs.foldl (offer slots) st.state
  have offers (ys : List (Seed K)) (state : NativeColdPhysical.State (Fin K) (Fin K) clock size) :
      (ys.foldl (offer slots) state).samples=state.samples := by
    induction ys generalizing state with
    | nil => rfl
    | cons z ys ih => exact ih _
  have same : live.samples=st.state.samples := offers _ _
  have pay := ready.2
  rw [←same] at pay
  obtain ⟨shape⟩ := NativeOrdinaryService.shape es conn s j C pos q qp light
  unfold NativeOrdinaryService.step NativeOrdinaryService.advance
  split
  · constructor
    · change Span _ st.state.samples live.samples
      rw [same]
      exact NativeCappedCutSpans.idle _ _
    · intro _ h
      cases h
  next cache atCache =>
    let win : NativeColdProgram.Window := ⟨some (q:ℝ), .localCell f⟩
    let job := NativeOrdinaryMeteredJob.action graph (pts).site wires root 0 start names address slots
      (NativeOrdinaryMeteredJob.prepare graph (pts).site wires root 0 start) (code).leaders (code).program win cache live
    have actual := (job.correct st.counts pay trivial).1
    change Span _ st.state.samples (job.eval st.counts).1.1.samples ∧
      ∀ mem, (job.eval st.counts).1.2=some mem → NativeCappedCutExecution.Valid (code).depth (code).program mem
    rw [actual, ←same]
    exact NativeCappedCutExecution.run slots (code).leaders location concrete _ _ names shape
      (layout es conn s j C pos q qp light) win origin NativeCappedCutSpans.root_path cache (valid cache atCache) live

local notation "sample" => NativePhysicalCalendar.Sample (Fin K) (Fin K) clock
local notation "step_" => NativeOrdinaryService.step es conn s j C pos q qp light
local notation "ready_" => NativeOrdinaryService.Ready es conn s j C pos q qp light
local notation "valid_" => ValidCache es conn s j C pos q qp light
local notation "barrier" => ProxyCalendar.ObservedForest.barrier

def ReverseBound {A T : Type} {t : MarkTree.Tree ℝ} (later earlier : NativePhysicalCalendar.Sample A T t) :=
  earlier.reading.event.key < later.reading.event.key + barrier later.reading.address earlier.reading.address

private theorem positiveTree {t : MarkTree.Tree ℝ} (w : CompleteNativeGrid.PositiveWidths t) :
    ProxyCalendar.ObservedForest.Nonnegative t := by
  induction t with
  | vertex => trivial
  | join l v r il ir => exact ⟨w.1.le, il w.2.1, ir w.2.2⟩

private theorem reverseWithin (lo : ℝ) (hi : NativeCuts.Cut ℝ) (ss : List sample)
    (position : ∀ x ∈ ss, NativeSchedule.Positioned lo hi x.reading)
    (order : ss.Pairwise (fun late early => NativeCappedCutSpans.Separated early late)) :
    ss.Pairwise ReverseBound := by
  induction ss with
  | nil => exact .nil
  | cons late rest ih =>
    obtain ⟨last, before⟩ := List.pairwise_cons.mp order
    refine List.pairwise_cons.mpr ⟨?_, ih (fun x hx => position x (List.mem_cons_of_mem _ hx)) before⟩
    intro early held
    apply lt_of_not_ge
    intro reversed
    exact (last early held).future (NativePhysicalCalendar.reading_deadline
      (position early (List.mem_cons_of_mem _ held)) late.reading.address reversed)

private theorem batch (st : session) (f : NativeClockMachine.Frame (q:ℝ)) (xs : List (Seed K))
    (ready : ready_ st) (valid : valid_ st) :
    let out := step_ st f xs
    ∃ ss, out.state.samples=ss++st.state.samples ∧
      (∀ x ∈ ss, f.slice.Contains x.reading.event.key) ∧ ss.Pairwise ReverseBound ∧ valid_ out := by
  obtain ⟨span, next⟩ := step es conn s j C pos q qp light st f xs ready valid
  obtain ⟨ss, eq, inside, sorted⟩ := span.pieces
  have placed (x) (hx : x∈ss) : NativeSchedule.Positioned f.slice.lower f.slice.rightCut x.reading := by
    obtain ⟨r, ok, same⟩ := inside x hx
    rw [same]
    exact ok
  exact ⟨ss, eq, fun x hx => (placed x hx).1, reverseWithin es conn s j C pos q qp _ _ ss placed sorted, next⟩

def Earlier {w : ℝ} (f g : NativeClockMachine.Frame w) :=
  ∀ a b, f.slice.Contains a → g.slice.Contains b → a < b

theorem run (lo upper : ℝ) (xs : List (NativeClockMachine.Frame (q:ℝ) × List (Seed K)))
    (times : xs.Pairwise (fun a b => Earlier a.1 b.1)) :
    (NativeOrdinaryService.runRows es conn s j C pos q qp light lo upper xs).state.samples.Pairwise ReverseBound := by
  let tick := fun (st : session) (r : NativeClockMachine.Frame (q:ℝ) × List (Seed K)) => step_ st r.1 r.2
  have loop (ys : List (NativeClockMachine.Frame (q:ℝ) × List (Seed K))) (st : session)
      (ready : ready_ st) (valid : valid_ st) (ordered : st.state.samples.Pairwise ReverseBound)
      (slots_ : ys.Pairwise (fun a b => Earlier a.1 b.1))
      (prior : ∀ x∈st.state.samples, ∀ t∈ys, ∀ z, t.1.slice.Contains z → x.reading.event.key<z) :
      (ys.foldl tick st).state.samples.Pairwise ReverseBound := by
    induction ys generalizing st with
    | nil => exact ordered
    | cons row rest ih =>
      obtain ⟨nextTimes, order⟩ := List.pairwise_cons.mp slots_
      obtain ⟨ss, made, inFrame, within, stored⟩ := batch es conn s j C pos q qp light st row.1 row.2 ready valid
      let after_ := tick st row
      have posted : after_.state.samples=ss++st.state.samples := made
      have mixed (a) (ha : a∈ss) (b) (hb : b∈st.state.samples) : ReverseBound a b := by
        have early := prior b hb row List.mem_cons_self _ (inFrame a ha)
        exact early.trans_le (le_add_of_nonneg_right (ProxyCalendar.ObservedForest.barrier_nonneg
          (positiveTree widths) a.reading.address b.reading.address))
      have combined : after_.state.samples.Pairwise ReverseBound := by
        rw [posted]
        exact List.pairwise_append.mpr ⟨within, ordered, mixed⟩
      refine ih after_ (NativeOrdinaryService.step_valid es conn s j C pos q qp light st row.1 row.2 ready)
        stored combined order ?_
      intro x hx t ht z hz
      rw [posted] at hx
      rcases List.mem_append.mp hx with fresh | past
      · exact nextTimes t ht _ z (inFrame x fresh) hz
      · exact prior x past t (List.mem_cons_of_mem _ ht) z hz
  exact loop xs _ ⟨⟨List.nodup_nil,fun _ h => by cases h⟩,rfl,rfl⟩
    (initialized es conn s j C pos q qp light lo upper) .nil times (fun _ h => by cases h)

end UndirectedSSSP.NativeOrdinaryTemporalProgram
