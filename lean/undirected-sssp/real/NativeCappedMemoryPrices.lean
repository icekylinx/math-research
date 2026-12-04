import NativeCappedMetricExecution
import NativeCappedMemoryDeadlines

/-! With the actual cached MST roads, reserve array, packet table and
recursive traversal, each physical job preserves truthful scalar
offers, observed event lower bounds, and genuine physical paths in its
book. The incoming book can be the preceding job's result. -/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option Elab.async false
namespace UndirectedSSSP.NativeCappedMemoryPrices

open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters)
open NativeMemoryJobs (Forest Handle capacity)
open NativeCopiedRows (Copy)
open NativeColdPhysical (physical)
open NativeCappedShape (Own)
open NativeCappedMetricCache (Seed Cover)
open NativeSplitBlocks (Index)
open OriginalOutput (IsDistance)
private theorem licensed {A T V I : Type} [DecidableEq A] [DecidableEq T] {G : OriginalOutput.Graph V ℝ≥0 I}
    {pts : NativeClockGaps.Anchors A V} {point : T → V}
    (slots : NativeColdOffers.Handles A h) (leaders : Array (Index h)) (j : NativeRootForest.Job A T)
    (rows : PhysicalBusiness.GraphRows G point) (model : RoleBaselines.Model V) (src : V)
    (calibration : NativeCappedMetricExecution.Calibration (pts:=pts) slots j.location rows model src)
    (family : MarkTree.Site j.tree → PhysicalBusiness.GraphRows G point) (batches : ∀x,(family x).batches=rows.batches)
    (p : NativeColdProgram.Program G pts h k j.tree) (book : ClosedPhysicalRoot.Book A T)
    (shape : NativeCappedShape.Shape slots leaders k p j.location.handle)
    (layout : NativeCappedTemporalLayout.Layout slots k p j.location.handle)
    (roads : NativeCappedMetricProgram.Licensed k p j.location.handle)
    (fits : NativeCappedProgramRanges.Matches k p (NativeColdBuild.full h))
    (seed : Seed (pts.time model.distance) j.location.handle (j.opening book))
    (cover : Cover (pts.time model.distance) j.location.handle (j.cap book).endpoint)
    (prior : NativeRolePrices.Priced (g:=G) (src:=src) (point:=point) model j.location (j.initial book)) :
    let state := NativeColdPhysical.mount slots (j.initial book)
    let out := (NativeCappedKernel.begin slots leaders (NativeCappedMetricExecution.observed slots j.location family) p (j.opening book) (j.cap book) state).1
    NativeRolePrices.Priced (g:=G) (src:=src) (point:=point) model j.location (physical out) := by
  intro state out
  let win : NativeColdProgram.Window := ⟨none,.root (j.opening book) (j.cap book)⟩
  let path : NativeClockPhysical.Path j.tree j.tree := ⟨id,id⟩
  let cache := NativeColdProgram.fresh k p (j.opening book)
  let zone := NativeColdBuild.full h
  have stock := NativeCappedMetricCache.first (pts.time model.distance) k p j.location.handle zone _ seed fits (NativeCappedRoots.whole _)
  have bank := (NativeColdPhysical.first slots (j.initial book)).2
  have ran := (NativeCappedMetricExecution.observed_run slots leaders j.location rows model src calibration family batches k p zone
    j.location.handle shape layout roads fits win path (fun _ => rfl) cache state (fun _ => False) bank stock cover prior).1
  exact ran

variable {n m : Nat} {source : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es source}
variable (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (δ ε : ℝ) (slot : Fin (capacity q D))
local notation "H" => Handle q D
local notation "L" => NativeMemoryRegistration.raw q p D δ ε slot
local notation "G" => OriginalRows.graph (HardeningPipeline.edges q.numerical)
local notation "points_" => NativeCappedMemory.anchors q p D
local notation "J" => NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count
local notation "roads" => NativeMemoryPhysicalRoutes.roads q p D
local notation "program" => NativeMemoryPhysicalProgram.compile q p D δ ε slot
variable (dist : Fin q.addresses.size → ℝ≥0) (metric : ∀v,IsDistance (OriginalRows.graph (HardeningPipeline.edges q.numerical)) q.source v (dist v))
local notation "model" => NativeCopiedRows.baselines (NativeGroupedSolve.geometry q p) dist metric (2*capacity q D)

include metric in
theorem observed (j : J) (listed : j∈(L).jobs) (book : ClosedPhysicalRoot.Book H H)
    (family : MarkTree.Site j.original.tree → PhysicalBusiness.GraphRows G Copy.site) (batches : ∀x,(family x).batches=(NativeCopiedReceipts.compiled L).batches)
    (honest : NativePrices.BookOK (model) G q.source Copy.site book) :
    let code := program j listed
    let slots := NativeColdMount.slots q p D δ ε slot j listed
    let job := (NativeClockMemory.attach q p D code.geometry.reserve (NativeCopiedCalibration.upper (NativeGroupedSolve.prepared q p)) j (NativeClockMemory.positive q p D δ ε slot j listed)).original
    let out := (NativeCappedKernel.begin slots code.code.leaders (NativeCappedMetricExecution.observed slots j.original.location family) code.code.program (job.opening book) (job.cap book) (NativeColdPhysical.mount slots (job.initial book))).1
    NativeRolePrices.Priced (g:=G) (src:=q.source) (point:=Copy.site) (model) j.original.location (physical out) := by
  dsimp only
  let code := program j listed
  let slots := NativeColdMount.slots q p D δ ε slot j listed
  let widths := NativeClockMemory.positive q p D δ ε slot j listed
  let state := NativeColdMount.mount q p D δ ε slot code.geometry.reserve j listed book
  let root := (NativeClockMemory.attach q p D code.geometry.reserve (NativeCopiedCalibration.upper (NativeGroupedSolve.prepared q p)) j widths).original
  let win : NativeColdProgram.Window := ⟨none,.root (root.opening book) (root.cap book)⟩
  let path : NativeClockPhysical.Path j.original.tree j.original.tree := ⟨id,id⟩
  let cache := NativeColdProgram.fresh code.code.depth code.code.program (root.opening book)
  let zone := NativeColdBuild.full (NativeColdLeaves.width j.original.tree)
  have made := NativeMemoryPhysicalProgram.compiled q p D δ ε slot j listed
  obtain ⟨p_,good,⟨shape⟩⟩ := NativeMemoryPhysicalPlan.prepared q p D δ ε slot j listed
  obtain rfl := Option.some.inj (made.symm.trans good)
  have layout := NativeCappedMemoryDeadlines.compiled_layout q p D δ ε slot j listed
  have fits := NativeCappedProgramRanges.build code.geometry.packets code.geometry.reserve slots.names j.original.tree widths made
  have initial := NativeCappedStart.initial q p D δ ε slot j listed dist metric code.geometry.reserve book honest
  have same := NativeCappedStart.phase q p D δ ε slot j listed dist metric
  have calibration : NativeCappedMetricExecution.Calibration (pts:=points_) slots j.original.location (NativeCopiedReceipts.compiled L) (model) q.source := by
    refine ⟨metric,NativeCopiedRows.typed _ _ _ _ dist metric,NativeCappedStart.registered q p D δ ε slot j listed,?_,fun x a => same a x⟩
    intro x a found;obtain ⟨y,named,_⟩ := NativeCappedStart.placed q p D δ ε slot j listed x a found;exact same a y named
  have seed : Seed ((points_).time dist) j.original.location.handle (root.opening book) := by
    obtain ⟨a,⟨x,_,named⟩,early⟩ := NativeCappedRoots.seed q p D δ ε slot j listed code.geometry.reserve book
    obtain ⟨y,found,_⟩ := NativeCappedStart.placed q p D δ ε slot j listed x a named
    refine ⟨a,⟨y,found⟩,?_⟩
    have price := initial.2 a
    rw [same a y found] at price
    exact price.trans_eq early
  have inherited : Cover ((points_).time dist) j.original.location.handle win.2.cap := by
    rintro a ⟨x,named⟩
    have val := initial.2 a;rw [same a x named] at val;exact val.trans (root.initial_key_inside book x a named).2
  exact licensed slots code.code.leaders root (NativeCopiedReceipts.compiled L) (model) q.source calibration family batches
    code.code.program book shape layout (NativeCappedMetricProgram.actual q p D δ ε slot j listed) fits seed inherited initial

include metric in
theorem actual (j : J) (listed : j∈(L).jobs) (book : ClosedPhysicalRoot.Book H H)
    (honest : NativePrices.BookOK (model) G q.source Copy.site book) :
    let out := (NativeMemoryPhysicalProgram.execute q p D δ ε slot j listed (program j listed) book).1
    NativeRolePrices.Priced (g:=G) (src:=q.source) (point:=Copy.site) (model) j.original.location (physical out) := by
  intro out
  let code := program j listed
  let slots := NativeColdMount.slots q p D δ ε slot j listed
  let job := (NativeClockMemory.attach q p D code.geometry.reserve (NativeCopiedCalibration.upper (NativeGroupedSolve.prepared q p)) j (NativeClockMemory.positive q p D δ ε slot j listed)).original
  have ran := observed q p D δ ε slot dist metric j listed book (fun _ => NativeCopiedReceipts.compiled L) (fun _ => rfl) honest
  have eq := NativeCappedKernel.root slots code.code.leaders j.original.location (NativeCopiedReceipts.compiled L) code.code.program (job.opening book) (job.cap book) (NativeColdPhysical.mount slots (job.initial book))
  exact Eq.mp (congrArg (fun res => NativeRolePrices.Priced (g:=G) (src:=q.source) (point:=Copy.site) (model) j.original.location (physical res.1)) eq) ran

end UndirectedSSSP.NativeCappedMemoryPrices
