import NativeCappedPriorityLeaf
import NativeCappedCutExecution
import NativeCappedIndexedJob

/-! A capped root now dispatches numbered writers and settles passive
tickets online in its retained physical word store. Shape and local
tree layout give the chronological cut condition required by the
two priority views through the actual execution. -/
noncomputable section
set_option maxHeartbeats 2000000
namespace UndirectedSSSP.NativeCappedPriorityJob
open scoped NNReal
open NativeCappedPriorityLeaf (Ordered context)
open NativeCappedAuxSweep (log)
open NativeColdOffers (Handles)
open NativeColdPhysical (State)
open NativeClockGaps (Anchors)
open NativeCuts (Cut)
open NativePhysicalCalendar (Addressing)
open NativeColdProgram (Program fresh)
open NativeSplitBlocks (Index)
open NativePatchedCallback (Setup)
open IndexedPassiveRetirement (Storage)
open OriginalOutput (Graph)
open NativeSchedule (lowerCut)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
variable {A T V I : Type} [DecidableEq A] [DecidableEq T] {G : Graph V ℝ≥0 I} {pts : Anchors A V} {point : T→V}
variable {loc : Addressing A T full} {rows : PhysicalBusiness.GraphRows G point}
variable (slots : Handles A h) (leaders : Array (Index h)) (cfg : Setup loc rows n)
variable (writer : IndexedNativeCalendar.Dispatch loc.ports rows a r) (compare : DecidableLE ℝ)
variable (p : Program G pts h k full)

private def action (lo : ℝ) (hi : Cut ℝ) (s : State A T full h) :=
  NativeCappedAuxProgram.run slots leaders loc rows (NativeCappedPriorityLeaf.leaf cfg compare (lowerCut lo) slots writer)
    k p ⟨none,.root lo hi⟩ (NativeCappedPatchedPaths.origin full) (fresh k p lo) s

def execute (lo : ℝ) (hi : Cut ℝ) (s : State A T full h) (store : Storage n ℝ≥0) :=
  let dual := (NativePatchedRun.start cfg compare (NativeColdPhysical.physical s) lo store).dual
  let out := (action slots leaders cfg writer compare p lo hi s).eval dual
  (out.1,out.2.raw.store)

theorem execute_ordered (lo : ℝ) (hi : Cut ℝ) (s : State A T full h) (store : Storage n ℝ≥0)
    (empty : s.samples=[]) (bank : store.view cfg.addr=s.store.machine.body.physical.bank)
    (ord : Ordered (lowerCut lo) (NativeCappedProgram.begin slots leaders loc rows p lo hi s).1.samples) :
    let out := execute slots leaders cfg writer compare p lo hi s store
    out.1=NativeCappedProgram.begin slots leaders loc rows p lo hi s ∧ out.2.view cfg.addr=out.1.1.store.machine.body.physical.bank := by
  let step := action slots leaders cfg writer compare p lo hi s
  let dual := (NativePatchedRun.start cfg compare (NativeColdPhysical.physical s) lo store).dual
  have ready : (context cfg compare (lowerCut lo)).ready (log s) dual := by
    change (∀f,NativePatchedCallback.Good cfg compare (NativeCappedPriorityLeaf.latest (lowerCut lo) s.samples) f dual) ∧ _
    rw [empty]
    exact NativePatchedRun.start_ready cfg compare (NativeColdPhysical.physical s) lo store bank
  obtain ⟨same,ok⟩ := step.correct dual ready ord
  refine ⟨same,?_⟩
  change (step.eval dual).2.raw.store.view cfg.addr=(step.eval dual).1.1.store.machine.body.physical.bank
  rw [same]
  exact ok.2

omit [DecidableEq A] [DecidableEq T] in
theorem from_span (lo : ℝ) (hi : Cut ℝ) (xs : List (NativePhysicalCalendar.Sample A T full))
    (span : NativeCappedCutSpans.Span (NativeCappedCutSpans.Window ⟨id,id⟩ lo hi) [] xs) : Ordered (lowerCut lo) xs := by
  obtain ⟨ds,eq,each,order⟩ := span.pieces
  rw [List.append_nil] at eq
  subst xs
  refine ⟨?_,order.imp (fun apart => apart.cuts)⟩
  intro x member site
  obtain ⟨read,within,same⟩ := each x member
  rw [same]
  exact (NativeCappedCutSpans.bounds read within site).1

theorem execute_exact (lo : ℝ) (hi : Cut ℝ) (s : State A T full h) (store : Storage n ℝ≥0)
    (empty : s.samples=[]) (bank : store.view cfg.addr=s.store.machine.body.physical.bank)
    (shape : NativeCappedShape.Shape slots leaders k p loc.handle) (layout : NativeCappedTemporalLayout.Layout slots k p loc.handle) :
    let out := execute slots leaders cfg writer compare p lo hi s store
    out.1=NativeCappedProgram.begin slots leaders loc rows p lo hi s ∧ out.2.view cfg.addr=out.1.1.store.machine.body.physical.bank := by
  apply execute_ordered slots leaders cfg writer compare p lo hi s store empty bank
  apply from_span lo hi
  have span := NativeCappedCutExecution.begun slots leaders loc rows k p shape layout lo hi s
  rwa [empty] at span

variable (j : NativeRootForest.Job A T) (config : Setup j.location rows n)
variable (dispatch : IndexedNativeCalendar.Dispatch j.location.ports rows a r) (addresses : Vector Nat d)
def indexed (p : Program G pts h k j.tree) (book : ClosedPhysicalRoot.Book A T) (store : Storage n ℝ≥0)
    (tables : NativeArchiveIndex.Tables rootsCount d) :=
  let key := IndexedRootForest.quoted compare addresses tables j book
  let window := ArchiveRoot.extrema j.handles key
  let s := NativeColdPhysical.mount slots (NativePhysicalCalendar.initial (tree:=j.tree) book key window.1)
  execute slots leaders config dispatch compare p window.1 ⟨window.2,true⟩ s store

theorem indexed_exact (p : Program G pts h k j.tree) (book : ClosedPhysicalRoot.Book A T) (store : Storage n ℝ≥0)
    (tables : NativeArchiveIndex.Tables rootsCount d) (valid : IndexedRootForest.Valid addresses book tables)
    (bank : store.view config.addr=book.physical.bank)
    (span : NativeCappedCutSpans.Span (NativeCappedCutSpans.Window ⟨id,id⟩ (j.opening book) (j.cap book)) []
      (NativeCappedProgram.begin slots leaders j.location rows p (j.opening book) (j.cap book) (NativeColdPhysical.mount slots (j.initial book))).1.samples) :
    let result := indexed slots leaders compare j config dispatch addresses p book store tables
    result.1=NativeCappedProgram.begin slots leaders j.location rows p (j.opening book) (j.cap book) (NativeColdPhysical.mount slots (j.initial book)) ∧
      result.2.view config.addr=result.1.1.store.machine.body.physical.bank := by
  simp only [indexed,IndexedRootForest.quoted_exact compare addresses tables j book valid]
  exact execute_ordered slots leaders config dispatch compare p _ _ _ store rfl bank (from_span _ _ _ span)

end UndirectedSSSP.NativeCappedPriorityJob
