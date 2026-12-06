import NativeCappedPriorityAgenda

/-! An ordered pass over the real twice-placed root programs. The
activation flags and minimum quote index persist between jobs. Only
the serial-delimited prefix written by a newly opened root is fed to
the next one. The erased trace retains the precise chronological input
and output books for downstream graph propagation. -/

noncomputable section
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 2500
namespace UndirectedSSSP.NativeCappedMemoryForest

open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters)
open NativeMemoryJobs (Forest Handle capacity)
open NativeCopiedRows (Copy)
open NativePhysicalCalendar (Sample)
open ClosedPhysicalRoot (Book)
open OriginalOutput (Graph)
variable {n m : Nat} {source : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es source}
variable (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (δ ε : ℝ) (slot : Fin (capacity q D))
local notation "G" => OriginalRows.graph (HardeningPipeline.edges q.numerical)
local notation "H" => Handle q D
local notation "L" => NativeMemoryRegistration.raw q p D δ ε slot
local notation "R" => NativeCopiedReceipts.compiled L
local notation "J" => NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count
local notation "E" => Entry q p D δ ε slot

inductive Trace : List J → Book H H → List (E) → Book H H → Prop where
  | nil (before : Book H H) : Trace [] before [] before
  | skip {tail before log after_} (j : J) (cold : GraphForest.rootEnabled (L).seeds before j.original.id=false)
      (next : Trace tail before log after_) : Trace (j::tail) before log after_
  | step {tail log after_} (e : E) (next : Trace tail e.after log after_) : Trace (e.job::tail) e.before (e::log) after_

structure Run (input : List J) (start : Book H H) where
  book : Book H H
  opened : List (E)
  activationChecks : Nat
  serialChecks : Nat
  writes : Nat
  trace : Trace q p D δ ε slot input start opened book
  checked : activationChecks=input.length
  prefixChecks : serialChecks≤writes+opened.length
  additions : book.offers.length=writes+start.offers.length
  sound : PhysicalBusiness.Sound G q.source Copy.site book.physical
  history : DirectReceipts.History R book

variable (compare : DecidableLE ℝ)

private theorem recorded {js : List J} {before after_ : Book H H} {log : List (E)}
    (trace : NativeCappedRootAgenda.Trace (NativeCappedPriorityEntry.spec q p D δ ε slot) (L).seeds js before log after_) :
    Trace q p D δ ε slot js before log after_ := by
  induction trace with
  | nil => exact .nil _
  | skip j cold _ ih => exact .skip j (j.named ▸ cold) ih
  | step e _ ih => exact .step e ih

def run : Run q p D δ ε slot (L).jobs (GraphForest.initial (A:=H) (L).source) := by
  let actual := NativeCappedPriorityAgenda.run q p D δ ε slot compare
  exact ⟨actual.book,actual.opened,actual.checks,actual.serialChecks,actual.writes,
    recorded q p D δ ε slot actual.trace,actual.tested,actual.examined,actual.growth,actual.final_valid.1,actual.final_valid.2⟩

structure Seen (a : H) where
  root : E
  opened : root∈(run q p D δ ε slot compare).opened
  sample : Sample H H root.job.original.tree
  archived : sample∈root.samples
  logged : NativePhysicalCalendar.Logged root.job.original.location R sample (run q p D δ ε slot compare).book
  handle : sample.handle=a
  home : root.job.original.id=(L).placement.root a

theorem archive_work :
    let out := run q p D δ ε slot compare
    out.activationChecks+out.serialChecks+out.writes≤(L).jobs.length+out.opened.length+2*out.book.offers.length := by
  intro out
  have tests := out.checked
  have head := out.prefixChecks
  have growth := out.additions
  change out.book.offers.length=out.writes+0 at growth
  omega

end UndirectedSSSP.NativeCappedMemoryForest
