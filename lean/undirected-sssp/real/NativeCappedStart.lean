import NativeCappedQuotes

/-! Exact initial pricing and row registration for the twice-relocated
physical root. The incoming archive shares the same copy indices as the
real row targets. Every named slot belongs to the root's list of true
callbacks, so the actual entry maximum covers its true metric phase. -/

noncomputable section
set_option maxHeartbeats 1200000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeCappedStart

open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters prepared geometry)
open NativeMemoryJobs (Forest Handle capacity)
open NativeMemoryRegistration (raw)
open NativeCopiedRows (Copy)
open NativeClockGaps (Anchors)
open MarkTree (Site)
open NativeSplitBlocks (Index)
open OriginalOutput (IsDistance)
variable {n m : Nat} {s : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es s}
variable (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (δ ε : ℝ) (slot : Fin (capacity q D))
local notation "G" => OriginalRows.graph (HardeningPipeline.edges q.numerical)
local notation "L" => raw q p D δ ε slot
local notation "H" => Handle q D
local notation "J" => NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count
variable (j : NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count) (listed : j∈(raw q p D δ ε slot).jobs)
include listed
local notation "slots" => NativeColdMount.slots q p D δ ε slot j listed
local notation "pts" => NativeCappedMemory.anchors q p D

theorem registered : NativePrices.Registered j.original.location.ports (NativeCopiedReceipts.compiled L) := by
  obtain ⟨i,_,issued⟩ := List.mem_filterMap.mp listed
  obtain ⟨sites,stored,rfl⟩ := (NativeFiberJobs.shape ..).mp issued
  intro batch present row belongs y target _
  obtain ⟨a,rfl⟩ := NativeCopiedRows.targets_actual _ _ _ _ batch present row belongs y target
  change (NativeCopiedRows.fire _ _ (Copy.decode (L).source a.index)).address=a.index.val
  rw [Copy.decode_index];rfl

theorem placed (i : Index (NativeColdLeaves.width j.original.tree)) (a : H) (named : (slots).names.get i=some a) :
    ∃x : Site j.original.tree,j.original.location.handle x=some a ∧ NativeColdLeaves.address j.original.tree x=i := by
  let x := j.original.location.address a
  have pos : NativeColdLeaves.address j.original.tree x=i := (slots).inverse i a named
  refine ⟨x,?_,pos⟩
  rw [←NativeColdLeaves.named j.original.tree j.original.location.handle x,pos];exact named

theorem real (a : H) (x : Site j.original.tree) (named : j.original.location.handle x=some a) :
    a.role∈NativeRoles.tickets (NativeRoles.table (geometry q p)) ∧ a.role.role.real=true := by
  obtain ⟨i,_,issued⟩ := List.mem_filterMap.mp listed
  obtain ⟨sites,stored,rfl⟩ := (NativeFiberJobs.shape ..).mp issued
  let X := NativeMemoryJobs.family q p D δ ε (NativeMemoryRegistration.micro q) (NativeMemoryRegistration.micro_positive q)
  have ok := (NativeFiberJobs.handle_iff X _ i x a).mp named
  obtain ⟨obs,avail⟩ := Bool.and_eq_true_iff.mp ok.2.2.1
  exact ⟨(NativeRoles.ticket_iff ..).mpr (List.contains_iff_mem.mp avail),obs⟩

variable (dist : Fin q.addresses.size → ℝ≥0) (metric : ∀v,IsDistance (OriginalRows.graph (HardeningPipeline.edges q.numerical)) q.source v (dist v))
local notation "model" => NativeCopiedRows.baselines (geometry q p) dist metric (2*capacity q D)

theorem phase (a : H) (x : Site j.original.tree) (name : j.original.location.handle x=some a) :
    (model).baseline (j.original.location.ports.template a).address=(pts).time dist a := by
  obtain ⟨visible,actual⟩ := real q p D δ ε slot j listed a x name
  rw [(L).templates j listed a]
  change (model).baseline a.index.val=(pts).time dist a
  rw [NativeCopiedRows.baseline_eq,NativeCappedMemory.baseline q p D a visible actual dist metric]

theorem initial (reserve : Nat → ℝ) (book : ClosedPhysicalRoot.Book H H)
    (prior : NativePrices.BookOK (model) G q.source Copy.site book) :
    NativeRolePrices.Priced (g:=G) (src:=q.source) (point:=Copy.site) (model) j.original.location
      (NativeColdPhysical.physical (NativeColdMount.mount q p D δ ε slot reserve j listed book)) := by
  let job := (NativeClockMemory.attach q p D reserve (NativeCopiedCalibration.upper (prepared q p)) j
    (NativeClockMemory.positive q p D δ ε slot j listed)).original
  change NativeRolePrices.Priced (g:=G) (src:=q.source) (point:=Copy.site) (model) job.location (job.initial book)
  refine ⟨prior,fun a => ArchiveRoot.lower (model) job.location.ports job.force book a ?_ prior.1.2⟩
  change (model).baseline (j.original.location.ports.template a).address≤_
  rw [(L).templates _ listed a]
  change (model).baseline a.index.val≤_
  rw [NativeCopiedRows.baseline_eq]
  exact NativeCalibratedWindows.force_ge _ _ (NativeCopiedCalibration.upper_attained _) _ metric _

theorem cap (reserve : Nat → ℝ) (book : ClosedPhysicalRoot.Book H H)
    (prior : NativePrices.BookOK (model) G q.source Copy.site book) :
    let job := (NativeClockMemory.attach q p D reserve (NativeCopiedCalibration.upper (prepared q p)) j
      (NativeClockMemory.positive q p D δ ε slot j listed)).original
    NativeCappedReach.Covers slots (NativeColdBuild.full _) pts dist (job.cap book).endpoint := by
  intro job a owned
  obtain ⟨idx,_,real_⟩ := owned
  obtain ⟨x,named,_⟩ := placed q p D δ ε slot j listed idx a real_
  have low := (initial q p D δ ε slot j listed dist metric reserve book prior).2 a
  rw [phase q p D δ ε slot j listed dist metric a x named] at low
  exact low.trans (ArchiveRoot.inside job.handles (job.quote book) a (j.original.owns x a named)).2

end UndirectedSSSP.NativeCappedStart
