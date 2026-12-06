import NativeCappedStart

/-! The root's first scalar is attained by an actual installed copy.
The full blocked range starts without fences. The minimum refresh
therefore enters the root at its true opening, and the permanent
metric cap covers every named handle in the padded root tape. -/

noncomputable section
set_option maxHeartbeats 1200000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeCappedRoots

open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters prepared geometry)
open NativeMemoryJobs (Forest Handle capacity)
open NativeMemoryRegistration (raw)
open NativeCopiedRows (Copy)
open NativeSplitScopes (Span)
open NativeColdIntervals (Includes)
open NativeClockMachine (Parent)
open OriginalOutput (IsDistance)
open MarkTree (Site)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

theorem attained (s : WindowExhaustion.Sites A) (f : A → ℝ) : ∃a,s.Owns a ∧ f a=(ArchiveRoot.extrema s f).1 := by
  induction s with
  | leaf a => exact ⟨a,rfl,rfl⟩
  | children l r il ir =>
    by_cases first : (ArchiveRoot.extrema l f).1≤(ArchiveRoot.extrema r f).1
    · obtain ⟨a,belongs,read⟩ := il
      exact ⟨a,.inl belongs,read.trans (min_eq_left first).symm⟩
    · obtain ⟨a,belongs,read⟩ := ir
      exact ⟨a,.inr belongs,read.trans (min_eq_right (le_of_not_ge first)).symm⟩

theorem whole (h : Nat) : Span (fun _ => False) (NativeColdBuild.full h).first (NativeColdBuild.full h).last := by
  intro x
  constructor
  · intro _
    exact ⟨Nat.zero_le _,by change x.val≤2^h-1;have := x.isLt;omega⟩
  · intro _ _ impossible;contradiction

variable {n m : Nat} {s : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es s}
variable (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (δ ε : ℝ) (slot : Fin (capacity q D))
local notation "G" => OriginalRows.graph (HardeningPipeline.edges q.numerical)
local notation "L" => raw q p D δ ε slot
local notation "H" => Handle q D
variable (j : NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count) (listed : j∈(raw q p D δ ε slot).jobs)
include listed
local notation "slots" => NativeColdMount.slots q p D δ ε slot j listed
local notation "pts" => NativeCappedMemory.anchors q p D
local notation "zone" => NativeColdBuild.full (NativeColdLeaves.width j.original.tree)
local notation "task" => fun reserve => (NativeClockMemory.attach q p D reserve (NativeCopiedCalibration.upper (prepared q p)) j
  (NativeClockMemory.positive q p D δ ε slot j listed)).original

theorem installed (a : H) (owned : j.original.handles.Owns a) :
    ∃x : Site j.original.tree,j.original.location.handle x=some a := by
  obtain ⟨i,_,issued⟩ := List.mem_filterMap.mp listed
  obtain ⟨sites,stored,rfl⟩ := (NativeFiberJobs.shape ..).mp issued
  exact (NativeFiberJobs.roster_iff ..).mp ⟨sites,stored,owned⟩

theorem seed (reserve : Nat → ℝ) (book : ClosedPhysicalRoot.Book H H) :
    let job := (task) reserve
    ∃a,NativeCappedReach.Owns slots zone a ∧ job.quote book a=job.opening book := by
  intro job
  obtain ⟨a,belongs,read⟩ := attained job.handles (job.quote book)
  obtain ⟨x,named⟩ := installed q p D δ ε slot j listed a belongs
  let i := NativeColdLeaves.address j.original.tree x
  have inside : Includes zone i := ⟨Nat.zero_le _,by change i.val≤2^(NativeColdLeaves.width j.original.tree)-1;have := i.isLt;omega⟩
  exact ⟨a,⟨i,inside,(NativeColdLeaves.named j.original.tree j.original.location.handle x).trans named⟩,read⟩

variable (dist : Fin q.addresses.size → ℝ≥0) (metric : ∀v,IsDistance (OriginalRows.graph (HardeningPipeline.edges q.numerical)) q.source v (dist v))
local notation "model" => NativeCopiedRows.baselines (geometry q p) dist metric (2*capacity q D)

theorem clock (reserve : Nat → ℝ) (book : ClosedPhysicalRoot.Book H H) (prior : NativePrices.BookOK model G q.source Copy.site book)
    (w extra : ℝ) (pos : 0<w) (diam : NativeCappedReach.Diameter slots zone G pts extra) :
    let job := (task) reserve
    let parent := Parent.root (job.opening book) (job.cap book)
    let state := NativeColdMount.mount q p D δ ε slot reserve j listed book
    let quote := (NativeCappedProgram.refresh zone none (job.opening book) parent.lo state).1
    quote=job.opening book ∧ ∃mem,(NativeClockMachine.enter w pos extra parent none (fun _ => some quote)).saved=some mem ∧
      mem.first=quote ∧ mem.cap=min (quote+extra) (job.cap book).endpoint ∧ NativeCappedReach.Covers slots zone pts dist mem.cap := by
  intro job parent state quote
  have paid := NativeCappedStart.initial q p D δ ε slot j listed dist metric reserve book prior
  have low : NativeCappedReach.Lower slots pts dist state := by
    intro i a named
    obtain ⟨x,has,_⟩ := NativeCappedStart.placed q p D δ ε slot j listed i a named
    exact (NativeCappedStart.phase q p D δ ε slot j listed dist metric a x has) ▸ paid.2 a
  obtain ⟨a,owned,atMin⟩ := seed q p D δ ε slot j listed reserve book
  have arrives : ∃b,NativeCappedReach.Owns slots zone b ∧ (pts).time dist b≤job.opening book :=
    ⟨a,owned,(low _ _ owned.choose_spec.2).trans_eq atMin⟩
  have same : quote=job.opening book := max_eq_left (min_le_left ..)
  have valid := (NativeColdMount.mounted q p D δ ε slot reserve j listed book).2
  have real := NativeCappedReach.permanent slots zone w pos parent extra (job.opening book) state valid.1 valid.2
    (whole _) q.source dist metric low arrives diam (NativeCappedStart.cap q p D δ ε slot j listed dist metric reserve book prior)
  have h : job.opening book≤(job.cap book).endpoint := atMin ▸
    (ArchiveRoot.inside job.handles (job.quote book) a (j.original.owns _ _ (NativeCappedStart.placed q p D δ ε slot j listed _ a owned.choose_spec.2).choose_spec.1)).2
  exact ⟨same,real (le_of_eq same.symm) (by change quote≤(job.cap book).endpoint;rw [same];exact h)⟩

end UndirectedSSSP.NativeCappedRoots
