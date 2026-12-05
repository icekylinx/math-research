import NativePreparedQuotedStart

/-! The root's first scalar is attained by an actual installed copy.
The full blocked range starts without fences. The minimum refresh
therefore enters the root at its true opening, and the permanent
metric cap covers every named handle in the padded root tape. -/

noncomputable section
set_option maxHeartbeats 1200000
set_option quotPrecheck false
namespace UndirectedSSSP.NativePreparedQuotedRoots

open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters prepared geometry)
open NativeMemoryJobs (Forest Handle capacity)
open NativePreparedQuotedLayout (raw)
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
variable (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (cfg : NativePreparedQuotedLayout.Configuration q p D)
local notation "G" => OriginalRows.graph (HardeningPipeline.edges q.numerical)
local notation "L" => raw q p D cfg
local notation "H" => Handle q D
variable (j : NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count) (listed : j∈(raw q p D cfg).jobs)
include listed
local notation "slots" => NativePreparedQuotedLayout.slots q p D cfg j listed
local notation "pts" => NativeCappedMemory.anchors q p D
local notation "zone" => NativeColdBuild.full (NativeColdLeaves.width j.original.tree)
local notation "task" => fun reserve => (NativeClockMemory.attach q p D reserve (NativeCopiedCalibration.upper (prepared q p)) j
  (NativePreparedQuotedLayout.positive q p D cfg j listed)).original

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
  obtain ⟨x,named⟩ := installed q p D cfg j listed a belongs
  let i := NativeColdLeaves.address j.original.tree x
  have inside : Includes zone i := ⟨Nat.zero_le _,by change i.val≤2^(NativeColdLeaves.width j.original.tree)-1;have := i.isLt;omega⟩
  exact ⟨a,⟨i,inside,(NativeColdLeaves.named j.original.tree j.original.location.handle x).trans named⟩,read⟩

end UndirectedSSSP.NativePreparedQuotedRoots
