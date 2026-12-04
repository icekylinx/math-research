import NativeCappedProbeCounts

/-! Sum the physical counters of successive capped frames while retaining
their exact program state. A cold record is counted once for each frame
that actually keeps it, including repeated visits after clipping. -/

noncomputable section
namespace UndirectedSSSP.NativeCappedProbeLedger

open scoped NNReal
open NativeColdOrder (Acc Service Item)
open NativeColdProgram (Loop fee)
open NativeColdPhysical (State)
open NativeColdOffers (Handles)
open NativeColdPivot (Directory)
open NativeClockMachine (Frame)
open NativeClockGaps (Anchors)
open NativeSplitBlocks (Index)
open NativeSplitService (free)
open NativeCappedProbeCounts (cold)
open OriginalOutput (Graph)
variable {A T M V I : Type} [DecidableEq A] {G : Graph V ℝ≥0 I} {pts : Anchors A V}

structure Count where
  probes : Nat := 0
  openings : Nat := 0
  surviving : Nat := 0
  served : Nat := 0
  bookkeeping : Nat := 0

structure Observation (A T M : Type*) (g : MarkTree.Tree ℝ) (h m : Nat) where
  current : Loop A T g h m M
  counts : Count

variable (slots : Handles A h) (leaders : Array (Index h)) (c : NativeGapRelease.Children G pts m) (d : Directory h m)
variable (visits : (f : Frame w) → Service A T g h m M)

def advance (s : Observation A T M g h m) (f : Frame w) : Observation A T M g h m :=
  let a := s.current
  let out := NativeCappedSweep.frame (NativeColdForce.step slots leaders c d f) d (visits f) a.items a.opened a.physical
  let overhead := 1+a.items.length+out.1.served+out.2.length
  ⟨⟨fee out.1.state overhead,out.1.opened,out.2⟩,
    ⟨s.counts.probes+out.1.probes,s.counts.openings+out.1.starts,s.counts.surviving+cold out.2,
      s.counts.served+out.1.served,s.counts.bookkeeping+overhead⟩⟩

def ledger (fs : List (Frame w)) (s : Observation A T M g h m) := fs.foldl (advance slots leaders c d visits) s

theorem state (fs : List (Frame w)) (s : Observation A T M g h m) :
    (ledger slots leaders c d visits fs s).current=NativeCappedProgram.frames slots leaders c d visits fs s.current := by
  induction fs generalizing s with
  | nil => rfl
  | cons f fs ih => exact ih (advance slots leaders c d visits s f)

theorem balance (fs : List (Frame w)) (s : Observation A T M g h m) :
    let out := ledger slots leaders c d visits fs s
    out.counts.probes+s.counts.openings+s.counts.surviving=s.counts.probes+out.counts.openings+out.counts.surviving ∧
      out.counts.openings+free out.current.opened=s.counts.openings+free s.current.opened := by
  induction fs generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons f fs ih =>
    let next := advance slots leaders c d visits s f
    let a := s.current
    let step_ := NativeCappedSweep.frame (NativeColdForce.step slots leaders c d f) d (visits f) a.items a.opened a.physical
    obtain ⟨one,two⟩ := NativeCappedProbeCounts.actual d (visits f) slots leaders c f a.items a.opened a.physical
    change step_.1.probes=step_.1.starts+cold step_.2 at one
    change step_.1.starts+free step_.1.opened=free s.current.opened at two
    let out := ledger slots leaders c d visits fs next
    obtain ⟨test,bits⟩ := ih next
    change out.counts.probes+(s.counts.openings+step_.1.starts)+(s.counts.surviving+cold step_.2)=
      (s.counts.probes+step_.1.probes)+out.counts.openings+out.counts.surviving at test
    change out.counts.openings+free out.current.opened=s.counts.openings+step_.1.starts+free step_.1.opened at bits
    change out.counts.probes+s.counts.openings+s.counts.surviving=s.counts.probes+out.counts.openings+out.counts.surviving ∧
      out.counts.openings+free out.current.opened=s.counts.openings+free s.current.opened
    exact ⟨by omega,by omega⟩

theorem total (fs : List (Frame w)) (s : Loop A T g h m M) :
    let run := ledger slots leaders c d visits fs ⟨s,{}⟩
    run.current=NativeCappedProgram.frames slots leaders c d visits fs s ∧
      run.counts.probes=run.counts.openings+run.counts.surviving ∧
      run.counts.openings+free run.current.opened=free s.opened := by
  intro run
  exact ⟨state ..,by simpa using balance slots leaders c d visits fs ⟨s,{}⟩⟩

end UndirectedSSSP.NativeCappedProbeLedger
