import NativeCappedWaitingCash
import NativeCappedMemoryDeadlines

/-! The initial root range starts at the actual minimum entry quote.
For an entire real root invocation its failed probes cost at most the
root reserve plus the weighted sum of its actual adjacent paths and
physical child radii. Each successful pivot spends a distinct bit. -/
noncomputable section
set_option maxHeartbeats 2400000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeCappedRootProbeCost
open scoped NNReal
open NativeColdProgram (Program Group fresh Window)
open NativeClockGaps (Anchors)
open NativeColdPhysical (State physical)
open NativeColdOffers (Handles)
open NativeSplitBlocks (Index)
open NativeCappedShape (Shape Own)
open NativeCappedTemporalLayout (Layout)
open NativeCappedProgramRanges (Matches)
open NativeCappedTimelyReceipt (History)
open NativeCappedGroupWaiting (observed)
open NativeCappedWaitingCash (income)
open NativePhysicalCalendar (Addressing)
open OriginalOutput (Graph)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
variable {k h : Nat}
variable {A T V I : Type} [DecidableEq A] [DecidableEq T] {G : Graph V ℝ≥0 I} {pts : Anchors A V} {point : T→V}
variable (slots : Handles A h) (leaders : Array (Index h))
variable (j : NativeRootForest.Job A T) (rows : PhysicalBusiness.GraphRows G point) (book : ClosedPhysicalRoot.Book A T)
variable (g : Group G pts h (Program G pts h k) j.tree)
local notation "lo" => j.opening book
local notation "hi" => j.cap book
local notation "win" => (⟨none,.root (lo) (hi)⟩ : Window)
local notation "cache" => fresh (k+1) (.inr g) (lo)
local notation "state" => NativeColdPhysical.mount slots (j.initial book)
def counts := (observed slots leaders j.location rows g (win) ⟨id,id⟩ (cache) (state)).counts

theorem job (shape : Shape slots leaders (k+1) (.inr g) j.location.handle)
    (layout : Layout slots (k+1) (.inr g) j.location.handle) (fit : Matches (k+1) (.inr g) (NativeColdBuild.full h))
    (reg : NativePrices.Registered j.location.ports rows)
    (inj : Function.Injective (fun a => (j.location.ports.template a).address)) (inv : ∀x a,j.location.handle x=some a → j.location.address a=x) :
    let work := counts slots leaders j rows book g
    (work.surviving:ℝ)*g.width≤income g.gaps g.width g.reserve ∧ work.probes=work.openings+work.surviving ∧ work.openings≤g.count+1 := by
  intro work
  let start := NativeCappedGroupWaiting.initial g (win) (cache) (state)
  let ctx := NativeCappedKernel.callback slots j.location rows
  let service := NativeCappedChildService.dispatch slots leaders g ctx (⟨id,id⟩ : NativeClockPhysical.Path j.tree j.tree)
  let q := (NativeCappedProgram.refresh g.range none (lo) (lo) (state)).1
  have price : q=lo := max_eq_left (min_le_left ..)
  let memo : NativeClockMachine.Memo := ⟨q,q,min (q+g.reserve) (hi).endpoint,some q⟩
  let visit := NativeClockMachine.enter g.width g.positive g.reserve (win).2 none (fun _ => some q)
  have area : g.range=NativeColdBuild.full h := fit.1
  obtain ⟨a,here⟩ := ArchiveRoot.occupied j.handles
  have inside := ArchiveRoot.inside j.handles (j.quote book) a here
  have ordered : (lo)≤(hi).endpoint := inside.1.trans inside.2
  have admitted : NativeSchedule.Contains (win).2.lo (win).2.hi q := by
    change (lo)≤q ∧ q≤(hi).endpoint
    rw [price];exact ⟨le_rfl,ordered⟩
  have cap : q≤memo.cap := le_min (le_add_of_nonneg_right shape.1.nonnegative) (price.le.trans ordered)
  let o : NativeCappedPause.Opening g.width g.positive (win).2 visit :=
    ⟨memo,q,1,1,by simp only [visit,NativeClockMachine.enter,show (win).2.lo≤q ∧ (win).2.hi.Admits q from admitted];rfl,
      rfl,min_le_right ..,by change max q (lo)≤min (hi).endpoint memo.cap;exact max_le (le_min (price.le.trans ordered) cap) (le_min ordered (price.ge.trans cap))⟩
  let P := fun s : State A T j.tree h => History j.location (lo) (physical s)
  have law : NativeCappedFrontierDispatch.Business slots j.location.handle j.location.address ctx P :=
    ⟨NativeCappedVisitor.physical slots j.location rows,NativeCappedFenceExecution.physical slots j.location rows,
     NativeCappedFrontierFloor.physical slots j.location rows,inv,NativeCappedTimelyReceipt.shrink j.location _,
     fun x _ cmd cuts s old floor => NativeCappedTimelyReceipt.leaf j.location _ rows reg inj slots x cmd cuts s old floor⟩
  have bank := (NativeColdPhysical.first slots (j.initial book)).2
  have fences := NativeCappedFenceCache.initial (k+1) (.inr g) g.range ⟨rfl,fit.2⟩ (lo) (area ▸ NativeCappedRoots.whole h)
  have bound := NativeCappedGroupWaiting.charged slots leaders j.location rows g j.location.handle (win) ⟨id,id⟩ (cache) (state)
    shape layout fit.2 (fun _ => rfl) (fun _ _ => rfl) P law (fun _ => False) bank fences
    (show P (state) from ⟨NativeCappedOfferBook.initial j book,(fun _ no => by cases no),(fun _ no => by cases no)⟩)
    (fun _ => le_rfl) o (NativeCappedCheckpoint.fresh shape.1.bands _ _ _ (fun _ _ _ => rfl))
    (fun b ⟨x,hx⟩ _ => (max_le (price.le.trans (j.initial_key_inside book x b hx).1) (j.initial_key_inside book x b hx).1))
  let out := observed slots leaders j.location rows g (win) ⟨id,id⟩ (cache) (state)
  let stop := NativeCappedGroupWaiting.close g.width q visit.frames
  have paid := NativeCappedWaitingCash.fresh (M:=NativeCappedChildService.Memo g) shape.1.bands g.gaps g.width g.positive g.reserve memo.cap q q
    shape.1.nonnegative (min_le_left ..) (le_add_of_nonneg_right g.positive.le) start.physical
  have safe := NativeCappedWaitingCash.nonnegative shape.1.bands g.gaps g.width g.positive memo.cap stop out.current
  have used : (work.surviving:ℝ)*g.width≤income g.gaps g.width g.reserve := (le_add_of_nonneg_right safe).trans (bound.trans paid)
  have measured := NativeCappedProbeLedger.total slots leaders g.gaps g.directory service visit.frames start
  have initial : NativeSplitService.free start.opened=g.count+1 := by
    change NativeSplitService.free (Vector.replicate (g.count+1) false)=_
    simp [NativeSplitService.free]
  exact ⟨used,measured.2.1,(Nat.le_add_right _ _).trans (measured.2.2.trans initial).le⟩

end UndirectedSSSP.NativeCappedRootProbeCost
