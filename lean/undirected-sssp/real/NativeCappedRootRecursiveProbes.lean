import NativeCappedProbeInduction
import NativeCappedRootProbeCost

/-! The actual zeroed root cache and root price register discharge all
dynamic hypotheses of the all-depth debit theorem. The remaining
structural hypothesis is the normalized parent-child width alternative. -/
noncomputable section
set_option quotPrecheck false
namespace UndirectedSSSP.NativeCappedRootRecursiveProbes
open scoped NNReal
open NativeColdProgram (Program fresh Window)
open NativeClockGaps (Anchors)
open NativeColdPhysical (State physical)
open NativeColdOffers (Handles)
open NativeSplitBlocks (Index)
open NativeCappedShape (Shape Own)
open NativeCappedTemporalLayout (Layout)
open NativeCappedProgramRanges (Matches)
open NativeCappedTimelyReceipt (History)
open NativeCappedRecursiveCredit (budget balance)
open NativeCappedRecursiveProbes (failed)
open NativeCappedGridResidency (Normal)
open OriginalOutput (Graph)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
variable {k h : Nat} {A T V I : Type} [DecidableEq A] [DecidableEq T] {G : Graph V ℝ≥0 I} {pts : Anchors A V} {point : T→V}
variable (slots : Handles A h) (leaders : Array (Index h))
variable (j : NativeRootForest.Job A T) (rows : PhysicalBusiness.GraphRows G point) (book : ClosedPhysicalRoot.Book A T)
variable (p : Program G pts h k j.tree)
local notation "lo" => j.opening book
local notation "hi" => j.cap book
local notation "win" => (⟨none,.root (lo) (hi)⟩ : Window)
local notation "seed" => fresh k p (lo)
local notation "state" => NativeColdPhysical.mount slots (j.initial book)

def measured := failed slots leaders j.location rows k p (win) ⟨id,id⟩ (seed) (state)

theorem job (shape : Shape slots leaders k p j.location.handle) (layout : Layout slots k p j.location.handle)
    (fit : Matches k p (NativeColdBuild.full h)) (norm : Normal k p none)
    (reg : NativePrices.Registered j.location.ports rows) (inj : Function.Injective (fun a => (j.location.ports.template a).address))
    (inv : ∀x a,j.location.handle x=some a→j.location.address a=x) : (measured slots leaders j rows book p:ℝ)≤budget k p := by
  let visitor := NativeCappedKernel.callback slots j.location rows
  let P := fun s : State A T j.tree h => History j.location (lo) (physical s) ∧ ∀a,s.store.machine.reached a≤(lo)
  have law : NativeCappedFrontierDispatch.Business slots j.location.handle j.location.address visitor P := by
    refine ⟨NativeCappedVisitor.physical slots j.location rows,NativeCappedFenceExecution.physical slots j.location rows,
      NativeCappedFrontierFloor.physical slots j.location rows,inv,?_,?_⟩
    · intro s t drops old
      exact ⟨NativeCappedTimelyReceipt.shrink j.location _ drops old.1,fun a => ((congrFun drops.reached a).le).trans (old.2 a)⟩
    · intro x tag window cuts live old floor_
      have preserved := NativeCappedTimelyReceipt.leaf j.location _ rows reg inj slots x window cuts live old.1 floor_
      have unchanged := NativeCappedWaitingExecution.leaf slots j.location rows x window cuts live
      exact ⟨⟨preserved.1,fun a => ((congrFun unchanged a).le).trans (old.2 a)⟩,preserved.2⟩
  obtain ⟨a,hits⟩ := ArchiveRoot.occupied j.handles
  have endpoints := ArchiveRoot.inside j.handles (j.quote book) a hits
  have span : (win).2.hi.Admits (win).2.lo := endpoints.1.trans endpoints.2
  have legal : NativeCappedNormalizedCursor.Registered (lo) (win).2 := by change (hi).endpoint≤(hi).endpoint;exact le_rfl
  have start : P (state) := ⟨⟨NativeCappedOfferBook.initial j book,(fun _ no => by cases no),(fun _ no => by cases no)⟩,fun _ => le_rfl⟩
  have used := NativeCappedProbeInduction.run slots leaders j.location rows P law (lo) (fun _ paid => paid.2) k p _ j.location.handle shape layout fit (win) (lo) legal norm
    ⟨id,id⟩ (fun _ => rfl) (fun _ _ => rfl) (seed) (state) (fun _ => False) (NativeColdPhysical.first slots (j.initial book)).2
    (NativeCappedFenceCache.initial k p _ fit (lo) (NativeCappedRoots.whole h)) span (.inl ⟨lo,rfl,⟨le_rfl,span⟩,fun _ _ => rfl⟩)
    (fun b ⟨x,here⟩ _ => (j.initial_key_inside book x b here).1) start le_rfl
  let out := NativeCappedKernel.run slots leaders visitor k p (win) ⟨id,id⟩ (seed) (state)
  have nn : 0≤NativeCappedCallDebit.pending (balance slots leaders k p j.location.handle shape) out.2 out.1 := by
    cases kept : out.2 with
    | none => exact le_rfl
    | some mem => exact NativeCappedCreditBounds.live slots leaders k p _ shape mem out.1
  have allowance := NativeCappedRecursiveCredit.initial slots leaders k p _ shape (lo) (state)
  exact (le_add_of_nonneg_right nn).trans (used.trans allowance.le)

end UndirectedSSSP.NativeCappedRootRecursiveProbes
