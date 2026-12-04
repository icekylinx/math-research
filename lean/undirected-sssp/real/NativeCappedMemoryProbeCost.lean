import NativeCappedRootProbeCost
import NativeCappedMemoryForest

/-! Measure the top group of every actually opened physical root,
uniformly over its incoming book and the shape of its compiled program.
The account uses its real gap packet and physical child radii. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2000000
set_option Elab.async false
namespace UndirectedSSSP.NativeCappedMemoryProbeCost
open scoped NNReal
open NativeColdProgram (Program)
open NativeColdOffers (Handles)
open NativeClockGaps (Anchors)
open NativeSplitBlocks (Index)
open NativeCappedShape (Shape)
open NativeCappedTemporalLayout (Layout)
open NativeCappedProgramRanges (Matches)
open OriginalOutput (Graph)
open ClosedPhysicalRoot (Book)
variable {A T V I : Type} [DecidableEq A] [DecidableEq T] {G : Graph V ℝ≥0 I} {pts : Anchors A V} {point : T→V}
structure Charge where
  measured : NativeCappedProbeLedger.Count
  width : ℝ
  income : ℝ
  children : Nat

def Charge.Paid (c : Charge) := (c.measured.surviving:ℝ)*c.width≤c.income ∧
  c.measured.probes=c.measured.openings+c.measured.surviving ∧ c.measured.openings≤c.children

variable (slots : Handles A h) (leaders : Array (Index h))
variable (j : NativeRootForest.Job A T) (rows : PhysicalBusiness.GraphRows G point) (book : Book A T)
def top : (k : Nat) → Program G pts h k j.tree → Charge
  | 0,_ => ⟨{},1,0,0⟩
  | _+1,.inl _ => ⟨{},1,0,0⟩
  | _+1,.inr g => ⟨NativeCappedRootProbeCost.counts slots leaders j rows book g,g.width,
    NativeCappedWaitingCash.income g.gaps g.width g.reserve,g.count+1⟩

theorem paid (k : Nat) (p : Program G pts h k j.tree) (shape : Shape slots leaders k p j.location.handle)
    (layout : Layout slots k p j.location.handle) (fit : Matches k p (NativeColdBuild.full h))
    (reg : NativePrices.Registered j.location.ports rows) (inj : Function.Injective (fun a => (j.location.ports.template a).address))
    (inv : ∀x a,j.location.handle x=some a → j.location.address a=x) :
    (top slots leaders j rows book k p).Paid := by
  cases k with
  | zero => simp [top,Charge.Paid]
  | succ k => cases p with
    | inl p => simp [top,Charge.Paid]
    | inr g => exact NativeCappedRootProbeCost.job slots leaders j rows book g shape layout fit reg inj inv

open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters)
open NativeMemoryJobs (Forest Handle capacity)
variable {n m : Nat} {source : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es source}
variable {q : mask.Quotient} {p : Parameters} {D : Forest q.addresses.size} {δ ε : ℝ} {slot : Fin (capacity q D)}
local notation "L" => NativeMemoryRegistration.raw q p D δ ε slot
local notation "roads" => NativeMemoryPhysicalRoutes.roads q p D
local notation "code_" => NativeMemoryPhysicalProgram.compile q p D δ ε slot
local notation "E" => NativeCappedMemoryForest.Entry q p D δ ε slot

def entry (e : E) : Charge :=
  let code := code_ e.job e.listed
  let job := NativeCappedMemoryForest.task q p D δ ε slot e.job e.listed code.geometry.reserve
  top (NativeColdMount.slots q p D δ ε slot e.job e.listed) code.code.leaders job (NativeCopiedReceipts.compiled L) e.before code.code.depth code.code.program

theorem actual (e : E) : (entry e).Paid := by
  let j := e.job
  let listed := e.listed
  let code := code_ j listed
  let slots := NativeColdMount.slots q p D δ ε slot j listed
  let widths := NativeClockMemory.positive q p D δ ε slot j listed
  have made := NativeMemoryPhysicalProgram.compiled q p D δ ε slot j listed
  obtain ⟨candidate,good,⟨shape⟩⟩ := NativeMemoryPhysicalPlan.prepared q p D δ ε slot j listed
  obtain rfl := Option.some.inj (made.symm.trans good)
  have pos := NativePhysicalReserveTable.nonnegative roads j.original.tree j.original.location.handle
  have layout := NativeCappedMemoryLayout.actual q p D δ ε slot code.geometry.spare roads code.geometry.reserve pos j listed code.code made
  have fits := NativeCappedProgramRanges.build code.geometry.packets code.geometry.reserve slots.names j.original.tree widths made
  have inj : Function.Injective (fun a => (j.original.location.ports.template a).address) := by
    intro a b eq
    change (j.original.location.ports.template a).address=(j.original.location.ports.template b).address at eq
    rw [(L).templates j listed a,(L).templates j listed b] at eq
    exact NativeCopiedRows.Copy.index_injective (Fin.ext eq)
  exact paid slots code.code.leaders (NativeCappedMemoryForest.task q p D δ ε slot j listed code.geometry.reserve)
    (NativeCopiedReceipts.compiled L) e.before code.code.depth code.code.program shape layout fits
    (NativeCappedStart.registered q p D δ ε slot j listed) inj (NativeColdMount.inverse q p D δ ε slot j listed)

end UndirectedSSSP.NativeCappedMemoryProbeCost
