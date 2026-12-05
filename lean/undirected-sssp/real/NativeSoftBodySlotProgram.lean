import NativeSoftBodySlotTape
import NativeSoftBodyCarryLeaf

/-! Name-vector equivalence for the actual persistent capped program.
A direct ordinal for every existing name suffices even for arbitrary
unregistered offer destinations, including all vector and heap costs. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodySlotProgram

open scoped NNReal
open NativeColdOffers (Handles)
open NativeColdPhysical (State)
open NativeClockGaps (Anchors)
open NativeGapRelease (Children)
open NativeColdPivot (Directory)
open NativeClockMachine (Frame)
open NativeColdProgram (Program Saved Local Loop Window)
open NativeColdOrder (Service)
open NativeClockPhysical (Path)
open NativeSplitBlocks (Index)
open NativePhysicalCalendar (Addressing)
open OriginalOutput (Graph)
open PhysicalBusiness (GraphRows)
open MarkTree (Site)
variable {A T V I M : Type} [DecidableEq A] {G : Graph V ℝ≥0 I} {pts : Anchors A V}
variable (fast ref : Handles A h) (same : fast.names=ref.names) (leaders : Array (Index h))

include same in
theorem deliveries : NativeColdOffers.deliver (B:=ClosedPhysicalRoot.Book A T) fast=NativeColdOffers.deliver ref := by
  funext s o
  exact NativeSoftBodySlotTape.deliver fast ref same s o

include same in
theorem step (c : Children G pts m) (d : Directory h m) (f : Frame w) :
    (NativeColdForce.step (T:=T) (g:=full) fast leaders c d f)=NativeColdForce.step ref leaders c d f := by
  funext r tags s
  simp only [NativeColdForce.step,NativeColdForce.next,NativeColdPivot.step,NativeColdPivot.pick,
    NativeColdPivot.openChild,NativeColdPhysical.release,same,deliveries (T:=T) fast ref same]

include same in
theorem frames (c : Children G pts m) (d : Directory h m) (serve : (f : Frame w) → Service A T full h m M)
    (fs : List (Frame w)) (s : Loop A T full h m M) :
    NativeCappedProgram.frames fast leaders c d serve fs s=NativeCappedProgram.frames ref leaders c d serve fs s := by
  simp only [NativeCappedProgram.frames,step (T:=T) fast ref same]

include same in
theorem run (business : NativeCappedKernel.Visitor A T full h) (k : Nat) {t}
    (p : Program G pts h k t) (win : Window) (path : Path full t) (old : Saved k p) (s : State A T full h) :
    NativeCappedKernel.run fast leaders business k p win path old s=NativeCappedKernel.run ref leaders business k p win path old s := by
  induction k generalizing t win s with
  | zero => rfl
  | succ k ih =>
    cases p with
    | inl p => rfl
    | inr g => simp only [NativeCappedKernel.run,ih,frames fast ref same]

omit [DecidableEq A] in
include same in
theorem mount (s : NativePhysicalCalendar.State A T full) :
    NativeColdPhysical.mount fast s=NativeColdPhysical.mount ref s := by
  simp only [NativeColdPhysical.mount,NativeColdOffers.start,same]

include same in
theorem visitor [DecidableEq T] {point : T→V} (loc : Addressing A T full) (family : Site full→GraphRows G point) :
    NativeSoftBodyCarryLeaf.visitor fast loc family=NativeSoftBodyCarryLeaf.visitor ref loc family := by
  funext x tag p cuts s
  simp only [NativeSoftBodyCarryLeaf.visitor,NativeCappedKernel.callback,NativeColdObservation.visit,
    NativeColdPhysical.callback,deliveries (T:=T) fast ref same]

end UndirectedSSSP.NativeSoftBodySlotProgram
