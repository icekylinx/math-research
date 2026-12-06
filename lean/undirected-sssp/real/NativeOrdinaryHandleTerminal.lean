import NativeCappedMetricExecution

/-! Eliminate a physical terminal with an explicitly typed state predicate.
Only a named leaf spends the unit fee and invokes the physical visitor. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryHandleTerminal
open NativeColdPhysical (State)
open NativeColdProgram (Terminal Window fee)
open NativeClockMachine (Parent)
open NativeClockPhysical (Path)
open NativeColdOffers (Handles)
open NativeCappedFenceSweep (Bank)
open NativeCappedMetricCache (Cover)
open NativeSplitBlocks (Index)
open MarkTree (Site)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
variable {h : Nat} {full : MarkTree.Tree ℝ} {A T : Type}
variable (slots : Handles A h) (observe : NativeCappedKernel.Visitor A T full h)
variable (good : State A T full h → Prop) (rate : A → ℝ) (lookup : Site full → Option A)

theorem run (leaf : ∀ (x : Site full) {tag : Option ℝ} (command : Parent tag)
      (cuts : Site full → NativeCuts.Cut ℝ) (st : State A T full h) (mask : Index h → Prop),
      Bank slots st mask → (∀a,lookup x=some a → rate a≤command.cap) → good st → good (observe x command cuts (fee st 1)).1) :
    ∀{t : MarkTree.Tree ℝ} (term : Terminal t) (name : Site t → Option A) (win : Window)
      (path : Path full t) (_ : ∀x,lookup (path.embed x)=name x) (st : State A T full h)
      (mask : Index h → Prop),Bank slots st mask → Cover rate name win.2.cap → good st → good (NativeCappedKernel.terminal observe term win path st).1
  | _, .quiet _, _, _, _, _, _, _, _, _, old => old
  | _, .leaf b, name, win, path, links, st, mask, bank, cover, old =>
    leaf (path.embed (.vertex b)) win.2 (path.lift fun _ => win.2.hi) st mask bank
      (fun a eq => cover a ⟨.vertex b,(links (.vertex b)).symm.trans eq⟩) old

end UndirectedSSSP.NativeOrdinaryHandleTerminal
