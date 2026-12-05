import NativeSoftBodyFusedLedger

/-! A selected physical callback drives the donor and master at its
actual observed frames. The accumulated bill includes every released
ticket and the subsequent positive restore credit. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyFusedOccurrence
open NativeSoftBodyFusedLedger (Bill Receipt Sound)
open NativeSoftBodyFusedDonor (State potential)
open NativeSoftBodyFusedRoster (Directory prepare target)
open NativeWarmPaths (Spine)
open NativeColdGeometry (View)
open NativeCutPatches (index)
open NativeClockBlueprint (size)
open MarkTree (Site)
variable {g : MarkTree.Tree ℝ} (v : NativeVirtualTree.View g) (p : Spine v.tree) (tickets : Vector (Site v.tree) n) (base : Nat)

structure Cursor (physical : View A none g) where
  bit : Bool
  tag : Option ℝ
  leaf : View A tag (.vertex bit)
  id : Nat
  parent : Nat
  slot : NativeSoftBodyFusedTraversal.Cursor physical leaf id parent (size g)
  fit : NativeSoftBodyFusedProgram.TerminalAt (.leaf bit) leaf id
  space : id<size g
  unit : Option ℝ
  window : NativeClockMachine.Parent unit
  within : NativeSoftBodyObservedPath.Packed slot.pos window
  ask : ℝ
  event : ProxyCalendar.Fire
  picked : NativeColdObservation.selected window ask=some event.key

/-- Compile the local site and its heavy-path hook once, before the callbacks. -/
structure Wire (v : NativeVirtualTree.View g) (p : Spine v.tree) (x : Site v.tree) where
  ordinal : Nat
  hook : NativeSoftBodyFusedMaster.Hook
  exit : Option (Fin p.width)
  located : ordinal=NativeClockLCA.offset (v.site x)
  positioned : hook=NativeSoftBodyFusedMaster.hook v p x
  exits : exit=NativeSoftBodyFusedRoster.locate p x

def wire (x : Site v.tree) : Wire v p x := ⟨_,_,_,rfl,rfl,rfl⟩

structure At (v : NativeVirtualTree.View g) (p : Spine v.tree) (physical : View A none g) extends Cursor physical where
  localSite : Site v.tree
  address : Wire v p localSite
  belongs : v.site localSite=slot.pos.native.embed (.vertex bit)

variable (src : NativeSoftBodyActiveFrames.Source g) (physical : View A none g)
variable (compare : DecidableLE ℝ)

def inspect (owners : Array Nat) (dir : Directory n p.width) (a : At v p physical) (s : State n p.width) :=
  NativeSoftBodyFusedDonor.step compare src.index owners
    (NativeSoftBodyFusedTraversal.terminal a.slot a.window.hi).frames a.address.ordinal
    a.event.key a.address.hook dir.donor dir.groups s

def bill (out : NativeSoftBodyFusedDonor.Result n m) : Bill :=
  {work:=out.work,probes:=1,released:=out.released,restored:=out.restore}

theorem checked (a : At v p physical) (s : State n p.width) (ready : Sound (prepare v p tickets base).rows s) :
    let d := prepare v p tickets base
    let out := inspect v p src physical compare (NativeCappedFrameOwners.build physical (index g)) d a s
    Sound d.rows out.state ∧ Receipt s out.state (bill out) := by
  let d := prepare v p tickets base
  let targets := Vector.ofFn (target p)
  have layout (j : Fin p.width) (e : NativeWarmResidency.Entry) (mem : s.master.slots.get j=some e) :
      e.left=NativeWarmHook.side (targets.get j).group ∧ e.width=NativeWarmHook.pitch (targets.get j).group := by
    have x := ready.layout j e mem
    have row : d.rows.get j=NativeSoftBodyFusedIntake.row v p (targets.get j) := Vector.getElem_map ..
    change NativeSoftBodyFusedLayout.Matches (d.rows.get j) e at x
    rwa [row] at x
  let dir := NativeCappedFrameOwners.build physical (index g)
  let data := (NativeSoftBodyFusedTraversal.terminal a.slot a.window.hi).frames
  let slot := NativeClockLCA.offset (v.site a.localSite)
  let hook := NativeSoftBodyFusedMaster.hook v p a.localSite
  let obs := NativeSoftBodyFusedMaster.inspect src.index dir data slot a.event.key hook s.master d.groups
  let out := inspect v p src physical compare (NativeCappedFrameOwners.build physical (index g)) d a s
  have paid := NativeSoftBodyFusedDonor.paid compare v src p physical a.slot a.fit a.space a.within a.ask a.event a.picked a.localSite a.belongs
    targets (tickets.map (fun x => NativeClockLCA.offset (v.site x))) base s ready.good layout
  have synced := NativeSoftBodyFusedDonor.synced compare src.index dir data slot a.event.key hook d.donor d.groups s ready.synced
  have positioned := NativeSoftBodyFusedLayout.observed compare src.index dir data slot a.event.key hook d.donor d.groups d.rows s ready.layout
  have mass := NativeSoftBodyFusedLedger.depth compare src.index dir data slot d.donor s ready.good obs
  have resultEq : out=NativeSoftBodyFusedDonor.step compare src.index dir data slot a.event.key hook d.donor d.groups s := by
    dsimp only [out,inspect,dir,data,slot,hook]
    rw [a.address.located,a.address.positioned]
  change Sound d.rows out.state ∧ Receipt s out.state (bill out)
  rw [resultEq]
  let result := NativeSoftBodyFusedDonor.step compare src.index dir data slot a.event.key hook d.donor d.groups s
  have exact_ : NativeSoftBodyFusedDonor.Paid s result := paid
  exact ⟨⟨paid.valid,synced,positioned⟩,⟨⟨result.hooks,paid.route⟩,mass,by
    have cost := exact_.charged
    change result.work+potential result.state+771*result.restore+1294*NativeBodyDonors.treeCharge s.world≤potential s+(bill result).allow p.width+1294*NativeBodyDonors.treeCharge result.state.world
    simp only [bill,Bill.allow,Nat.mul_zero,Nat.zero_add,Nat.mul_one,Nat.add_zero]
    omega⟩⟩

end UndirectedSSSP.NativeSoftBodyFusedOccurrence
