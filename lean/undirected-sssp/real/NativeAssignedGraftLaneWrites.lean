import NativeAssignedGraftEmitter
import NativeGraftLaneWrites

/-! A retained original row can emit from any live direct or terminal
donor to a live copy of the specified old head. The emitted row's
permit still tests exactly the two selected old anchors. -/
noncomputable section
set_option maxHeartbeats 2100000
set_option quotPrecheck false
set_option Elab.async false
namespace UndirectedSSSP.NativeAssignedGraftLaneWrites
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (geometry)
open NativeGraftPassivePrices (delta epsilon positive)
open NativeRoles (Address)
open NativeCopiedRows (Copy Registered)
open NativeMemoryJobs (Handle capacity)
open NativeMemoryCopies (read old lane pack tracks)
open NativeOldRegistration (base)
open NativeFiberSelectedPaths (active path)
open NativeCopiedBoundary (label)
open NativeMemoryProgram (program)
open NativeCopiedAdmission (Seen)
open NativeCopiedReceipts (compiled Callback)
open NativeMemoryOperating (currentRow)
open NativeAssignedGraftChoice (Chosen actual)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (limit : Nat)
local notation "N" => q.addresses.size
local notation "P" => NativeRadialCompiler.parameters N
local notation "G" => geometry q P
local notation "T" => NativeRoles.table G
local notation "M" => NativeBodyMemory.fromGeometry G
local notation "E" => HardeningPipeline.edges q.numerical
local notation "D" => NativeAssignedGraftChoice.forest q limit
local notation "K" => capacity q D
local notation "F" => NativeMarkedFiberJobs.table (D).count (D).names (D).fallback
local notation "L" => NativeAssignedGraftChoice.layout q limit
local notation "ops" => NativeRoles.operations E T (P).guard
local notation "kept" => NativeCopiedRows.register ops (L).placement (L).permits

open NativeAssignedGraftEmitter (Reads)
open NativeBodyMemory (move sameBody longEdge native)
open NativeMemoryOperating (currentRow)

theorem placed {pick : Address N→Fin K} (chosen : Chosen q limit pick) (id : Nat) (op : NativeRoles.Operation E)
    (selected : active q P (.original id op)) (reach : Nonempty (path q P F delta (base op.tail)))
    (t a b : Handle q D) (donor : t.role=op.tail) (receiver : b.role=op.head)
    (from_ : old t.slot=pick (base op.tail)) (to_ : old b.slot=pick (base op.head))
    (liveT : (L).placement.live t=true) (liveB : (L).placement.live b=true)
    (fit : (⟨id,op,t.slot,b.slot,a.slot⟩ : currentRow q D).launchFits=true) :
    (⟨id,op,t.slot,b.slot,a.slot⟩ : currentRow q D)∈kept := by
  apply (NativeAssignedGraftEmitter.registered q limit _).mpr
  exact NativeGraftLaneWrites.placed q (.mounted limit)
    (NativeAssignedGraftChoice.legacy q limit chosen) id op selected reach t a b
    donor receiver from_ to_ liveT liveB fit

theorem actual {pick : Address N→Fin K} (chosen : Chosen q limit pick) (id : Nat) (op : NativeRoles.Operation E)
    (selected : active q P (.original id op)) (reach : Nonempty (path q P F delta (base op.tail)))
    (t a b : Handle q D) (record : ProxyCalendar.Fire × PhysicalBusiness.Body (Handle q D)) (address : a.index.val=record.1.address)
    (donor : t.role=op.tail) (receiver : b.role=op.head) (from_ : old t.slot=pick (base op.tail)) (to_ : old b.slot=pick (base op.head))
    (liveT : (L).placement.live t=true) (liveA : (L).placement.live a=true) (liveB : (L).placement.live b=true)
    (z : ℝ≥0) (reads : Reads q limit op a record t z) :
    ∃r : currentRow q D,r∈kept ∧ r.op=op ∧ r.tail=t ∧ r.head=b ∧ Callback (L).placement r record z := by
  let v : currentRow q D := ⟨id,op,t.slot,b.slot,a.slot⟩
  have tail : v.tail=t := by cases t with | mk ad slot => exact congrArg (fun name => Copy.mk name slot) donor.symm
  have head : v.head=b := by cases b with | mk ad slot => exact congrArg (fun name => Copy.mk name slot) receiver.symm
  have fit : v.launchFits=true := by
    rcases reads with ⟨how,eq,_⟩|⟨how,_⟩
    · simp [v,Registered.launchFits,how,eq]
    · simp [v,Registered.launchFits,how]
  have keptV := placed q limit chosen id op selected reach t a b donor receiver from_ to_ liveT liveB fit
  refine ⟨v,keptV,rfl,tail,head,?_⟩
  rcases reads with ⟨how,eq,bank⟩|⟨how,bank⟩
  · have atSource : (⟨a.role,v.fromSlot⟩ : Handle q D)=a := by
      change (⟨a.role,t.slot⟩ : Handle q D)=a
      rw [eq]
    exact .direct a.role how (atSource ▸ liveA) ((congrArg (fun h : Handle q D => h.index.val) atSource).trans address) (tail ▸ bank)
  · exact .terminal a.role how liveA address (tail ▸ bank)

end UndirectedSSSP.NativeAssignedGraftLaneWrites
