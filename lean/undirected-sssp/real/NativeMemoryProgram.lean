import NativeGraftPassivePrices
import NativeMemorySameBase
import NativeCopiedFirstWriters

/-! Run the calibrated root jobs of the copied memory forest, keeping the
same doubled slots, legal registrations, physical bank and scalar queue.
Each job uses the installed copied adjustment and exact old-root pointers. -/
noncomputable section
set_option maxHeartbeats 2000000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeMemoryProgram
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest Handle capacity)
open NativeMemoryRegistration (micro)
open NativeCopiedAdmission (Seen Covers Ordered jobs)
open NativeCopiedReceipts (compiled)
open NativeCopiedRows (Copy)
open NativeCappedForest (ClockTree)
open NativeRootForest (Job)
open OrderedCuts (Location Hierarchy)
open NativeOldRegistration (test localTest)
open ProxyCalendar.ObservedForest (barrier)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (δ ε : ℝ) (sourceSlot : Fin (capacity q D))
local notation "G" => geometry q p
local notation "T" => NativeRoles.table G
local notation "M" => NativeBodyMemory.fromGeometry G
local notation "X" => NativeMemoryJobs.family q p D δ ε (micro q) (NativeMemoryRegistration.micro_positive q)
local notation "point" => NativeMemoryJobs.clock q p D δ ε (micro q)
local notation "start" => NativeMemoryCopies.pack sourceSlot 0

def program := NativeFiberJobs.layout q p X δ start
local notation "L" => program q p D δ ε sourceSlot

theorem ordered : Ordered L := NativeFiberJobs.ordered ..
theorem routing : NativeCopiedProxyTimes.Routing L := NativeFiberJobs.routing ..
theorem root_count : (L).jobs.length≤D.count := NativeFiberJobs.root_count ..

theorem covers (a : Handle q D) (enabled : (L).placement.live a=true) (real : NativeBaseJobs.real T a.role=true) :
    Covers L a := NativeFiberJobs.covers q p X δ start a ⟨_,NativeMemoryJobs.root_valid q p D δ a enabled⟩
      (point a).site (NativeMemoryJobs.handle q p D δ ε (micro q) (NativeMemoryRegistration.micro_positive q) a enabled real)

abbrev setup (i : Fin D.count) (sites : WindowExhaustion.Sites (Handle q D)) (has : NativeFiberJobs.bank X T i=some sites) :=
  NativeFiberJobs.treeJob X T (NativeFiberJobs.source q start) i sites has

theorem member {job : Job (Handle q D) (Handle q D)} (inJobs : job∈jobs L) :
    ∃ (i : Fin D.count) (sites : WindowExhaustion.Sites (Handle q D)) (has : NativeFiberJobs.bank X T i=some sites),
      job=(NativeCopiedCalibration.gridJob (NativeMemoryRegistration.raw q p D δ ε sourceSlot)
        (setup q p D δ ε sourceSlot i sites has) ((X).widths i)).original := by
  obtain ⟨j,mem,rfl⟩ := List.mem_map.mp inJobs
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp mem
  obtain ⟨u,hu⟩ := u
  obtain ⟨i,_,present⟩ := List.mem_filterMap.mp hu
  obtain ⟨sites,has,rfl⟩ := (NativeFiberJobs.shape ..).mp present
  exact ⟨i,sites,has,rfl⟩

theorem ports : NativeCopiedFirstWriters.Ports L := by
  constructor
  · intro job mem a
    obtain ⟨i,sites,has,rfl⟩ := member q p D δ ε sourceSlot mem
    rfl
  · intro job mem a
    obtain ⟨i,sites,has,rfl⟩ := member q p D δ ε sourceSlot mem
    exact NativeCopiedRows.adjust_order _ _ a

theorem paid_at (job : Job (Handle q D) (Handle q D)) (mem : job∈jobs L) (a b : Handle q D)
    (atA : (point a).tree=job.id) (atB : (point b).tree=job.id) (fee : ℝ) (nonneg : 0≤fee)
    (paid : test fee (point a) (point b)=true) :
    barrier (job.location.address a) (job.location.address b)≤fee := by
  obtain ⟨i,sites,has,rfl⟩ := member q p D δ ε sourceSlot mem
  change (point a).tree=i.val at atA
  change (point b).tree=i.val at atB
  change barrier (NativeFiberJobs.address X i a) (NativeFiberJobs.address X i b)≤fee
  unfold NativeFiberJobs.address
  change barrier (if h : (point a).tree=i.val then _ else _) (if h : (point b).tree=i.val then _ else _)≤fee
  rw [dite_eq_left atA,dite_eq_left atB]
  have convert {ts : Nat→ClockTree} (x y : Location ts) (i : Nat) (ax : x.tree=i) (bx : y.tree=i)
      (pays : test fee x y=true) :
      barrier ((congrArg ts ax) ▸ x.site) ((congrArg ts bx) ▸ y.site)≤fee := by
    rcases x with ⟨u,x⟩
    rcases y with ⟨v,y⟩
    change u=i at ax; change v=i at bx
    subst u; subst v
    have cuts : localTest fee x y=true := by simpa [test] using pays
    exact (NativeOldRegistration.localTest_barrier nonneg _ _).mp cuts
  exact convert _ _ _ atA atB paid

end UndirectedSSSP.NativeMemoryProgram
