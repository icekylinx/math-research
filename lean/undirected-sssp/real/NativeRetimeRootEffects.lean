import NativeRetimeRootRecords
import NativeSoftBodyEffects
/-! Scalar writers, receipt reads and once-only ready purchases in a
normalized physical root retain their literal cutoff at each registered
old address. -/
noncomputable section
set_option quotPrecheck false
namespace UndirectedSSSP.NativeRetimeRootEffects
open scoped NNReal
open NativePhysicalCalendar (Addressing Sample)
open NativeRetimeProjection (location sample state member)
open NativeRetimePayment (Fits)
open OriginalOutput (Graph)
open PhysicalBusiness (GraphRows)
variable {A T V I : Type} {G : Graph V ℝ≥0 I} {point : T→V} [DecidableEq T] [DecidableEq A]
variable {t u : MarkTree.Tree ℝ} (fit : Fits t u) (loc : Addressing A T t) (rows : GraphRows G point)
variable (s : NativeColdPhysical.State A T u k)

theorem receipts (old : NativeCappedMemoryEffects.History (location fit loc) rows (NativeColdPhysical.physical s)) :
    NativeCappedMemoryEffects.History loc rows (NativeColdPhysical.physical (state fit s)) := by
  refine ⟨?_,old.reads.1,?_,?_⟩
  · intro r hr
    obtain ⟨x,hx,rfl⟩ := (member fit s r).mp hr
    exact old.issued x hx
  · intro r hr
    obtain ⟨x,hx,rfl⟩ := (member fit s r).mp hr
    exact old.reads.2.1 x hx
  · intro r hr
    obtain ⟨x,hx,rfl⟩ := (member fit s r).mp hr
    exact old.reads.2.2 x hx

theorem purchases (i : ReadyItems.Registration rows)
    (old : NativeReadyChronology.History i (location fit loc) (NativeColdPhysical.physical s)) :
    NativeReadyChronology.History i loc (NativeColdPhysical.physical (state fit s)) := by
  constructor
  · intro r hr
    obtain ⟨x,hx,rfl⟩ := (member fit s r).mp hr
    exact old.permanent x hx
  · intro spent
    obtain ⟨x,hx,z,stamp,emitted⟩ := old.consumed spent
    exact ⟨sample fit x,(member fit s _).mpr ⟨x,hx,rfl⟩,z,stamp,emitted⟩
  · intro r hr
    obtain ⟨x,hx,rfl⟩ := (member fit s r).mp hr
    intro matched z val
    obtain ⟨a,ha,serial,emitted⟩ := old.observed x hx matched z val
    exact ⟨sample fit a,(member fit s _).mpr ⟨a,ha,rfl⟩,serial,emitted⟩

open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters)
open NativeMemoryJobs (Forest capacity Handle)
open NativeCappedShape (Own)
variable {n m : Nat} {source : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es source}
variable (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (δ ε : ℝ) (slot : Fin (capacity q D))
variable (j : NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count)
  (listed : j∈(NativeMemoryRegistration.raw q p D δ ε slot).jobs)
local notation "H" => Handle q D
local notation "L" => NativeMemoryRegistration.raw q p D δ ε slot
local notation "R" => NativeCopiedReceipts.compiled (L)
local notation "owner" => NativeSoftBodyMemory.owner (NativeRoles.table (NativeGroupedSolve.geometry q p))
local notation "bank" => NativeSoftBodyMemory.bank q p D δ ε slot
local notation "loc" => NativeRetimeMemoryService.location q p D δ ε slot j listed
local notation "family" => NativeSoftBodyBusiness.atSite (loc) (R) (bank) (owner)
local notation "slots" => NativeColdMount.slots q p D δ ε slot j listed
local notation "code" => NativeRetimeMemoryService.compile q p D δ ε slot j listed
local notation "pay" => NativeRetimeMemoryService.payment q p D δ ε slot j listed
local notation "rad" => NativePhysicalReserveTable.reserve (NativeMemoryPhysicalRoutes.roads q p D) j.original.tree j.original.location.handle
local notation "job" => NativeCappedMemoryForest.task q p D δ ε slot j listed (rad)
variable (before : ClosedPhysicalRoot.Book (Handle q D) (Handle q D))
local notation "initial" => NativeColdPhysical.mount (slots) (NativePhysicalCalendar.initial (tree:=NativeRetimeMemoryService.tree q p D δ ε slot j listed) before ((job).quote before) ((job).opening before))
local notation "out" => NativeRetimeMemoryService.execute q p D δ ε slot j listed before
local notation "projected" => NativeColdPhysical.physical (NativeRetimeRootRecords.run q p D δ ε slot j listed before)

theorem actual (incoming : DirectReceipts.History (R) before) :
    NativeCappedMemoryEffects.History j.original.location (R) (projected) := by
  apply receipts (pay) j.original.location (R) (out).1
  apply NativeSoftBodyEffects.run (loc) (R) (family) (fun _ => rfl) (slots) (code).leaders (code).program
      ((job).opening before) ((job).cap before) (initial)
  exact ⟨(fun _ h => by cases h),incoming,(fun _ h => by cases h),(fun _ h => by cases h)⟩

theorem ready (i : ReadyItems.Registration (R)) (fresh : i.id∉before.physical.spent) :
    NativeReadyChronology.History i j.original.location (projected) := by
  apply purchases (pay) j.original.location (R) (out).1 i
  apply NativeSoftBodyEffects.purchases (loc) (R) (family) (fun _ => rfl) (slots) (code).leaders i (code).program
      ((job).opening before) ((job).cap before) (initial)
  exact ⟨(fun _ h => by cases h),(fun h => (fresh h).elim),(fun _ h => by cases h)⟩

end UndirectedSSSP.NativeRetimeRootEffects
