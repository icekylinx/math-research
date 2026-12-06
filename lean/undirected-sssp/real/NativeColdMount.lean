import NativeColdLeaves

/-! The blocked bank starts from the actual twice-relocated root job,
the current incoming physical book, and its one globally calibrated
original-MST upper-price vector. The raw handle inverse is obtained
from the constructor that emitted this job. -/

noncomputable section
namespace UndirectedSSSP.NativeColdMount

open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters prepared)
open NativeMemoryJobs (Forest Handle capacity)
open NativeMemoryRegistration (raw)
open MarkTree (Site)
variable {n m : Nat} {s : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es s}
variable (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size)
variable (δ ε : ℝ) (slot : Fin (capacity q D))
local notation "L" => raw q p D δ ε slot
local notation "H" => Handle q D
local notation "J" => NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count

theorem inverse (j : J) (registered : j∈(L).jobs) :
    ∀x a,j.original.location.handle x=some a → j.original.location.address a=x := by
  obtain ⟨i,_,issued⟩ := List.mem_filterMap.mp registered
  obtain ⟨sites,stored,rfl⟩ := (NativeFiberJobs.shape ..).mp issued
  exact fun x a h => NativeFiberJobs.inverse
    (NativeMemoryJobs.family q p D δ ε (NativeMemoryRegistration.micro q) (NativeMemoryRegistration.micro_positive q))
    (NativeRoles.table (NativeGroupedSolve.geometry q p)) i x a h

def slots (j : J) (registered : j∈(L).jobs) : NativeColdOffers.Handles H (NativeColdLeaves.width j.original.tree) :=
  NativeColdLeaves.handles _ j.original.location (inverse q p D δ ε slot j registered)

def mount (reserve : Nat → ℝ) (j : J) (registered : j∈(L).jobs) (book : ClosedPhysicalRoot.Book H H) :=
  let shared := NativeCopiedCalibration.upper (prepared q p)
  let task := NativeClockMemory.attach q p D reserve shared j (NativeClockMemory.positive q p D δ ε slot j registered)
  NativeColdPhysical.mount (slots q p D δ ε slot j registered) (task.original.initial book)

theorem mounted (reserve : Nat → ℝ) (j : J) (registered : j∈(L).jobs) (book : ClosedPhysicalRoot.Book H H) :
    let bank := mount q p D δ ε slot reserve j registered book
    let shared := NativeCopiedCalibration.upper (prepared q p)
    let task := NativeClockMemory.attach q p D reserve shared j (NativeClockMemory.positive q p D δ ε slot j registered)
    NativeColdPhysical.physical bank=task.original.initial book ∧
      NativeColdOffers.Synced (slots q p D δ ε slot j registered) bank.store ∧
      NativeSplitInvariant.Correct 3 _ bank.store.bank (fun _ => False) := NativeColdPhysical.first ..

theorem original (reserve : Nat → ℝ) (j : J) (registered : j∈(L).jobs) (book : ClosedPhysicalRoot.Book H H)
    (x : Site j.original.tree) (a : H) (named : j.original.location.handle x=some a) :
    let bank := mount q p D δ ε slot reserve j registered book
    let i := NativeColdLeaves.address j.original.tree x
    NativeSplitBank.price 3 _ bank.store.bank i=(bank.store.machine.key a:NativeSplitRegisters.Price) := by
  let bank := mount q p D δ ε slot reserve j registered book
  let i := NativeColdLeaves.address j.original.tree x
  have valid := (mounted q p D δ ε slot reserve j registered book).2.1 i
  change NativeSplitBank.price 3 _ bank.store.bank i=NativeColdOffers.raw bank.store.machine.key
    ((NativeColdLeaves.names j.original.tree j.original.location.handle).get i) at valid
  rw [NativeColdLeaves.named _ _ x,named] at valid
  exact valid

end UndirectedSSSP.NativeColdMount
