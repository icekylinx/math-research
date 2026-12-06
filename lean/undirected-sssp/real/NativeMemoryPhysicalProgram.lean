import NativeMemoryPhysicalPlan

/-! Compile actual physical geometry once, retain the typed recursive
code and its direct tables, then invoke it on an incoming book. Each
invocation closes the cache and archives every registered physical leaf. -/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2800000
namespace UndirectedSSSP.NativeMemoryPhysicalProgram
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters)
open NativeMemoryJobs (Forest Handle capacity)
open NativeClockGaps (Anchors)
open NativeCappedForest (ClockTree)
open NativeCappedShape (Own)
open NativePhysicalCalendar (Sample)
open NativeCopiedRows (Copy)
open PhysicalBusiness (Sound)
open OriginalOutput (Graph)

structure Program {A V I : Type} (G : Graph V ℝ≥0 I) (pts : Anchors A V) (t : ClockTree) where
  geometry : NativeMemoryPhysicalPlan.Plan G pts t
  code : NativeColdBuild.Prepared G pts (NativeColdLeaves.width t) t

variable {n m : Nat} {s : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es s}
variable (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (δ ε : ℝ) (slot : Fin (capacity q D))
local notation "G" => OriginalRows.graph (HardeningPipeline.edges q.numerical)
local notation "H" => Handle q D
local notation "L" => NativeMemoryRegistration.raw q p D δ ε slot
local notation "pts" => NativeCappedMemory.anchors q p D
local notation "J" => NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count

def compile (j : J) (listed : j∈(L).jobs) : Program G pts j.original.tree :=
  let plan := NativeMemoryPhysicalPlan.build q p D δ ε slot j listed
  let code := NativeCappedMemory.prepare q p D δ ε slot plan.packets plan.reserve j listed
  have yes : code.isSome := by
    obtain ⟨program,stored,_⟩ := NativeMemoryPhysicalPlan.prepared q p D δ ε slot j listed
    exact Option.isSome_iff_exists.mpr ⟨program,stored⟩
  ⟨plan,code.get yes⟩

theorem compiled (j : J) (listed : j∈(L).jobs) :
    let program := compile q p D δ ε slot j listed
    NativeCappedMemory.prepare q p D δ ε slot program.geometry.packets program.geometry.reserve j listed=some program.code := by
  exact (Option.some_get _).symm

def execute (j : J) (listed : j∈(L).jobs) (program : Program G pts j.original.tree)
    (book : ClosedPhysicalRoot.Book H H) :=
  NativeCappedMemory.execute q p D δ ε slot j listed program.geometry.reserve book program.code

theorem exhausted (j : J) (listed : j∈(L).jobs) (book : ClosedPhysicalRoot.Book H H) :
    let result := execute q p D δ ε slot j listed (compile q p D δ ε slot j listed) book
    result.2=none ∧ ∀a,Own j.original.location.handle a → result.1.store.machine.finished a=true := by
  obtain ⟨code,stored,done⟩ := NativeMemoryPhysicalPlan.exhausted q p D δ ε slot j listed book
  have same : code=(compile q p D δ ε slot j listed).code :=
    Option.some.inj (stored.symm.trans (compiled q p D δ ε slot j listed))
  subst code
  exact done

theorem reference (j : J) (listed : j∈(L).jobs) (book : ClosedPhysicalRoot.Book H H) :
    NativeMemoryPhysicalPlan.run q p D δ ε slot j listed book=
      some (execute q p D δ ε slot j listed (compile q p D δ ε slot j listed) book).1 := by
  unfold NativeMemoryPhysicalPlan.run NativeCappedMemory.run
  dsimp only
  rw [show NativeCappedMemory.prepare q p D δ ε slot
    (NativeMemoryPhysicalPlan.build q p D δ ε slot j listed).packets
    (NativeMemoryPhysicalPlan.build q p D δ ε slot j listed).reserve j listed=
      some (compile q p D δ ε slot j listed).code from compiled q p D δ ε slot j listed]
  rfl

theorem samples (j : J) (listed : j∈(L).jobs) (book : ClosedPhysicalRoot.Book H H)
    (sound : Sound G q.source Copy.site book.physical) :
    let out := (execute q p D δ ε slot j listed (compile q p D δ ε slot j listed) book).1
    NativeColdArchive.Law j.original.location (NativeCopiedReceipts.compiled L) q.source book.next (NativeColdPhysical.physical out) ∧
      ∀a,Own j.original.location.handle a → a∈out.samples.map Sample.handle := by
  obtain ⟨out,ran,law,all⟩ := NativeMemoryPhysicalPlan.samples q p D δ ε slot j listed book sound
  rw [reference q p D δ ε slot j listed book] at ran
  obtain rfl := Option.some.inj ran
  exact ⟨law,all⟩

end UndirectedSSSP.NativeMemoryPhysicalProgram
