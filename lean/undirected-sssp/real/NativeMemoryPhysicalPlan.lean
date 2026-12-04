import NativeMemoryPhysicalRoutes
import NativePhysicalReserveRoutes
import NativeCappedMemoryExhaustion
import NativeMemoryIndexVolume
import NativeNumericReserves

/-! A concrete immutable physical plan for each actual memory job.
It retains one reserve array and the genuine packet array. Dynamic
invocations read those cached arrays, with no radius or path oracle
in the entry point. This establishes construction and physical archive
coverage; the normalized execution-cost bound is a separate obligation. -/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2700000
namespace UndirectedSSSP.NativeMemoryPhysicalPlan
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters)
open NativeMemoryJobs (Forest Handle capacity)
open NativeClockGaps (Anchors Leg)
open NativeCappedForest (ClockTree)
open NativePhysicalReserveTree (Cell)
open NativeColdBuild (Packet)
open NativeCappedShape (Shape Own)
open NativePhysicalCalendar (Sample)
open PhysicalBusiness (Sound)
open NativeCopiedRows (Copy)
open MarkTree (Site)
open OriginalOutput (Graph)

structure Plan {A V I : Type} (G : Graph V ℝ≥0 I) (pts : Anchors A V) (t : ClockTree) where
  cells : Vector (Option (Cell A)) (NativeClockBlueprint.size t)
  packets : Array (Option (Packet G pts))

def Plan.spare {A V I : Type} {G : Graph V ℝ≥0 I} {pts : Anchors A V} {t : ClockTree}
    (plan : Plan G pts t) (i : Nat) : ℝ≥0 := (NativePhysicalReserveTable.get plan.cells i).radius

def Plan.reserve {A V I : Type} {G : Graph V ℝ≥0 I} {pts : Anchors A V} {t : ClockTree}
    (plan : Plan G pts t) (i : Nat) : ℝ := 2*(plan.spare i:ℝ)

variable {n m : Nat} {s : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es s}
variable (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (δ ε : ℝ) (slot : Fin (capacity q D))
local notation "G" => OriginalRows.graph (HardeningPipeline.edges q.numerical)
local notation "H" => Handle q D
local notation "L" => NativeMemoryRegistration.raw q p D δ ε slot
local notation "pts" => NativeCappedMemory.anchors q p D
local notation "J" => NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count
local notation "roads" => NativeMemoryPhysicalRoutes.roads q p D

def reference (j : J) (listed : j∈(L).jobs) : Plan G pts j.original.tree :=
  let cells := NativePhysicalReserveTable.table roads j.original.tree j.original.location.handle
  let spare := fun i => (NativePhysicalReserveTable.get cells i).radius
  let reserve := fun i => 2*(spare i:ℝ)
  let slots := NativeColdMount.slots q p D δ ε slot j listed
  let widths := NativeClockMemory.positive q p D δ ε slot j listed
  let packets := NativeCappedPrepared.packets (L).source spare roads reserve slots.names j.original.tree widths
  ⟨cells,packets⟩

def build (j : J) (listed : j∈(L).jobs) : Plan G pts j.original.tree :=
  let cached := NativeMemoryPhysicalRoutes.quotes q p D
  let actual := fun a b => (cached a b).leg
  let prices := fun a b => (cached a b).amount
  let cells := NativeNumericReserves.table prices j.original.tree j.original.location.handle
  let spare := fun i => (NativePhysicalReserveTable.get cells i).radius
  let reserve := fun i => 2*(spare i:ℝ)
  let slots := NativeColdMount.slots q p D δ ε slot j listed
  let widths := NativeClockMemory.positive q p D δ ε slot j listed
  let packets := NativeCappedPrepared.packets (L).source spare actual reserve slots.names j.original.tree widths
  ⟨cells,packets⟩

theorem build_eq (j : J) (listed : j∈(L).jobs) :
    build q p D δ ε slot j listed=reference q p D δ ε slot j listed := by
  unfold build reference
  dsimp only
  rw [NativeNumericReserves.table_exact (fun a b => (NativeMemoryPhysicalRoutes.quotes q p D a b).amount)
    (fun a b => (NativeMemoryPhysicalRoutes.quotes q p D a b).leg)
    (fun a b => NativeCertificateRouter.Quote.priced (NativeMemoryPhysicalRoutes.quotes q p D a b))]
  rfl

theorem queries (j : J) :
    (NativeNumericReserves.run (NativeMemoryPhysicalRoutes.prices q p D) j.original.tree
      j.original.location.handle 0 []).2≤NativeClockBlueprint.size j.original.tree :=
  NativeNumericReserves.queries _ _ _ _ _

theorem prepared (j : J) (listed : j∈(L).jobs) :
    let plan := build q p D δ ε slot j listed
    let slots := NativeColdMount.slots q p D δ ε slot j listed
    ∃code,NativeCappedMemory.prepare q p D δ ε slot plan.packets plan.reserve j listed=some code ∧
      Nonempty (Shape slots code.leaders code.depth code.program j.original.location.handle) := by
  rw [build_eq]
  exact NativeCappedMemoryExhaustion.prepared q p D δ ε slot
    (NativePhysicalReserveTable.spare roads j.original.tree j.original.location.handle) roads
    (NativePhysicalReserveTable.reserve roads j.original.tree j.original.location.handle)
    (NativePhysicalReserveTable.nonnegative roads j.original.tree j.original.location.handle) j listed

theorem exhausted (j : J) (listed : j∈(L).jobs) (book : ClosedPhysicalRoot.Book H H) :
    let plan := build q p D δ ε slot j listed
    ∃code,NativeCappedMemory.prepare q p D δ ε slot plan.packets plan.reserve j listed=some code ∧
      let result := NativeCappedMemory.execute q p D δ ε slot j listed plan.reserve book code
      result.2=none ∧ ∀a,Own j.original.location.handle a → result.1.store.machine.finished a=true := by
  rw [build_eq]
  exact NativeCappedMemoryExhaustion.exhausted q p D δ ε slot
    (NativePhysicalReserveTable.spare roads j.original.tree j.original.location.handle) roads
    (NativePhysicalReserveTable.reserve roads j.original.tree j.original.location.handle)
    (NativePhysicalReserveTable.nonnegative roads j.original.tree j.original.location.handle) j listed book

def run (j : J) (listed : j∈(L).jobs) (book : ClosedPhysicalRoot.Book H H) :=
  let plan := build q p D δ ε slot j listed
  NativeCappedMemory.run q p D δ ε slot plan.packets plan.reserve j listed book

theorem samples (j : J) (listed : j∈(L).jobs) (book : ClosedPhysicalRoot.Book H H)
    (sound : Sound G q.source Copy.site book.physical) :
    ∃out,run q p D δ ε slot j listed book=some out ∧
      NativeColdArchive.Law j.original.location (NativeCopiedReceipts.compiled L) q.source book.next (NativeColdPhysical.physical out) ∧
      ∀a,Own j.original.location.handle a → a∈out.samples.map Sample.handle := by
  unfold run
  rw [build_eq]
  exact NativeCappedMemoryExhaustion.samples q p D δ ε slot
    (NativePhysicalReserveTable.spare roads j.original.tree j.original.location.handle) roads
    (NativePhysicalReserveTable.reserve roads j.original.tree j.original.location.handle)
    (NativePhysicalReserveTable.nonnegative roads j.original.tree j.original.location.handle) j listed book sound

theorem radius (j : J) (listed : j∈(L).jobs) (c : AffordablePlacement.Container j.original.tree)
    (head : NativeColdFrontier.Head H (NativePhysicalReserveTable.subtree c))
    (valid : NativeColdRegistration.Valid
      (NativeColdGeometry.read (NativeColdMount.slots q p D δ ε slot j listed).names)
      (build q p D δ ε slot j listed).reserve (NativePhysicalReserveTable.number c) (NativePhysicalReserveAnchors.offset c)
      (head.view (p:=parent)))
    (x : Site (NativePhysicalReserveTable.subtree c)) (a : H)
    (named : j.original.location.handle (NativePhysicalReserveTable.embed c x)=some a) :
    ∃path : Leg G pts a (NativePhysicalPackets.anchor
      (NativeColdGeometry.read (NativeColdMount.slots q p D δ ε slot j listed).names) (L).source head),
      path.cost≤((build q p D δ ε slot j listed).spare head.id:ℝ) := by
  rw [build_eq] at valid ⊢
  exact NativePhysicalReserveAnchors.radius roads j.original.tree j.original.location.handle _
    (NativeColdGeometry.physical j.original.tree j.original.location.handle) c head (L).source valid x a named

theorem pairs (j : J) (listed : j∈(L).jobs) (c : AffordablePlacement.Container j.original.tree)
    (x y : Site (NativePhysicalReserveTable.subtree c)) (a b : H)
    (atA : j.original.location.handle (NativePhysicalReserveTable.embed c x)=some a)
    (atB : j.original.location.handle (NativePhysicalReserveTable.embed c y)=some b) :
    ∃path : Leg G pts a b,path.cost≤(build q p D δ ε slot j listed).reserve (NativePhysicalReserveTable.number c) := by
  rw [build_eq]
  exact NativePhysicalReserveTable.pairs roads j.original.tree j.original.location.handle c x y a b atA atB

theorem cells (j : J) (listed : j∈(L).jobs) :
    (build q p D δ ε slot j listed).cells.toArray.size=NativeClockBlueprint.size j.original.tree := Vector.size_toArray _

end UndirectedSSSP.NativeMemoryPhysicalPlan
