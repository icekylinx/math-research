import NativeColdBuild
import NativePlanningMetric

/-! Mount the verified sparse cap-exhausting interpreter on a job
emitted by both actual memory-placement passes. The immutable program
uses the registered original tree, integer leaf names, actual callback
templates, and original-graph metric certificate packets. Each dynamic
invocation starts from its incoming physical book and calibrated keys. -/

noncomputable section
set_option maxHeartbeats 1500000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeCappedMemory

open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry prepared)
open NativeMemoryJobs (Forest Handle capacity)
open NativeMemoryRegistration (raw)
open NativeClockGaps (Anchors)
open NativeColdBuild (Packet Prepared)
open NativeCopiedRows (Copy)
open PhysicalBusiness (Sound)
variable {n m : Nat} {s : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es s}
variable (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size)
variable (δ ε : ℝ) (slot : Fin (capacity q D))
local notation "G" => OriginalRows.graph (HardeningPipeline.edges q.numerical)
local notation "L" => raw q p D δ ε slot
local notation "H" => Handle q D
local notation "J" => NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count

def anchors : Anchors H (Fin q.addresses.size) where
  site a := ((NativeRoles.table (geometry q p)).get a.site).host
  offset a :=
    let row := (NativeRoles.table (geometry q p)).get a.site
    match a.role.role with
    | .hard | .entry => 0
    | .sentinel | .receipt => -row.envelope.b.eval
    | .early | .earlyClone => -(16*row.envelope.beta)
    | .late | .lateClone => 16*row.envelope.beta

theorem projection (a : H) :
    let data := NativeRoles.table (geometry q (NativeRadialCompiler.parameters q.addresses.size))
    let pts := anchors q (NativeRadialCompiler.parameters q.addresses.size) D
    pts.site a=(data.get a.site).host ∧ pts.offset a=NativePlanningMetric.sigma q a.role := ⟨rfl,by
      cases a with | mk addr slot =>
        cases addr with | mk site kind => cases kind <;> rfl⟩

theorem baseline (a : H) (member : a.role∈NativeRoles.tickets (NativeRoles.table (geometry q p)))
    (real : a.role.role.real=true) (dist : Fin q.addresses.size → ℝ≥0) (metric : ∀v,OriginalOutput.IsDistance G q.source v (dist v)) :
    (anchors q p D).time dist a=(NativeRoles.baselines (geometry q p) dist metric).baseline a.role.index.val := by
  let data := NativeRoles.table (geometry q p)
  rcases a with ⟨⟨v,k⟩,slot⟩
  have available := (NativeRoles.ticket_iff data v k).mp member
  unfold NativeClockGaps.Anchors.time RoleBaselines.Model.baseline NativeRoles.baselines
  simp only [NativeRoles.Address.decode_index]
  cases k with
  | hard =>
    have marked : (data.get v).hard=true := by
      cases h : (data.get v).hard with
      | true => rfl
      | false => simp [NativeRoles.available,h] at available
    have own := NativeRadialEnvelope.hard_host_self (geometry q p) (NativeGroupedSolve.positive q) v
      (by simpa [data,NativeRoles.table_read] using marked)
    change (dist ((data.get v).host):ℝ)+0=dist v;rw [own,add_zero]
  | sentinel | early | late => simp [anchors,NativeRoles.Role.kind,Copy.site,sub_eq_add_neg]
  | entry | receipt | earlyClone | lateClone => contradiction

def prepare (packets : Array (Option (Packet G (anchors q p D)))) (reserve : Nat → ℝ)
    (j : J) (listed : j∈(L).jobs) :=
  NativeColdBuild.build packets reserve (NativeColdMount.slots q p D δ ε slot j listed).names j.original.tree
    (NativeClockMemory.positive q p D δ ε slot j listed)

def execute (j : J) (listed : j∈(L).jobs) (reserve : Nat → ℝ) (book : ClosedPhysicalRoot.Book H H)
    (code : Prepared G (anchors q p D) (NativeColdLeaves.width j.original.tree) j.original.tree) :=
  let shared := NativeCopiedCalibration.upper (prepared q p)
  let root := (NativeClockMemory.attach q p D reserve shared j (NativeClockMemory.positive q p D δ ε slot j listed)).original
  NativeCappedProgram.begin (NativeColdMount.slots q p D δ ε slot j listed) code.leaders j.original.location
    (NativeCopiedReceipts.compiled L) code.program (root.opening book) (root.cap book)
    (NativeColdMount.mount q p D δ ε slot reserve j listed book)

theorem actual (j : J) (listed : j∈(L).jobs) (reserve : Nat → ℝ) (book : ClosedPhysicalRoot.Book H H)
    (code : Prepared G (anchors q p D) (NativeColdLeaves.width j.original.tree) j.original.tree)
    (sound : Sound G q.source Copy.site book.physical) :
    let out := (execute q p D δ ε slot j listed reserve book code).1
    NativeColdValidity.Live (NativeColdMount.slots q p D δ ε slot j listed)
      j.original.location (NativeCopiedReceipts.compiled L) q.source book.next out := by
  let root := (NativeClockMemory.attach q p D reserve (NativeCopiedCalibration.upper (prepared q p)) j
    (NativeClockMemory.positive q p D δ ε slot j listed)).original
  exact NativeCappedValidity.begun (NativeColdMount.slots q p D δ ε slot j listed) code.leaders j.original.location
    (NativeCopiedReceipts.compiled L) q.source code.program book (root.quote book) (root.opening book) (root.cap book) sound

def run (packets : Array (Option (Packet G (anchors q p D)))) (reserve : Nat → ℝ) (j : J) (listed : j∈(L).jobs)
    (book : ClosedPhysicalRoot.Book H H) :=
  (prepare q p D δ ε slot packets reserve j listed).map fun code =>
    (execute q p D δ ε slot j listed reserve book code).1

theorem archive (packets : Array (Option (Packet G (anchors q p D)))) (reserve : Nat → ℝ)
    (j : J) (listed : j∈(L).jobs) (book : ClosedPhysicalRoot.Book H H) (sound : Sound G q.source Copy.site book.physical)
    {a} (ran : run q p D δ ε slot packets reserve j listed book=some a) :
    NativeColdValidity.Live (NativeColdMount.slots q p D δ ε slot j listed)
      j.original.location (NativeCopiedReceipts.compiled L) q.source book.next a := by
  obtain ⟨code,_,eq⟩ := Option.map_eq_some_iff.mp ran
  exact eq ▸ actual q p D δ ε slot j listed reserve book code sound

end UndirectedSSSP.NativeCappedMemory
