import NativeReadyDrain

/-! The original-edge ready closure uses each native ticket's actual root,
price adjustment, shared RMQ and current physical frame. A padded finite
address cannot dispatch a duplicate ticket. -/

noncomputable section
namespace UndirectedSSSP.NativeReadyFrames

open scoped NNReal
open NativeReadyOffers (Gate Down State Good)
open NativeFrameRun (Snapshot Located)
open NativeCutPatches (Visit Index)
open NativeCutTable (Face)
open NativePhysicalCalendar (Addressing)
open IndexedPassiveRetirement (Storage)
open HandledHeap (Site)
open NativePassiveDeltas (ordinal)

local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

variable {A T V Id : Type*} {n : Nat} {tree : MarkTree.Tree ℝ}
variable {graph : OriginalOutput.Graph V ℝ≥0 Id} {point : T → V}

abbrev Slots (T : Type*) (n : Nat) := IndexedPassiveRetirement.Addressing T n

structure Ticket where
  root : Nat
  address : Nat
  adjust : ℝ≥0 → ℝ

def tickets (loc : Addressing A T tree) (addr : Slots T n) : Vector (Option Ticket) n :=
  Vector.ofFn fun i =>
    let t := addr.decode i
    if addr.slot t=i then
      some ⟨loc.ports.ticketRoot t,ordinal (loc.address (loc.ports.ticket t)),loc.ports.adjust t⟩
    else none

def gate (compare : DecidableLE ℝ) (oracle : NativeClockLCA.Index tree) (directory : Array Nat)
    (local_ : Vector (Option Ticket) n) (root : Nat) (snap : Snapshot) : Gate n := fun i z =>
  match local_.get i with
  | none => false
  | some t => t.root<root || (t.root==root && NativeReceiptDispatch.test compare oracle directory snap t.address (t.adjust z))

def current (compare : DecidableLE ℝ) (idx : Index tree) (loc : Addressing A T tree) (addr : Slots T n) :=
  gate compare (NativeClockLCA.prepare tree) (NativeReceiptDispatch.directory idx) (tickets loc addr) loc.ports.root

theorem gate_exact (compare : DecidableLE ℝ) (idx : Index tree) (loc : Addressing A T tree) (addr : Slots T n)
    {prior : Array Face} {snap : Snapshot} {v : Visit tree} (actual : Located 0 prior snap v) (i : Site n) (z : ℝ≥0) :
    current compare idx loc addr snap i z=true ↔ addr.slot (addr.decode i)=i ∧
      ClosedPhysicalRoot.gate loc.ports (NativePhysicalCalendar.cutsFor loc v.reading.cut) v.event (addr.decode i) z=true := by
  classical
  have read : (tickets loc addr).get i = if addr.slot (addr.decode i)=i then some ⟨loc.ports.ticketRoot (addr.decode i),
      ordinal (loc.address (loc.ports.ticket (addr.decode i))),loc.ports.adjust (addr.decode i)⟩ else none :=
    Vector.getElem_ofFn i.isLt
  unfold current gate
  rw [read]
  by_cases occupied : addr.slot (addr.decode i)=i
  · simp [occupied,ClosedPhysicalRoot.gate,NativePhysicalCalendar.cutsFor,NativeReceiptDispatch.test_exact compare idx actual]
    exact ⟨fun h => decide_eq_true h,fun h => of_decide_eq_true h⟩
  · simp [occupied]

theorem downward (compare : DecidableLE ℝ) (idx : Index tree) (loc : Addressing A T tree) (addr : Slots T n)
    {prior : Array Face} {snap : Snapshot} {v : Visit tree} (actual : Located 0 prior snap v)
    (mono : ∀ x, Monotone (loc.ports.adjust x)) : Down (current compare idx loc addr snap) := by
  classical
  intro i x y xy accepted
  obtain ⟨used,physical⟩ := (gate_exact compare idx loc addr actual i y).mp accepted
  refine (gate_exact compare idx loc addr actual i x).mpr ⟨used,?_⟩
  unfold ClosedPhysicalRoot.gate at physical ⊢
  rcases of_decide_eq_true physical with past | ⟨this,under⟩
  · exact decide_eq_true (.inl past)
  · exact decide_eq_true (.inr ⟨this,(NativePhysicalCalendar.cutsFor loc v.reading.cut (loc.ports.ticket (addr.decode i))).downward (mono _ xy) under⟩)

/-- Every physical row emits its scalar at the actual destination's dense
address. Source and destination multiplicities and row order are preserved. -/
def row (rows : PhysicalBusiness.GraphRows graph point) (addr : Slots T n) (i : Site n) : List (Site n × ℝ≥0) :=
  (rows.internal (addr.decode i)).map (fun e => (addr.slot e.1,e.2))

theorem edge_exact (rows : PhysicalBusiness.GraphRows graph point) (addr : Slots T n) (i j : Site n) (w : ℝ≥0) :
    (j,w)∈row rows addr i ↔ addr.slot (addr.decode j)=j ∧ (addr.decode j,w)∈rows.internal (addr.decode i) := by
  constructor
  · intro mem
    obtain ⟨⟨dest,weight⟩,physical,match_⟩ := List.mem_map.mp mem
    cases match_
    simpa [addr.decode_slot] using physical
  · rintro ⟨slot,mem⟩
    exact List.mem_map.mpr ⟨_,mem,Prod.ext slot rfl⟩

theorem original_edge (rows : PhysicalBusiness.GraphRows graph point) (addr : Slots T n) (i j : Site n)
    (w : ℝ≥0) (issued : (j,w)∈row rows addr i) :
    ∃ id, OriginalOutput.Incident graph id (point (addr.decode i)) w (point (addr.decode j)) :=
  rows.actual _ _ _ ((edge_exact rows addr i j w).mp issued).2

/-- The physical entry snapshot initializes both dense banks only once when
bootstrapping the closure. A maintained ready state can enter the same drain
directly after the sparse observer has exposed newly eligible tickets. -/
def start (accept : Gate n) (addr : Slots T n) (bank : RawRetirement.Bank T ℝ≥0) : State n :=
  let store := Storage.load addr bank
  NativeReadyClosure.load accept store.raw store.done

theorem start_exact (accept : Gate n) (addr : Slots T n) (bank : RawRetirement.Bank T ℝ≥0) :
    Good accept (start accept addr bank) ∧ ∀ x,
      (start accept addr bank).bank.raw (addr.slot x)=bank.raw x ∧ (start accept addr bank).bank.done (addr.slot x)=bank.done x := by
  let store := Storage.load addr bank
  have init := NativeReadyClosure.loaded accept store.raw store.done
  have copied := Storage.load_view addr bank
  refine ⟨init.1,?_⟩
  intro x
  change (NativeReadyClosure.load accept store.raw store.done).bank.raw (addr.slot x)=_ ∧
    (NativeReadyClosure.load accept store.raw store.done).bank.done (addr.slot x)=_
  rw [init.2]
  exact ⟨congrArg (fun (z : RawRetirement.Bank T ℝ≥0) => z.raw x) copied,
    congrArg (fun (z : RawRetirement.Bank T ℝ≥0) => z.done x) copied⟩

def drain (compare : DecidableLE ℝ) (idx : Index tree) (loc : Addressing A T tree) (addr : Slots T n)
    (rows : PhysicalBusiness.GraphRows graph point) (snap : Snapshot) (s : State n) :=
  NativeReadyDrain.run (current compare idx loc addr snap) (row rows addr) n s

/-- For a genuine snapshot the meter counts the actual input-edge incidence
list of every popped ticket exactly once, including writes made during closure. -/
theorem measured (compare : DecidableLE ℝ) (idx : Index tree) (loc : Addressing A T tree) (addr : Slots T n)
    (rows : PhysicalBusiness.GraphRows graph point) {prior : Array Face} {snap : Snapshot} {v : Visit tree}
    (actual : Located 0 prior snap v) (mono : ∀ x, Monotone (loc.ports.adjust x)) (s : State n)
    (good : Good (current compare idx loc addr snap) s) :
    let out := drain compare idx loc addr rows snap s
    out.writes+NativeReadyDrain.edges (row rows addr) out.state=NativeReadyDrain.edges (row rows addr) s ∧
      out.work+NativeReadyClosure.credit out.state≤NativeReadyClosure.credit s+
        (16*HeapDegreeHistory.bucketCapacity n+4)*out.pops+42*out.writes+1 ∧
      ∀ x, NativeReadyDrain.eligible (current compare idx loc addr snap) out.state x=none := by
  let down := downward compare idx loc addr actual mono
  have cost := NativeReadyDrain.account _ down (row rows addr) n good
  exact ⟨cost.2.2.1,cost.2.2.2,NativeReadyDrain.drained _ down (row rows addr) n good
    (by simpa using Finset.card_le_univ (NativeReadyDrain.live s))⟩

end UndirectedSSSP.NativeReadyFrames
