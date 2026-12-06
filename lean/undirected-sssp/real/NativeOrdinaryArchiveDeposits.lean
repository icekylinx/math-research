import NativeOrdinaryScalarArchive

/-! Real incoming deposits reduce direct slots while preserving each earlier numbered write. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryArchiveDeposits
open scoped NNReal
open NativeClockGaps (Route)
open NativeOrdinaryService (Receipt Seed offer begin Session Ready)
open PhysicalBusiness (Body Feasible)
open OriginalOutput (Graph OriginalWalk)
open ProxyCalendar (Fire)
set_option quotPrecheck false
set_option maxHeartbeats 60000
set_option pp.maxSteps 1800
variable {V I W D : Type} {k m w : Nat} (G : Graph V ℝ≥0 I) (sites : Fin k→V)
  (rows : Vector (NativeSubatomBusinessRows.Wire (Fin k) m) w) (root : Fin k→Nat)
variable {ambient : Graph W ℝ≥0 D} {src : W} {point : Fin k→W}
variable (witness : ∀i,Route ambient (point (rows.get i).tail) (point (rows.get i).head) (rows.get i).weight)
local notation "bank" => NativeOrdinaryWriters.writers G sites rows root
local notation "batch" => NativeOrdinaryWriters.batch G sites rows root
local notation "good" => Feasible ambient src point


variable (active : Nat) (fallback : Fin k) (dist : W→ℝ≥0)
variable (metric : ∀x,OriginalOutput.IsDistance ambient src x (dist x))
local notation "port" => NativeOrdinaryWriters.ports root active fallback
local notation "cost" => fun (a : Fin k) => (dist (point a):ℝ)

variable {t : MarkTree.Tree ℝ} (name : MarkTree.Site t→Option (Fin k)) (address : Fin k→MarkTree.Site t)
local notation "loc" => (⟨port,name,address⟩ : NativePhysicalCalendar.Addressing (Fin k) (Fin k) t)
local notation "records" => NativeOrdinaryTightRead.Records (ambient:=ambient) (src:=src) (point:=point) G sites rows root dist name


theorem recorded (b : ClosedPhysicalRoot.Book (Fin k) (Fin k))
    (ss : List (NativePhysicalCalendar.Sample (Fin k) (Fin k) t))
    (z : NativeOrdinaryService.Receipt ambient src point) (old : records b ss) :
    records {b with physical:=PhysicalBusiness.put b.physical z.target .direct z.price} ss := by
  refine ⟨PhysicalBusiness.writes old.costs z.target z.attained,?_,old.actual,old.order⟩
  refine ⟨old.writes.earlier,?_,old.writes.thenRead⟩
  intro rec logged y order u note
  exact ExteriorWrites.put_keeps b.physical z.target .direct z.price y order u
    (old.writes.delivered rec logged y order u note)

theorem funded (slots : NativeColdOffers.Handles (Fin k) h)
    (s : NativeColdPhysical.State (Fin k) (Fin k) t h) (xs : List (NativeOrdinaryService.Receipt ambient src point))
    (old : records s.store.machine.body s.samples) :
    let out := (xs.map NativeOrdinaryService.Receipt.toSeed).foldl (NativeOrdinaryService.offer slots) s
    records out.store.machine.body out.samples := by
  induction xs generalizing s with
  | nil => exact old
  | cons z xs ih =>
    apply ih (NativeOrdinaryService.offer slots s z.toSeed)
    simp only [NativeOrdinaryService.offer, NativeColdOffers.machine, WindowExhaustion.update]
    exact recorded G sites rows root dist name s.store.machine.body s.samples z old

end UndirectedSSSP.NativeOrdinaryArchiveDeposits
