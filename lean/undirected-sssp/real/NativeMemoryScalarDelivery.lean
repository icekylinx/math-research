import NativeCopiedProxyTimes
import NativeMemoryFirstPayment

/-! Deliver literal scalar rows and host hooks to their actual covered
receiver, in the same or a later root. The fee is evaluated on the copied
clock and the local archive retains the exact tagged cut that emitted it. -/
noncomputable section
set_option maxHeartbeats 1800000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeMemoryScalarDelivery
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest Handle capacity)
open NativeMemoryProgram (program)
open NativeCopiedAdmission (Seen jobs native Covers)
open NativeCopiedReceipts (compiled Callback)
open NativeCopiedProxyTimes (headFire charge)
open NativeMemoryOperating (currentRow)
open NativeOldRegistration (test)
open NativeCopiedRows (Copy Registered)
open ProxyCalendar.ObservedForest (barrier)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (δ ε : ℝ) (slot : Fin (capacity q D))
local notation "L" => program q p D δ ε slot
local notation "G" => geometry q p
local notation "T" => NativeRoles.table G
local notation "E" => HardeningPipeline.edges q.numerical
local notation "point" => NativeMemoryJobs.clock q p D δ ε (NativeMemoryRegistration.micro q)
local notation "ops" => NativeRoles.operations E T p.guard
local notation "kept" => NativeCopiedRows.register ops (L).placement (L).permits

def literal {a : Handle q D} (x : Seen L a) (b : Handle q D) (value : ℝ) :=
  let target := headFire L b
  ProxyCalendar.emit x.record.1 target value (fun _ => x.sample.reading.cut
    (x.root.job.location.address (x.root.job.location.ports.destination target)))

theorem stored {a : Handle q D} (x : Seen L a) (r : currentRow q D) (stored : r∈kept)
    (z : ℝ≥0) (bank : Callback (L).placement r x.record z) {real : r.op.head.role.real=true}
    (effect : r.op.effect=.scalar real) : literal q p D δ ε slot x r.head (charge q p r z)∈x.root.after.offers := by
  let target := headFire L r.head
  let batch := fun source : PhysicalBusiness.Donor =>
    (⟨r.tail,source,[r.business T (L).placement]⟩ : PhysicalBusiness.Batch (OriginalRows.graph E) Copy.site)
  have emitted : ∃ source,r.batch T (L).placement=some (batch source) ∧ BodyAssembly.SnapshotDonor (batch source) x.record z := by
    cases bank with
    | direct a dispatch on fired read =>
      exact ⟨.direct x.record.1.address,by simp [Registered.batch,dispatch,on,fired,batch],.inl ⟨rfl,read⟩⟩
    | terminal a dispatch on fired read =>
      exact ⟨.terminal x.record.1.address,by simp [Registered.batch,dispatch,on,fired,batch],.inr ⟨rfl,read⟩⟩
  obtain ⟨source,built,read⟩ := emitted
  exact NativeActivePropagation.written_at_cut (compiled L) (L).seeds (jobs L) (GraphForest.initial (L).source)
    x.root x.opened x.sample x.archived (batch source) (NativeCopiedRows.compiled_emit _ _ _ _ stored built) z read.fixed
    (r.business T (L).placement) (List.mem_singleton_self _) target (charge q p r z)
    (by simp [RegisteredReceivers.intended,Registered.business,effect,target,charge,headFire])

theorem deliver {a : Handle q D} (x : Seen L a) (b : Handle q D) (distinct : a≠b) (cover : Covers L b)
    (price : ℝ) (sent : literal q p D δ ε slot x b price∈x.root.after.offers)
    (fee : ℝ) (nonneg : 0≤fee) (clock : test fee (point a) (point b)=true)
    (limit : ℝ) (scalar : price≤limit) (paid : x.record.1.key+fee≤limit) :
    ∃y : Seen L b,y.record.1.key≤limit := by
  have ordered := NativeMemoryProgram.ordered q p D δ ε slot
  let route := NativeMemoryProgram.routing q p D δ ε slot
  by_cases same : (point a).tree=(point b).tree
  · have mem := (NativeRootForest.entered (compiled L) (L).seeds (jobs L) (GraphForest.initial (L).source) x.root x.opened).1
    have atA : (point a).tree=x.root.job.id := x.home.symm
    have cap := NativeMemoryProgram.paid_at q p D δ ε slot x.root.job mem a b atA (same.symm.trans atA) fee nonneg clock
    have observed := route.inverse x.root.job mem x.sample.reading.address a (x.logged.assigned.trans (congrArg some x.handle))
    rw [observed] at cap
    exact NativeCopiedProxyTimes.shared_offer L ordered route x x.sample x.archived le_rfl price sent same distinct cover
      limit ((add_le_add_right cap _).trans paid) scalar
  · have forward : (point a).tree<(point b).tree := by simpa only [test,dite_eq_right same,decide_eq_true_eq] using clock
    obtain ⟨y,upper⟩ := NativeCopiedProxyTimes.cross_offer L ordered x x.sample x.root_id price sent forward cover
    exact ⟨y,upper.trans scalar⟩

theorem actual {a : Handle q D} (x : Seen L a) (r : currentRow q D) (keptRow : r∈kept)
    (z : ℝ≥0) (bank : Callback (L).placement r x.record z) {real : r.op.head.role.real=true}
    (effect : r.op.effect=.scalar real) (distinct : a≠r.head) (fee : ℝ) (nonneg : 0≤fee)
    (clock : test fee (point a) (point r.head)=true) (limit : ℝ)
    (value : charge q p r z≤limit) (paid : x.record.1.key+fee≤limit) :
    ∃y : Seen L r.head,y.record.1.key≤limit := by
  obtain ⟨gen,_,enabled,_,_⟩ := (NativeCopiedRows.register_exact ..).mp keptRow
  have roles := (NativeRoles.operations_roles T p.guard (List.fst_mem_of_mem_zipIdx gen)).2.1
  have isReal : NativeBaseJobs.real T r.head.role=true :=
    Bool.and_eq_true_iff.mpr ⟨real,List.contains_iff_mem.mpr ((NativeRoles.ticket_iff ..).mp roles)⟩
  exact deliver q p D δ ε slot x r.head distinct (NativeMemoryProgram.covers q p D δ ε slot r.head enabled isReal)
    _ (stored q p D δ ε slot x r keptRow z bank effect) fee nonneg clock limit value paid

end UndirectedSSSP.NativeMemoryScalarDelivery
