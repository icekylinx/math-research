import NativeMemoryScalarDelivery

/-! Charge the actual copied clock for a once-only scalar row, including
rows already consumed by an earlier callback in the same active container. -/
noncomputable section
set_option maxHeartbeats 1800000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeMemoryReadyDelivery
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

theorem actual {a : Handle q D} (x : Seen L a) (r : currentRow q D) (z : ℝ≥0)
    (selected : NativeCopiedProxyTimes.Selected L x r z) (distinct : a≠r.head) (fee : ℝ) (nonneg : 0≤fee)
    (clock : test fee (point a) (point r.head)=true) (limit : ℝ)
    (value : charge q p r z≤limit) (paid : x.record.1.key+fee≤limit) :
    ∃y : Seen L r.head,y.record.1.key≤limit := by
  obtain ⟨gen,_,enabled,_,_⟩ := (NativeCopiedRows.register_exact ..).mp selected.registered
  have roles := (NativeRoles.operations_roles T p.guard (List.fst_mem_of_mem_zipIdx gen)).2.1
  have real : NativeBaseJobs.real T r.head.role=true :=
    Bool.and_eq_true_iff.mpr ⟨selected.real,List.contains_iff_mem.mpr ((NativeRoles.ticket_iff ..).mp roles)⟩
  let route := NativeMemoryProgram.routing q p D δ ε slot
  apply NativeCopiedProxyTimes.deliver L (NativeMemoryProgram.ordered q p D δ ε slot) route x r z selected
    (NativeMemoryProgram.covers q p D δ ε slot r.head enabled real) limit value
  by_cases same : (point a).tree=(point r.head).tree
  · have mem := (NativeRootForest.entered (compiled L) (L).seeds (jobs L) (GraphForest.initial (L).source) x.root x.opened).1
    have atA : (point a).tree=x.root.job.id := x.home.symm
    have cap := NativeMemoryProgram.paid_at q p D δ ε slot x.root.job mem a r.head atA (same.symm.trans atA) fee nonneg clock
    have observed := route.inverse x.root.job mem x.sample.reading.address a (x.logged.assigned.trans (congrArg some x.handle))
    rw [observed] at cap
    exact Or.inr ⟨same,distinct,(add_le_add_right cap _).trans paid⟩
  · have forward : (point a).tree<(point r.head).tree := by simpa only [test,dite_eq_right same,decide_eq_true_eq] using clock
    exact Or.inl forward

end UndirectedSSSP.NativeMemoryReadyDelivery
