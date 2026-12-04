import NativeMemoryScalarDelivery

/-! A strictly paid clock gap orders the two actual callback serials.
This is the step used to read a direct slot after a selected exterior writer. -/
noncomputable section
set_option maxHeartbeats 1700000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeMemoryPaidOrder
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest Handle capacity)
open NativeMemoryProgram (program)
open NativeCopiedAdmission (Seen jobs Paid)
open NativeCopiedReceipts (compiled)
open NativeOldRegistration (test)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (δ ε : ℝ) (slot : Fin (capacity q D))
local notation "L" => program q p D δ ε slot
local notation "point" => NativeMemoryJobs.clock q p D δ ε (NativeMemoryRegistration.micro q)

theorem actual {a b : Handle q D} (x : Seen L a) (y : Seen L b) (fee : ℝ) (nonneg : 0≤fee)
    (clock : test fee (point a) (point b)=true) (gap : x.record.1.key+fee<y.record.1.key) : Paid x y := by
  have ordered := NativeMemoryProgram.ordered q p D δ ε slot
  let route := NativeMemoryProgram.routing q p D δ ε slot
  by_cases same : (point a).tree=(point b).tree
  · have shared := x.shared ordered y same
    have mem := (NativeRootForest.entered (compiled L) (L).seeds (jobs L) (GraphForest.initial (L).source) x.root x.opened).1
    refine .same shared (route.nonnegative _ mem) ?_
    have atA : (point a).tree=x.root.job.id := x.home.symm
    have paid := NativeMemoryProgram.paid_at q p D δ ε slot x.root.job mem a b atA (same.symm.trans atA) fee nonneg clock
    have assignedA := route.inverse _ mem x.sample.reading.address a (x.logged.assigned.trans (congrArg some x.handle))
    have moved {d : Handle q D} (v : Seen L d) (run : NativeRootForest.Executed (Handle q D) (Handle q D)) (h : v.root=run) :
        run.job.location.handle (h ▸ v.sample : NativePhysicalCalendar.Sample _ _ run.job.tree).reading.address=some d := by
      cases h
      exact v.logged.assigned.trans (congrArg some v.handle)
    have assignedB := route.inverse _ mem _ b (moved y x.root shared)
    rw [assignedA,assignedB] at paid
    exact (add_le_add_right paid _).trans_lt gap
  · apply Paid.forward
    change (point a).tree<(point b).tree
    simpa only [test,dite_eq_right same,decide_eq_true_eq] using clock

end UndirectedSSSP.NativeMemoryPaidOrder
