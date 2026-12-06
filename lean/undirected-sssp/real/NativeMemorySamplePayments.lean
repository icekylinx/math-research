import NativeMemoryProgram

/-! Every calibrated job's actual passive addressing satisfies the predecessor
price inequality, including for tickets whose common root lies elsewhere. -/
noncomputable section
set_option maxHeartbeats 1800000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeMemorySamplePayments
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest Handle capacity)
open NativeMemoryProgram (program)
open NativeMemoryOperating (currentRow)
open NativeMemoryCopies (bottom)
open NativeCopiedAdmission (jobs)
open NativeOldRegistration (test)
open NativeRootForest (Job)
open ProxyCalendar.ObservedForest (barrier)
open MarkTree (Site)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (δ ε : ℝ) (slot : Fin (capacity q D))
local notation "L" => program q p D δ ε slot
local notation "G" => geometry q p
local notation "T" => NativeRoles.table G
local notation "M" => NativeBodyMemory.fromGeometry G
local notation "E" => HardeningPipeline.edges q.numerical
local notation "point" => NativeMemoryJobs.clock q p D δ ε (NativeMemoryRegistration.micro q)
local notation "X" => NativeMemoryJobs.family q p D δ ε (NativeMemoryRegistration.micro q) (NativeMemoryRegistration.micro_positive q)

theorem price (job : Job (Handle q D) (Handle q D)) (mem : job∈jobs L) (a : Handle q D) (z : ℝ≥0) :
    job.location.ports.adjust a z=NativeCopiedRows.adjust T (bottom M) a z := by
  obtain ⟨i,sites,has,rfl⟩ := NativeMemoryProgram.member q p D δ ε slot mem
  rfl

theorem raw_port (job : Job (Handle q D) (Handle q D)) (mem : job∈jobs L) (a : Handle q D) :
    job.location.ports.ticket a=a := by
  obtain ⟨i,sites,has,rfl⟩ := NativeMemoryProgram.member q p D δ ε slot mem
  rfl

private theorem zero {t : NativeCappedForest.ClockTree} (x : Site t) : barrier x x=0 := by induction x <;> simp_all [barrier]

private theorem outside (job : Job (Handle q D) (Handle q D)) (mem : job∈jobs L) (a b : Handle q D)
    (away : (point a).tree≠job.id) (other : (point b).tree≠job.id) :
    barrier (job.location.address a) (job.location.address b)=0 := by
  obtain ⟨i,sites,has,rfl⟩ := NativeMemoryProgram.member q p D δ ε slot mem
  change (point a).tree≠i.val at away
  change (point b).tree≠i.val at other
  change barrier (NativeFiberJobs.address X i a) (NativeFiberJobs.address X i b)=0
  unfold NativeFiberJobs.address
  change barrier (if h : (point a).tree=i.val then _ else _) (if h : (point b).tree=i.val then _ else _)=0
  rw [dite_eq_right away,dite_eq_right other,zero]

theorem predecessor (job : Job (Handle q D) (Handle q D)) (mem : job∈jobs L) (r : currentRow q D)
    (funded : NativeMemoryPassiveVariants.Paid q p D δ ε r) (z : ℝ≥0) :
    let loc := job.location
    loc.ports.ticketRoot r.tail<loc.ports.ticketRoot r.head ∨
      (loc.ports.ticketRoot r.tail=loc.ports.ticketRoot r.head ∧
        loc.ports.adjust r.tail z+barrier (loc.address (loc.ports.ticket r.tail)) (loc.address (loc.ports.ticket r.head))≤
        loc.ports.adjust r.head (z+((E).get r.op.id).weight)) := by
  intro loc
  obtain ⟨nn,paid⟩ := funded z
  let b := NativeCopiedRows.adjust T (bottom M) r.head (z+((E).get r.op.id).weight)-
    NativeCopiedRows.adjust T (bottom M) r.tail z
  change 0≤b at nn
  change test b (point r.tail) (point r.head)=true at paid
  have home := (NativeMemoryProgram.ports q p D δ ε slot).home job mem
  simp only [loc,home,price q p D δ ε slot job mem,raw_port q p D δ ε slot job mem]
  change (point r.tail).tree<(point r.head).tree ∨ ((point r.tail).tree=(point r.head).tree ∧ _)
  by_cases same : (point r.tail).tree=(point r.head).tree
  · right
    refine ⟨same,?_⟩
    have cap : barrier (job.location.address r.tail) (job.location.address r.head)≤b := by
      by_cases atRoot : (point r.tail).tree=job.id
      · exact NativeMemoryProgram.paid_at q p D δ ε slot job mem r.tail r.head atRoot (same.symm.trans atRoot) b nn paid
      · rw [outside q p D δ ε slot job mem r.tail r.head atRoot (fun h => atRoot (same.trans h))]
        exact nn
    exact (le_sub_iff_add_le'.mp cap)
  · left
    simpa only [test,dite_eq_right same,decide_eq_true_eq] using paid

end UndirectedSSSP.NativeMemorySamplePayments
