import NativeMemoryActualCuts

/-! The copied root jobs keep each live ticket at its own physical site.
A paid operation out of an actual callback thus yields the first-writer
payment needed to release an exterior entry in the archived raw bank. -/
noncomputable section
set_option maxHeartbeats 1900000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeMemoryFirstPayment
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest Handle capacity roster)
open NativeMemoryProgram (program)
open NativeCopiedAdmission (Seen jobs)
open NativeCopiedReceipts (compiled)
open NativeRootForest (Job)
open NativeOldRegistration (test)
open OrderedCuts (original Location)
open NativeCappedForest (ClockTree)
open NativeMemoryCopies (bottom)
open NativeCopiedBoundary (label)
open NativeCopiedFirstWriters (Payment)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (δ ε : ℝ) (slot : Fin (capacity q D))
local notation "L" => program q p D δ ε slot
local notation "G" => geometry q p
local notation "T" => NativeRoles.table G
local notation "M" => NativeBodyMemory.fromGeometry G
local notation "point" => NativeMemoryJobs.clock q p D δ ε (NativeMemoryRegistration.micro q)
local notation "X" => NativeMemoryJobs.family q p D δ ε (NativeMemoryRegistration.micro q) (NativeMemoryRegistration.micro_positive q)

theorem address_unique (job : Job (Handle q D) (Handle q D)) (mem : job∈jobs L)
    (a b : Handle q D) (ha : a∈roster q p D) (hb : b∈roster q p D)
    (atA : (point a).tree=job.id) (atB : (point b).tree=job.id)
    (equal : job.location.address a=job.location.address b) : a=b := by
  obtain ⟨i,sites,has,rfl⟩ := NativeMemoryProgram.member q p D δ ε slot mem
  change (point a).tree=i.val at atA
  change (point b).tree=i.val at atB
  change NativeFiberJobs.address X i a=NativeFiberJobs.address X i b at equal
  unfold NativeFiberJobs.address at equal
  change (if h : (point a).tree=i.val then _ else _)=(if h : (point b).tree=i.val then _ else _) at equal
  rw [dite_eq_left atA,dite_eq_left atB] at equal
  apply NativeMemoryJobs.unique q p D δ ε _ a b ha hb
  have decode {ts : Nat→ClockTree} (x y : Location ts) (i : Nat) (ax : x.tree=i) (bx : y.tree=i)
      (same : ((congrArg ts ax) ▸ x.site)=((congrArg ts bx) ▸ y.site)) : original x=original y := by
    rcases x with ⟨u,x⟩
    rcases y with ⟨v,y⟩
    change u=i at ax; change v=i at bx
    subst u; subst v
    change x=y at same
    subst y
    rfl
  exact decode _ _ _ atA atB equal

theorem actual {a : Handle q D} (x : Seen L a) (t : Handle q D)
    (ha : a∈roster q p D) (ht : t∈roster q p D) (distinct : a≠t)
    (fee : ℝ) (positive : 0≤fee) (paid : test fee (point a) (point t)=true)
    (budget : x.record.1.key+fee≤NativeCopiedRows.adjust T (bottom M) t (label q t.site)) :
    Payment x t := by
  let job := x.root.job
  have mem : job∈jobs L := (NativeRootForest.entered (compiled L) (L).seeds (jobs L) (GraphForest.initial (L).source) x.root x.opened).1
  by_cases same : (point a).tree=(point t).tree
  · have atA : (point a).tree=job.id := x.home.symm
    have atT := same.symm.trans atA
    have inverse := (NativeMemoryProgram.routing q p D δ ε slot).inverse job mem x.sample.reading.address a
      (x.logged.assigned.trans (congrArg some x.handle))
    refine .localEntry atT ?_ ?_
    · rw [NativeMemorySamplePayments.raw_port q p D δ ε slot job mem,←inverse]
      exact fun h => distinct (address_unique q p D δ ε slot job mem a t ha ht atA atT h)
    · rw [NativeMemorySamplePayments.price q p D δ ε slot job mem,NativeMemorySamplePayments.raw_port q p D δ ε slot job mem,←inverse]
      exact (add_le_add_right (NativeMemoryProgram.paid_at q p D δ ε slot job mem a t atA atT fee positive paid) _).trans budget
  · apply Payment.prior
    change (point a).tree<(point t).tree
    simpa only [test,dite_eq_right same,decide_eq_true_eq] using paid

end UndirectedSSSP.NativeMemoryFirstPayment
