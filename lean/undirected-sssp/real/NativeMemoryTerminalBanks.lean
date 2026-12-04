import NativeMemoryRear

/-! A late terminal and its passive clone share one numbered old base. The
real terminal uses its site's largest admissible bottom, so every compatible
clone in that same base reaches the real terminal at zero physical price. -/
noncomputable section
set_option maxHeartbeats 1800000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeMemoryTerminalBanks
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest Handle roster clock start scope)
open NativeMemoryCopies (read bottom)
open NativeMemoryTargets (direction budget largest)
open NativeOldRegistration (base test localTest)
open NativeBodyMemory (Table choices)
open OrderedCuts (Location)
open MarkTree (Site)
open MemoryBands (Band)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size)
local notation "G" => geometry q p
local notation "T" => NativeRoles.table G
local notation "M" => NativeBodyMemory.fromGeometry G

private theorem lower (bs : List (Band ℝ)) (h : ℝ) :
    h≤bs.foldl (fun a b => max a b.bottom) h ∧ ∀ b∈bs, b.bottom≤bs.foldl (fun a b => max a b.bottom) h := by
  induction bs generalizing h with
  | nil => simp
  | cons b bs ih =>
    let next := max h b.bottom
    have high := (ih next).1
    refine ⟨(le_max_left ..).trans high,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | mem
    · exact (le_max_right ..).trans high
    · exact (ih next).2 x mem

theorem bottom_le {v c : Nat} (table : Table v ℝ) (a : NativeCopiedRows.Copy v (2*c)) :
    bottom table a≤largest table a.site := by
  let bs := (choices table a.site).filterMap id
  have h := lower bs 0
  cases atB : read table a with
  | none => simpa [bottom,atB,largest,bs] using h.1
  | some mem =>
    cases mem with
    | none => simpa [bottom,atB,largest,bs] using h.1
    | some b =>
      have inB : b∈bs := List.mem_filterMap.mpr ⟨some b,List.mem_of_getElem? atB,rfl⟩
      simpa [bottom,atB,largest,bs] using h.2 b inB

theorem old_base (δ : ℝ) (a b : Handle q D) (matchRole : base a.role=base b.role)
    (slot : NativeMemoryCopies.old a.slot=NativeMemoryCopies.old b.slot) : start q p D δ a=start q p D δ b := by
  apply congrArg (NativeRegularOrderedFrames.moved (NativeMemoryFirstRoster.order D) T δ D.names)
  change (NativeMarkedFiberJobs.table D.count D.names D.fallback).location (base a.role) (NativeMemoryCopies.old a.slot)=_
  rw [matchRole,slot]
  rfl

theorem self {trees : Nat→NativeCappedForest.ClockTree} (fee : ℝ) (x : Location trees) : test fee x x=true := by
  have same {t : NativeCappedForest.ClockTree} (a : Site t) : localTest fee a a=true := by
    induction a with | vertex => rfl | left a ih | right a ih => exact ih
  simp [test,same]

theorem late (δ ε : ℝ) (ep : 0≤ε) (a b : Handle q D) (listed : a∈roster q p D) (actual : b∈roster q p D)
    (clone : a.role.role=.lateClone) (gate : b.role.role=.late) (site : a.site=b.site)
    (slot : NativeMemoryCopies.old a.slot=NativeMemoryCopies.old b.slot)
    (j : Fin (geometry q p).bodyCount) (owner : ((T).get a.site).body=some j) :
    test 0 (clock q p D δ ε (NativeMemoryRegistration.micro q) a) (clock q p D δ ε (NativeMemoryRegistration.micro q) b)=true := by
  have same : base a.role=base b.role := by
    simp only [base,clone,gate]
    exact congrArg (fun v => (⟨v,.late⟩ : NativeRoles.Address q.addresses.size)) site
  have loc := old_base q p D δ a b same slot
  have endOwner : ((T).get b.site).body=some j := site ▸ owner
  have first : direction a.role.role=some false := clone ▸ rfl
  have last : direction b.role.role=some false := gate ▸ rfl
  have le : budget M ε a≤budget M ε b := by
    simp only [budget,clone,gate,reduceCtorEq,ite_true,ite_false]
    exact mul_le_mul_of_nonneg_left ((bottom_le M a).trans_eq (congrArg (largest M) site)) ep
  have h := NativeMemoryContainers.pass q p D δ ε ep j a b listed actual owner endOwner false first last le
    (by rw [loc]; exact self ..)
  rcases h with ⟨root,shared⟩|forward
  · have ahead := NativeMemoryRear.actual q p D δ ε a b listed actual j j owner endOwner first last root shared (clone ▸ rfl)
    simpa only [gate,NativeRoles.Role.real,ite_true] using ahead
  · exact forward

end UndirectedSSSP.NativeMemoryTerminalBanks
