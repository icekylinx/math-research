import NativePreplacementGraft

/-! Changing the preplacement units preserves the full unfiltered
source-certificate copy stream, including duplicate physical origins.
The cast only changes the proof of the slot limit. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1600000
namespace UndirectedSSSP.NativePreplacementRoster
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest capacity Handle)
open NativeMarkedFiberJobs (slots size)
open NativeCopiedRows (Copy)
open NativeRoles (Address Table)
open NativeMemoryCopies (drop)
open NativeRetimePayment (Fits)
open NativeCappedForest (ClockTree)

def retype {n c d : Nat} (eq : c=d) (a : Copy n c) : Copy n d := ⟨a.role,⟨a.slot.val,eq ▸ a.slot.isLt⟩⟩

theorem back {n c d : Nat} (eq : c=d) (a : Copy n c) : retype eq.symm (retype eq a)=a := by cases eq;rfl

private def catalogue {n b : Nat} (data : Table n b) (memory : NativeBodyMemory.Table n ℝ) (cap : Nat)
    (sizes : Address n→Nat) (bound : ∀a,sizes a≤cap) {count : Nat}
    (owner : Address n→Nat→Fin count) (preorder : List (Fin count)) : List (Copy n (2*cap)) :=
  let old := (NativeRoles.tickets data).flatMap fun a => (List.finRange (sizes a)).map fun i =>
    (⟨a,⟨i.val,i.isLt.trans_le (bound a)⟩⟩ : Copy n cap)
  NativeCertificateCopies.roster (fun a : Copy n (2*cap) => owner (drop a).role (drop a).slot.val)
    (NativeMemoryTargets.copies memory old) preorder

private theorem agree {n b : Nat} (data : Table n b) (memory : NativeBodyMemory.Table n ℝ) {c d : Nat}
    (eq : c=d) {f g : Address n→Nat} (same : f=g) (p : ∀a,f a≤c) (q : ∀a,g a≤d)
    {count : Nat} (owner : Address n→Nat→Fin count) (pre : List (Fin count)) :
    (catalogue data memory c f p owner pre).map (retype (congrArg (2*·) eq))=catalogue data memory d g q owner pre := by
  cases eq
  cases same
  exact List.map_id _

variable {n m : Nat} {s : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es s}
  (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size)
  (clocks : Nat→ClockTree) (fit : ∀i,Fits (D.trees i) (clocks i))
  (ordered : ∀i : Fin D.count,OrderedCuts.Hierarchy (clocks i.val))
  (pos : ∀i : Fin D.count,CompleteNativeGrid.PositiveWidths (clocks i.val))
local notation "fresh" => NativeForestRetime.build D clocks fit ordered pos
local notation "eqCap" => NativeForestRetime.slots_kept D clocks fit ordered pos
local notation "G" => geometry q p

def copy (a : Handle q fresh) : Handle q D := retype (congrArg (2*·) eqCap) a
def castBack (a : Handle q D) : Handle q fresh := retype (congrArg (2*·) (eqCap).symm) a

theorem copies : ((NativeMemoryJobs.physicalRoster q p fresh).map (copy q D clocks fit ordered pos))=
    NativeMemoryJobs.physicalRoster q p D := by
  apply agree (NativeRoles.table G) (NativeBodyMemory.fromGeometry G) eqCap
    (f:=size D.count (fresh).names) (g:=size D.count D.names)
  · funext a
    apply NativeForestRetime.bucket_size
  · exact fun a => NativeOldFibers.capacity_bound _ _ (NativeOldRegistration.base a)
  · exact fun a => NativeOldFibers.capacity_bound _ _ (NativeOldRegistration.base a)

theorem filtered (keep : Handle q fresh→Bool) :
    ((((NativeMemoryJobs.physicalRoster q p fresh).filter (fun a => a.role.role.real)).filter keep).map
      (copy q D clocks fit ordered pos))=
    ((NativeMemoryJobs.physicalRoster q p D).filter (fun a => a.role.role.real)).filter
      (fun a => keep (castBack q D clocks fit ordered pos a)) := by
  rw [←copies q p D clocks fit ordered pos]
  simp only [List.filter_map,List.filter_filter]
  congr 1

theorem old_home (a : Handle q fresh) :
    (NativeMarkedFiberJobs.location (fresh).count (fresh).names (fresh).fallback (drop a)).tree=
    (NativeMarkedFiberJobs.location D.count D.names D.fallback (drop (copy q D clocks fit ordered pos a))).tree :=
  congrArg OrderedCuts.Location.tree (NativeForestRetime.located fit D.names D.count D.fallback (drop a))

end UndirectedSSSP.NativePreplacementRoster
