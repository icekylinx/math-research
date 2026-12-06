import NativeAssignedFirstScanBudget
import NativeBucketVolume

/-! Count the three kinds of work in the old copied-coordinate directory:
the DFS visits and mark callbacks, actual emitted and scattered occurrences,
and the filled role and copied-slot tables. All lists retain duplicates. -/
noncomputable section
set_option quotPrecheck false
namespace UndirectedSSSP.NativeAssignedFirstDirectoryCost
open scoped NNReal
open NativeMarkedFiberJobs (Anchors marks slots)
open NativeCappedForest (ClockTree)
open NativeClockOffsets (Keyed)
open NativeOldRegistration (base)
open OrderedCuts (rank Location)
open ExecutableFrontend (InputEdges SourceMask)

variable {n : Nat} {trees : Nat→ClockTree} (count : Nat) (A : Anchors n trees)

def walk (i : Nat) :=
  NativeClockOffsets.walk (trees i) (fun x k rows =>
    (marks A i x).foldl (fun out a => (base a,i,k)::out) rows) 0 ([] : List (Keyed n))

theorem emitted_root (i : Nat) :
    (walk A i).value.reverse=NativeClockOffsets.rootRows (marks A) i := rfl

private theorem atMostOne (xs : List α) (f : α→Option β) :
    (xs.map (fun x=>(f x).toList.length)).sum≤xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have point : (f x).toList.length≤1 := by cases f x <;> simp
    change (f x).toList.length+(xs.map (fun z => (f z).toList.length)).sum≤xs.length+1
    omega

theorem offered_root (i : Nat) :
    (NativeClockOffsets.rootRows (marks A) i).length≤rank.lpack (trees i) := by
  rw [NativeClockOffsets.rootRows_count]
  exact (atMostOne (NativeOldFibers.leaves (trees i)) (A i)).trans_eq (NativeMemoryTreeVolume.leaf_length _)

def walkWork :=
  ((List.range count).map fun i => (walk A i).visits+(walk A i).callbacks).sum

def emitted := NativeClockOffsets.emitted count (marks A)

def stable := BusinessIndex.bucketed (fun e : Keyed n => some e.1.index) (emitted count A)

def scatter :=
  ((List.finRange (8*n)).map (fun i => ((stable count A).get i).length)).sum

/-- Count mark insertion, reversal, root concatenation and scattering for
each occurrence. Mapping and array conversion each visit every stored entry.
Charge five full role ranges for the stable bucket vector, transformed
buckets, sizes, and the outer pointer directory. Both coordinate vectors
are filled at all copied slots. -/
def paid :=
  walkWork count A+4*(emitted count A).length+2*scatter count A+
    5*(8*n)+2*(8*n*slots count A)

def population := ((List.range count).map (fun i => rank.lpack (trees i))).sum

private theorem gather (xs : List α) (f g : α→Nat) (k : Nat) (each : ∀x,f x≤k*g x) :
    (xs.map f).sum≤k*(xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,Nat.mul_add];exact Nat.add_le_add (each x) ih

theorem actual :
    paid count A≤9*population (trees:=trees) count+5*(8*n)+2*(8*n*slots count A) := by
  have visit (i : Nat) : (walk A i).visits+(walk A i).callbacks≤3*rank.lpack (trees i) := by
    have h := NativeClockOffsets.walk_counts (trees i) (fun x k rows =>
      (marks A i x).foldl (fun out a => (base a,i,k)::out) rows) 0 ([] : List (Keyed n))
    change (walk A i).callbacks=_ ∧ (walk A i).visits+1=_ at h
    omega
  have walking : walkWork count A≤3*population (trees:=trees) count := gather _ _ _ _ visit
  have offers : (emitted count A).length≤population (trees:=trees) count := by
    unfold emitted NativeClockOffsets.emitted
    rw [List.length_flatMap]
    simpa only [Nat.one_mul,population] using gather (List.range count)
      (fun i => (NativeClockOffsets.rootRows (marks A) i).length) (fun i => rank.lpack (trees i)) 1
      (fun i => (offered_root A i).trans_eq (Nat.one_mul _).symm)
  have scattered : scatter count A≤(emitted count A).length := NativeBucketVolume.bucket_mass _ _
  unfold paid
  omega

variable {m : Nat} {s : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es s}
  (q : mask.Quotient) (limit : Nat) (ε : ℝ≥0) (eps : 0<ε) (C : Nat) (cp : 0<C) (δ : ℝ≥0)
local notation "F" => NativeGraftedClocks.run q limit ε
local notation "out" => NativeMemoryGraft.compile F (NativeGraftedNames.build F) (NativeMemoryGraft.prices q ε)
local notation "D" => NativePreplacementGraft.build C cp out eps

theorem input :
    NativeAssignedFirstScanBudget.measured q limit ε eps C cp δ+paid (D).count (D).names≤
      115532*n+25169920*m := by
  have scans := NativeAssignedFirstScanBudget.input q limit ε eps C cp δ
  have directory := actual (D).count (D).names
  have stock := NativeAssignedFirstScanBudget.population q limit ε eps C cp
  change population (trees:=(D).trees) (D).count≤324*q.addresses.size at stock
  have cap := (NativePreplacementGraft.capacity_kept C cp out eps).le.trans (NativeMemoryCapacity.run_capacity q limit ε eps)
  have slotsBound := Nat.mul_le_mul (Nat.mul_le_mul_left 8 q.addresses.size_le) cap
  change 8*q.addresses.size*slots (D).count (D).names≤8*n*32 at slotsBound
  have countBound := q.addresses.size_le
  omega

end UndirectedSSSP.NativeAssignedFirstDirectoryCost
