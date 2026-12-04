import NativeMemoryRootLookup
import NativeMemoryBodyVolume

/-! Measured binary root queries and shared-array volume in the memory
plan. These bounds count the real queries; sparse virtual-tree building
and the affordable-container searches are separate costs. -/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1600000
namespace UndirectedSSSP.NativeMemoryRootCost
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeCappedForest (ClockTree)
open NativeRoles (Table)
open NativeCopiedRows (Copy)
open NativeMemoryTargets (byBody)
open NativeMemoryRootLookup (bank lookup)
open OrderedCuts (Location)
variable {n m N b c : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n}
  {mask : SourceMask es s} {trees : Nat → ClockTree}

theorem arrays (data : Table N b) (whereAt : Copy N c → Location trees) (xs : List (Copy N c)) :
    ((List.finRange b).map (fun body => ((bank data whereAt xs).get body).size)).sum≤xs.length := by
  have sum (bs : List (Fin b)) :
      (bs.map (fun body => ((bank data whereAt xs).get body).size)).sum≤
        (bs.map (fun body => ((byBody data xs).get body).length)).sum := by
    induction bs with
    | nil => simp
    | cons body tail ih =>
      simp only [List.map_cons,List.sum_cons]
      exact Nat.add_le_add (NativeMemoryRootLookup.bank_size data whereAt xs body) ih
  exact (sum (List.finRange b)).trans (NativeBucketVolume.bucket_mass _ xs)

def queries (data : Table N b) (whereAt : Copy N c → Location trees) (xs : List (Copy N c)) : Nat :=
  let cache := bank data whereAt xs
  (xs.map fun a => (data.get a.site).body.elim 0 (fun body => (lookup (cache.get body) (whereAt a).tree).2)).sum

theorem query_bound (data : Table N b) (whereAt : Copy N c → Location trees) (xs : List (Copy N c))
    (cap : Nat) (bound : ∀body,((byBody data xs).get body).length≤cap) :
    queries data whereAt xs≤xs.length*(Accounting.bits cap+1) := by
  let fee (a : Copy N c) := (data.get a.site).body.elim 0
    (fun body => (lookup ((bank data whereAt xs).get body) (whereAt a).tree).2)
  have each (a : Copy N c) : fee a≤Accounting.bits cap+1 := by
    cases owner : (data.get a.site).body with
    | none => simp [fee,owner]
    | some body =>
      have tests := NativeMemoryRootLookup.lookup_comparisons ((bank data whereAt xs).get body) (whereAt a).tree
      have size := (NativeMemoryRootLookup.bank_size data whereAt xs body).trans (bound body)
      have bits := LocalCosts.bits_mono size
      simp only [Accounting.bits] at bits ⊢
      simpa only [fee,owner,Option.elim_some] using tests.trans (by omega)
  have sum (ys : List (Copy N c)) : (ys.map fee).sum≤ys.length*(Accounting.bits cap+1) := by
    induction ys with
    | nil => simp
    | cons a tail ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
      have first := each a
      omega
  exact sum xs

variable (q : mask.Quotient) (limit : Nat) (ε : ℝ≥0) (eps : 0<ε)
local notation "D" => NativeMemoryGraft.run q limit ε eps
local notation "P" => NativeRadialCompiler.parameters q.addresses.size
local notation "T" => NativeRoles.table (NativeGroupedSolve.geometry q P)

theorem actual_arrays (δ : ℝ) :
    ((List.finRange (NativeGroupedSolve.geometry q P).bodyCount).map
      (fun body => ((bank T (NativeMemoryJobs.start q P D δ) (NativeMemoryJobs.roster q P D)).get body).size)).sum≤
      448*q.addresses.size :=
  (arrays _ _ _).trans (NativeMemoryVolume.actual_roster q limit ε eps P)

theorem actual_queries (δ : ℝ) :
    queries T (NativeMemoryJobs.start q P D δ) (NativeMemoryJobs.roster q P D)≤
      4928*(q.addresses.size*Accounting.L q.addresses.size) := by
  have first := query_bound T (NativeMemoryJobs.start q P D δ) (NativeMemoryJobs.roster q P D)
    (448*Accounting.blockSize q.addresses.size)
    (fun body => (NativeMemoryBodyVolume.actual_body_population q limit ε eps body).le)
  have count := NativeMemoryVolume.actual_roster q limit ε eps P
  have bits : Accounting.bits (448*Accounting.blockSize q.addresses.size)≤Accounting.L q.addresses.size+9 := by
    have h := SSSP.OrderedGrouping.Costs.multiplicity_bits q.addresses.size 448
    exact (LocalCosts.bits_mono (show 448*Accounting.blockSize q.addresses.size≤
      2+448*Accounting.blockSize q.addresses.size by omega)).trans (by simpa [Accounting.bits] using h)
  have positive : 1≤Accounting.L q.addresses.size := Accounting.iter_pos 4 _
  have fee : Accounting.bits (448*Accounting.blockSize q.addresses.size)+1≤11*Accounting.L q.addresses.size := by omega
  exact first.trans ((Nat.mul_le_mul count fee).trans_eq (by ring))

theorem grouping_and_queries (δ : ℝ) :
    NativeMemoryBodyVolume.rootTests T (NativeMemoryJobs.start q P D δ) (NativeMemoryJobs.roster q P D)+
      queries T (NativeMemoryJobs.start q P D δ) (NativeMemoryJobs.roster q P D)≤
        9408*(q.addresses.size*Accounting.L q.addresses.size) := by
  have sort := NativeMemoryBodyVolume.actual_root_tests q limit ε eps δ
  have read := actual_queries q limit ε eps δ
  omega

end UndirectedSSSP.NativeMemoryRootCost
